import Erdos787Analytic.Sub443Sampler
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub439C2Audit

/-!
# Sub448: Pair442 from A5Pair442 — obstruction + corrected extraction

Scratch only: `C:\Temp\opencode\sub448_pair442.lean`.
Namespace `Erdos787Analytic.Sub451Pair442`.
Verify with `lake env lean C:\Temp\opencode\sub448_pair442.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.  No `lake build`.

## Findings (honest)

* `Pair442` verbatim (Sub443 §2) does **not** follow from `A5Pair442`:
  - `Pair442` quantifies over unrelated data: its row defect uses
    `(γc, ρ, W, T, X, εdef, δc, Llog)`, while `A5Pair442`'s pairing uses
    `(Γ, ρ1, ρ2, lam, θ, ε, r, m, A1, A2)`; no identification between the
    two parameter sets is stated in either definition.
  - `Pair442` has **no cap** on `εdef * δc / Llog` (needed: `≤ 1/16`,
    since `τ ≤ 1/4`), no `0 < Llog`, and no in-span control.
  - The smoothing in `A5Pair442` is uniform averaging over
    `Bohr(Γ ∪ Δ, ρ'')` plus the `r`-fold `productWeight` over
    `T.image (· - s0)`: for `χ ∈ span Γ` (in particular in-span
    non-trivial `χ`) the multiplier is `≈ 1`, **not** `0`.  So in-span
    Fourier mass is not killed by the smoothing; excess pairing can be
    entirely in-span.  There is no in-tree statement
    `ν̂(χ) = 0` for `χ ∈ span(Γ) ∖ {0}`.
* Concrete obstruction (`not_pair442448`): in `G = ZMod 2 × ZMod 2`
  with `γc = ψ ∘ fst` (`ψ` the non-trivial char of `ZMod 2`),
  `coordKer γc = {0} × ZMod 2`, `W = {(1,0), (1,1)}` is invariant under
  every `coordKer` translation, hence `relCoeff264 W χ = 0` for every
  active `χ`; yet with `ρ = 2` (`Bohr = univ`), `εdef = 1/2`,
  `δc = 1/8`, `Llog = 1` the RHS is `1/16` (capped regime) and the row
  defect `(1 + 1/2)·(1/2) = 3/4 ≤ 1 = rowAvg` holds.  So `Pair442` is
  **false as quantified**, even in the capped regime.
* What is true from a row defect alone (in-tree scalings):
  `discNorm442 B W {x₀} T = rowAvg / density_B(W)` (Sub446 identity),
  so the defect gives deviation `≥ εdef` from `|B|/|G|`, and Sub446's
  `exists_large_relCoeff_of_deviation442` gives some `χ ≠ 0` with
  `εdef²·|T| ≤ |B|²·‖relCoeff264 W χ‖²` — quadratic in `εdef`, with the
  `1/|B|`-type loss, and `χ ≠ 0` only (not active).
* Corrected conditional Pair442 (`pair442448_of_outspan448`): under
  Sub446's **out-of-span** discrepancy hypothesis (the missing input)
  plus the cap
  `εdef·δc/Llog ≤ min (εout²·α·δB) (1/16)`, `Pair442` holds.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv

namespace Erdos787Analytic.Sub451Pair442

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Verbatim audits -/

/-- **Pair442, verbatim** (`Sub443Sampler.lean:307-312`): `Iff.rfl`. -/
theorem pair442_verbatim448 {r : ℕ} (γc : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W T X : Finset G) (εdef δc Llog : ℝ) :
    Pair442 γc ρ W T X εdef δc Llog ↔
      ∀ x₀ ∈ X, (1 + εdef) * density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
          rowAvg438 W T x₀ →
        ∃ χ τ, (∃ y ∈ coordKer γc, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
          τ ≤ ‖relCoeff264 W χ‖ ∧ εdef * δc / Llog ≤ τ ^ 2 :=
  Iff.rfl

/-- **A5Pair442, verbatim** (`Sub443Sampler.lean:143-164`): `Iff.rfl`.
The pairing bound is
`1 + ε/2 ≤ μ(B₁) * (smoothed pairing)` with
`μ(B₁) = |Bohr(Γ,ρ1)| / card G`; there is no `W, T, X, γc, εdef, δc,
Llog` in it. -/
theorem a5Pair442_verbatim448 {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ} {A1 A2 : Finset G} :
    A5Pair442 (Γ := Γ) (ρ1 := ρ1) (ρ2 := ρ2) (lam := lam) (θ := θ)
        (ε := ε) (r := r) (m := m) (A1 := A1) (A2 := A2) ↔
      ∃ (b : Fin m → G) (s0 : G) (T : Finset G), s0 ∈ T ∧
        T ⊆ bohrSet Γ (lam * ρ2) ∧
        (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
          ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
            (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
          (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
        ∃ (Δ : Finset (AddChar G ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
          (∀ γ ∈ Finset.univ.filter
              (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
                (densityOfSubset (T.image (· - s0))) γ‖),
            ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
              (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
          1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ) *
            (∑ x : G, (((∑ y : G, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
              ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → G,
                  ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                    convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                      (x + t + ∑ j, tt j))))).re :=
  Iff.rfl

/-- No `τ ≤ 1/4` satisfies `εdef·δc/Llog ≤ τ²` when `1/16 < εdef·δc/Llog`:
`Pair442` as quantified needs the cap `εdef·δc/Llog ≤ 1/16`. -/
theorem no_tau_pair442448 {εdef δc Llog τ : ℝ} (hτ : τ ≤ 1 / 4)
    (hτnn : 0 ≤ τ) (hgt : 1 / 16 < εdef * δc / Llog) :
    ¬ εdef * δc / Llog ≤ τ ^ 2 := by
  intro hle
  have hsq : τ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hτnn hτ 2
  norm_num at hsq
  linarith

/-! ## §1. Ker-invariance kills every active coefficient -/

/-- If `W` is invariant under translation by `y` and `χ y ≠ 1`, then
`relCoeff264 W χ = 0` (the `W`-character sum is fixed by multiplication
by `conj (χ y) ≠ 1`). -/
theorem relCoeff_eq_zero_of_translate_invariant448 {W : Finset G}
    (hW : W.Nonempty) {y : G} (himg : W.image (fun x => x + y) = W)
    {χ : AddChar G ℂ} (hy : χ y ≠ 1) : relCoeff264 W χ = 0 := by
  rw [relCoeff264_apply442 hW]
  have hsum : (∑ x ∈ W, (starRingEnd ℂ) (χ x)) =
      (starRingEnd ℂ) (χ y) * ∑ x ∈ W, (starRingEnd ℂ) (χ x) := by
    calc (∑ x ∈ W, (starRingEnd ℂ) (χ x))
        = ∑ x ∈ W.image (fun x => x + y), (starRingEnd ℂ) (χ x) := by
          rw [himg]
      _ = ∑ x ∈ W, (starRingEnd ℂ) (χ (x + y)) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact add_right_cancel hab
      _ = (starRingEnd ℂ) (χ y) *
            ∑ x ∈ W, (starRingEnd ℂ) (χ x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [AddChar.map_add_eq_mul, map_mul]
          ring
  have hc1 : (starRingEnd ℂ) (χ y) ≠ 1 := by
    intro h
    apply hy
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2
  have hS : (∑ x ∈ W, (starRingEnd ℂ) (χ x)) = 0 := by
    have h0 : ((1 : ℂ) - (starRingEnd ℂ) (χ y)) *
        (∑ x ∈ W, (starRingEnd ℂ) (χ x)) = 0 := by
      calc ((1 : ℂ) - (starRingEnd ℂ) (χ y)) *
            (∑ x ∈ W, (starRingEnd ℂ) (χ x))
          = (∑ x ∈ W, (starRingEnd ℂ) (χ x)) -
              (starRingEnd ℂ) (χ y) * ∑ x ∈ W, (starRingEnd ℂ) (χ x) := by ring
        _ = 0 := by rw [← hsum]; simp
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso; apply hc1
      exact (sub_eq_zero.mp h).symm
    · exact h
  rw [hS, mul_zero]

/-- **General obstruction:** if `W` is invariant under every
`coordKer γc` translation and the row defect holds at some `x₀ ∈ X`,
then `Pair442` is false (every active `χ` has `relCoeff264 W χ = 0`,
so `0 < τ ≤ ‖relCoeff264 W χ‖` is impossible).  No cap on
`εdef·δc/Llog` can repair this: the active coefficient is zero. -/
theorem not_pair442_of_ker_invariant448 {r : ℕ} {γc : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W T X : Finset G} {εdef δc Llog : ℝ}
    (hW : W.Nonempty)
    (hinv : ∀ y ∈ coordKer γc, W.image (fun x => x + y) = W)
    (hdef : ∃ x₀ ∈ X, (1 + εdef) *
        density438 W (bohrSet (Finset.univ.image γc) ρ) ≤ rowAvg438 W T x₀) :
    ¬ Pair442 γc ρ W T X εdef δc Llog := by
  intro hpair
  obtain ⟨x₀, hx₀, hle⟩ := hdef
  obtain ⟨χ, τ, ⟨y, hy, hyne⟩, hτpos, _hτ14, hτcoeff, _hτbound⟩ :=
    hpair x₀ hx₀ hle
  have hrel : relCoeff264 W χ = 0 :=
    relCoeff_eq_zero_of_translate_invariant448 hW (hinv y hy) hyne
  rw [hrel, norm_zero] at hτcoeff
  linarith

/-! ## §2. Concrete obstruction in `ZMod 2 × ZMod 2` -/

/-- The non-trivial additive character of `ZMod 2`, `ψ(a) = (-1)^(a.val)`. -/
noncomputable def ψ448 : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (show ((-1 : ℂ)) ^ 2 = 1 by norm_num)

theorem ψ448_apply448 (a : ZMod 2) : ψ448 a = (-1 : ℂ) ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem ψ448_zero448 : ψ448 0 = 1 := by
  simp [ψ448_apply448]

theorem zmod2_cases448 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem ψ448_one448 : ψ448 1 = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [ψ448_apply448, h1]
  norm_num

theorem ψ448_eq_one_iff448 {a : ZMod 2} : ψ448 a = 1 ↔ a = 0 := by
  rcases zmod2_cases448 a with rfl | rfl
  · simp [ψ448_zero448]
  · rw [ψ448_one448]
    constructor
    · intro h; norm_num at h
    · intro h; norm_num at h

/-- `γc448 : Fin 1 → AddChar (ZMod 2 × ZMod 2) ℂ`, `γ(a,b) = ψ(a)`. -/
noncomputable def γc448 : Fin 1 → AddChar (ZMod 2 × ZMod 2) ℂ :=
  fun _ => ψ448.compAddMonoidHom (AddMonoidHom.fst (ZMod 2) (ZMod 2))

theorem γc448_apply448 (i : Fin 1) (y : ZMod 2 × ZMod 2) :
    γc448 i y = ψ448 y.1 := rfl

/-- `W448 = {(1,0), (1,1)}`: a full `coordKer`-coset transversal in the
first coordinate; invariant under every `coordKer` translation, and
supported on the in-span character `ψ ∘ fst`. -/
def W448 : Finset (ZMod 2 × ZMod 2) := {(1, 0), (1, 1)}

theorem bohr448_eq_univ448 :
    bohrSet (Finset.univ.image γc448) 2 = Finset.univ := by
  ext x
  simp only [mem_bohrSet, Finset.mem_univ, iff_true]
  intro γ hγ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ
  rw [γc448_apply448]
  rcases zmod2_cases448 x.1 with h | h
  · rw [h, ψ448_zero448]; simp
  · rw [h, ψ448_one448]; norm_num

theorem mem_coordKer448448 {y : ZMod 2 × ZMod 2} :
    y ∈ coordKer γc448 ↔ y.1 = 0 := by
  rw [mem_coordKer]
  constructor
  · intro h
    have h0 := h 0
    rw [γc448_apply448] at h0
    exact ψ448_eq_one_iff448.mp h0
  · intro h i
    rw [γc448_apply448, h, ψ448_zero448]

theorem W448_invariant448 :
    ∀ y ∈ coordKer γc448, W448.image (fun x => x + y) = W448 := by
  intro y hy
  have hy1 : y.1 = 0 := mem_coordKer448448.mp hy
  rcases zmod2_cases448 y.2 with h2 | h2
  · have hyy : y = (0, 0) := by
      rw [Prod.ext_iff]; exact ⟨hy1, h2⟩
    rw [hyy]; decide
  · have hyy : y = (0, 1) := by
      rw [Prod.ext_iff]; exact ⟨hy1, h2⟩
    rw [hyy]; decide

/-- **Concrete obstruction:** `Pair442` is false for
`γc448, ρ = 2, W448, T = {(0,0)}, X = {(1,0)}, εdef = 1/2, δc = 1/8,
Llog = 1`.  The `Pair442` RHS here is `1/16` (the capped regime), the
row defect is `(1 + 1/2)·(1/2) = 3/4 ≤ 1 = rowAvg_{W,T}(1,0)`, yet every
active character (those detecting the second coordinate) has
`relCoeff264 W448 χ = 0`. -/
theorem not_pair442448 :
    ¬ Pair442 γc448 2 W448 {(0, 0)} {(1, 0)} (1 / 2) (1 / 8) 1 := by
  have hWne : W448.Nonempty := ⟨(1, 0), by simp [W448]⟩
  refine not_pair442_of_ker_invariant448 hWne W448_invariant448 ?_
  refine ⟨(1, 0), by simp, ?_⟩
  have hdens : density438 W448 (bohrSet (Finset.univ.image γc448) 2) = 1 / 2 := by
    rw [bohr448_eq_univ448]
    unfold density438
    simp [W448]
    norm_num
  have hrow : rowAvg438 W448 {(0, 0)} ((1, 0) : ZMod 2 × ZMod 2) = 1 := by
    unfold rowAvg438
    simp [W448]
    decide
  rw [hdens, hrow]
  norm_num

/-- The capped RHS in `not_pair442448`: `εdef·δc/Llog = 1/16 ≤ 1/16`. -/
theorem pair442448_rhs_cap : (1 / 2 : ℝ) * (1 / 8) / 1 ≤ 1 / 16 := by norm_num

/-! ## §3. Row defect ⇒ full deviation ⇒ quadratic extraction (true form) -/

/-- With `X' = {x₀}`, Sub446's `discNorm442` is exactly
`rowAvg_{W,T}(x₀) / density_B(W)`. -/
theorem discNorm_eq_rowAvg_div448 {B W T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hT : T.Nonempty)
    (hWsub : W ⊆ B) (x₀ : G) :
    discNorm442 B W {x₀} T =
      rowAvg438 W T x₀ / density438 W B := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hdens : density438 W B = (W.card : ℝ) / (B.card : ℝ) :=
    density438_eq_card_div442 hWsub
  have hsum : (∑ x ∈ T, ∑ y ∈ ({x₀} : Finset G),
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) =
      ((W.card : ℝ) / (B.card : ℝ))⁻¹ *
        ∑ y ∈ T, (if x₀ + y ∈ W then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_singleton]
    by_cases h : x₀ + y ∈ W <;> simp [h, add_comm y x₀]
  unfold discNorm442 rowAvg438
  rw [hdens, hsum]
  simp only [Finset.card_singleton, Nat.cast_one, mul_one]
  field_simp [hTpos.ne']

/-- A row defect `(1+εdef)·density_B(W) ≤ rowAvg_{W,T}(x₀)` gives
deviation `εdef ≤ |D - |B|/|G||` for `D = discNorm442 B W {x₀} T`
(the trivial-character term is `|B|/|G| ≤ 1`). -/
theorem deviation_of_rowDefect448 {B W T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hT : T.Nonempty)
    (hWsub : W ⊆ B) {εdef : ℝ} {x₀ : G}
    (hdef : (1 + εdef) * density438 W B ≤ rowAvg438 W T x₀) :
    εdef ≤ |discNorm442 B W {x₀} T -
      (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  rw [discNorm_eq_rowAvg_div448 hB hW hT hWsub x₀]
  have hdpos : 0 < density438 W B := density438_pos442 hW hWsub hB
  have hdiv : (1 + εdef) ≤ rowAvg438 W T x₀ / density438 W B :=
    (le_div_iff₀ hdpos).mpr hdef
  have hβ : (B.card : ℝ) / (Fintype.card G : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos (α := G))]
    exact_mod_cast Finset.card_le_univ B
  calc εdef = (1 + εdef) - 1 := by ring
    _ ≤ rowAvg438 W T x₀ / density438 W B -
          (B.card : ℝ) / (Fintype.card G : ℝ) := by linarith [hdiv, hβ]
    _ ≤ |rowAvg438 W T x₀ / density438 W B -
          (B.card : ℝ) / (Fintype.card G : ℝ)| := le_abs_self _

/-- **True extraction from a single row defect (Sub446 deviation form):**
some `χ ≠ 0` (not necessarily active) has
`εdef²·|T| ≤ |B|²·‖relCoeff264 W χ‖²`.  This is quadratic in `εdef`
with the `|T|/|B|²` loss; it does not give Pair442's
`τ² ≥ εdef·δc/Llog` at an active `χ`. -/
theorem exists_large_relCoeff_of_rowDefect448 {Γ : Finset (AddChar G ℂ)}
    {ρ : ℝ} (hρ0 : 0 < ρ) {W T : Finset G}
    (hW : W.Nonempty) (hT : T.Nonempty) (hWsub : W ⊆ bohrSet Γ ρ)
    (hs : (Finset.univ.erase (0 : AddChar G ℂ)).Nonempty)
    {εdef : ℝ} (hεnn : 0 ≤ εdef) {x₀ : G}
    (hdef : (1 + εdef) * density438 W (bohrSet Γ ρ) ≤ rowAvg438 W T x₀) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      εdef ^ 2 * ((T.card : ℝ) * 1) ≤
        ((bohrSet Γ ρ).card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := by
  have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hdev : εdef ≤ |discNorm442 (bohrSet Γ ρ) W {x₀} T -
      ((bohrSet Γ ρ).card : ℝ) / (Fintype.card G : ℝ)| :=
    deviation_of_rowDefect448 hBne hW hT hWsub hdef
  obtain ⟨χ, hχ, hle⟩ := exists_large_relCoeff_of_deviation442 hρ0 hW
    (Finset.singleton_nonempty x₀) hT hs hεnn hdev
  refine ⟨χ, hχ, ?_⟩
  simpa using hle

/-! ## §4. Corrected conditional Pair442 (out-of-span input + cap) -/

/-- **Corrected Pair442 (`pair442448_of_outspan448`), modulo exactly:**
(i) Sub446's out-of-span discrepancy hypothesis `hOut` (this is the
input that `A5Pair442`'s in-span-`≈1` smoothing does not supply), and
(ii) the cap `εdef·δc/Llog ≤ min (εout²·α·δB) (1/16)` relating
Pair442's RHS to the quadratic bound `cor442_proved` actually proves.
Under these, the `Pair442` conclusion holds (the row defect itself is
not needed once `hOut` is assumed). -/
theorem pair442448_of_outspan448 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB εout : ℝ} (hα : 0 < α) (hεout : 0 < εout) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hOut : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εout ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖)
    {X : Finset G} {εdef δc Llog : ℝ}
    (hcap : εdef * δc / Llog ≤ min (εout ^ 2 * α * δB) (1 / 16)) :
    Pair442 γ ρ W T X εdef δc Llog := by
  intro x₀ _hx₀ _hdef
  obtain ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, hτbound, _hW, _hWsub⟩ :=
    cor442_proved hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
      hα hεout hδB hWdens hX'dens hδdens hsout hOut
  exact ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, le_trans hcap hτbound⟩

/-! ## §5. Scalar Fourier models: in-span concentration and spreading -/

/-- **Scalar in-span obstruction:** on `Fin 2` (index `0` = in-span,
index `1` = out-of-span/active), `a = (5/4, 0)`, `b ≡ 1` satisfies
`a ≥ 0`, `b ≤ 1`, `Σ a·b = 5/4 = 1 + ε/2` (`ε = 1/2`),
`Σ a = 5/4` (Parseval total), yet the out-of-span coefficient is
`a₁ = 0`.  Pairing excess + Parseval + `|b| ≤ 1` alone cannot force an
active large coefficient: the mass can sit in-span, where the
`A5Pair442` smoothing multiplier is `≈ 1`, not `0`. -/
theorem pairing_inspan_obstruction448 :
    ∃ a b : Fin 2 → ℝ,
      (∀ i, 0 ≤ a i) ∧ (∀ i, b i ≤ 1) ∧ b 0 = 1 ∧
      (∑ i, a i * b i) = 5 / 4 ∧ (∑ i, a i) = 5 / 4 ∧ a 1 = 0 := by
  refine ⟨fun i => if i = 0 then 5 / 4 else 0, fun _ => 1, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> norm_num
  · intro i; norm_num
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp

/-- **Scalar spreading obstruction:** for every `η > 0` and `P > 0`
there are `a b : Fin N → ℝ` (`N` large) with `a ≥ 0`, `b ≤ 1`,
`Σ a·b = Σ a = P` (pairing excess `P`, Parseval total `P`), yet every
`aᵢ < η`.  So no bound `max aᵢ ≥ η` (in particular no
`τ² ≥ εdef·δc/Llog` with `τ² = aᵢ`) follows from pairing + Parseval
alone; a spectrum-size/mass input (`Llog ≍ log`, Chang) with the
correct powers is essential, and Sub446's sharp form is quadratic. -/
theorem pairing_spread_obstruction448 {P η : ℝ} (hP : 0 < P) (hη : 0 < η) :
    ∃ (N : ℕ) (a b : Fin N → ℝ),
      0 < N ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, b i ≤ 1) ∧
      (∑ i, a i * b i) = P ∧ (∑ i, a i) = P ∧ (∀ i, a i < η) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (P / η)
  have hNpos : 0 < N := by
    have hpos : (0 : ℝ) < P / η := div_pos hP hη
    have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans hpos hN
    exact_mod_cast hN0
  have hNη : P < η * (N : ℝ) := by
    have h := (div_lt_iff₀ hη).mp hN
    linarith [h]
  refine ⟨N, fun _ => P / (N : ℝ), fun _ => 1, hNpos,
    fun _ => div_nonneg hP.le (Nat.cast_nonneg N),
    fun _ => by norm_num, ?_, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  · intro _
    rw [div_lt_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < (N : ℝ))]
    linarith [hNη]

/-- Sharpness restated from Sub446: a linear correlation `1/16` with
mass `2` and Parseval energies `Σ‖b‖² = 2`, `Σ‖a‖² = 1/512` can have
every `‖aχ‖² = 1/1024 < 1/16`; the square in
`scalar_exists_of_mass442` (`L² ≤ M²‖aχ‖²`) cannot be removed. -/
theorem linear_pairing_no_linear_extraction448 :
    ∃ a b : Fin 2 → ℂ,
      (∑ χ, (starRingEnd ℂ) (b χ) * a χ) = 1 / 16 ∧
      (∑ χ, ‖b χ‖ * ‖b χ‖) = 2 ∧
      (∑ χ, ‖a χ‖ ^ 2) = 1 / 512 ∧
      (∀ χ, ‖a χ‖ ≤ 1 ∧ ‖b χ‖ ≤ 1 ∧ ‖a χ‖ ^ 2 < 1 / 16) :=
  scalar_obstruction442

/-! ## §6. Concrete `A5Pair442` instance in the same group `ZMod 2 × ZMod 2` -/

/-- `ψ ∘ fst` and `ψ ∘ snd` on `ZMod 2 × ZMod 2`. -/
noncomputable def ψfst448 : AddChar (ZMod 2 × ZMod 2) ℂ :=
  ψ448.compAddMonoidHom (AddMonoidHom.fst (ZMod 2) (ZMod 2))

noncomputable def ψsnd448 : AddChar (ZMod 2 × ZMod 2) ℂ :=
  ψ448.compAddMonoidHom (AddMonoidHom.snd (ZMod 2) (ZMod 2))

theorem ψfst448_apply448 (y : ZMod 2 × ZMod 2) : ψfst448 y = ψ448 y.1 := rfl

theorem ψsnd448_apply448 (y : ZMod 2 × ZMod 2) : ψsnd448 y = ψ448 y.2 := rfl

/-- `Bohr(univ, 1/2) = {0}`: every non-zero `x` is detected by
`ψ ∘ fst` or `ψ ∘ snd` taking value `-1` at `x`. -/
theorem bohr_univ_half448 :
    bohrSet (({0} ∪ Finset.univ) : Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) (1 / 2) =
      {0} := by
  have hunion : (({0} ∪ Finset.univ) : Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) =
      Finset.univ := by ext χ; simp
  rw [hunion]
  ext x
  simp only [mem_bohrSet, Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · intro hx
    by_contra hx0
    rcases zmod2_cases448 x.1 with h1 | h1
    · have h2 : x.2 = 1 := by
        rcases zmod2_cases448 x.2 with h2 | h2
        · exfalso; exact hx0 (Prod.ext_iff.mpr ⟨h1, h2⟩)
        · exact h2
      have hle := hx ψsnd448 trivial
      rw [ψsnd448_apply448, h2, ψ448_one448] at hle
      norm_num at hle
    · have hle := hx ψfst448 trivial
      rw [ψfst448_apply448, h1, ψ448_one448] at hle
      norm_num at hle
  · intro hx γ _
    rw [hx]
    simp

theorem card448 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide

theorem prod_zero448 : ((0, 0) : ZMod 2 × ZMod 2) = 0 := rfl

/-- Probability convolution of `{(0,0)}` with itself is `δ₀`. -/
theorem probConv_singleton448 (x : ZMod 2 × ZMod 2) :
    (∑ y, probDensity {(0, 0)} y * probDensity {(0, 0)} (x + y)) =
      if x = 0 then 1 else 0 := by
  rw [Finset.sum_eq_single (0 : ZMod 2 × ZMod 2)]
  · simp [probDensity, prod_zero448]
  · intro y _ hy
    have hy' : y ∉ ({(0, 0)} : Finset (ZMod 2 × ZMod 2)) := by
      simp [prod_zero448, Finset.mem_singleton, hy]
    rw [probDensity_of_notMem hy', zero_mul]
  · simp

/-- `convExp` of `densityOfSubset {(0,0)}` with its reflection is `4δ₀`. -/
theorem conv_singleton448 (x : ZMod 2 × ZMod 2) :
    convExp (densityOfSubset {(0, 0)})
        (fun z => densityOfSubset {(0, 0)} (-z)) x =
      if x = 0 then 4 else 0 := by
  have hsum : (∑ y, densityOfSubset {(0, 0)} y *
        densityOfSubset {(0, 0)} (-(x - y))) =
      if x = 0 then 16 else 0 := by
    rw [Finset.sum_eq_single (0 : ZMod 2 × ZMod 2)]
    · simp [densityOfSubset, card448, prod_zero448, neg_eq_zero]
      split_ifs <;> norm_num
    · intro y _ hy
      have hy' : y ∉ ({(0, 0)} : Finset (ZMod 2 × ZMod 2)) := by
        simp [prod_zero448, Finset.mem_singleton, hy]
      simp [densityOfSubset, hy']
    · simp
  unfold convExp
  rw [hsum, card448]
  by_cases hx : x = 0 <;> simp [hx] <;> norm_num

/-- The `r = 1` product-weight smoothing of the singleton convolution. -/
theorem inner_smooth448 (z : ZMod 2 × ZMod 2) :
    (∑ tt : Fin 1 → ZMod 2 × ZMod 2,
      ((productWeight (fun _ : Fin 1 => probDensity {(0, 0)}) tt : ℝ) : ℂ) *
        convExp (densityOfSubset {(0, 0)})
          (fun w => densityOfSubset {(0, 0)} (-w)) (z + ∑ j, tt j)) =
      if z = 0 then 4 else 0 := by
  rw [Finset.sum_eq_single (fun _ => (0 : ZMod 2 × ZMod 2))]
  · have hpw1 : productWeight (fun _ : Fin 1 => probDensity {(0, 0)})
        (fun _ => (0 : ZMod 2 × ZMod 2)) = 1 := by
      simp [productWeight, probDensity, prod_zero448]
    have hsum0 : (∑ j : Fin 1, (fun _ => (0 : ZMod 2 × ZMod 2)) j) = 0 := by simp
    rw [hpw1, hsum0, add_zero]
    simp only [Complex.ofReal_one, one_mul]
    exact conv_singleton448 z
  · intro tt _ htt
    have h00 : tt 0 ≠ 0 := by
      intro h00
      apply htt
      funext j
      have hj : j = 0 := Subsingleton.elim j 0
      rw [hj, h00]
    have hy' : tt 0 ∉ ({(0, 0)} : Finset (ZMod 2 × ZMod 2)) := by
      simp [prod_zero448, Finset.mem_singleton, h00]
    have hpw : productWeight (fun _ : Fin 1 => probDensity {(0, 0)}) tt = 0 := by
      simp [productWeight, Fin.prod_univ_one, probDensity_of_notMem hy']
    rw [hpw]
    simp
  · simp

/-- **Concrete `A5Pair442`:** with `Γ = {0}`, `ρ1 = ρ2 = lam = 1`,
`θ = 0`, `ε = 1/2`, `r = m = 1`, `A1 = A2 = {(0,0)}`, the witnessed
data `b ≡ 0, s₀ = 0, T = {(0,0)}, Δ = univ, ρ'' = 1/2` give
`Bohr(Γ∪Δ, ρ'') = {0}` and smoothed pairing `4`, so
`1 + ε/2 = 5/4 ≤ 1 · 4`.  In the **same group**, `Pair442` fails
(`not_pair442448`): no parameter identification connects the two. -/
theorem a5pair448_instance :
    A5Pair442 (Γ := ({0} : Finset (AddChar (ZMod 2 × ZMod 2) ℂ)))
      (ρ1 := 1) (ρ2 := 1) (lam := 1) (θ := 0) (ε := 1 / 2)
      (r := 1) (m := 1)
      (A1 := ({(0, 0)} : Finset (ZMod 2 × ZMod 2)))
      (A2 := ({(0, 0)} : Finset (ZMod 2 × ZMod 2))) := by
  rw [a5Pair442_verbatim448]
  refine ⟨fun _ => 0, 0, {(0, 0)}, by simp [Finset.mem_singleton, prod_zero448], ?_, ?_, Finset.univ, 1 / 2,
    by norm_num, ?_, ?_⟩
  · rw [bohrSet_singleton_zero442 (show (0 : ℝ) ≤ 1 * 1 by norm_num)]
    exact Finset.subset_univ _
  · have hbohr : bohrSet ({0} : Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) (1 * 1) =
        Finset.univ :=
      bohrSet_singleton_zero442 (by norm_num)
    rw [hbohr]
    have himg : (({(0, 0)} : Finset (ZMod 2 × ZMod 2)).image Neg.neg) =
        {(0, 0)} := by simp
    rw [himg]
    have hprod : ((({(0, 0)} : Finset (ZMod 2 × ZMod 2)) ×ˢ Finset.univ).image
        (fun q => q.1 + q.2)) = Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        exact ⟨(0, z), ⟨rfl, trivial⟩, by simp⟩
    rw [hprod, Finset.card_singleton, Finset.card_univ, card448]
    norm_num
  · intro γ _ t ht
    rw [bohr_univ_half448] at ht
    have ht0 : t = 0 := Finset.mem_singleton.mp ht
    have hγ0 : γ 0 = 1 := by simp
    rw [ht0, hγ0]
    simp only [sub_self, norm_zero]
    positivity
  · have hμ : ((bohrSet ({0} : Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) 1).card : ℝ) /
        (Fintype.card (ZMod 2 × ZMod 2) : ℝ) = 1 := by
      rw [bohrSet_singleton_zero442 (by norm_num : (0 : ℝ) ≤ 1), card448]
      simp
    have hTp : (({(0, 0)} : Finset (ZMod 2 × ZMod 2)).image
        (fun y => y - (0 : ZMod 2 × ZMod 2))) = {(0, 0)} := by simp
    have hpair_eq : (∑ x : ZMod 2 × ZMod 2,
          (((∑ y : ZMod 2 × ZMod 2, probDensity {(0, 0)} y *
              probDensity {(0, 0)} (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (({0} ∪ Finset.univ) :
                Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) (1 / 2)).card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (({0} ∪ Finset.univ) :
                  Finset (AddChar (ZMod 2 × ZMod 2) ℂ)) (1 / 2),
                (∑ tt : Fin 1 → ZMod 2 × ZMod 2,
                  ((productWeight
                      (fun _ : Fin 1 => probDensity {(0, 0)}) tt : ℝ) : ℂ) *
                    convExp (densityOfSubset {(0, 0)})
                      (fun z => densityOfSubset {(0, 0)} (-z))
                      (x + t + ∑ j, tt j))))) = 4 := by
      rw [bohr_univ_half448]
      simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
        Finset.sum_singleton]
      rw [Finset.sum_eq_single (0 : ZMod 2 × ZMod 2)]
      · rw [probConv_singleton448, inner_smooth448]
        simp
      · intro x _ hx0
        rw [probConv_singleton448]
        simp [hx0]
      · simp
    rw [hμ, hTp, hpair_eq]
    norm_num

end Erdos787Analytic.Sub451Pair442

#print axioms Erdos787Analytic.Sub451Pair442.pair442_verbatim448
#print axioms Erdos787Analytic.Sub451Pair442.a5Pair442_verbatim448
#print axioms Erdos787Analytic.Sub451Pair442.not_pair442448
#print axioms Erdos787Analytic.Sub451Pair442.discNorm_eq_rowAvg_div448
#print axioms Erdos787Analytic.Sub451Pair442.exists_large_relCoeff_of_rowDefect448
#print axioms Erdos787Analytic.Sub451Pair442.pair442448_of_outspan448
#print axioms Erdos787Analytic.Sub451Pair442.pairing_inspan_obstruction448
#print axioms Erdos787Analytic.Sub451Pair442.pairing_spread_obstruction448
#print axioms Erdos787Analytic.Sub451Pair442.a5pair448_instance
