import Erdos787Analytic.Sub325Iiiv2
import Erdos787Analytic.Sub314Iiiv

/-!
# Sub271 — (iii-W270) weighted span-Γ modelling bound: fibre identity proved

Scratch only: `C:\Temp\opencode\sub271_iiiw.lean`.  No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`.  Verify with
`lake env lean C:\Temp\opencode\sub271_iiiw.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Exact Sub325 target read verbatim (`Sub325Iiiv2.weighted_ge270_general`,
hypothesis `hspanw270`, and the excess form in `weighted_ge270`):

```
∀ ρ' ∈ [floor265 (univ.image γ) ρ τ₀ X, 2·floor265 …],
  IsRegularBohr (insert χ (univ.image γ)) ρ' →
  (|G|/|B|) ≤ ∑ ψ ∈ spanChars268 γ,
    ‖relCoeff264 X ψ‖² ‖μ̂_{Bohr(insert χ Γ,ρ')}ψ‖²
```
(resp. `(|G|/|B|)(1+1/64) ≤ (span-Γ weighted sum) + τ₀²/4`.)

What is proved here (namespace `Erdos787Analytic.Sub332Iiiw`), by the fibre
identity route, exact with no degree/closeness losses:

* `span_weighted_eq271`: with `p_X, p_K, p_{B'}` the uniform probability
  functions on `X`, on `K = coordKer γ`, on `B'`,
  `f̄ = p_X * p_K` (ordinary convolution; the `K`-fibre average of `p_X`)
  and `h = f̄ * p_{B'}`,
  `∑_{ψ∈spanΓ}‖rel X ψ‖²‖μ̂_{B'}ψ‖² = |G|·∑_z h(z)²`.
  Proof: `f̄` in density normalisation is
  `convExp (densityOfSubset X) (densityOfSubset K)`, whose Fourier
  coefficient is `rel X ψ` on span-Γ and `0` off span-Γ
  (`fourierCoeff_density_coordKer271_of_mem/_of_not_mem`); then
  `fourierCoeff_convExp` + `fourier_parseval`.
* `span_weighted_ge_dilate271`: `h ≥ 0`, `∑ h = 1`, and
  `supp h ⊆ Bohr(Γ, ρ+ρ')` whenever `X ⊆ Bohr(Γ,ρ)` and
  `B' ⊆ Bohr(Γ,ρ')` (a supporting point is `y + (z-y)` with `y` in the
  `K`-fibre of a point of `X`, hence `y ∈ Bohr(Γ,ρ)`, and `z-y ∈ B'`).
  Cauchy over the dilate gives the exact bound
  `|G|/|Bohr(Γ,ρ+ρ')| ≤ ∑_{spanΓ}‖rel‖²‖μ̂_{B'}‖²`.
  No regularity and no smallness of `ρ'` are used here.
* `span_weighted_ge_of_regular271`: if moreover `B = Bohr(Γ,ρ)` is regular
  (`IsRegularBohr Γ ρ`, part of the base 267 setup) and
  `δ := ρ'/ρ ≤ 1/(100|Γ|)`, then with `u := 100|Γ|ρ'/ρ`,
  `(|G|/|B|)(1-u) ≤ ∑_{spanΓ}‖rel‖²‖μ̂_{B'}ψ‖²`
  (regularity at `δ`: `|Bohr(Γ,(1+δ)ρ)| ≤ (1+u)|B|`, and
  `1/(1+u) ≥ 1-u`).
* `floor_dilate_bounds271`: at floor radii `ρ' ≤ 2·floor265 Γ ρ τ₀ X`
  (`0<τ₀≤1/4`), the `δ`-condition above holds and
  `u ≤ U := τ₀²/(10000·|Γ|)` (from `2·floor = ρτ₀²/(10⁶|Γ|²(1+T))`,
  `T = 2log(2|B|/|X|)+2log2 ≥ 0`; the `(1+T)` is dropped for the weaker
  clean bound `U`).
* `iiiW270_proved`: combining the regular span bound with the active-χ
  term `τ₀²/4` already isolated in Sub325
  (`weighted_ge_of_spanγ270` + `chi_term_ge270`, using activity (i)
  `χ ∉ spanΓ`), for every regular insert-χ floor radius,
  `(|G|/|B|)(1+c₀) ≤ W270 X B'` with the explicit
  `c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|)`.
  (The χ-term is the absolute `τ₀²/4` in the `relCoeff264`
  normalisation, i.e. `τ₀²/(4R)` relative to `R=|G|/|B|`; it is not
  `R·τ₀²/4`.)
* `iiiW270_proved_pos`: under the additional explicit smallness
  `R ≤ 1250|Γ|` (equivalently `U ≤ τ₀²/(8R)`), one gets the positive gain
  `(|G|/|B|)(1+τ₀²|B|/(8|G|)) ≤ W`.
* `dens_gain_of_iiiW271`: with link (ii) (`hlink`), the density
  consequence `∃x', β(1+c₀) ≤ dens127 S B' x'` at `c₀` above
  (Sub314 `exists_dens_of_weighted_ge268`).

What is NOT proved: the exact Sub325 form `R ≤ span-Γ weighted sum`
(`u = 0`).  The fibre identity shows the sharp general bound has the
dilate denominator `|Bohr(Γ,ρ+ρ')|`; in the one-dimensional box model
`S/R ≈ 1 − ρ'/(3ρ) < 1` (see report `sub271_iiiw.md`: even the proved
support bound is lossy there, and a numeric `ZMod 120` box example gives
`S/R = 0.9192` at `ρ'/ρ = 1/3`).  Positivity of the explicit `c₀` above
needs `U < τ₀²/(4R)`, i.e. roughly `R < 2500|Γ|`; floor + regularity
alone give only `u ≤ U`.  Hypothesis (iii-β) `β ≤ 1/(1+c₀)` is therefore
included only in the density corollary's context: the weighted lower
bound itself needs activity (i) and the floor/regularity setup, not
(iii-β) or link (ii) (link is used for the density conclusion).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2

namespace Erdos787Analytic.Sub332Iiiw

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Probability functions and the fibre-averaged convolution -/

/-- Uniform probability function of a finset: `p_A(x) = |A|⁻¹` on `A`. -/
noncomputable def prob271 (A : Finset G) : G → ℝ :=
  fun x => if x ∈ A then ((A.card : ℝ))⁻¹ else 0

theorem prob271_nonneg271 (A : Finset G) (x : G) : 0 ≤ prob271 A x := by
  unfold prob271
  split_ifs <;> positivity

theorem sum_prob271 {A : Finset G} (hA : A.Nonempty) :
    (∑ x, prob271 A x) = 1 := by
  have hpos : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold prob271
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hpos]

theorem sum_prob271_sub271 {A : Finset G} (hA : A.Nonempty) (y : G) :
    (∑ z, prob271 A (z - y)) = 1 := by
  calc (∑ z, prob271 A (z - y)) = ∑ u, prob271 A (y + u - y) :=
        (Equiv.sum_comp (Equiv.addLeft y) (fun z => prob271 A (z - y))).symm
    _ = ∑ u, prob271 A u :=
        Finset.sum_congr rfl fun u _ => by rw [add_sub_cancel_left]
    _ = 1 := sum_prob271 hA

theorem mem_of_prob271_ne_zero {A : Finset G} {x : G}
    (h : prob271 A x ≠ 0) : x ∈ A := by
  by_contra hx
  exact h (by simp [prob271, hx])

/-- `densityOfSubset A = |G| · ↑(prob271 A)` (density normalisation). -/
theorem densityOfSubset_eq271 (A : Finset G) (x : G) :
    densityOfSubset A x =
      ((Fintype.card G : ℂ)) * ((prob271 A x : ℝ) : ℂ) := by
  by_cases hx : x ∈ A <;> simp [densityOfSubset, prob271, hx, div_eq_mul_inv]

theorem coordKer_nonempty271 {k : ℕ} (γ : Fin k → AddChar G ℂ) :
    (coordKer γ).Nonempty :=
  ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩

/-- The `K`-fibre average of `p_X` (ordinary convolution `p_X * p_K`):
constant on `Φ_γ`-fibres, `= |K|⁻¹∑_{y∈fibre} p_X(y)`. -/
noncomputable def fbarR271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X : Finset G) :
    G → ℝ :=
  fun z => ∑ y, prob271 X y * prob271 (coordKer γ) (z - y)

/-- The fibre convolution `h = f̄ * p_{B'}` (ordinary convolution). -/
noncomputable def hR271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X B' : Finset G) :
    G → ℝ :=
  fun z => ∑ y, fbarR271 γ X y * prob271 B' (z - y)

theorem fbarR271_nonneg271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X : Finset G)
    (z : G) : 0 ≤ fbarR271 γ X z :=
  Finset.sum_nonneg fun y _ =>
    mul_nonneg (prob271_nonneg271 X y) (prob271_nonneg271 _ _)

theorem hR271_nonneg271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X B' : Finset G)
    (z : G) : 0 ≤ hR271 γ X B' z :=
  Finset.sum_nonneg fun y _ =>
    mul_nonneg (fbarR271_nonneg271 γ X y) (prob271_nonneg271 _ _)

theorem sum_fbarR271 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X : Finset G}
    (hX : X.Nonempty) : (∑ y, fbarR271 γ X y) = 1 := by
  calc (∑ y, fbarR271 γ X y)
      = ∑ y, ∑ x, prob271 X x * prob271 (coordKer γ) (y - x) := rfl
    _ = ∑ x, ∑ y, prob271 X x * prob271 (coordKer γ) (y - x) :=
        Finset.sum_comm
    _ = ∑ x, prob271 X x * ∑ y, prob271 (coordKer γ) (y - x) :=
        Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x, prob271 X x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_prob271_sub271 (coordKer_nonempty271 γ) x, mul_one]
    _ = 1 := sum_prob271 hX

theorem sum_hR271 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X B' : Finset G}
    (hX : X.Nonempty) (hB' : B'.Nonempty) :
    (∑ z, hR271 γ X B' z) = 1 := by
  calc (∑ z, hR271 γ X B' z)
      = ∑ z, ∑ y, fbarR271 γ X y * prob271 B' (z - y) := rfl
    _ = ∑ y, ∑ z, fbarR271 γ X y * prob271 B' (z - y) := Finset.sum_comm
    _ = ∑ y, fbarR271 γ X y * ∑ z, prob271 B' (z - y) :=
        Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ y, fbarR271 γ X y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_prob271_sub271 hB' y, mul_one]
    _ = 1 := sum_fbarR271 hX

/-! ## §B. Support of `h` in the dilate Bohr set -/

theorem hR271_eq_zero_of_not_mem271 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ} {X B' : Finset G}
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hB'sub : B' ⊆ bohrSet (Finset.univ.image γ) ρ')
    {z : G} (hz : z ∉ bohrSet (Finset.univ.image γ) (ρ + ρ')) :
    hR271 γ X B' z = 0 := by
  classical
  unfold hR271
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  obtain ⟨hfne, hpne⟩ := mul_ne_zero_iff.mp hne
  have hzyB' : z - y ∈ B' := mem_of_prob271_ne_zero hpne
  have hex : ∃ x, prob271 X x * prob271 (coordKer γ) (y - x) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hfne (Finset.sum_eq_zero fun x _ => hc x)
  obtain ⟨x, hxne⟩ := hex
  obtain ⟨hpx, hpk⟩ := mul_ne_zero_iff.mp hxne
  have hxX : x ∈ X := mem_of_prob271_ne_zero hpx
  have hyxK : y - x ∈ coordKer γ := mem_of_prob271_ne_zero hpk
  have hxB : x ∈ bohrSet (Finset.univ.image γ) ρ := hXB hxX
  have hγeq : ∀ j, γ j y = γ j x := by
    intro j
    have hk : γ j (y - x) = 1 := mem_coordKer.mp hyxK j
    rw [AddChar.map_sub_eq_div] at hk
    have hne0 : γ j x ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    exact (div_eq_one_iff_eq hne0).mp hk
  have hyB : y ∈ bohrSet (Finset.univ.image γ) ρ := by
    rw [mem_bohrSet] at hxB ⊢
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hψ
    rw [hγeq j]
    exact hxB (γ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hsum := add_mem_bohrSet hyB (hB'sub hzyB')
  have heqz : y + (z - y) = z := by abel
  rw [heqz] at hsum
  exact hz hsum

/-! ## §C. Fourier coefficients of the fibre average -/

theorem fourierCoeff_density_coordKer271_of_mem {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {ψ : AddChar G ℂ}
    (hψ : ψ ∈ spanChars268 γ) :
    fourierCoeff (densityOfSubset (coordKer γ)) ψ = 1 := by
  classical
  have hcard : ((coordKer γ).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (coordKer_nonempty271 γ)).ne'
  rw [fourierCoeff_densityOfSubset_apply (coordKer_nonempty271 γ)]
  have hterm : ∀ x ∈ coordKer γ, (starRingEnd ℂ) (ψ x) = 1 := by
    intro x hx
    rw [(mem_spanChars268.mp hψ) x hx]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp [hcard]

theorem fourierCoeff_density_coordKer271_of_not_mem {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {ψ : AddChar G ℂ}
    (hψ : ψ ∉ spanChars268 γ) :
    fourierCoeff (densityOfSubset (coordKer γ)) ψ = 0 := by
  classical
  have hex : ∃ y ∈ coordKer γ, ψ y ≠ 1 := by
    by_contra hc
    apply hψ
    rw [mem_spanChars268]
    push_neg at hc
    exact hc
  have hsumψ : (∑ x ∈ coordKer γ, ψ x) = 0 := by
    unfold coordKer
    exact sum_char_eq_zero_of_exists_mem_ker_ne_one hex 1
  have hconj : (∑ x ∈ coordKer γ, (starRingEnd ℂ) (ψ x)) = 0 := by
    rw [← map_sum, hsumψ]
    simp
  rw [fourierCoeff_densityOfSubset_apply (coordKer_nonempty271 γ), hconj,
    mul_zero]

/-- Density-normalised fibre average: `convExp (densityOfSubset X)
(densityOfSubset K)`. -/
noncomputable def fbarC271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X : Finset G) :
    G → ℂ :=
  convExp (densityOfSubset X) (densityOfSubset (coordKer γ))

/-- Density-normalised fibre convolution with `B'`. -/
noncomputable def hC271 {k : ℕ} (γ : Fin k → AddChar G ℂ) (X B' : Finset G) :
    G → ℂ :=
  convExp (fbarC271 γ X) (densityOfSubset B')

theorem inv_mul_sq271 {𝕜 : Type*} [Field 𝕜] {a : 𝕜} (ha : a ≠ 0) (S : 𝕜) :
    a⁻¹ * (a ^ 2 * S) = a * S := by
  rw [show a ^ 2 * S = a * (a * S) from by ring, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul]

theorem fbarC271_eq {k : ℕ} {γ : Fin k → AddChar G ℂ} {X : Finset G} (z : G) :
    fbarC271 γ X z =
      (((Fintype.card G : ℝ) * fbarR271 γ X z : ℝ) : ℂ) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ y : G,
      densityOfSubset X y * densityOfSubset (coordKer γ) (z - y) =
        ((Fintype.card G : ℂ)) ^ 2 *
          (((prob271 X y * prob271 (coordKer γ) (z - y) : ℝ)) : ℂ) := by
    intro y
    rw [densityOfSubset_eq271, densityOfSubset_eq271]
    push_cast
    ring
  calc fbarC271 γ X z
      = ((Fintype.card G : ℂ))⁻¹ * ∑ y,
          densityOfSubset X y * densityOfSubset (coordKer γ) (z - y) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ * ∑ y, ((Fintype.card G : ℂ)) ^ 2 *
          (((prob271 X y * prob271 (coordKer γ) (z - y) : ℝ)) : ℂ) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => hterm y
    _ = (Fintype.card G : ℂ) * ∑ y,
          (((prob271 X y * prob271 (coordKer γ) (z - y) : ℝ)) : ℂ) := by
        rw [← Finset.mul_sum, inv_mul_sq271 hN]
    _ = (((Fintype.card G : ℝ) * fbarR271 γ X z : ℝ) : ℂ) := by
        unfold fbarR271
        push_cast [Complex.ofReal_sum]
        rfl

theorem hC271_eq {k : ℕ} {γ : Fin k → AddChar G ℂ} {X B' : Finset G} (z : G) :
    hC271 γ X B' z =
      (((Fintype.card G : ℝ) * hR271 γ X B' z : ℝ) : ℂ) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ y : G,
      fbarC271 γ X y * densityOfSubset B' (z - y) =
        ((Fintype.card G : ℂ)) ^ 2 *
          (((fbarR271 γ X y * prob271 B' (z - y) : ℝ)) : ℂ) := by
    intro y
    rw [fbarC271_eq, densityOfSubset_eq271]
    push_cast
    ring
  calc hC271 γ X B' z
      = ((Fintype.card G : ℂ))⁻¹ * ∑ y,
          fbarC271 γ X y * densityOfSubset B' (z - y) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ * ∑ y, ((Fintype.card G : ℂ)) ^ 2 *
          (((fbarR271 γ X y * prob271 B' (z - y) : ℝ)) : ℂ) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => hterm y
    _ = (Fintype.card G : ℂ) * ∑ y,
          (((fbarR271 γ X y * prob271 B' (z - y) : ℝ)) : ℂ) := by
        rw [← Finset.mul_sum, inv_mul_sq271 hN]
    _ = (((Fintype.card G : ℝ) * hR271 γ X B' z : ℝ) : ℂ) := by
        unfold hR271
        push_cast [Complex.ofReal_sum]
        rfl

/-- **Fibre identity (exact).** The span-Γ weighted sum equals
`|G|·∑_z h(z)²` for the fibre convolution `h = f̄ * p_{B'}`. -/
theorem span_weighted_eq271 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X B' : Finset G}
    (hX : X.Nonempty) (hB' : B'.Nonempty) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ z, (hR271 γ X B' z) ^ 2 := by
  classical
  have hNne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfbar : ∀ ψ : AddChar G ℂ, ψ ∈ spanChars268 γ →
      fourierCoeff (fbarC271 γ X) ψ = relCoeff264 X ψ := by
    intro ψ hψ
    unfold fbarC271 relCoeff264
    rw [fourierCoeff_convExp,
      fourierCoeff_density_coordKer271_of_mem hψ, mul_one]
  have hfbar0 : ∀ ψ : AddChar G ℂ, ψ ∉ spanChars268 γ →
      fourierCoeff (fbarC271 γ X) ψ = 0 := by
    intro ψ hψ
    unfold fbarC271
    rw [fourierCoeff_convExp,
      fourierCoeff_density_coordKer271_of_not_mem hψ, mul_zero]
  have hcoeff : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (hC271 γ X B') ψ‖ ^ 2 =
        if ψ ∈ spanChars268 γ then
          ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2
        else 0 := by
    intro ψ
    unfold hC271
    rw [fourierCoeff_convExp, norm_mul, mul_pow]
    by_cases hψ : ψ ∈ spanChars268 γ
    · rw [if_pos hψ, hfbar ψ hψ]
    · rw [if_neg hψ, hfbar0 ψ hψ]
      simp
  have hsumψ : (∑ ψ : AddChar G ℂ, ‖fourierCoeff (hC271 γ X B') ψ‖ ^ 2) =
      ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
    calc (∑ ψ : AddChar G ℂ, ‖fourierCoeff (hC271 γ X B') ψ‖ ^ 2)
        = ∑ ψ : AddChar G ℂ, (if ψ ∈ spanChars268 γ then
            ‖relCoeff264 X ψ‖ ^ 2 *
              ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun ψ _ => hcoeff ψ
      _ = ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnormz : ∀ z : G, ‖hC271 γ X B' z‖ ^ 2 =
      ((Fintype.card G : ℝ) * hR271 γ X B' z) ^ 2 := by
    intro z
    rw [hC271_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hR271_nonneg271 γ X B' z))]
  have hsumz : (∑ z, ‖hC271 γ X B' z‖ ^ 2) =
      (Fintype.card G : ℝ) ^ 2 * ∑ z, (hR271 γ X B' z) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hnormz z]
    ring
  calc (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2)
      = ∑ ψ : AddChar G ℂ, ‖fourierCoeff (hC271 γ X B') ψ‖ ^ 2 :=
        hsumψ.symm
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ z, ‖hC271 γ X B' z‖ ^ 2 :=
        fourier_parseval _
    _ = (Fintype.card G : ℝ)⁻¹ *
          ((Fintype.card G : ℝ) ^ 2 * ∑ z, (hR271 γ X B' z) ^ 2) := by
        rw [hsumz]
    _ = (Fintype.card G : ℝ) * ∑ z, (hR271 γ X B' z) ^ 2 :=
        inv_mul_sq271 hNne _

/-! ## §D. Dilate bound and regular-dilate bound -/

/-- **Exact dilate bound (iii-W270, dilate form).** For `X ⊆ Bohr(Γ,ρ)`,
`B' ⊆ Bohr(Γ,ρ')` (both nonempty, `0 ≤ ρ, ρ'`):
`|G|/|Bohr(Γ,ρ+ρ')| ≤ ∑_{spanΓ}‖rel‖²‖μ̂_{B'}‖²`.  Cauchy over the
support of the fibre convolution `h` (`∑h = 1`, `supp h ⊆ Bohr(Γ,ρ+ρ')`). -/
theorem span_weighted_ge_dilate271 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ} {X B' : Finset G}
    (hρnn : 0 ≤ ρ) (hρ'nn : 0 ≤ ρ')
    (hX : X.Nonempty) (hB' : B'.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hB'sub : B' ⊆ bohrSet (Finset.univ.image γ) ρ') :
    (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) ≤
      ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
  classical
  set D := bohrSet (Finset.univ.image γ) (ρ + ρ') with hDdef
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_bohrSet (add_nonneg hρnn hρ'nn)⟩
  have hsupp : ∀ z ∉ D, hR271 γ X B' z = 0 :=
    fun z hz => hR271_eq_zero_of_not_mem271 hXB hB'sub hz
  have hsumD : (∑ z ∈ D, hR271 γ X B' z) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ D)
      (fun z _ hz => hsupp z hz)]
    exact sum_hR271 hX hB'
  have hsumsqD : (∑ z ∈ D, (hR271 γ X B' z) ^ 2) =
      ∑ z, (hR271 γ X B' z) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ D) fun z _ hz => ?_
    rw [hsupp z hz]
    simp
  have hCS : (1 : ℝ) ≤ (D.card : ℝ) * ∑ z, (hR271 γ X B' z) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ))
      (hR271 γ X B')
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
    rw [hsumD, hsumsqD] at h
    have h1 : ((1 : ℝ)) ^ 2 = 1 := by norm_num
    rwa [h1] at h
  have hS := span_weighted_eq271 (γ := γ) (X := X) (B' := B') hX hB'
  rw [div_le_iff₀ hDpos]
  have hNnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hCS hNnn
  rw [hS]
  nlinarith [hmul]

theorem mul_one_sub_le_div271 {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) :
    R * (1 - u) ≤ R / (1 + u) := by
  have h1u : (0 : ℝ) < 1 + u := by linarith
  rw [le_div_iff₀ h1u]
  nlinarith [mul_nonneg hR (sq_nonneg u), hu, hR]

/-- **Regular-dilate form.** If `B = Bohr(Γ,ρ)` is regular and
`δ = ρ'/ρ ≤ 1/(100|Γ|)`, then with `u = 100|Γ|ρ'/ρ`,
`(|G|/|B|)(1-u) ≤ span-Γ weighted sum`. -/
theorem span_weighted_ge_of_regular271 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ} {X B' : Finset G}
    (hρ0 : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    (hδ : ρ' / ρ ≤ 1 / (100 * ((Finset.univ.image γ).card : ℝ)))
    (hX : X.Nonempty) (hB' : B'.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hB'sub : B' ⊆ bohrSet (Finset.univ.image γ) ρ') :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) ≤
      ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
  classical
  have hδnn : 0 ≤ ρ' / ρ := div_nonneg hρ'pos.le hρ0.le
  have hδpos : 0 < ρ' / ρ := div_pos hρ'pos hρ0
  obtain ⟨-, hup⟩ := hregB (ρ' / ρ) hδpos hδ
  have hρeq : (1 + ρ' / ρ) * ρ = ρ + ρ' := by
    field_simp [hρ0.ne']
  rw [hρeq] at hup
  have hdil := span_weighted_ge_dilate271 hρ0.le hρ'pos.le hX hB' hXB hB'sub
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hDpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_bohrSet (add_nonneg hρ0.le hρ'pos.le)⟩
  set u : ℝ := 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ) with hudef
  have hu : 0 ≤ u := by
    rw [hudef]
    positivity
  have hupil : ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) ≤
      (1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    have e : (1 + 100 * (ρ' / ρ) * ((Finset.univ.image γ).card : ℝ)) *
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) =
        (1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
      rw [hudef]
      ring
    rwa [e] at hup
  have hfrac : (Fintype.card G : ℝ) /
        ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) :=
    div_le_div_of_nonneg_left hNpos.le hDpos hupil
  have hRpos : 0 ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  have hstep : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 - u) ≤
      (Fintype.card G : ℝ) /
        ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) := by
    have e : (Fintype.card G : ℝ) /
          ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) =
        ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) / (1 + u) := by
      rw [mul_comm (1 + u) ((bohrSet (Finset.univ.image γ) ρ).card : ℝ),
        div_mul_eq_div_div]
    rw [e]
    exact mul_one_sub_le_div271 hRpos hu
  calc ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 - u)
      ≤ (Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) :=
        le_trans hstep hfrac
    _ ≤ ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := hdil

/-! ## §E. Floor radii: the `δ`-condition and the explicit error `U` -/

theorem floor_dilate_bounds271 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ τ0 ρ' : ℝ} {X : Finset G}
    (hρ0 : 0 < ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hρ'le : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X) :
    (ρ' / ρ ≤ 1 / (100 * ((Finset.univ.image γ).card : ℝ))) ∧
      (100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ) ≤
        τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ))) := by
  classical
  set Γi : Finset (AddChar G ℂ) := Finset.univ.image γ with hΓdef
  set B : Finset G := bohrSet Γi ρ with hBdef
  set T : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB, hXpos]
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg hratio))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have h1T : (1 : ℝ) ≤ 1 + T := by linarith
  have hΓposR : (0 : ℝ) < (Γi.card : ℝ) := hdpos
  have hΓnat : 0 < Γi.card := by exact_mod_cast hdpos
  have hΓ1 : (1 : ℝ) ≤ (Γi.card : ℝ) := by exact_mod_cast hΓnat
  have hFdef : floor265 Γi ρ τ0 X =
      (ρ * (1 / 2) * τ0 ^ 2) /
        (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) := rfl
  have hdenpos : (0 : ℝ) < 1000000 * (Γi.card : ℝ) ^ 2 * (1 + T) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hΓposR 2)) (by linarith)
  have h2F : 2 * floor265 Γi ρ τ0 X =
      ρ * τ0 ^ 2 / (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) := by
    rw [hFdef]
    ring
  have hρ'ρ : ρ' / ρ ≤
      τ0 ^ 2 / (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) := by
    rw [h2F] at hρ'le
    calc ρ' / ρ ≤ (ρ * τ0 ^ 2 /
            (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T))) / ρ :=
          div_le_div_of_nonneg_right hρ'le hρ0.le
      _ = τ0 ^ 2 / (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) := by
          field_simp [hρ0.ne', hdenpos.ne']
  have hτsq16 : τ0 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0pos.le hτ014 2
    norm_num at h
    exact h
  have hδle : τ0 ^ 2 / (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T)) ≤
      1 / (100 * (Γi.card : ℝ)) := by
    rw [div_le_div_iff₀ hdenpos (by positivity)]
    have hΓsq1 : (1 : ℝ) ≤ (Γi.card : ℝ) ^ 2 := by nlinarith [hΓ1, hΓposR]
    have hprod1 : (1 : ℝ) ≤ (Γi.card : ℝ) ^ 2 * (1 + T) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hΓsq1) (sub_nonneg.mpr h1T),
        hΓsq1]
    have hRHS : (100 : ℝ) * (Γi.card : ℝ) ≤
        1000000 * (Γi.card : ℝ) ^ 2 * (1 + T) := by
      nlinarith [hprod1, hΓ1, hΓposR,
        mul_nonneg (sub_nonneg.mpr hΓ1) hΓposR.le]
    nlinarith [hτsq16, hRHS, hΓposR, mul_nonneg hτ0pos.le hΓposR.le]
  have hu4 : 100 * (Γi.card : ℝ) * (ρ' / ρ) ≤
      τ0 ^ 2 / (10000 * (Γi.card : ℝ) * (1 + T)) := by
    calc 100 * (Γi.card : ℝ) * (ρ' / ρ)
        ≤ 100 * (Γi.card : ℝ) *
            (τ0 ^ 2 / (1000000 * (Γi.card : ℝ) ^ 2 * (1 + T))) :=
          mul_le_mul_of_nonneg_left hρ'ρ (by positivity)
      _ = τ0 ^ 2 / (10000 * (Γi.card : ℝ) * (1 + T)) := by
          field_simp [hΓposR.ne', show (1 + T) ≠ 0 by linarith]
          norm_num
  have hu : 100 * (Γi.card : ℝ) * (ρ' / ρ) ≤
      τ0 ^ 2 / (10000 * (Γi.card : ℝ)) := by
    refine le_trans hu4 ?_
    refine div_le_div_of_nonneg_left (pow_nonneg hτ0pos.le 2)
      (mul_pos (by norm_num) hΓposR) ?_
    nlinarith [mul_nonneg hΓposR.le hTnn, hΓposR]
  exact ⟨le_trans hρ'ρ hδle, hu⟩

/-! ## §F. (iii-W270) assembled: `iiiW270_proved` and consequences -/

theorem bohr_insert_subset271 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {ρ' : ℝ} :
    bohrSet (insert χ (Finset.univ.image γ)) ρ' ⊆
      bohrSet (Finset.univ.image γ) ρ' := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  exact fun ψ hψ => hx ψ (Finset.mem_insert_of_mem hψ)

/-- **(iii-W270) proved (regular/dilate form, explicit `c₀`).**  In the
base 267 setup (`B = Bohr(Γ,ρ)` regular, `X ⊆ B` nonempty, χ active (i),
`0<τ₀≤1/4`, `τ₀ ≤ ‖relCoeff264 X χ‖`), at every
`ρ' ∈ [floor,2·floor]` with `IsRegularBohr (insert χ Γ) ρ'`
(the regularity of `B'` is not needed for the bound; it is included to
match the Sub325 quantifier shape):
`(|G|/|B|)(1+c₀) ≤ W270 X B'` with
`c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|)`. -/
theorem iiiW270_proved {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + (τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (4 * (Fintype.card G : ℝ)) -
          τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ)))) ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
  intro ρ' hρ'ge hρ'le _hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
    hρ'ge hρ'le
  have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hb.1.le⟩
  have hχterm := chi_term_ge270 (γ := γ) hτ0pos.le hτ0coeff hb.1.le hb.2
  have hcore := weighted_ge_of_spanγ270 hχact hχterm
  have hfloorb := floor_dilate_bounds271 hρ0 hdpos hτ0pos hτ014 hX hXB hρ'le
  have hSreg := span_weighted_ge_of_regular271 hρ0 hb.1 hdpos hregB
    hfloorb.1 hX hB'ne hXB bohr_insert_subset271
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hRnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  have hSge : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      (1 - τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ))) ≤
      ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
    refine le_trans ?_ hSreg
    apply mul_le_mul_of_nonneg_left _ hRnn
    linarith [hfloorb.2]
  have heq : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      (1 + (τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (4 * (Fintype.card G : ℝ)) -
        τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ)))) =
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 - τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ))) +
        τ0 ^ 2 / 4 := by
    field_simp [hNpos.ne', hBpos.ne', hdpos.ne']
    ring
  rw [heq]
  linarith [hcore, hSge]

/-- **Positive-gain corollary.**  Under the additional explicit
smallness `|G|/|B| ≤ 1250|Γ|` (so the floor error `U` is at most half the
χ-gain `τ₀²/(4R)`), the gain `c₀⁺ = τ₀²|B|/(8|G|) > 0` holds:
`(|G|/|B|)(1+c₀⁺) ≤ W`.  This is the form in which (iii-β)
`β ≤ 1/(1+c₀⁺)` is meaningful. -/
theorem iiiW270_proved_pos {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hRsmall : (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
      1250 * ((Finset.univ.image γ).card : ℝ)) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      0 < τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (8 * (Fintype.card G : ℝ)) ∧
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (8 * (Fintype.card G : ℝ))) ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
  intro ρ' hρ'ge hρ'le hreg'
  have hmain := iiiW270_proved hρ0 hρ2 hdpos hregB hX hXB hχact hτ0pos
    hτ014 hτ0coeff ρ' hρ'ge hρ'le hreg'
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hcpos : 0 < τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
      (8 * (Fintype.card G : ℝ)) := by positivity
  refine ⟨hcpos, ?_⟩
  have hUle : τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ)) ≤
      τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (8 * (Fintype.card G : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hNB : (Fintype.card G : ℝ) ≤
        1250 * ((Finset.univ.image γ).card : ℝ) *
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hRsmall hBpos.le
      rwa [div_mul_cancel₀ _ hBpos.ne'] at h
    have hscaled := mul_le_mul_of_nonneg_left hNB (pow_nonneg hτ0pos.le 2)
    nlinarith [hscaled]
  have heq2 : τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (4 * (Fintype.card G : ℝ)) =
      2 * (τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (8 * (Fintype.card G : ℝ))) := by
    field_simp [hNpos.ne']
    norm_num
  have hc0le : τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (8 * (Fintype.card G : ℝ)) ≤
      τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (4 * (Fintype.card G : ℝ)) -
        τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ)) := by
    linarith [hUle, heq2]
  have hRnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  refine le_trans ?_ hmain
  apply mul_le_mul_of_nonneg_left _ hRnn
  linarith [hc0le]

/-- **Density consequence (link (ii) used here).**  From
`iiiW270_proved` at `c₀` above and the link
`X = (S ∩ (x₀+B)) − x₀`, there is a centre `x'` with
`β(1+c₀) ≤ dens127 S B' x'` (Sub314 `exists_dens_of_weighted_ge268`). -/
theorem dens_gain_of_iiiW271 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ∃ x' : G,
        ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
              (4 * (Fintype.card G : ℝ)) -
            τ0 ^ 2 / (10000 * ((Finset.univ.image γ).card : ℝ)))) ≤
          dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  intro ρ' hρ'ge hρ'le hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
    hρ'ge hρ'le
  have hW := iiiW270_proved hρ0 hρ2 hdpos hregB hX hXB hχact hτ0pos hτ014
    hτ0coeff ρ' hρ'ge hρ'le hreg'
  unfold weightedSum270 at hW
  exact exists_dens_of_weighted_ge268 hX hρ0 hlink hb.1 hW

end Erdos787Analytic.Sub332Iiiw

#print axioms Erdos787Analytic.Sub332Iiiw.span_weighted_eq271
#print axioms Erdos787Analytic.Sub332Iiiw.span_weighted_ge_dilate271
#print axioms Erdos787Analytic.Sub332Iiiw.span_weighted_ge_of_regular271
#print axioms Erdos787Analytic.Sub332Iiiw.floor_dilate_bounds271
#print axioms Erdos787Analytic.Sub332Iiiw.iiiW270_proved
#print axioms Erdos787Analytic.Sub332Iiiw.iiiW270_proved_pos
#print axioms Erdos787Analytic.Sub332Iiiw.dens_gain_of_iiiW271
