import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.SamplerAssembly
import Erdos787Analytic.Sub298CrootSisask
import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.Sub438Trim

/-!
# Sub442: sampler442 — A.5 pairing + spectral extraction ⇒ density gain

Scratch only: `C:\Temp\opencode\sub442_sampler.lean`.
Namespace `Erdos787Analytic.Sub443Sampler`.
Verify with `lake env lean C:\Temp\opencode\sub442_sampler.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.  No `lake build`.

## Status (honest)

* `Sampler438` is copied verbatim (`sampler438_verbatim442`, §0).
* The in-tree A.5 chain is proved here at its exact conclusion:
  `exists_moment_param_a5[_bounded_simplified]` (`m ≲ p r²/ε`,
  `ε⁻¹`, explicit `24000000`), `exists_good_shift_set`, and
  `a5_smoothed_lower_of_good_shift_endtoend`, packaged as
  `A5Pair442` (`a5Pair442_of_good_shift_endtoend442`, §0).  Its
  conclusion is the pairing bound
  `1 + ε/2 ≤ μ(B₁) * (smoothed pairing)` plus spectrum closeness
  for `Δ` — **not** a density conclusion.
* `sampler442` (§2) is proved **modulo `Pair442`**, defined in §2
  as the missing Beker A.5 (18)–(19) spectral extraction:
  a row defect `(1+εdef)·density_{B_j}(W) ≤ rowAvg_{W,T}(x₀)`
  yields an active `χ` with `0 < τ ≤ 1/4`,
  `τ ≤ ‖relCoeff264 W χ‖` and `εdef·δc/Llog ≤ τ²`.
  `Pair442` is **not** proved here and is **not** in-tree;
  `A5Pair442` (proved) does not imply it in-tree.  Everything
  after the extraction is in-tree: Sub334 via
  `Sub438Trim.inTree_gain438` with `S = X = W_j`
  (`link_self438`), giving a regular sub-Bohr
  `Bohr(insert χ Γ, ρ')`, rank `+1`, and
  `dens127 W_j (Bohr') x' ≥ density_{B_j}(W_j)(1+τ²/2)`.
* Centre mismatch: Sub334 gives density at a centre `x'`
  (`dens127`), whereas `Sampler438` asks for
  `density438 W (bohrSet Γ' ρ')` at centre `0`
  (`dens127_zero_eq_density442` records the `x' = 0` case).
  So `sampler442` is the Beker Prop. 3.4-shaped gain form
  `density ≥ (1 + εdef·δc/(2·Llog))·γ_j` at a centre, **not**
  `Sampler438` verbatim.  The centre transfer is listed as a
  gap in the report.
* Sifting/moment transfer (§1): the grid moment
  `E_{x∈X}(rowAvg/γ)^s > 2^{p/2}−1` gives a high row
  (`exists_high_row438`), the root gain
  (`gain_root438`), and the convolution-count defect
  `#{y∈T : x₀+y∈W} > (1+u)γ|T|`, `u = (log 2)p/(8s)`
  (`moment_to_row_defect442`, `moment_to_convolution_defect442`).
  `sampler442_of_grid442` chains this into `sampler442` with
  `εdef = u`.
* Rank (§3): explicit sampler constant
  `24000000 = 2·120·100·1000` (`rankBd442`, from
  `exists_moment_param_a5_bounded_simplified`), Sanders-clean
  `|Δ|δ² ≤ 2log(2|B|/|X|)+2log2`, finish rank `+1`, and the
  total `O(k¹⁰H⁷)` accounting reusing
  `Sub439.rank_total_improved438` (`rank442_total442`).
  The Sub317 constant `C0268 = 4096001` is the `ε⁻²` route and
  is not used for the improved rank (Sub439 audit).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub127L2kEnergy

namespace Erdos787Analytic.Sub443Sampler

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Verbatim audits -/

/-- **Sampler438, verbatim** (`Sub439C2Audit.lean:356-362`):
for every high row `x₀ ∈ X` there is a regular sub-Bohr
`bohrSet Γ' ρ' ⊆ bohrSet Γj ρj` with `Γj ⊆ Γ'`,
`rank Γ' ≤ rank Γj + rankBd`, and
`(1 − δs)·rowAvg_{W,T}(x₀) ≤ density_{B'}(W)` (centre `0`). -/
theorem sampler438_verbatim442 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) :
    Sampler438 Γj ρj W T X δs rankBd ↔
      ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ') :=
  Iff.rfl

/-- **Audit: A.5 moment choice, verbatim**
(`SamplerAssembly.exists_moment_param_a5`, `SamplerAssembly.lean:3345-3350`):
at `u = 1/(100r)`, `ζ = ε/(1000r)`, some `m ≥ 1` satisfies
`2·(120p/(m·u))^p ≤ ζ^p`. -/
theorem audit_moment_a5_442 {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  exists_moment_param_a5 hp hε hr

/-- **Audit: A.5 moment choice, bounded/simplified, verbatim**
(`SamplerAssembly.exists_moment_param_a5_bounded_simplified`,
`SamplerAssembly.lean:4652-4657`): the `m` above can be chosen with
`(m:ℝ) ≤ 24000000·p·r²/ε + 2` — the explicit `ε⁻¹` constant
`24000000 = 2·120·100·1000` (`1/u = 100r`, `1/ζ = 1000r/ε`). -/
theorem audit_moment_a5_bounded_simplified442 {p : ℕ} (hp : 1 ≤ p)
    {ε : ℝ} {r : ℕ} (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  exists_moment_param_a5_bounded_simplified hp hε hr

/-- **Audit: good shift set, verbatim**
(`SamplerAssembly.exists_good_shift_set`, `SamplerAssembly.lean:82-93`). -/
theorem audit_good_shift442 {D Q B0 Bsharp : Finset G}
    (hD : D.Nonempty) (hB0 : B0.Nonempty) (hBsharp : Bsharp.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) {ζ : ℝ} (hζ : 0 < ζ)
    (hKζ : 2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p) :
    ∃ b : Fin m → G, ∃ T ⊆ B0,
      (1 / 2) * (((D.card : ℝ)) /
        (((D ×ˢ B0).image (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ) ∧
      ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤
        ζ ^ p ∧ (∀ j, b j - s ∈ D) :=
  exists_good_shift_set hD hB0 hBsharp hm hu0 hu1 hp hζ hKζ

/-- **A5Pair442: the in-tree A.5 pairing conclusion, verbatim**
(conclusion of `SamplerAssembly.a5_smoothed_lower_of_good_shift_endtoend`,
`SamplerAssembly.lean:3916-3935`): good-shift data `b, s₀, T` and,
for some `Δ, ρ''`, spectrum closeness at
`ν = ε√(α₁α₂)/64` together with the pairing bound
`1 + ε/2 ≤ μ(B₁) · (smoothed pairing)`.  This is a pairing
bound, **not** a density-of-`W` conclusion. -/
def A5Pair442 {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ} {A1 A2 : Finset G} : Prop :=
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
                  (x + t + ∑ j, tt j))))).re

/-- `A5Pair442` is the exact conclusion of the in-tree end-to-end
A.5 theorem (hypotheses verbatim from
`SamplerAssembly.lean:3892-3915`).  The `hKζ` budget is supplied
by `audit_moment_a5_442` at `p₀ = ⌈log(2/α₁)⌉₊`. -/
theorem a5Pair442_of_good_shift_endtoend442 {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2pos : 0 < ρ2) (hlampos : 0 < lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hΓ : Γ.Nonempty) (hρbig : 4 * lam * ρ2 ≤ 2)
    {A1 A2 : Finset G}
    (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1) (hA2B1 : A2 ⊆ bohrSet Γ ρ1)
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hKζ : 2 * (120 * (⌈Real.log
        (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
        ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
      (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹)) x ≤
        ε / 16)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
      (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
        ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) :
    A5Pair442 (Γ := Γ) (ρ1 := ρ1) (ρ2 := ρ2) (lam := lam) (θ := θ)
      (ε := ε) (r := r) (m := m) (A1 := A1) (A2 := A2) := by
  unfold A5Pair442
  exact a5_smoothed_lower_of_good_shift_endtoend hρ1nn hθnn hρ2pos
    hlampos hε0 hε1 hεpos hr hm hΓ hρbig hA1ne hA2ne hA1B1 hA2B1
    hwidth hBsharp_le hKζ hF0 hrν

/-! ## §1. Sifting/moment transfer: grid moment ⇒ high row ⇒ defect -/

/-- Density of `W ⊆ B` in `B` is `|W|/|B|`. -/
theorem density438_eq_card_div442 {W B : Finset G} (hW : W ⊆ B) :
    density438 W B = (W.card : ℝ) / (B.card : ℝ) := by
  unfold density438
  rw [Finset.inter_eq_left.mpr hW]

/-- Positive density of a nonempty `W ⊆ B` in a nonempty `B`. -/
theorem density438_pos442 {W B : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ B) (hB : B.Nonempty) :
    0 < density438 W B := by
  rw [density438_eq_card_div442 hWsub]
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hW)
    (by exact_mod_cast Finset.card_pos.mpr hB)

/-- At centre `0`, `dens127` is `density438` (the case Sub334 does
**not** produce in general; see the centre gap in the report). -/
theorem dens127_zero_eq_density442 (W B : Finset G) :
    dens127 W B 0 = density438 W B := by
  have himg : B.image (fun b : G => (0 : G) + b) = B := by
    ext y
    simp [Finset.mem_image]
  unfold dens127 d127 density438
  rw [himg]

/-- Row average as a count: `rowAvg_{W,T}(x) = #{y∈T : x+y∈W}/|T|`,
i.e. the convolution `(1_W ∗ 1_{-T})(x)/|T|` in count form. -/
theorem rowAvg442_count (W T : Finset G) (x : G) :
    rowAvg438 W T x =
      ((T.filter (fun y => x + y ∈ W)).card : ℝ) / (T.card : ℝ) := by
  have hsum : ((T.filter (fun y => x + y ∈ W)).card : ℝ) =
      ∑ y ∈ T, (if x + y ∈ W then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  unfold rowAvg438
  rw [← hsum, div_eq_mul_inv, mul_comm]

/-- **Moment ⇒ row defect.**  Grid moment
`E_{x∈X}(rowAvg_{W,T}(x)/γ)^s > 2^{p/2}−1` (Sub436 `grid_to_set`
output form, `F = rowAvg/γ`, `s` the moment exponent) gives a row
`x₀ ∈ X` with `(1 + (log 2)p/(8s))·γ < rowAvg_{W,T}(x₀)`.
Via Sub439 `exists_high_row438` + `gain_root438`. -/
theorem moment_to_row_defect442 {W T X : Finset G} {γ : ℝ} {p s : ℕ}
    (hX : X.Nonempty) (hγpos : 0 < γ) (hp16 : 16 ≤ p) (hs : 0 < s)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γ) ^ s)) :
    ∃ x₀ ∈ X, (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) * γ <
        rowAvg438 W T x₀ ∧
      (2 : ℝ) ^ ((p : ℝ) / 2) - 1 < (rowAvg438 W T x₀ / γ) ^ s := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γ :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hs hE0 hrow
  refine ⟨x₀, hx₀, ?_, hrow⟩
  have h1 : γ * (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) <
      γ * (rowAvg438 W T x₀ / γ) := mul_lt_mul_of_pos_left hgain hγpos
  have h2 : γ * (rowAvg438 W T x₀ / γ) = rowAvg438 W T x₀ :=
    mul_div_cancel₀ _ hγpos.ne'
  have h3 : (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) * γ =
      γ * (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) := by ring
  rw [h3, ← h2]
  exact h1

/-- **Moment ⇒ convolution-count defect.**
`#{y∈T : x₀+y∈W} > (1 + (log 2)p/(8s))·γ·|T|`. -/
theorem moment_to_convolution_defect442 {W T X : Finset G} {γ : ℝ}
    {p s : ℕ}
    (hX : X.Nonempty) (hT : T.Nonempty) (hγpos : 0 < γ)
    (hp16 : 16 ≤ p) (hs : 0 < s)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γ) ^ s)) :
    ∃ x₀ ∈ X, (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) * γ *
        (T.card : ℝ) <
      ((T.filter (fun y => x₀ + y ∈ W)).card : ℝ) := by
  obtain ⟨x₀, hx₀, hdefect, -⟩ :=
    moment_to_row_defect442 hX hγpos hp16 hs hmom
  refine ⟨x₀, hx₀, ?_⟩
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  rw [rowAvg442_count] at hdefect
  have h := (lt_div_iff₀ hTpos).mp hdefect
  calc (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) * γ * (T.card : ℝ)
      = ((1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) * γ) * (T.card : ℝ) := rfl
    _ < ((T.filter (fun y => x₀ + y ∈ W)).card : ℝ) := h

/-! ## §2. Pair442, Gain442, and sampler442 modulo Pair442 -/

/-- **Pair442 (the isolated spectral extraction, Beker A.5
(18)–(19) form).**  In the `γc`-coordinates setup
`B_j = Bohr(univ.image γc, ρ)`, a row defect
`(1+εdef)·density_{B_j}(W) ≤ rowAvg_{W,T}(x₀)` at some `x₀ ∈ X`
yields an **active** character `χ`
(`∃ y ∈ coordKer γc, χ y ≠ 1`) with `0 < τ ≤ 1/4`,
`τ ≤ ‖relCoeff264 W χ‖` and `εdef·δc/Llog ≤ τ²`
(`δc` = carrier relative density, `Llog` = log-density factor;
instantiation `Llog ≍ log(2/α_W)` is **not** verified here).

STATUS: **not proved, not in-tree.**  `A5Pair442` (§0) is the
proved pairing inequality; the implication
`A5Pair442` + row defect ⇒ `Pair442` (spectral mass
`∑_χ |μ̂_W(χ)|²|μ̂_T(−2χ)|²` concentrated at a large active
coefficient, via Parseval + Chang) is the missing bootstrap. -/
def Pair442 {r : ℕ} (γc : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W T X : Finset G) (εdef δc Llog : ℝ) : Prop :=
  ∀ x₀ ∈ X, (1 + εdef) * density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
      rowAvg438 W T x₀ →
    ∃ χ τ, (∃ y ∈ coordKer γc, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 W χ‖ ∧ εdef * δc / Llog ≤ τ ^ 2

/-- Rank budget of the A.5 sampler:
`rankBd442 p ε r = 24000000·p·r²/ε + 2`
(`audit_moment_a5_bounded_simplified442`). -/
noncomputable def rankBd442 (p ε : ℝ) (r : ℕ) : ℝ :=
  24000000 * p * (r : ℝ) ^ 2 / ε + 2

theorem rankBd442_ge_two442 {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε)
    (r : ℕ) :
    2 ≤ rankBd442 p ε r := by
  unfold rankBd442
  refine le_add_of_nonneg_left ?_
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp)
    (pow_nonneg (Nat.cast_nonneg r) 2)) hε.le

/-- **Gain442: the sampler442 conclusion** (Prop. 3.4 shape):
an active `χ`, `τ` with `εdef·δc/Llog ≤ τ²`, a regular
radius `ρ' ∈ [floor265 Γ ρ τ W, 2·floor265 Γ ρ τ W]`, `ρ' ≤ ρ`,
rank `≤ |Γ|+1 ≤ |Γ| + rankBd442 pA5 εA5 rA5`, sub-Bohr
inclusion, and centre density gain
`density_{B_j}(W)·(1+τ²/2) ≤ dens127 W (Bohr(insert χ Γ) ρ') x'`,
in quantitative form
`density_{B_j}(W)·(1 + εdef·δc/(2·Llog)) ≤ dens127 … x'`. -/
def Gain442 {r : ℕ} (γc : Fin r → AddChar G ℂ) (ρ : ℝ) (W : Finset G)
    (εdef δc Llog pA5 εA5 : ℝ) (rA5 : ℕ) : Prop :=
  ∃ χ τ ρ' x', (∃ y ∈ coordKer γc, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
    τ ≤ ‖relCoeff264 W χ‖ ∧ εdef * δc / Llog ≤ τ ^ 2 ∧
    0 < ρ' ∧ ρ' ≤ ρ ∧
    floor265 (Finset.univ.image γc) ρ τ W ≤ ρ' ∧
    ρ' ≤ 2 * floor265 (Finset.univ.image γc) ρ τ W ∧
    IsRegularBohr (insert χ (Finset.univ.image γc)) ρ' ∧
    bohrSet (insert χ (Finset.univ.image γc)) ρ' ⊆
      bohrSet (Finset.univ.image γc) ρ ∧
    ((insert χ (Finset.univ.image γc)).card : ℝ) ≤
      ((Finset.univ.image γc).card : ℝ) + 1 ∧
    ((insert χ (Finset.univ.image γc)).card : ℝ) ≤
      ((Finset.univ.image γc).card : ℝ) + rankBd442 pA5 εA5 rA5 ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) * (1 + τ ^ 2 / 2) ≤
      dens127 W (bohrSet (insert χ (Finset.univ.image γc)) ρ') x' ∧
    density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      dens127 W (bohrSet (insert χ (Finset.univ.image γc)) ρ') x'

/-- **sampler442, modulo `Pair442`.**  Setup:
`B_j = Bohr(univ.image γc, ρ)` regular, `0 < ρ ≤ 2`,
`W ⊆ B_j` nonempty (first endpoint, `E = W_j`), row defect at
`x₀ ∈ X`.  `Pair442` supplies `(χ, τ)`; the finish is in-tree
Sub334 (`Sub438Trim.inTree_gain442` = `inTree_gain438` at
`S = X = W`, link `link_self438`), giving `Gain442`. -/
theorem sampler442 {r : ℕ} {γc : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γc) ρ)
    (hdpos : 0 < ((Finset.univ.image γc).card : ℝ))
    {W T X : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γc) ρ)
    {εdef δc Llog pA5 εA5 : ℝ} {rA5 : ℕ}
    (hLlog : 0 < Llog) (hpA5 : 0 ≤ pA5) (hεA5 : 0 < εA5)
    (hpair : Pair442 γc ρ W T X εdef δc Llog)
    {x₀ : G} (hx₀ : x₀ ∈ X)
    (hdefect : (1 + εdef) *
        density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
      rowAvg438 W T x₀) :
    Gain442 γc ρ W εdef δc Llog pA5 εA5 rA5 := by
  obtain ⟨χ, τ, hχact, hτpos, hτ14, hτcoeff, hτbound⟩ :=
    hpair x₀ hx₀ hdefect
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrankNat, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hχact hτpos hτ14 hτcoeff
  have hdense' : density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + τ ^ 2 / 2) ≤
      dens127 W (bohrSet (insert χ (Finset.univ.image γc)) ρ') x' := by
    rw [density438_eq_card_div442 hWsub]
    exact hdense
  have hdnn : 0 ≤ density438 W (bohrSet (Finset.univ.image γc) ρ) := by
    rw [density438_eq_card_div442 hWsub]
    positivity
  have hfac : (1 : ℝ) + εdef * δc / (2 * Llog) ≤ 1 + τ ^ 2 / 2 := by
    have heq : εdef * δc / (2 * Llog) = (εdef * δc / Llog) / 2 := by
      rw [div_div, mul_comm Llog 2]
    rw [heq]
    linarith [hτbound]
  have hquant : density438 W (bohrSet (Finset.univ.image γc) ρ) *
        (1 + εdef * δc / (2 * Llog)) ≤
      dens127 W (bohrSet (insert χ (Finset.univ.image γc)) ρ') x' :=
    le_trans (mul_le_mul_of_nonneg_left hfac hdnn) hdense'
  have hrankR : ((insert χ (Finset.univ.image γc)).card : ℝ) ≤
      ((Finset.univ.image γc).card : ℝ) + 1 := by
    exact_mod_cast hrankNat
  have hrankBd : ((insert χ (Finset.univ.image γc)).card : ℝ) ≤
      ((Finset.univ.image γc).card : ℝ) + rankBd442 pA5 εA5 rA5 := by
    have h2 := rankBd442_ge_two442 hpA5 hεA5 rA5
    linarith [hrankR, h2]
  have hsub : bohrSet (insert χ (Finset.univ.image γc)) ρ' ⊆
      bohrSet (Finset.univ.image γc) ρ :=
    bohrSet_subset438 (Finset.subset_insert χ _) hρ'le
  exact ⟨χ, τ, ρ', x', hχact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hsub, hrankR, hrankBd, hdense', hquant⟩

/-- **Grid moment ⇒ sampler442 gain, modulo `Pair442`**
(with `εdef = (log 2)p/(8s)`, `γ` in the moment taken to be
`density_{B_j}(W)`).  Chains §1 into `sampler442`. -/
theorem sampler442_of_grid442 {r : ℕ} {γc : Fin r → AddChar G ℂ}
    {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γc) ρ)
    (hdpos : 0 < ((Finset.univ.image γc).card : ℝ))
    {W T X : Finset G} (hW : W.Nonempty) (hX : X.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γc) ρ)
    {δc Llog pA5 εA5 : ℝ} {rA5 : ℕ} {p s : ℕ}
    (hLlog : 0 < Llog) (hpA5 : 0 ≤ pA5) (hεA5 : 0 < εA5)
    (hp16 : 16 ≤ p) (hs : 0 < s)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x /
        density438 W (bohrSet (Finset.univ.image γc) ρ)) ^ s))
    (hpair : Pair442 γc ρ W T X
      (Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) δc Llog) :
    Gain442 γc ρ W (Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) δc Llog
      pA5 εA5 rA5 := by
  have hBne : (bohrSet (Finset.univ.image γc) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hγpos : 0 < density438 W (bohrSet (Finset.univ.image γc) ρ) :=
    density438_pos442 hW hWsub hBne
  obtain ⟨x₀, hx₀, hdefectLt, -⟩ :=
    moment_to_row_defect442 hX hγpos hp16 hs hmom
  have hdefect : (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) *
        density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
      rowAvg438 W T x₀ := hdefectLt.le
  exact sampler442 hρ0 hρ2 hreg hdpos hW hWsub hLlog hpA5 hεA5
    hpair hx₀ hdefect

/-! ## §3. Rank442: explicit constants and total accounting -/

/-- **rank442 (moment/sample size).**  Some `m ≥ 1` satisfies the
A.5 budget and `(m:ℝ) ≤ rankBd442 p ε r`
(`24000000·p·r²/ε + 2`, `ε⁻¹`).  Verbatim content of
`exists_moment_param_a5_bounded_simplified`. -/
theorem rank442_moment442 {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ rankBd442 (p : ℝ) ε r ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p := by
  obtain ⟨m, hm1, hmupper, hbudget⟩ :=
    audit_moment_a5_bounded_simplified442 hp hε hr
  exact ⟨m, hm1, hmupper, hbudget⟩

/-- **rank442 (Chang–Sanders spectrum, clean form).**  Verbatim
conclusion of `SandersAssembly.exists_dissociated_bohr_closeness_clean`
(`SandersAssembly.lean:282-296`): dissociated `Δ` in the
`δ`-large spectrum with `|Δ|·δ² ≤ 2log(2|B|/|X|) + 2log 2`
(no `|Γ|log(1/ρ)` error) and a radius `ρ''` with closeness on
`Bohr(Γ∪Δ, ρ'')`.  At `δ = 1/2` (A.5 pairing) this is
`|Δ| ≤ 8log(2|B|/|X|) + 8log 2`-form. -/
theorem rank442_chang_clean442 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hregB : IsRegularBohr Γ ρ)
    (hdpos : 0 < (Γ.card : ℝ))
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      (Δ.card : ℝ) * δ ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
        ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
        ((ρ * ν * δ ^ 2) /
          (1000000 * (Γ.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2)))) ≤ ρ'' ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν :=
  exists_dissociated_bohr_closeness_clean hρ0 hρ2 hregB hdpos hX hXne
    hδ hδ1 hν hν1

/-- From `|Δ|·τ² ≤ T` to `|Δ| ≤ T/τ²` (rank as `τ⁻²·log` form;
with `Pair442`'s `τ² ≥ εdef·δc/Llog` this is
`≤ T·Llog/(εdef·δc)` — the `ε⁻¹` shape, `T` logarithmic). -/
theorem card_le_div_of_mul_le442 {D T τ : ℝ} (hτ : 0 < τ)
    (h : D * τ ^ 2 ≤ T) :
    D ≤ T / τ ^ 2 := by
  rw [le_div_iff₀ (pow_pos hτ 2)]
  exact h

/-- **rank442 (per-step, improved `ε⁻¹` form)** — wrapper of
Sub439 `perstep_improved438`: `C·ε⁻¹·p²·H⁴ ≤ C·k⁸·H⁶` given
`ε⁻¹ ≤ k²`, `p ≤ k³H`. -/
theorem rank442_perstep442 {C εinv p H k : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ εinv) (he2 : εinv ≤ k ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ k ^ 3 * H) (hH : 0 ≤ H) (hk : 0 ≤ k) :
    C * εinv * p ^ 2 * H ^ 4 ≤ C * k ^ 8 * H ^ 6 :=
  perstep_improved438 hC he he2 hp0 hp hH hk

/-- **rank442 total `O(k¹⁰H⁷)`** — wrapper of Sub439
`rank_total_improved438`: steps `≤ C1·9216k²·H`, per-step
rank `≤ C2·k⁸H⁶` (from `rank442_perstep442` under its
hypotheses) ⇒ `total ≤ C442·k¹⁰·H⁷`, `C442 = C1·C2·9216`. -/
theorem rank442_total442 {k : ℕ} {H steps rankStep total C1 C2 : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hH : 0 ≤ H) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hsteps : steps ≤ C1 * (9216 * (k : ℝ) ^ 2) * H)
    (hstep : rankStep ≤ C2 * (k : ℝ) ^ 8 * H ^ 6)
    (htotal : total ≤ steps * rankStep)
    (hsteps0 : 0 ≤ steps) (hrank0 : 0 ≤ rankStep) :
    ∃ C442 : ℝ, 0 ≤ C442 ∧ total ≤ C442 * (k : ℝ) ^ 10 * H ^ 7 :=
  rank_total_improved438 hk hH hC1 hC2 hsteps hstep htotal hsteps0 hrank0

/-! ## §4. Doubling pullback (exact equiv form, reused) -/

/-- **Doubling pullback audit.**  Sub439 `density_image_equiv438`:
for `W = S.image e` (`e` an equiv; for `ZMod N`, `N` odd,
`e = (·*2)`), `density_{B'}(W) = density_{e⁻¹B'}(S)` exactly.
Converting the preimage to a regular dilate sub-Bohr (the
`B_j/2` regularity loss) is **not** claimed here. -/
theorem doubling_pullback442 (e : G ≃ G) (S B' : Finset G) :
    density438 (S.image e) B' =
      density438 S (Finset.univ.filter (fun x => e x ∈ B')) :=
  density_image_equiv438 e S B'

#print axioms sampler438_verbatim442
#print axioms a5Pair442_of_good_shift_endtoend442
#print axioms moment_to_row_defect442
#print axioms moment_to_convolution_defect442
#print axioms sampler442
#print axioms sampler442_of_grid442
#print axioms rank442_moment442
#print axioms rank442_total442

end Erdos787Analytic.Sub443Sampler
