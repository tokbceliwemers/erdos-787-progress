import Erdos787Analytic.Sub296SandersRel
import Erdos787Analytic.FourierSmoothing

/-!
# Sub265 — RelTransfer264 modulo the fibre-conditional-mean lemma

Scratch only: `C:\Temp\opencode\sub265_reltransfer.lean`.
Report: `C:\Temp\opencode\sub264_sanders_rel.md` is Sub264's report
(`C:\Temp\opencode\sub264_sanders_rel.md`); this round's report is
`C:\Temp\opencode\sub265_reltransfer.md`.

Target (verbatim from `Sub296SandersRel`, §G): `RelTransfer264 c₀ c₁`
(lines 389-406 of `Sub296SandersRel.lean`): for every ordered frequency
family `γ`, regular `B = Bohr(Γ,ρ)` with `Γ = univ.image γ`, `0 < |Γ|`,
nonempty `S, X`, `X ⊆ B`, `¬dom^B(X)` at `1/4`, there exist `χ, ρ', x', τ`
active (`∃ y ∈ coordKer γ, χ y ≠ 1`), `0 < τ ≤ 1/4`,
`τ ≤ ‖relCoeff264 X χ‖`, `0 < ρ' ≤ ρ` above the clean-closeness floor
`(ρ·½·τ²)/(10⁶|Γ|²(1+T))`, `T = 2log(2|B|/|X|) + 2log 2`, regular
`Bohr(Γ∪{χ},ρ')`, relative density `≥ β(1+c₀)` for
`β = |X|/|B|` in `dens127 S · x'`, and `c₁ ≤ Q_γ(μ_S,χ)/2` where
`Q_γ = condMeanSq264 γ μ_S χ`.

What is proved unconditionally in this file:
* §A: single-character closeness on `Bohr(insert χ Γ, ρ')` for
  `ρ' ≤ 1/2` and `‖μ̂_C χ‖ ≥ 1/2` (reusing in-tree
  `norm_avg_conj_sub_one_le263`), plus verbatim wrappers for the
  parametrised closeness (`exists_rel_bohr_closeness264`, Sub296 §C),
  the clean closeness (`exists_rel_closeness_clean264`, Sub296 §D =
  `exists_dissociated_bohr_closeness_clean`, SandersAssembly:277, at
  `ν = 1/2`), the relative Chang/Riesz bound
  (`sum_sq_le_of_isDissociatedWrt`, RelativeEntropy:129) and the
  FourierSmoothing split estimate
  (`norm_sub_translate_conv_iter_le_split`, FourierSmoothing:56).
* §B: the floor/regular-radius conjuncts: for every `χ` and every
  `0 < τ ≤ 1/4` there is a regular `ρ' ∈ [floor265, 2·floor265] ⊆ (0,ρ]`
  for `insert χ Γ`, via `exists_isRegularBohr_dilate` (BohrRegular:807)
  applied at radius `2·floor265`.  This is the `(ρ·½·τ²)/(10⁶|Γ|²(1+T))`
  floor of `RelTransfer264`, with `1+T ≥ 1` from `X ⊆ B`.
* §C: entropy deficit in the correct direction
  (`½Q ≤ log|χ(kerΦ_γ)| - ΔH`, from Sub296
  `entropy_snoc_add_half_condMeanSq_le264` = in-tree
  `entropy_prod_eq_add_entropy_cond` (FiniteEntropy:838) +
  `sum_mul_entropy_charValue_le` (ChangEntropyIncrement:454)), and
  Jensen `‖μ̂_A χ‖² ≤ Q_γ(μ_A,χ)` (Sub296
  `norm_fourierCoeff_sq_le_condMeanSq264`).
* §D: off-spectrum relative mass: `8 ≤ ∑_{off}‖relCoeff264‖²`
  (Sub296 `eight_le_sum_sq_off_rel264`) and hence some off-spectrum
  `ψ` has `relCoeff264 X ψ ≠ 0`; global pigeonhole
  `∃x', (|S|/|G|) ≤ dens127 S C x'` (in-tree `sum_dens127`,
  MidpointCount:7786) and `dens127 ≤ 1`.  Note the global average is
  `|S|/|G|`, **not** `β = |X|/|B|` — see report §5.

What is NOT proved: the existence of the active `χ` with
`τ ≤ ‖relCoeff264 X χ‖`, `Q_γ(μ_S,χ)/2 ≥ c₁`, and the relative density
gain at every regular radius in `[floor, 2·floor]`.  That is exactly
the single hypothesis-definition `FibreConditionalMeanLemma265` (§E),
the fibre-conditional-mean/modelling lemma isolated in Sub264 report
§5(c) (and §5(a)-(b) for the density clause).  The main theorem
`relTransfer264_of_fibre265` proves `RelTransfer264 c₀ c₁` from it,
supplying the floor/regular conjuncts (§B) itself.  Instantiating the
lemma at `c₀ = 1/64`, `c₁ = 1/32` gives those constants in
`RelTransfer264`; see report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel

namespace Erdos787Analytic.Sub300RelTransfer

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Closeness ingredients (verbatim wrappers + single-χ form) -/

/-- Pointwise single-character closeness on a Bohr set containing `χ`:
if `t ∈ Bohr(insert χ Γ, ρ')` then `‖χ t - 1‖ ≤ ρ'`.  Immediate from
`mem_bohrSet` (BohrSets). -/
theorem norm_sub_one_le_of_mem_bohr_insert265 {Γ : Finset (AddChar G ℂ)}
    {χ : AddChar G ℂ} {ρ' : ℝ} {t : G} (ht : t ∈ bohrSet (insert χ Γ) ρ') :
    ‖χ t - 1‖ ≤ ρ' :=
  mem_bohrSet.mp ht χ (Finset.mem_insert_self χ Γ)

/-- Single-character spectrum lower bound on the sub-Bohr set: for
`ρ' ≤ 1/2`, `χ` is `1/2`-close to `1` on `C = Bohr(insert χ Γ, ρ')`,
hence `‖μ̂_C χ‖ ≥ 1/2`.  Proof pattern verbatim from Sub296 §C
(lines 253-263), reusing in-tree `norm_avg_conj_sub_one_le263`
(Sub293SandersIter:114). -/
theorem half_le_norm_fourierCoeff_bohr_insert265
    {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} {ρ' : ℝ}
    (hρ'nn : 0 ≤ ρ') (hρ'le : ρ' ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset (bohrSet (insert χ Γ) ρ')) χ‖ := by
  classical
  have hBne : (bohrSet (insert χ Γ) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'nn⟩
  have hclose : ∀ t ∈ bohrSet (insert χ Γ) ρ', ‖χ t - 1‖ ≤ 1 / 2 :=
    fun t ht => le_trans (norm_sub_one_le_of_mem_bohr_insert265 ht) hρ'le
  rw [fourierCoeff_densityOfSubset_apply hBne]
  have havg := norm_avg_conj_sub_one_le263 hBne hclose
  have htri := abs_norm_sub_norm_le
    (((bohrSet (insert χ Γ) ρ').card : ℂ)⁻¹ *
      ∑ t ∈ bohrSet (insert χ Γ) ρ', (starRingEnd ℂ) (χ t)) (1 : ℂ)
  rw [norm_one] at htri
  have habs := (abs_le.mp (le_trans htri havg)).1
  linarith [habs]

/-- Parametrised relative closeness (Sub296 §C, verbatim wrapper):
maximal dissociated `D' ⊆ E` gives `1/2`-closeness of all of `E` on
`Bohr(Γ∪D',ρ')`, `ρ' = 1/(4(|D'|+1))`, and `‖μ̂_C χ‖ ≥ 1/2` on `E`. -/
theorem exists_rel_bohr_closeness265 {Γ : Finset (AddChar G ℂ)}
    (E : Finset (AddChar G ℂ)) (h0E : (0 : AddChar G ℂ) ∉ E) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      DissociatedSet D' ∧ D' ⊆ E ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      0 < ρ' ∧ (bohrSet (Γ ∪ D') ρ').Nonempty ∧
      bohrSet (Γ ∪ D') ρ' ⊆ bohrSet Γ ρ' ∧
      (∀ χ ∈ E, ∀ t ∈ bohrSet (Γ ∪ D') ρ', ‖χ t - 1‖ ≤ 1 / 2) ∧
      (∀ χ ∈ E, (1 / 2 : ℝ) ≤
        ‖fourierCoeff (densityOfSubset (bohrSet (Γ ∪ D') ρ')) χ‖) ∧
      (((ρ' / 10) ^ (Γ ∪ D').card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ ∪ D') ρ').card : ℝ)) :=
  exists_rel_bohr_closeness264 E h0E

/-- Clean relative closeness at `ν = 1/2` (Sub296 §D, verbatim
wrapper of in-tree `exists_dissociated_bohr_closeness_clean`,
SandersAssembly:277, at `δ = τ`): card bound `|Δ|τ² ≤ T`, radius
`ρ'' ∈ (0,ρ]` with `(2|Δ|+2)ρ'' ≤ 1/2`, the clean floor
`(ρ·½·τ²)/(10⁶|Γ|²(1+T)) ≤ ρ''`, and `1/2`-closeness of `Spec_τ(X)`
on `Bohr(Γ∪Δ,ρ'')`. -/
theorem exists_rel_closeness_clean265 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hregB : IsRegularBohr Γ ρ)
    (hdpos : 0 < (Γ.card : ℝ))
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => τ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      (Δ.card : ℝ) * τ ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
        ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ 1 / 2 ∧
        ((ρ * (1 / 2) * τ ^ 2) /
          (1000000 * (Γ.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2)))) ≤ ρ'' ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => τ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ 1 / 2 :=
  exists_rel_closeness_clean264 hρ0 hρ2 hregB hdpos hX hXne hτ hτ1

/-- Relative Chang/Riesz bound (in-tree `sum_sq_le_of_isDissociatedWrt`,
RelativeEntropy:129): if `Λ` is `(1, μ_{B₀})`-dissociated
(`IsDissociatedWrt B0 1 Λ`, RelativeEntropy:26) and `X ⊆ B₀` nonempty,
then `∑_{γ∈Λ}‖μ̂_X γ‖² ≤ 2log(|B₀|/|X|) + 2`. -/
theorem sum_sq_le_of_isDissociatedWrt265 {B0 X : Finset G}
    (hX : X ⊆ B0) (hXne : X.Nonempty) (hB0 : B0.Nonempty)
    {Λ : Finset (AddChar G ℂ)} (hΛ : IsDissociatedWrt B0 1 Λ) :
    ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
      2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2 :=
  sum_sq_le_of_isDissociatedWrt hX hXne hB0 hΛ

/-- FourierSmoothing split estimate (in-tree
`norm_sub_translate_conv_iter_le_split`, FourierSmoothing:56):
translating the `r`-fold smoothed convolution by `t` costs at most
`(ν + 2·(1/2)^r) · ∑_γ‖F̂γ‖` when `Spec`-characters are `ν`-close at
`t` and off-`Spec` `‖μ̂_X‖ ≤ 1/2`.  The `ℓ¹` cost `∑‖F̂‖` is explicit;
closeness_clean does not bound it (Sub264 report §5(c)). -/
theorem norm_sub_translate_conv_iter_le_split265 {μX F : G → ℂ} {r : ℕ} {t x : G}
    {Spec : Finset (AddChar G ℂ)} {ν : ℝ}
    (hν : 0 ≤ ν) (hμX : ∀ γ, ‖fourierCoeff μX γ‖ ≤ 1)
    (hSpec : ∀ γ ∈ Spec, ‖γ t - 1‖ ≤ ν)
    (hoff : ∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) :
    ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) :=
  norm_sub_translate_conv_iter_le_split hν hμX hSpec hoff

/-! ## §B. The clean floor and a regular radius above it (unconditional) -/

/-- The clean-closeness floor of `RelTransfer264` at `(ν,δ) = (1/2,τ)`,
as a definition:
`(ρ·½·τ²)/(10⁶|Γ|²(1+T))`,
`T = 2log(2|Bohr(Γ,ρ)|/|X|) + 2log 2`.  This is definitionally the
floor expression in `RelTransfer264`/`exists_rel_closeness_clean264`. -/
noncomputable def floor265 (Γ : Finset (AddChar G ℂ)) (ρ τ : ℝ) (X : Finset G) : ℝ :=
  (ρ * (1 / 2) * τ ^ 2) /
    (1000000 * (Γ.card : ℝ) ^ 2 *
      (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
        2 * Real.log 2)))

/-- **Floor + regularity conjuncts, unconditional.**  For every `χ`,
every `0 < τ ≤ 1/4`, nonempty `X ⊆ Bohr(Γ,ρ)` (`0 < ρ ≤ 2`, `0 < |Γ|`),
there is a radius `ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]` with
`0 < ρ' ≤ ρ` and `IsRegularBohr (insert χ Γ) ρ'`.  Proof: the floor is
`≤ ρ/2` (since `1+T ≥ 1`, `|Γ| ≥ 1`, `τ² ≤ 1/16`, so the denominator
is `≥ 10⁶`), hence `2·floor ≤ ρ ≤ 2`, and
`exists_isRegularBohr_dilate` (BohrRegular:807) at radius `2·floor`
for the finset `insert χ Γ` gives a regular `ρ' ∈ [floor, 2·floor]`. -/
theorem exists_regular_ge_floor265 {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ}
    {ρ τ : ℝ} {X : Finset G}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hdpos : 0 < (Γ.card : ℝ))
    (hτ0 : 0 < τ) (hτ14 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ) :
    ∃ ρ', floor265 Γ ρ τ X ≤ ρ' ∧ ρ' ≤ 2 * floor265 Γ ρ τ X ∧ ρ' ≤ ρ ∧
      0 < ρ' ∧ IsRegularBohr (insert χ Γ) ρ' := by
  classical
  set B := bohrSet Γ ρ with hBdef
  set T : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB]
  have hTnn : 0 ≤ T := by
    have h1 : 0 ≤ Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) :=
      Real.log_nonneg hratio
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [hTdef]
    linarith [h1, h2]
  have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : 0 < Γ.card := by exact_mod_cast hdpos
    exact_mod_cast h1
  have hΓsq : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 := by nlinarith [hd1, hdpos]
  have hprod : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 * (1 + T) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Γ.card : ℝ) ^ 2 * (1 + T) :=
          mul_le_mul hΓsq (by linarith [hTnn] : (1 : ℝ) ≤ 1 + T)
            zero_le_one (by linarith [hΓsq] : (0 : ℝ) ≤ (Γ.card : ℝ) ^ 2)
  have hden_ge : (1 : ℝ) ≤ 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
    calc (1 : ℝ) ≤ 1000000 * (1 : ℝ) := by norm_num
      _ ≤ 1000000 * ((Γ.card : ℝ) ^ 2 * (1 + T)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by ring
  have hden_pos : 0 < 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) :=
    lt_of_lt_of_le zero_lt_one hden_ge
  have hFdef : floor265 Γ ρ τ X =
      (ρ * (1 / 2) * τ ^ 2) / (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) := rfl
  have hnum_pos : 0 < ρ * (1 / 2) * τ ^ 2 :=
    mul_pos (mul_pos hρ0 (by norm_num)) (pow_pos hτ0 2)
  have hFpos : 0 < floor265 Γ ρ τ X := by
    rw [hFdef]
    exact div_pos hnum_pos hden_pos
  have hτsq : τ ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0.le hτ14 2
    have e : ((1 / 4 : ℝ)) ^ 2 = 1 / 16 := by norm_num
    rwa [e] at h
  have hnumle : ρ * (1 / 2) * τ ^ 2 ≤ ρ / 32 := by
    calc ρ * (1 / 2) * τ ^ 2 ≤ ρ * (1 / 2) * (1 / 16) :=
          mul_le_mul_of_nonneg_left hτsq
            (mul_nonneg hρ0.le (by norm_num))
      _ = ρ / 32 := by ring
  have hFle : floor265 Γ ρ τ X ≤ ρ / 2 := by
    rw [hFdef]
    calc (ρ * (1 / 2) * τ ^ 2) / (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T))
        ≤ ρ * (1 / 2) * τ ^ 2 :=
          div_le_self hnum_pos.le hden_ge
      _ ≤ ρ / 32 := hnumle
      _ ≤ ρ / 2 := by linarith [hρ0]
  have h2Fleρ : 2 * floor265 Γ ρ τ X ≤ ρ := by linarith [hFle]
  have h2Fpos : 0 < 2 * floor265 Γ ρ τ X := by linarith [hFpos]
  have h2Fle2 : 2 * floor265 Γ ρ τ X ≤ 2 := le_trans h2Fleρ hρ2
  obtain ⟨ρ', hρ'ge, hρ'le, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := insert χ Γ) (ρ := 2 * floor265 Γ ρ τ X)
      h2Fpos h2Fle2
  refine ⟨ρ', ?_, hρ'le, le_trans hρ'le h2Fleρ, ?_, hreg⟩
  · linarith [hρ'ge]
  · linarith [hFpos, hρ'ge]

/-! ## §C. Entropy: deficit direction and Jensen (unconditional) -/

/-- **Deficit direction (correction to Sub263 §4).**  From Sub296
`entropy_snoc_add_half_condMeanSq_le264` (assembly of in-tree
`entropy_prod_eq_add_entropy_cond` (FiniteEntropy:838) +
`sum_mul_entropy_charValue_le` (ChangEntropyIncrement:454) +
`entropy_joint_eq_entropy_coordMap_snoc`): for active `χ`,
`½·Q_γ(μ_S,χ) ≤ log|χ(ker Φ_γ)| - (H_{μ_S}(Φ_{snoc γ χ}) - H_{μ_S}(Φ_γ))`,
i.e. `log|χkerΦ| - ΔH ≥ ½Q`.  The budgetable quantity is this deficit,
not a lower bound on `ΔH` itself. -/
theorem half_condMeanSq_le_log_sub_entropy_diff265 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {χ : AddChar G ℂ}
    (hχ : ∃ y ∈ coordKer γ, χ y ≠ 1) {S : Finset G} (hS : S.Nonempty) :
    (1 / 2) * condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ ≤
      Real.log (((coordKer γ).image χ).card : ℝ) -
        (entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ χ) i = v),
              (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ)) -
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ))) := by
  have h := entropy_snoc_add_half_condMeanSq_le264 hχ hS
  linarith [h]

/-- Jensen (Sub296 `norm_fourierCoeff_sq_le_condMeanSq264`, wrapper):
`‖μ̂_A χ‖² ≤ Q_γ(μ_A,χ)`, from in-tree
`sq_abs_sum_le_sum_sq_abs_condMean` (FiniteEntropy:682). -/
theorem norm_sq_fourierCoeff_le_condMeanSq265 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {A : Finset G} (hA : A.Nonempty) (χ : AddChar G ℂ) :
    ‖fourierCoeff (densityOfSubset A) χ‖ ^ 2 ≤
      condMeanSq264 γ (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0) χ :=
  norm_fourierCoeff_sq_le_condMeanSq264 hA χ

/-! ## §D. Off-spectrum mass and global pigeonhole (unconditional) -/

/-- Some off-spectrum character has nonzero relative coefficient:
from Sub296 `eight_le_sum_sq_off_rel264`
(`8 ≤ ∑_{ψ:‖relCoeff‖<1/4}‖relCoeff‖²` under `¬dom^B`), the sum is
positive, so some term is positive.  Note: off-*spectrum*
(`‖·‖ < 1/4`), not off-*span*; activity is §E's content. -/
theorem exists_offSpec_relCoeff265 {X : Finset G} (hX : X.Nonempty)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)) :
    ∃ ψ : AddChar G ℂ, ¬ (1 / 4 : ℝ) ≤ ‖relCoeff264 X ψ‖ ∧
      0 < ‖relCoeff264 X ψ‖ := by
  classical
  have h8 := eight_le_sum_sq_off_rel264 hX hnd
  have hpos : 0 < ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖relCoeff264 X ψ‖),
        ‖relCoeff264 X ψ‖ ^ 2 := by linarith [h8]
  obtain ⟨ψ, hψmem, hψpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun ψ _ => pow_nonneg (norm_nonneg _) 2)).mp hpos
  refine ⟨ψ, (Finset.mem_filter.mp hψmem).2, ?_⟩
  have hne : relCoeff264 X ψ ≠ 0 := by
    intro ha
    rw [ha] at hψpos
    simp at hψpos
  exact norm_pos_iff.mpr hne

/-- Global pigeonhole over **all** translates in `G`: some `x'` has
`dens127 S C x' ≥ |S|/|G|`, from in-tree `sum_dens127`
(MidpointCount:7786: `∑_{x:G} dens127 T B x = |T|`).  The average is
`|S|/|G| = α`, not the relative density `β = |X|/|B|`; averaging over
a sub-family of centres is §E's content (Sub264 report §5(a)-(b)). -/
theorem exists_dens127_ge_card_div_card265 {S C : Finset G} (hC : C.Nonempty) :
    ∃ x : G, (S.card : ℝ) / (Fintype.card G : ℝ) ≤ dens127 S C x := by
  classical
  by_contra h
  push_neg at h
  have hsum := sum_dens127 S C hC
  have hlt : (∑ x : G, dens127 S C x) <
      ∑ _x : G, (S.card : ℝ) / (Fintype.card G : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun x _ => h x)
  have hGne : ((Fintype.card G : ℝ)) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hconst : (∑ _x : G, (S.card : ℝ) / (Fintype.card G : ℝ)) =
      (S.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hGne]
  rw [hconst] at hlt
  linarith [hsum, hlt]

/-- `dens127 S C x ≤ 1` for nonempty `C`: the numerator counts points
of `S` in a translate of `C`, at most `|C|`. -/
theorem dens127_le_one265 {S C : Finset G} (hC : C.Nonempty) (x : G) :
    dens127 S C x ≤ 1 := by
  classical
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hC
  unfold dens127 d127
  rw [div_le_one hCpos]
  have hle : (S ∩ C.image (fun b => x + b)).card ≤ C.card := by
    calc (S ∩ C.image (fun b => x + b)).card
        ≤ (C.image (fun b => x + b)).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = C.card := by
          rw [Finset.card_image_of_injOn]
          intro a _ b _ hab
          exact add_left_cancel hab
  exact_mod_cast hle

/-! ## §E. The single missing lemma and RelTransfer264 modulo it -/

/-- **The single missing lemma (fibre conditional mean + density
transfer).**  For every setup as in `RelTransfer264`
(`γ`, regular `Bohr(Γ,ρ)`, `0 < |Γ|`, nonempty `S, X`, `X ⊆ Bohr(Γ,ρ)`,
`¬dom^B(X)`), there exist an active `χ` (`∃ y ∈ coordKer γ, χ y ≠ 1`,
hence `χ ∉ span Γ` operationally, cf. Sub296
`not_mem_image_of_active264`) and a scale `0 < τ ≤ 1/4` with
`τ ≤ ‖relCoeff264 X χ‖` such that

* (fibre gain) `c₁ ≤ Q_γ(μ_S,χ)/2`, where
  `Q_γ(μ_S,χ) = condMeanSq264 γ μ_S χ` — the conditional means of
  `conj χ` under the **fixed global** `μ_S` on `Φ_γ`-fibres
  (Sub264 report §5(c): no in-tree lemma connects `Spec_τ(X)`
  membership or `C`-closeness to this quantity); and
* (density transfer) for **every** regular radius
  `ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`, some translate centre
  `x'` has `dens127 S (Bohr(insert χ Γ,ρ')) x' ≥ β(1+c₀)`,
  `β = |X|/|Bohr(Γ,ρ)|` (Sub264 report §5(a)-(b): the `B`-average
  second moment is the triple sum `weighted_second_moment124`, not
  diagonal Parseval; closeness alone does not give this).

STATUS: **not proved, not in tree.**  This is the exact interface
either a Sanders modelling proof (Riesz-over-`B` + per-fibre deficit
`sum_mul_entropy_charValue_le` with `p = μ_S` fixed) or an `ℓ²`
triple-sum bound must deliver.  Note the formal `RelTransfer264`
statement does not record the intended relation
`X = (S ∩ (x₀+B)) - x₀`; the density clause above therefore also
encodes that relation implicitly (see report). -/
def FibreConditionalMeanLemma265 (c₀ c₁ : ℝ) : Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)),
    ∃ (χ : AddChar G ℂ) (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧
      c₁ ≤ condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2 ∧
      ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
        ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
        IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
        ∃ x' : G,
          ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
            dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x'

/-- **RelTransfer264 modulo `FibreConditionalMeanLemma265`.**
The active character, scale, and fibre gain come from the lemma;
the radius `ρ' ∈ [floor, 2·floor]` regular for `insert χ Γ` is
supplied unconditionally by `exists_regular_ge_floor265` (§B), and
the density clause of the lemma is then specialised at that `ρ'`.
Direction of the entropy conjunct: `c₁ ≤ Q_γ(μ_S,χ)/2`, which by §C
is `log|χ(kerΦ_γ)| - ΔH ≥ ½Q ≥ c₁` for the deficit. -/
theorem relTransfer264_of_fibre265 {c₀ c₁ : ℝ}
    (hF : FibreConditionalMeanLemma265 (G := G) c₀ c₁) :
    RelTransfer264 (G := G) c₀ c₁ := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB hnd
  obtain ⟨χ, τ, hact, hτ0, hτ14, hτcoeff, hQ, hdens⟩ :=
    hF γ hρ0 hρ2 hreg hdpos hS hX hXB hnd
  obtain ⟨ρ', hFle, hρ'le2F, hρ'le, hρ'pos, hreg'⟩ :=
    exists_regular_ge_floor265 (Γ := Finset.univ.image γ) (χ := χ)
      hρ0 hρ2 hdpos hτ0 hτ14 hX hXB
  obtain ⟨x', hx'dens⟩ := hdens ρ' hFle hρ'le2F hreg'
  exact ⟨χ, ρ', x', τ, hact, hτ0, hτ14, hτcoeff, hρ'pos, hρ'le, hFle,
    hreg', hx'dens, hQ⟩

/-- Constants instance: modulo the fibre lemma at `c₀ = 1/64`,
`c₁ = 1/32`, `RelTransfer264 (1/64) (1/32)` holds.  (Any `c₀, c₁`
work in `relTransfer264_of_fibre265`; `1/64, 1/32` are the values the
lemma is asked to deliver — see report §7 budget check.) -/
theorem relTransfer264_one_div_64_of_fibre265
    (hF : FibreConditionalMeanLemma265 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ)) :
    RelTransfer264 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ) :=
  relTransfer264_of_fibre265 hF

end Erdos787Analytic.Sub300RelTransfer
