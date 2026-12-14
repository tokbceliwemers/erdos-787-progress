import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub148DyadicChain

/-!
# Sub154: fresh-`Γ` (maximal dissociated in `Spec_{1/2}(T)`) iteration

Scratch file only (`C:\Temp\opencode\sub154_fresh_gamma.lean`).

## What is proved

1. **`fresh_trichotomy154`**: at an *untraced* state
   `B = bohrSet Γ ρ`, `T ⊆ B`, with `Γ` taken as a given dissociated set
   satisfying the fresh-maximality property
   `hMax154 : ∀ χ, 1/2 < ‖μ̂_T χ‖ → χ ∈ signedSpan108 Γ`,
   one of:
   - **alt1** (`traced_alt1_143` at `B' = B`);
   - **small-sector**: `∃χ∉M`, trigger `q/4 < ‖μ̂_Tχ‖ ≤ 1/2`, `q = |M|α < 2`,
     and Sub131's sector trace at `χ` (factor `β(1+m/16)`, derived
     `β(1+q/64)`);
   - **specB154**: same `χ` but the sector hypothesis `hBsmall` fails:
     `q/16 < ‖μ̂_B χ‖` (i.e. `χ ∈ Spec_{q/16}(B)`);
   - **half**: `∃ψ∉M`, `ψ+ψ∈M`, `q<4`, and Sub143's traced half data at
     `B' = B`, plus `3/4 ≤ ‖μ̂_{T''} ψ‖` on the trace.
   The **genuine sector case is vacuous under `hMax154`**: regime
   `2 ≤ q` plus trigger `q/4 < ‖μ̂_Tχ‖` gives `‖μ̂_Tχ‖ > 1/2`, hence
   `χ ∈ M` by `hMax154`, contradicting `χ ∉ M`
   (`no_genuine_of_max154`).  Also every `χ∉M` has `‖μ̂_Tχ‖ ≤ 1/2`.

2. **`half_distinct154`**: abstract nested-sequence lemma.  If every
   `T_{i+1}` is contained in the sector trace
   `{y | z_i - y ∈ bohrSet {ψ_i} (1/2)}`, `T` nested decreasing, and
   `hMax154` holds at every `Γ_i`, then the half characters `ψ_i` are
   pairwise distinct, `3/4 ≤ ‖μ̂_{T_{i+1}} ψ_i‖`, the bound persists to
   every later `T_k`, and `ψ_j ∈ signedSpan108 Γ_k` for `j < k`
   (so `ψ_j` can never half-fire again).  The analytic input is
   `muHat_norm_ge_three_quarter_of_trace154`: on the trace,
   `ψ(z-y)` is a unit within `1/2` of `1`, hence has real part
   `≥ 7/8 ≥ 3/4` after rotation by `ψ(z)`.

3. **Bernstein fresh bound** `fresh_card_le154`
   (`|Γ| ≤ 8 log(2/α)` for dissociated `Γ ⊆ Spec_{1/2}(T)`, via
   Sub146's `card_mul_sq_le_of_dissociated146`), and
   **abstract existence** `exists_maximal_dissociated_spec_span154`
   of *some* maximal dissociated `Γ ⊆ Spec_{1/2}(T)` satisfying
   `hMax154` (maximal-cardinality choice + Sub143's dissociated-insert
   lemma).

4. **Count obstruction / honest no-bound**:
   `half_count_le_sum_spec154` bounds the number of half steps only by
   the sum of the *full* spectrum sizes `|Spec_{1/2}(T_i)|` (vacuous:
   full spectra are not dissociated, so Bernstein does not apply, and
   the sum is over the steps themselves).
   `dyad_not_maximal154` proves the Sub148 dyadic sets
   `Γ_i = {ψ_j : j ≤ i}` do **not** satisfy `hMax154` at `T_i`:
   `χ = 2^{i+2} • ψ_i` has `‖μ̂_{T_i}χ‖ > 1/2` but
   `χ ∉ signedSpan108 Γ_i` (signed coefficients are `≤ 2^{i+1}-1`).
   Hence the prompted claim "the Sub148 chain satisfies `hMax154`"
   is false as stated.  `fresh_no_bound154` proves the honest
   replacement: for every `C` there is a Sub148 dyadic chain of length
   `K > C·(ℓ+1)`, `ℓ = log(2/α₀)`, satisfying at every step the
   *half-branch conclusions* of `fresh_trichotomy154`
   (non-membership, doubling membership, indicator trigger, `q<4`,
   sign-trace, `β/2 ≤ β''`, distinctness, `3/4`-spectrum on the next
   set) — while simultaneously `Γ_i` fails `hMax154` at every `i`.
   So no step bound `N = O(ℓ)` follows from fresh-maximality *
   vacuity of the genuine case* together with the half conclusions,
   distinctness and trigger alone; whether a maximal-`Γ_i` chain
   (with half-`ψ` outside the fresh span at each step) of length
   `≫ ℓ` exists is not established here and is not realized by the
   dyadic `Γ_i`.
-/

namespace Sub154FreshGamma

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub126ThirdAlternative
open Erdos787Analytic.Sub131BetaIncrement
open Erdos787Analytic.Sub138LocalizedIncrement
open Erdos787Analytic.Sub143TracedTrichotomy
open Erdos787Analytic.Sub146SectorSpec
open Sub148DyadicChain

/-! ## Part A: spectrum on a sector trace -/

/-- A unit within `1/2` of `1` has real part `≥ 3/4`
(in fact `≥ 7/8`, from `‖w-1‖² = 2 - 2·Re w`). -/
theorem re_ge_three_quarter_of_norm_sub_one_le_half154 {w : ℂ}
    (hw : ‖w‖ = 1) (h : ‖w - 1‖ ≤ 1 / 2) : 3 / 4 ≤ w.re := by
  have hnorm1 : w.re * w.re + w.im * w.im = 1 := by
    have h1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw]; norm_num
    rwa [Complex.normSq_apply] at h1
  have hA : ‖w - 1‖ ^ 2 = 2 - 2 * w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith [hnorm1]
  have hsq : ‖w - 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [hA, hsq]

/-- **Sector-trace spectrum.**  If every `y ∈ T'` satisfies
`z - y ∈ bohrSet {ψ} (1/2)`, then `3/4 ≤ ‖μ̂_{T'} ψ‖`: rotating by the
unit `ψ z`, the rotated average is the average of the units
`ψ(z-y)`, each of real part `≥ 3/4`. -/
theorem muHat_norm_ge_three_quarter_of_trace154 {p : ℕ} [Fact p.Prime]
    {T' : Finset (ZMod p)} (hT' : T'.Nonempty)
    {ψ : AddChar (ZMod p) ℂ} {z : ZMod p}
    (hcond : ∀ y ∈ T', z - y ∈ bohrSet {ψ} (1 / 2 : ℝ)) :
    3 / 4 ≤ ‖Erdos787Analytic.fourierCoeff
      (Erdos787Analytic.densityOfSubset T') ψ‖ := by
  classical
  have hTpos : (0 : ℝ) < (T'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT'
  have hterm : ∀ y ∈ T', (3 / 4 : ℝ) ≤ (ψ (z - y)).re := by
    intro y hy
    have hdev : ‖ψ (z - y) - 1‖ ≤ 1 / 2 :=
      mem_bohrSet.mp (hcond y hy) ψ (Finset.mem_singleton_self ψ)
    exact re_ge_three_quarter_of_norm_sub_one_le_half154
      (AddChar.norm_apply ψ (z - y)) hdev
  have hneg : ∀ y : ZMod p, ψ z * (starRingEnd ℂ) (ψ y) = ψ (z - y) := by
    intro y
    have hψneg : ψ (-y) = (starRingEnd ℂ) (ψ y) := by
      rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply ψ y)]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hψneg]
  have hsumge : (T'.card : ℝ) * (3 / 4) ≤ ∑ y ∈ T', (ψ (z - y)).re := by
    calc (T'.card : ℝ) * (3 / 4) = ∑ _y ∈ T', (3 / 4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T', (ψ (z - y)).re := Finset.sum_le_sum hterm
  have hrot_eq : ψ z * Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset T') ψ
      = ((T'.card : ℂ))⁻¹ * ∑ y ∈ T', ψ (z - y) := by
    rw [Erdos787Analytic.fourierCoeff_densityOfSubset_apply hT' ψ]
    have e : ψ z * (((T'.card : ℂ))⁻¹ * ∑ y ∈ T', (starRingEnd ℂ) (ψ y))
        = ((T'.card : ℂ))⁻¹ * (ψ z * ∑ y ∈ T', (starRingEnd ℂ) (ψ y)) := by ring
    rw [e, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => hneg y)
  have hre : 3 / 4 ≤ (ψ z * Erdos787Analytic.fourierCoeff
      (Erdos787Analytic.densityOfSubset T') ψ).re := by
    rw [hrot_eq]
    have hcast : ((T'.card : ℂ))⁻¹ = (((T'.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    calc (3 / 4 : ℝ) = ((T'.card : ℝ))⁻¹ * ((T'.card : ℝ) * (3 / 4)) := by
          field_simp
      _ ≤ ((T'.card : ℝ))⁻¹ * ∑ y ∈ T', (ψ (z - y)).re :=
          mul_le_mul_of_nonneg_left hsumge (inv_nonneg.mpr hTpos.le)
  calc (3 / 4 : ℝ) ≤ (ψ z * Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T') ψ).re := hre
    _ ≤ ‖ψ z * Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T') ψ‖ := Complex.re_le_norm _
    _ = ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T') ψ‖ := by
        rw [norm_mul, AddChar.norm_apply, one_mul]

/-! ## Part B: half-distinctness for a fresh nested sequence -/

/-- **Half-distinctness (`half_distinct154`).**  For a nested sequence
`T₀ ⊇ T₁ ⊇ …` with fresh-maximal `Γᵢ` (`hMax154` at every step) and
half characters `ψᵢ ∉ signedSpan108 Γᵢ` whose successor set `T_{i+1}`
lies in the sector trace `{y | zᵢ - y ∈ bohrSet {ψᵢ} (1/2)}`:
the `ψᵢ` are pairwise distinct, `‖μ̂_{T_{i+1}}ψᵢ‖ ≥ 3/4`, this persists
to every later `T_k` (`k > i`), and `ψᵢ ∈ signedSpan108 Γ_k` for
`i < k` — so the same character never half-fires twice. -/
theorem half_distinct154 {p : ℕ} [Fact p.Prime]
    {Tseq : ℕ → Finset (ZMod p)}
    {Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)}
    {ψseq : ℕ → AddChar (ZMod p) ℂ} {zseq : ℕ → ZMod p}
    (hTne : ∀ i, (Tseq i).Nonempty)
    (hMax : ∀ i χ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset (Tseq i)) χ‖ →
      χ ∈ signedSpan108 (Γseq i))
    (hHalfNot : ∀ i, ψseq i ∉ signedSpan108 (Γseq i))
    (hTrace : ∀ i, ∀ y ∈ Tseq (i + 1),
      zseq i - y ∈ bohrSet {ψseq i} (1 / 2 : ℝ))
    (hNest : ∀ a b : ℕ, a ≤ b → Tseq b ⊆ Tseq a) :
    Function.Injective ψseq ∧
    (∀ i, (3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
      (Erdos787Analytic.densityOfSubset (Tseq (i + 1))) (ψseq i)‖) ∧
    (∀ j k : ℕ, j < k → ψseq j ∈ signedSpan108 (Γseq k)) := by
  have hspec : ∀ i, (3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
      (Erdos787Analytic.densityOfSubset (Tseq (i + 1))) (ψseq i)‖ :=
    fun i => muHat_norm_ge_three_quarter_of_trace154 (hTne (i + 1)) (hTrace i)
  have hpersist : ∀ j k : ℕ, j < k → (3 / 4 : ℝ) ≤
      ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset (Tseq k)) (ψseq j)‖ := by
    intro j k hjk
    refine muHat_norm_ge_three_quarter_of_trace154 (hTne k) (ψ := ψseq j)
      (z := zseq j) ?_
    intro y hy
    exact hTrace j y (hNest (j + 1) k hjk hy)
  have hmem : ∀ j k : ℕ, j < k → ψseq j ∈ signedSpan108 (Γseq k) := by
    intro j k hjk
    exact hMax k (ψseq j) (by linarith [hpersist j k hjk])
  refine ⟨?_, hspec, hmem⟩
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hab ▸ hmem a b h) (hHalfNot b)
  · exact h
  · exact absurd (hab.symm ▸ hmem b a h) (hHalfNot a)

/-- **Vacuous half count (`count154`).**  Distinctness gives only
`N ≤ ∑_{i<N} |Spec_{1/2}(T_{i+1})|` for the half characters: the full
spectra are not dissociated (Bernstein bounds dissociated subsets
only), the spectra vary with `i`, and the sum runs over the steps
themselves — this does not close an `N = O(ℓ)` budget. -/
theorem half_count_le_sum_spec154 {p : ℕ} [Fact p.Prime]
    {Tseq : ℕ → Finset (ZMod p)}
    {Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)}
    {ψseq : ℕ → AddChar (ZMod p) ℂ} {zseq : ℕ → ZMod p}
    (hTne : ∀ i, (Tseq i).Nonempty)
    (hMax : ∀ i χ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset (Tseq i)) χ‖ →
      χ ∈ signedSpan108 (Γseq i))
    (hHalfNot : ∀ i, ψseq i ∉ signedSpan108 (Γseq i))
    (hTrace : ∀ i, ∀ y ∈ Tseq (i + 1),
      zseq i - y ∈ bohrSet {ψseq i} (1 / 2 : ℝ))
    (hNest : ∀ a b : ℕ, a ≤ b → Tseq b ⊆ Tseq a) (N : ℕ) :
    N ≤ ∑ i ∈ Finset.range N,
      (Erdos787Analytic.Sub146SectorSpec.spec146 (Tseq (i + 1)) (1 / 2)).card := by
  obtain ⟨hinj, hspec, -⟩ :=
    half_distinct154 hTne hMax hHalfNot hTrace hNest
  have hsub : (Finset.range N).image ψseq ⊆
      (Finset.range N).biUnion
        (fun i => Erdos787Analytic.Sub146SectorSpec.spec146 (Tseq (i + 1)) (1 / 2)) := by
    intro χ hχ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hχ
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    rw [Erdos787Analytic.Sub146SectorSpec.mem_spec146]
    linarith [hspec i]
  calc N = ((Finset.range N).image ψseq).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ ((Finset.range N).biUnion
          (fun i => Erdos787Analytic.Sub146SectorSpec.spec146
            (Tseq (i + 1)) (1 / 2))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range N,
          (Erdos787Analytic.Sub146SectorSpec.spec146 (Tseq (i + 1)) (1 / 2)).card :=
        Finset.card_biUnion_le

/-! ## Part C: the fresh trichotomy at an untraced state -/

/-- The fresh radius `ρ = 1/(21(|Γ|+1))` satisfies `0 ≤ ρ` and
`2(|Γ|ρ) ≤ 1/8` (the `hsmall` hypothesis of `fresh_trichotomy154`). -/
theorem rho154_small {p : ℕ} (Γ : Finset (AddChar (ZMod p) ℂ)) :
    0 ≤ 1 / (21 * (((Γ.card : ℝ)) + 1)) ∧
      2 * (((Γ.card : ℝ)) * (1 / (21 * (((Γ.card : ℝ)) + 1)))) ≤ 1 / 8 := by
  set c : ℝ := (Γ.card : ℝ) with hcdef
  have hcnn : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hD : (0 : ℝ) < 21 * (c + 1) := by positivity
  constructor
  · positivity
  · have e : 2 * (c * (1 / (21 * (c + 1)))) = (2 * c) / (21 * (c + 1)) := by
      field_simp
    rw [e, div_le_iff₀ hD]
    linarith [hcnn]

/-- **Genuine-sector vacuity under fresh maximality.**  If
`2 ≤ q = |M|α` and `χ ∉ M = signedSpan108 Γ`, then the trigger
`q/4 < ‖μ̂_Tχ‖` is impossible: it would give `‖μ̂_Tχ‖ > 1/2`, hence
`χ ∈ M` by `hMax154`. -/
theorem no_genuine_of_max154 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T : Finset (ZMod p)}
    (hMax154 : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      χ ∈ signedSpan108 Γ)
    {χ : AddChar (ZMod p) ℂ} (hχM : χ ∉ signedSpan108 Γ)
    (hreg : (2 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) :
    ¬ (((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖) := by
  intro htrig
  exact hχM (hMax154 χ (by linarith [htrig, hreg]))

/-- **Fresh trichotomy (`fresh_trichotomy154`).**  At the untraced
state `B = bohrSet Γ ρ`, `T ⊆ B` nonempty, `2|Γ|ρ ≤ 1/8`,
`hMcard8' : p ≤ 8^|Γ||M||B|`, and `Γ` fresh-maximal in
`Spec_{1/2}(T)` (`hMax154`), one of alt1 / small-sector / specB154 /
half holds.  The genuine sector case (`2 ≤ q`, Sub141 increment) is
vacuous by `no_genuine_of_max154`; every trigger character `χ∉M`
satisfies `‖μ̂_Tχ‖ ≤ 1/2`.  No equidistribution hypotheses are needed:
alt1 is `traced_alt1_143` at `B' = B`, the sector step is Sub131's
`sector_increment131` (split on its `hBsmall` hypothesis, whose
failure is the specB154 alternative), and the half step is
`half_increment_traced143` at `B' = B`. -/
theorem fresh_trichotomy154 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T : Finset (ZMod p)}
    (hTsub : T ⊆ bohrSet Γ ρ) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * (((Γ.card : ℝ)) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hMax154 : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      χ ∈ signedSpan108 Γ) :
    ((T.card : ℝ) ^ 2 * (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ))) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((P40 T : ℕ) : ℝ)) ∨
    (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
      χ ∉ signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      B'' = (bohrSet Γ ρ).filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ B'' ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) χ‖ / 16)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + (((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 64)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (T.card : ℝ) *
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ / 256
        ≤ (B''.card : ℝ) ∧
      ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ)) ∨
    (∃ χ : AddChar (ZMod p) ℂ,
      χ ∉ signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      (((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 16 <
        ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (bohrSet Γ ρ)) χ‖) ∨
    (∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ ∧ ψ + ψ ∈ signedSpan108 Γ ∧
      ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 4 ∧
      ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
        B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
        T''.Nonempty ∧ B''.Nonempty ∧
        (((B'' = (bohrSet Γ ρ).filter (fun x => 0 ≤ (ψ x).re)) ∧
            (T'' = T.filter (fun x => 0 ≤ (ψ x).re)) ∧
            (∀ x ∈ B'', ‖ψ x - 1‖ ≤ 1 / 4) ∧
            (∀ x ∈ B'', 31 / 32 ≤ (ψ x).re)) ∨
          ((B'' = (bohrSet Γ ρ).filter (fun x => (ψ x).re < 0)) ∧
            (T'' = T.filter (fun x => (ψ x).re < 0)) ∧
            (∀ x ∈ B'', ‖ψ x + 1‖ ≤ 1 / 4) ∧
            (∀ x ∈ B'', (ψ x).re ≤ -31 / 32))) ∧
        ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
        ((((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
            ((bohrSet Γ ρ).card : ℝ) / 2 ≤ (B''.card : ℝ))) ∧
        ((((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) / 2 ≤
          (T''.card : ℝ) / (B''.card : ℝ))) ∧
        ((((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
            ((T''.card : ℝ) / (T.card : ℝ)) ≤
          (T''.card : ℝ) / (B''.card : ℝ))) ∧
        ((((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
            (31 / 32 + |(∑ x ∈ T, (ψ x).re) / (T.card : ℝ)|) / 2 ≤
          (T''.card : ℝ) / (B''.card : ℝ))) ∧
        (B'' ⊆ (bohrSet Γ ρ).filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
        (((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ)) ∧
        ((3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T'') ψ‖)) := by
  classical
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hBposR : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hTne.mono hTsub)
  have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ) :=
    div_nonneg htposR.le hBposR.le
  by_cases hUnif : ∀ ψ ∉ signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (ind40 T) (ψ + ψ)‖ ≤
        ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4
  · exact Or.inl (traced_alt1_143 (Finset.Subset.refl _) hTsub hTne hρ0
      hsmall hMcard8' hUnif)
  push Not at hUnif
  obtain ⟨ψ, hψM, hlt⟩ := hUnif
  by_cases h2ψM : ψ + ψ ∈ signedSpan108 Γ
  · -- Half case: `q < 4` forced, then Sub143's half step at `B' = B`.
    have hMα4 : ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 := by
      have hnormle := norm_fourierCoeff_ind40_le_alpha126 T (ψ + ψ)
      have hltα : ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 <
          (T.card : ℝ) / (p : ℝ) := lt_of_lt_of_le hlt hnormle
      by_contra hnot
      push Not at hnot
      have hge : (T.card : ℝ) / (p : ℝ) ≤
          ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 := by
        have hmul := mul_le_mul_of_nonneg_right hnot
          (show (0 : ℝ) ≤ ((T.card : ℝ) / (p : ℝ)) / 4 from
            div_nonneg hαpos.le (by norm_num))
        have heq1 : (4 : ℝ) * (((T.card : ℝ) / (p : ℝ)) / 4) =
            (T.card : ℝ) / (p : ℝ) := by ring
        have heq2 : (((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) *
              (((T.card : ℝ) / (p : ℝ)) / 4) =
            ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 := by
          ring
        rw [heq1, heq2] at hmul
        exact hmul
      linarith [hltα, hge]
    obtain ⟨B'', T'', z, hB''sub, hT''sub, hT''B'', hT''ne, hB''ne, hside, hmass,
      hBcard, hβ2, hmassfrac, hμdens, htrace, hPle⟩ :=
      half_increment_traced143 (Finset.Subset.refl _) hTsub hTne hρ0 hsmall
        hψM h2ψM
    have hspec34 : (3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset T'') ψ‖ := by
      refine muHat_norm_ge_three_quarter_of_trace154 hT''ne (z := z) ?_
      intro y hy
      exact (Finset.mem_filter.mp (htrace (hT''B'' hy))).2
    exact Or.inr (Or.inr (Or.inr ⟨ψ, hψM, h2ψM, hMα4, B'', T'', z, hB''sub,
      hT''sub, hT''B'', hT''ne, hB''ne, hside, hmass, hBcard, hβ2, hmassfrac,
      hμdens, htrace, hPle, hspec34⟩))
  · -- `χ = ψ+ψ ∉ M`: regime `2 ≤ q` is vacuous by maximality.
    have hχM : ψ + ψ ∉ signedSpan108 Γ := h2ψM
    have hχ0 : ψ + ψ ≠ 0 := by
      intro h0
      apply hχM
      rw [h0]
      exact zero_mem_signedSpan108 Γ
    have htrig := trigger_muHat_of_large_chi143 hTne hlt
    by_cases hreg : (2 : ℝ) ≤
        ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))
    · exact absurd (no_genuine_of_max154 hMax154 hχM hreg) (not_not_intro htrig)
    · have hreglt : ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 :=
        not_le.mp hreg
      have hmle : ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ≤ 1 / 2 := by
        by_contra hc
        push Not at hc
        exact hχM (hMax154 (ψ + ψ) hc)
      have hmpos : (0 : ℝ) < ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ :=
        lt_of_le_of_lt (by positivity : (0 : ℝ) ≤
          ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4) htrig
      by_cases hBsmall : ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset (bohrSet Γ ρ)) (ψ + ψ)‖ ≤
          ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ / 4
      · obtain ⟨T'', B'', z, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'',
          hincrsec, hshrinksec, hPle⟩ :=
          sector_increment131 hTsub hTne hmpos hBsmall
        have hfactorq : ((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
              (1 + (((signedSpan108 Γ).card : ℝ) *
                ((T.card : ℝ) / (p : ℝ))) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) := by
          refine le_trans ?_ hincrsec
          apply mul_le_mul_of_nonneg_left _ hβnn
          linarith [htrig]
        exact Or.inr (Or.inl ⟨ψ + ψ, T'', B'', z, hχM, hχ0, htrig, hmle,
          hreglt, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'', hincrsec,
          hfactorq, hshrinksec, hPle⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ψ + ψ, hχM, hχ0, htrig, hmle, hreglt,
          by linarith [not_le.mp hBsmall, htrig]⟩))

/-! ## Part D: Bernstein bound and abstract fresh `Γ` -/

/-- **Bernstein bound for a fresh `Γ`.**  A dissociated
`Γ ⊆ Spec_{1/2}(T)` satisfies `|Γ| ≤ 8 log (p/|T|) ≤ 8 log (2/α)`,
`α = |T|/p`, via Sub146's `card_mul_sq_le_of_dissociated146` at
`η = 1/2`. -/
theorem fresh_card_le154 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T : Finset (ZMod p)}
    (hTne : T.Nonempty) (hdis : DissociatedSet Γ)
    (hspec : ∀ γ ∈ Γ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) γ‖) :
    (Γ.card : ℝ) ≤ 8 * Real.log ((p : ℝ) / (T.card : ℝ)) ∧
      (Γ.card : ℝ) ≤ 8 * Real.log (2 / (((T.card : ℝ) / (p : ℝ)))) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have h := Erdos787Analytic.Sub146SectorSpec.card_mul_sq_le_of_dissociated146
    hTne hdis (η := 1 / 2) (by norm_num) (fun γ hγ => (hspec γ hγ).le)
  have heq : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rw [heq] at h
  have h1 : (Γ.card : ℝ) ≤ 8 * Real.log ((p : ℝ) / (T.card : ℝ)) := by
    linarith [h]
  refine ⟨h1, le_trans h1 ?_⟩
  have hle : (p : ℝ) / (T.card : ℝ) ≤ 2 / (((T.card : ℝ) / (p : ℝ))) := by
    have e : 2 / (((T.card : ℝ) / (p : ℝ))) = 2 * ((p : ℝ) / (T.card : ℝ)) := by
      field_simp
    rw [e]
    have hpos : (0 : ℝ) ≤ (p : ℝ) / (T.card : ℝ) := by positivity
    linarith [hpos]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) / (T.card : ℝ)) hle)
    (by norm_num)

/-- **Abstract existence of a fresh maximal `Γ`.**  For every `T`
there is a dissociated `Γ ⊆ Spec_{1/2}(T)` satisfying `hMax154`
(maximal-cardinality/inclusion choice among dissociated subsets of
the finite spectrum + Sub143's `dissociated_insert_of_notMem_signedSpan143`).
This realizes the hypothesis of `fresh_trichotomy154` at a single
step; it does not by itself produce a chain in which the next half
character lies outside the fresh span. -/
theorem exists_maximal_dissociated_spec_span154 {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} :
    ∃ Γ : Finset (AddChar (ZMod p) ℂ), DissociatedSet Γ ∧
      (∀ γ ∈ Γ, (1 / 2 : ℝ) <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
        χ ∈ signedSpan108 Γ) := by
  classical
  set Spec : Finset (AddChar (ZMod p) ℂ) := Finset.univ.filter
    (fun ψ => (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ‖) with hSpecdef
  set 𝒟 : Finset (Finset (AddChar (ZMod p) ℂ)) :=
    Spec.powerset.filter DissociatedSet with h𝒟def
  have hne : 𝒟.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [h𝒟def, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, dissociatedSet_empty⟩
  obtain ⟨Γ, hΓmax⟩ := Finset.exists_maximal hne
  have hΓmem : Γ ∈ 𝒟 := hΓmax.prop
  have hΓsub : Γ ⊆ Spec :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hΓmem).1
  have hΓdis : DissociatedSet Γ := (Finset.mem_filter.mp hΓmem).2
  refine ⟨Γ, hΓdis, ?_, ?_⟩
  · intro γ hγ
    exact (Finset.mem_filter.mp (hΓsub hγ)).2
  · intro χ hχ
    by_contra hχspan
    have hχSpec : χ ∈ Spec := Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩
    have hdis : DissociatedSet (insert χ Γ) :=
      dissociated_insert_of_notMem_signedSpan143 hΓdis hχspan
    have hsub : insert χ Γ ⊆ Spec := Finset.insert_subset hχSpec hΓsub
    have hmem : insert χ Γ ∈ 𝒟 := by
      simp only [h𝒟def, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub, hdis⟩
    have hle : insert χ Γ ⊆ Γ :=
      hΓmax.le_of_ge hmem (Finset.subset_insert χ Γ)
    have hχΓ : χ ∈ Γ := hle (Finset.mem_insert_self χ Γ)
    exact hχspan (subset_signedSpan108143 Γ hχΓ)

/-! ## Part E: the Sub148 dyadic `Γᵢ` is not fresh-maximal -/

/-- **Dyadic maximality fails (`dyad_not_maximal154`).**  In the
Sub148 Bertrand window, for `i ≤ K`, the character
`χ = 2^{i+2} • ψᵢ` (i.e. `4 • γ`) satisfies
`‖μ̂_{Tᵢ}χ‖ > 1/2` — on `Tᵢ = {2ⁱt}`, `χ` evaluates as `ζ^{2^{i+2}t}`
with `2^{i+2}t ≤ 2^{K+2} ≪ p`, so `‖χ - 1‖ ≤ 1/32` there — but
`χ ∉ signedSpan108 Γᵢ`: every signed sum of `Γᵢ` is `n • ψᵢ` with
`|n| ≤ 2^{i+1} - 1 < 2^{i+2}` (`signedSum_eq_nsmul148`), and
`n ≡ 2^{i+2} [ZMOD p]` is impossible since `|n - 2^{i+2}| < 2^{i+3} < p`
and `n - 2^{i+2} ≠ 0`.  Hence the Sub148 dyadic chain does **not**
satisfy `hMax154`, contrary to the prompted compatibility claim. -/
theorem dyad_not_maximal154 {p : ℕ} [Fact p.Prime] [NeZero p]
    {K i : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) (hi : i ≤ K) :
    ∃ χ : AddChar (ZMod p) ℂ,
      (1 / 2 : ℝ) < ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset (T148 (p := p) K i)) χ‖ ∧
      χ ∉ signedSpan108 (gammaSet148 (p := p) i) := by
  classical
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2ltK : 2 ^ (K + 3) < p := two_pow_lt148 hbig
  have hlt_i : 2 ^ i < p :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ K + 3)) h2ltK
  have hTne : (T148 (p := p) K i).Nonempty := T_nonempty148 hbig hi
  set χ : AddChar (ZMod p) ℂ := ((2 ^ (i + 2) : ℕ)) • dyad148 (p := p) i with hχdef
  refine ⟨χ, ?_, ?_⟩
  · -- Spectral: `χ ≈ 1` on `Tᵢ` with deviation `≤ 1/32`.
    have hdev : ∀ x ∈ T148 (p := p) K i, ‖χ x - 1‖ ≤ 1 / 32 := by
      intro x hx
      unfold T148 struct148 at hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      have htlt : t < 2 ^ (K - i) := Finset.mem_range.mp ht
      have heval : χ (structElem148 (p := p) i t)
          = (zeta148 (p := p)) ^ (2 ^ (i + 2) * t) := by
        rw [hχdef, AddChar.nsmul_apply, dyad_structElem148 hp (le_refl i)]
        simp only [Nat.sub_self, pow_zero, one_mul, ← pow_mul]
        rw [mul_comm t (2 ^ (i + 2))]
      have hsN : 2 ^ (i + 2) * t ≤ 2 ^ (K + 2) := by
        calc 2 ^ (i + 2) * t ≤ 2 ^ (i + 2) * 2 ^ (K - i) :=
              Nat.mul_le_mul_left _ htlt.le
          _ = 2 ^ (K + 2) := by
              rw [← pow_add, show i + 2 + (K - i) = K + 2 by omega]
      have hsR : ((2 ^ (i + 2) * t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 2) := by
        exact_mod_cast hsN
      have hpRle : (2 : ℝ) ^ (K + 10) ≤ (p : ℝ) := by
        have hN : 2 ^ (K + 10) ≤ p := by
          calc 2 ^ (K + 10) = 1 * 2 ^ (K + 10) := (one_mul _).symm
            _ ≤ 21 * (K + 2) * 2 ^ (K + 10) :=
                Nat.mul_le_mul_right _ (by omega)
            _ ≤ p := hbig
        exact_mod_cast hN
      rw [heval]
      refine le_trans (norm_zeta_pow148 (p := p) _) ?_
      calc (2 * Real.pi / (p : ℝ)) * ((2 ^ (i + 2) * t : ℕ) : ℝ)
          ≤ (2 * Real.pi / (p : ℝ)) * (2 : ℝ) ^ (K + 2) :=
            mul_le_mul_of_nonneg_left hsR (by positivity)
        _ ≤ 1 / 32 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpposR]
            have hπ : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four.le]
            have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ (K + 2) := by positivity
            have hstep : 2 * Real.pi * (2 : ℝ) ^ (K + 2) ≤ 8 * (2 : ℝ) ^ (K + 2) :=
              mul_le_mul_of_nonneg_right hπ hXnn
            have hmul := mul_le_mul_of_nonneg_left hpRle
              (show (0 : ℝ) ≤ 1 / 32 by norm_num)
            have e8 : (1 / 32 : ℝ) * (2 : ℝ) ^ (K + 10) = 8 * (2 : ℝ) ^ (K + 2) := by
              rw [show K + 10 = (K + 2) + 8 by ring, pow_add]
              ring_nf
            rw [e8] at hmul
            linarith [hstep, hmul]
    have hRe := (norm_sub_one_le_and_re_density138 hTne
      (show (0 : ℝ) ≤ 1 / 32 by norm_num) hdev).2
    have hnormge : 1 - 1 / 32 ≤ ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset (T148 (p := p) K i)) χ‖ :=
      le_trans hRe (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    linarith [hnormge]
  · -- Not in the signed span: coefficient comparison modulo `p`.
    intro hmem
    obtain ⟨n, hn_eq, hn_abs⟩ :=
      signedSum_eq_nsmul148 hp hlt_i (mem_signedSpan108.mp hmem)
    have hn_upper : n ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := (abs_le.mp hn_abs).2
    have hn_lower : -((2 ^ (i + 1) - 1 : ℕ) : ℤ) ≤ n := (abs_le.mp hn_abs).1
    have e1 : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num : (0 : ℕ) < 2))]
      push_cast
      ring
    have e2 : ((2 ^ (i + 3) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 3) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num : (0 : ℕ) < 2))]
      push_cast
      ring
    have hmZ : ((2 ^ (i + 2) : ℕ) : ℤ) = (2 : ℤ) ^ (i + 2) := by simp
    have hχm : χ = (((2 ^ (i + 2) : ℕ) : ℤ)) • dyad148 (p := p) i := by
      rw [hχdef, ← natCast_zsmul]
    have key : ((n - ((2 ^ (i + 2) : ℕ) : ℤ)) • dyad148 (p := p) i) = 0 := by
      rw [sub_zsmul, ← hn_eq, ← hχm]
      exact add_neg_cancel χ
    have h1 : (((n - ((2 ^ (i + 2) : ℕ) : ℤ)) • dyad148 (p := p) i) 1) = 1 := by
      rw [key]; simp
    rw [AddChar.zsmul_apply, dyad_one148] at h1
    have hpow : ((zeta148 (p := p)) ^ (freq148 (p := p) i)) ^
          (n - ((2 ^ (i + 2) : ℕ) : ℤ))
        = (zeta148 (p := p)) ^ (((freq148 (p := p) i : ℤ)) *
            (n - ((2 ^ (i + 2) : ℕ) : ℤ))) := by
      rw [← zpow_natCast, ← zpow_mul]
    rw [hpow] at h1
    have hdvd : (p : ℤ) ∣ (freq148 (p := p) i : ℤ) *
        (n - ((2 ^ (i + 2) : ℕ) : ℤ)) :=
      ((zeta148_prim (p := p)).zpow_eq_one_iff_dvd _).mp h1
    have hfreq_ndvd : ¬ (p : ℤ) ∣ (freq148 (p := p) i : ℤ) := by
      intro hd
      have hdvdN : p ∣ freq148 (p := p) i := Int.natCast_dvd_natCast.mp hd
      have hcast : ((freq148 (p := p) i : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvdN
      rw [freq_cast148] at hcast
      exact inv_ne_zero (pow_two_ne148 hp i) hcast
    have hprimeZ : Prime (p : ℤ) :=
      Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
    have hdvd2 : (p : ℤ) ∣ (n - ((2 ^ (i + 2) : ℕ) : ℤ)) :=
      ((hprimeZ.dvd_mul).mp hdvd).resolve_left hfreq_ndvd
    have hApos : (0 : ℤ) < (2 : ℤ) ^ (i + 1) := pow_pos (by norm_num) _
    have e2A : (2 : ℤ) ^ (i + 2) = 2 * (2 : ℤ) ^ (i + 1) := by
      rw [show i + 2 = (i + 1) + 1 by ring, pow_succ']
    have hmne : (n - ((2 ^ (i + 2) : ℕ) : ℤ)) ≠ 0 := by
      rw [e1] at hn_upper
      rw [hmZ, e2A]
      have hneg : n - 2 * (2 : ℤ) ^ (i + 1) < 0 := by linarith [hn_upper, hApos]
      exact ne_of_lt hneg
    have hboundZ : |n - ((2 ^ (i + 2) : ℕ) : ℤ)| ≤ ((2 ^ (i + 3) - 1 : ℕ) : ℤ) := by
      have e3A : (2 : ℤ) ^ (i + 3) = 4 * (2 : ℤ) ^ (i + 1) := by
        rw [show i + 3 = (i + 1) + 2 by ring, pow_add]
        ring_nf
      rw [e1] at hn_upper hn_lower
      rw [hmZ, e2, e2A, e3A, abs_le]
      constructor <;> linarith [hn_upper, hn_lower, hApos]
    have hboundN : (n - ((2 ^ (i + 2) : ℕ) : ℤ)).natAbs ≤ 2 ^ (i + 3) - 1 := by
      have hle : (((n - ((2 ^ (i + 2) : ℕ) : ℤ)).natAbs : ℕ) : ℤ) ≤
          ((2 ^ (i + 3) - 1 : ℕ) : ℤ) := by
        rwa [Int.natCast_natAbs]
      exact_mod_cast hle
    have hdvdN : p ∣ (n - ((2 ^ (i + 2) : ℕ) : ℤ)).natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd2
      simpa using h
    have hposnat : 0 < (n - ((2 ^ (i + 2) : ℕ) : ℤ)).natAbs :=
      Int.natAbs_pos.mpr hmne
    have hple : p ≤ (n - ((2 ^ (i + 2) : ℕ) : ℤ)).natAbs :=
      Nat.le_of_dvd hposnat hdvdN
    have hplt : 2 ^ (i + 3) < p :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : i + 3 ≤ K + 3)) h2ltK
    have hpowpos : 0 < 2 ^ (i + 3) := pow_pos (by norm_num) _
    omega

/-! ## Part F: honest no-bound from the half conclusions alone -/

/-- **No step bound from half conclusions + distinctness
(`fresh_no_bound154`, honest form).**  For every real `C` there is a
Sub148 dyadic chain (prime `p`, length `K`, `Γᵢ = {ψⱼ : j ≤ i}`,
`Tᵢ = {2ⁱt : t < 2^{K-i}}`) with `K > C·(ℓ+1)`,
`ℓ = log(2/α₀)`, `α₀ = |T₀|/p`, such that at every step `i < K` the
*half-branch conclusions* of `fresh_trichotomy154` hold:
`ψ_{i+1} ∉ signedSpan108 Γᵢ`, `ψ_{i+1}+ψ_{i+1} ∈ signedSpan108 Γᵢ`,
`ψ_{i+1}+ψ_{i+1} = ψᵢ`, the indicator trigger
`|Mᵢ|αᵢ²/4 < ‖ĉ_{Tᵢ}(ψᵢ)‖`, `qᵢ < 4` (indeed `< 2`), the sign trace
`T_{i+1} = Tᵢ.filter (0 ≤ Re ψ_{i+1})`, `βᵢ/2 ≤ β_{i+1}`, and
`3/4 ≤ ‖μ̂_{T_{i+1}}ψ_{i+1}‖`; the half characters are distinct.
Simultaneously, `Γᵢ` fails the fresh-maximality hypothesis
`hMax154` at every `i ≤ K` (`dyad_not_maximal154`).  Hence **`N = O(ℓ)`
does not follow from the half conclusions, distinctness, the trigger
and `β ≤ 1/2` alone** (Sub148's `length_vs_ell148`), and the dyadic
chain does not realize the fresh-maximal regime in which the genuine
sector case is vacuous. -/
theorem fresh_no_bound154 (C : ℝ) :
    ∃ K p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p,
      @ChainProps148 p hF hNZ K ∧
      C * (Real.log (2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ))) + 1) < (K : ℝ) ∧
      (∀ i < K,
        dyad148 (p := p) (i + 1) ∉ signedSpan108 (gammaSet148 (p := p) i) ∧
        dyad148 (p := p) (i + 1) + dyad148 (p := p) (i + 1)
          ∈ signedSpan108 (gammaSet148 (p := p) i) ∧
        dyad148 (p := p) (i + 1) + dyad148 (p := p) (i + 1) = dyad148 (p := p) i ∧
        ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
            * ((((T148 (p := p) K i).card : ℝ) / (p : ℝ))) ^ 2 / 4
          < ‖Erdos787Analytic.fourierCoeff (ind40 (T148 (p := p) K i))
              (dyad148 (p := p) i)‖ ∧
        ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
            * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) < 4 ∧
        (3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (T148 (p := p) K (i + 1)))
          (dyad148 (p := p) (i + 1))‖ ∧
        T148 (p := p) K (i + 1)
          = (T148 (p := p) K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re) ∧
        (((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ)) / 2
          ≤ ((T148 (p := p) K (i + 1)).card : ℝ)
            / ((Bchain148 (p := p) K (i + 1)).card : ℝ)) ∧
      (∀ i ≤ K, ∃ χ : AddChar (ZMod p) ℂ,
        (1 / 2 : ℝ) < ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (T148 (p := p) K i)) χ‖ ∧
        χ ∉ signedSpan108 (gammaSet148 (p := p) i)) ∧
      (∀ j ≤ K, ∀ k ≤ K, dyad148 (p := p) j = dyad148 (p := p) k → j = k) := by
  obtain ⟨K, p, hF, hNZ, hchain, hKgt⟩ := length_vs_ell148 C
  haveI := hF
  haveI := hNZ
  have hb1 : 21 * (K + 2) * 2 ^ (K + 10) ≤ p := hchain.1
  have hp : p ≠ 2 := p_ne_two148 hb1
  refine ⟨K, p, hF, hNZ, hchain, hKgt, ?_, ?_, ?_⟩
  · intro i hi
    have hiK : i ≤ K := le_of_lt hi
    have hi1K : i + 1 ≤ K := hi
    have h2le2 : (2 : ℕ) ^ (i + 2) ≤ p :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : i + 2 ≤ K + 3))
        (two_pow_lt148 hb1).le
    have hhalf : ((T148 (p := p) K (i + 1)).card : ℝ)
        = ((T148 (p := p) K i).card : ℝ) / 2 := by
      rw [T_card_real148 hb1 hi1K, T_card_real148 hb1 hiK]
      have e2 : (2 : ℝ) ^ (K - i) = 2 * (2 : ℝ) ^ (K - (i + 1)) := by
        rw [show K - i = (K - (i + 1)) + 1 by omega, pow_succ']
      rw [e2]; ring
    have hBposR : (0 : ℝ) < ((Bchain148 (p := p) K i).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ((T_nonempty148 hb1 hiK).mono (T_subset_Bchain148 hb1 hiK))
    have hB'posR : (0 : ℝ) < ((Bchain148 (p := p) K (i + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ((T_nonempty148 hb1 hi1K).mono (T_subset_Bchain148 hb1 hi1K))
    have hBle : ((Bchain148 (p := p) K (i + 1)).card : ℝ)
        ≤ ((Bchain148 (p := p) K i).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (by rw [Bchain_succ148]; exact Finset.filter_subset _ _)
    have hβ2 : (((T148 (p := p) K i).card : ℝ)
          / ((Bchain148 (p := p) K i).card : ℝ)) / 2
        ≤ ((T148 (p := p) K (i + 1)).card : ℝ)
          / ((Bchain148 (p := p) K (i + 1)).card : ℝ) := by
      have e : (((T148 (p := p) K i).card : ℝ)
            / ((Bchain148 (p := p) K i).card : ℝ)) / 2
          = (((T148 (p := p) K i).card : ℝ) / 2)
            / ((Bchain148 (p := p) K i).card : ℝ) := by ring
      rw [e, ← hhalf]
      exact div_le_div_of_nonneg_left (by positivity) hB'posR hBle
    have hspec : (3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset (T148 (p := p) K (i + 1)))
        (dyad148 (p := p) (i + 1))‖ := by
      have hRe := (norm_sub_one_le_and_re_density138 (T_nonempty148 hb1 hi1K)
        (rhoSt_pos148 K).le (T_dev148 hb1 hi1K)).2
      have hnormge : 1 - rhoSt148 K ≤ ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (T148 (p := p) K (i + 1)))
          (dyad148 (p := p) (i + 1))‖ :=
        le_trans hRe (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      have hrho := rhoSt_le148 K
      linarith [hnormge, hrho]
    exact ⟨dyad_succ_notMem_signedSpan148 hp h2le2, dyad_succ_double_mem148 hp i,
      dyad_add_self148 hp i, trigger_ind148 hb1 hiK,
      by linarith [q_lt_two148 hb1 hiK], hspec, T_filter148 hb1 hi, hβ2⟩
  · intro i hi
    exact dyad_not_maximal154 hb1 hi
  · intro j hj k hk heq
    have h2lt : 2 ^ K < p :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ K + 3))
        (two_pow_lt148 hb1)
    exact dyad_inj148 hp h2lt j hj k hk heq

end Sub154FreshGamma
