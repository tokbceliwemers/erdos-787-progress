import Erdos787Analytic.MidpointCount

/-!
# Sub180: discharging `KHyp176` — obstruction and Fourier-tail input

Scratch only.  In-tree definitions used verbatim:

* `Sub99SamplerProduct.pairDensity X Ã i j`
  `= ((X i ×ˢ X j).filter (fun p => p.1 + p.2 ∈ twoMulFinset (Ã j))).card
     / (|X i| * |X j|)`  (TuranConflict.lean:29598);
* `Sub91SamplerGlue.prodGoodTuples X Ã`
  `= (Fintype.piFinset X).filter (∀ i<j, x i + x j ∈ twoMulFinset (Ã j))`
  (TuranConflict.lean:27634);
* `Sub91SamplerGlue.twoMulFinset A = A.image (fun z => z + z)`
  (TuranConflict.lean:27624);
* `Sub176Bonferroni.betaS176`, `KHyp176` (MidpointCount.lean:31960,31978);
* `Sub163GramCentred.gram163_eq` (MidpointCount.lean:29410): the Gram entry
  factorises as a product of autocorrelations of the targets `2Ã_{p.j}`.

Findings (all proved below):

1. **`KHyp176` is false for every `N ≥ 2`** (`not_kHyp176_180`), already at
   `k = 1`: `X₀={0,1}, X₁={0}, Ã={0}`, past `=1`.  Then `β₀₁=1/2`,
   `β_univ(past)=0`, relative error `1`, but `KHyp176` demands
   `σ ≤ 1/4`.  Densities in the example: `|X_last|/N = |2Ã_last|/N = 1/N`.
   So `KHyp176` cannot be discharged from `gram163_eq`/Parseval at the
   hypotheses available at assembly (the `GraphAvgOfSmall163` /
   `CarrierOfLarge163` averaged interfaces); extra analytic input is
   genuinely needed for a *pointwise* (every good past) statement.

2. **Parseval/Cauchy–Schwarz gives exactly the vacuous bound.**
   `singleTail180_le_betaTilde_mul_sqrt180`: the ℓ¹ Fourier tail of the
   last edge is `≤ β̃ · √((N/|X_last|)(N/|2Ã_last|))`, and the square-root
   factor is `≥ 1` always (`one_le_sqrt_density_factor180`), since both
   densities are `≤ 1`.  Hence this route can never produce
   `σ ≤ 1/(4k)`, `k ≥ 1`; cf. in-tree `secondMoment163_le`, which gives
   the factor `1/∏β̃` against `#χ = N^(#pairs)`.

3. **Averaged replacement suffices downstream (§3b).**  In
   `graph_count_aux171` the ∀-past bound is consumed only via
   `Finset.sum_le_sum` to prove the summed step `hsum`.  Hence the
   averaged hypothesis `AvgPerIndex180` (sum over good pasts with the
   `prodGoodTuples` counting measure, exactly `hsum`) gives the full
   graph count and `GramProductBound`
   (`graph_count180`, `gram_of_avgPerIndex180`), proved by adapting
   `graph_count_aux171` verbatim with that one step replaced.  The
   pointwise `UnivLower180` (§3, false in general by (1)) implies it
   (`avgPerIndex180_of_perIndexCond171`), and the averaged `β`-form is
   `avgBeta180_of_avgPerIndex180`.

4. **Restricted pointwise `KHyp176` under ℓ¹ floors (§5).**
   `TailSmall180` (joint tail `≤ β̃^{|S|}/(16k)`, singleton tail
   `≤ β̃/(16k²)`) plus the unconditional Fourier expansions
   `abs_betaS_sub_pow_le_jointTail180`,
   `abs_pairDensity_sub_betaTilde_le_singleTail180` give the full
   `KHyp176` (`kHyp176_of_fourierTailSmall180`) and the restricted
   univ lower bound (`univLower_of_tailSmall180`).  At `ZMod 3`
   (§2b/§5b, verified by `decide` for the finite parts) the pointwise
   bound fails but the averaged bound holds, the singleton tail is
   `2/3`, and `TailSmall180` fails — density floors
   (`|X_last|/3 = |2Ã_last|/3 = 1/3`) alone do not exclude it.
   `FourierTailSmall180` is **not** implied by
   `sigmaAudit163 ≤ v163 k` (averaged Hilbert–Schmidt smallness, only
   assumed in-tree in `GraphAvgOfSmall163`); the assembly-safe route
   remains the averaged step + maximality
   (`Sub163GramDichotomy.gram_of_amax163`), bypassing `KHyp176`.
-/

namespace Erdos787Analytic

namespace Sub180KHyp

open Finset
open Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub99SamplerProduct
open Erdos787Analytic.Sub139GramBound
open Erdos787Analytic.Sub151GramSpectrum
open Erdos787Analytic.Sub163GramCentred
open Erdos787Analytic.Sub171GraphCount
open Erdos787Analytic.Sub176Bonferroni
open Erdos787Analytic.Sub172ProdCompare

/-! ## §1. The ℓ¹ Fourier tails of the last block -/

/-- Singleton ℓ¹ Fourier tail for the last edge:
`∑_{ψ≠0} ‖ĉ_{2Ã_last}(ψ)‖ · ‖μ̂_{X_last}(ψ)‖`, where `μ̂` is
`blockFourier139` (the uniform-block character mean). -/
noncomputable def singleTail180 {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N)) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
    ‖fourierCoeff (ind139 (twoMulFinset (Ã (Fin.last k)))) ψ‖ *
      ‖blockFourier139 X (Fin.last k) ψ‖

/-- Joint ℓ¹ Fourier tail for a subset `S` of past coordinates: sum over
nonzero character assignments `φ : ↥S → dual` of
`(∏_{j∈S} ‖ĉ_{2Ã_last}(φ_j)‖) · ‖μ̂_{X_last}(∑_{j∈S} φ_j)‖`.
This is the assignmentwise tail in the expansion of `β_S(past)`
(`abs_betaS_sub_pow_le_jointTail180` below); the past only enters through
phases of modulus `1`, so the tail is past-independent. -/
noncomputable def jointTail180 {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (S : Finset (Fin k)) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : ↥S → AddChar (ZMod N) ℂ => φ ≠ 0),
    (∏ j : ↥S, ‖fourierCoeff (ind139 (twoMulFinset (Ã (Fin.last k)))) (φ j)‖) *
      ‖blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j)‖

theorem singleTail180_nonneg {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N)) : 0 ≤ singleTail180 X Ã := by
  unfold singleTail180
  exact Finset.sum_nonneg fun ψ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem jointTail180_nonneg {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (S : Finset (Fin k)) :
    0 ≤ jointTail180 X Ã S := by
  unfold jointTail180
  exact Finset.sum_nonneg fun φ _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => norm_nonneg _) (norm_nonneg _)

/-- `‖μ̂_X(ψ)‖ ≤ 1`: an average of unit-modulus character values. -/
theorem norm_blockFourier139_le_one180 {N k : ℕ} [NeZero N]
    {X : Fin k → Finset (ZMod N)} {l : Fin k} (hl : (X l).Nonempty)
    (ψ : AddChar (ZMod N) ℂ) : ‖blockFourier139 X l ψ‖ ≤ 1 := by
  have hcardpos : (0 : ℝ) < ((X l).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hl
  unfold blockFourier139
  rw [norm_mul]
  have hnorminv : ‖((X l).card : ℂ)⁻¹‖ = (((X l).card : ℝ))⁻¹ := by
    rw [norm_inv]
    simp
  rw [hnorminv]
  calc (((X l).card : ℝ))⁻¹ * ‖∑ x ∈ X l, ψ x‖
      ≤ (((X l).card : ℝ))⁻¹ * ∑ x ∈ X l, ‖ψ x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _)
          (inv_nonneg.mpr hcardpos.le)
    _ = 1 := by
        rw [Finset.sum_congr rfl (fun x _ => AddChar.norm_apply ψ x)]
        simp [hcardpos.ne']

/-- **Parseval/Cauchy–Schwarz bound** (the `≲ √((N/|X_k|)(N/|2Ã_k|))`
bound): `singleTail180² ≤ β̃ · (N/|X_last|)`, from in-tree Parseval
`sum_norm_sq_fourierCoeff_ind163` (`∑‖ĉ_B‖² = |B|/N`) and
`sum_norm_sq_blockFourier163` (`∑‖μ̂_{X_l}‖² = N/|X_l|`). -/
theorem singleTail180_sq_le180 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} (hlast : (X (Fin.last k)).Nonempty) :
    (singleTail180 X Ã) ^ 2 ≤
      betaTilde139 Ã (Fin.last k) * ((N : ℝ) / ((X (Fin.last k)).card : ℝ)) := by
  classical
  set B := twoMulFinset (Ã (Fin.last k)) with hBdef
  set s := Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) with hsdef
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun ψ => ‖fourierCoeff (ind139 B) ψ‖)
    (fun ψ => ‖blockFourier139 X (Fin.last k) ψ‖)
  have ha2 : (∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ ^ 2) ≤
      betaTilde139 Ã (Fin.last k) := by
    have hle : (∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ ^ 2) ≤
        ∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind139 B) ψ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ψ _ _ => sq_nonneg _)
    rw [sum_norm_sq_fourierCoeff_ind163] at hle
    have hβ : betaTilde139 Ã (Fin.last k) = (B.card : ℝ) / (N : ℝ) := rfl
    rw [hβ]
    exact hle
  have hb2 : (∑ ψ ∈ s, ‖blockFourier139 X (Fin.last k) ψ‖ ^ 2) ≤
      (N : ℝ) / ((X (Fin.last k)).card : ℝ) := by
    have hle : (∑ ψ ∈ s, ‖blockFourier139 X (Fin.last k) ψ‖ ^ 2) ≤
        ∑ ψ : AddChar (ZMod N) ℂ, ‖blockFourier139 X (Fin.last k) ψ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ψ _ _ => sq_nonneg _)
    rw [sum_norm_sq_blockFourier163 hlast] at hle
    exact hle
  have ha2nn : (0 : ℝ) ≤ ∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ ^ 2 :=
    Finset.sum_nonneg fun ψ _ => sq_nonneg _
  have hb2nn : (0 : ℝ) ≤ ∑ ψ ∈ s, ‖blockFourier139 X (Fin.last k) ψ‖ ^ 2 :=
    Finset.sum_nonneg fun ψ _ => sq_nonneg _
  have hβnn : (0 : ℝ) ≤ betaTilde139 Ã (Fin.last k) := by
    unfold betaTilde139
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htail : singleTail180 X Ã =
      ∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ *
        ‖blockFourier139 X (Fin.last k) ψ‖ := rfl
  rw [htail]
  calc (∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ *
          ‖blockFourier139 X (Fin.last k) ψ‖) ^ 2
      ≤ (∑ ψ ∈ s, ‖fourierCoeff (ind139 B) ψ‖ ^ 2) *
          (∑ ψ ∈ s, ‖blockFourier139 X (Fin.last k) ψ‖ ^ 2) := hCS
    _ ≤ betaTilde139 Ã (Fin.last k) *
          ((N : ℝ) / ((X (Fin.last k)).card : ℝ)) :=
        mul_le_mul ha2 hb2 hb2nn hβnn

/-- The square-root density factor is always `≥ 1` (both densities
`|X_last|/N`, `|2Ã_last|/N` are `≤ 1`), so the bound
`singleTail180 ≤ β̃ · √((N/|X_last|)(N/|2Ã_last|))` is vacuous as a
smallness statement: it can never give a relative error `< 1`. -/
theorem one_le_sqrt_density_factor180 {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hX : (0 : ℝ) < ((X (Fin.last k)).card : ℝ))
    (hB : (0 : ℝ) < ((twoMulFinset (Ã (Fin.last k))).card : ℝ)) :
    (1 : ℝ) ≤ Real.sqrt
      (((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
        ((N : ℝ) / ((twoMulFinset (Ã (Fin.last k))).card : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcardX : ((X (Fin.last k)).card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ (X (Fin.last k))
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hcardB : ((twoMulFinset (Ã (Fin.last k))).card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ (twoMulFinset (Ã (Fin.last k)))
    rw [ZMod.card N] at h
    exact_mod_cast h
  have h1 : (1 : ℝ) ≤ (N : ℝ) / ((X (Fin.last k)).card : ℝ) :=
    (one_le_div₀ hX).mpr hcardX
  have h2 : (1 : ℝ) ≤
      (N : ℝ) / ((twoMulFinset (Ã (Fin.last k))).card : ℝ) :=
    (one_le_div₀ hB).mpr hcardB
  have hprod : (1 : ℝ) ≤ ((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
      ((N : ℝ) / ((twoMulFinset (Ã (Fin.last k))).card : ℝ)) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
          ((N : ℝ) / ((twoMulFinset (Ã (Fin.last k))).card : ℝ)) :=
          mul_le_mul h1 h2 zero_le_one (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hprod
  rwa [Real.sqrt_one] at hsqrt

/-- **`σ ≲ √((N/|X_last|)(N/|2Ã_last|))` form:** the singleton ℓ¹ tail is
at most `β̃` times that square root.  Combined with
`one_le_sqrt_density_factor180`, this Parseval bound has relative factor
`≥ 1` always, so it cannot yield `σ ≤ 1/(4k)` for `k ≥ 1`. -/
theorem singleTail180_le_betaTilde_mul_sqrt180 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)}
    (hlast : (X (Fin.last k)).Nonempty) (hlastA : (Ã (Fin.last k)).Nonempty) :
    singleTail180 X Ã ≤ betaTilde139 Ã (Fin.last k) * Real.sqrt
      (((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
        ((N : ℝ) / ((twoMulFinset (Ã (Fin.last k))).card : ℝ))) := by
  classical
  set B := twoMulFinset (Ã (Fin.last k)) with hBdef
  have hBne : B.Nonempty := by
    obtain ⟨z, hz⟩ := hlastA
    exact ⟨z + z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hBcardposR : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hXcardposR : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hlast
  have hβpos : (0 : ℝ) < betaTilde139 Ã (Fin.last k) := by
    unfold betaTilde139
    exact div_pos hBcardposR hNposR
  have hβeq : betaTilde139 Ã (Fin.last k) = (B.card : ℝ) / (N : ℝ) := rfl
  have hRhsnn : (0 : ℝ) ≤ betaTilde139 Ã (Fin.last k) * Real.sqrt
      (((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
        ((N : ℝ) / (B.card : ℝ))) :=
    mul_nonneg hβpos.le (Real.sqrt_nonneg _)
  have hsq : (betaTilde139 Ã (Fin.last k) * Real.sqrt
      (((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
        ((N : ℝ) / (B.card : ℝ)))) ^ 2 =
      betaTilde139 Ã (Fin.last k) * ((N : ℝ) / ((X (Fin.last k)).card : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hβeq]
    field_simp
  have hle := abs_le_of_sq_le_sq
    (a := singleTail180 X Ã)
    (b := betaTilde139 Ã (Fin.last k) * Real.sqrt
      (((N : ℝ) / ((X (Fin.last k)).card : ℝ)) *
        ((N : ℝ) / (B.card : ℝ))))
    (by rw [hsq]; exact singleTail180_sq_le180 hlast) hRhsnn
  exact le_trans (le_abs_self _) hle

/-! ## §2. Counterexample: `KHyp176` is false for every `N ≥ 2` -/

/-- Counterexample blocks over `ZMod N`: `X₀ = {0,1}`, `X₁ = {0}`. -/
def X180gen {N : ℕ} : Fin 2 → Finset (ZMod N) := ![{0, 1}, {0}]

/-- Counterexample targets: `Ã₀ = Ã₁ = {0}`, so `2Ã₁ = {0}`. -/
def A180gen {N : ℕ} : Fin 2 → Finset (ZMod N) := fun _ => {0}

/-- The bad (but good, in the `prodGoodTuples` sense) past `past ≡ 1`. -/
def past180gen {N : ℕ} : Fin 1 → ZMod N := fun _ => 1

theorem twoMul180gen {N : ℕ} (j : Fin 2) :
    twoMulFinset (A180gen (N := N) j) = {0} := by
  simp [A180gen, twoMulFinset]

theorem pairDensity180gen {N : ℕ} (hN : 2 ≤ N) :
    pairDensity (X180gen (N := N)) (A180gen (N := N)) 0 1 = 1 / 2 := by
  have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero_zmod172 hN
  have hfilt :
      ((((X180gen (N := N)) 0 ×ˢ (X180gen (N := N)) 1).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset ((A180gen (N := N)) 1))).card = 1) := by
    have heq : (((X180gen (N := N)) 0 ×ˢ (X180gen (N := N)) 1).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset ((A180gen (N := N)) 1))) = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Prod.mk.injEq]
      rw [twoMul180gen]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        have ha0 : a = 0 := by
          have ha' : a ∈ ({0, 1} : Finset (ZMod N)) := by
            simpa [X180gen] using ha
          rcases Finset.mem_insert.mp ha' with h | h
          · exact h
          · have h1 : a = 1 := Finset.mem_singleton.mp h
            subst h1
            rw [show b = 0 from Finset.mem_singleton.mp
              (by simpa [X180gen] using hb)] at hab
            simp at hab
            exact absurd hab h10
        have hb0 : b = 0 := by simpa [X180gen] using hb
        exact ⟨ha0, hb0⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, by simp⟩
        · simp [X180gen]
        · simp [X180gen]
    rw [heq]
    simp
  have hc0 : ((X180gen (N := N)) 0).card = 2 := by
    have h1 : (X180gen (N := N)) 0 = {0, 1} := by simp [X180gen]
    rw [h1]
    exact Finset.card_pair (fun h => h10 h.symm)
  have hc1 : ((X180gen (N := N)) 1).card = 1 := by
    have h1 : (X180gen (N := N)) 1 = {0} := by simp [X180gen]
    rw [h1]
    simp
  unfold pairDensity
  rw [hfilt, hc0, hc1]
  norm_num

theorem past180gen_good {N : ℕ} :
    (past180gen (N := N)) ∈ prodGoodTuples ((X180gen (N := N)) ∘ Fin.castSucc)
      ((A180gen (N := N)) ∘ Fin.castSucc) := by
  apply mem_prodGoodTuples.mpr
  constructor
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [past180gen, X180gen]
  · intro i j hij
    have hijeq : i = j := Subsingleton.elim i j
    subst hijeq
    exact absurd hij (lt_irrefl _)

theorem betaS180gen_univ {N : ℕ} (hN : 2 ≤ N) :
    betaS176 (X180gen (N := N)) (A180gen (N := N)) past180gen Finset.univ = 0 := by
  have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero_zmod172 hN
  have hlastX : (X180gen (N := N)) (Fin.last 1) = {0} := by simp [X180gen]
  have hfilt : ((X180gen (N := N)) (Fin.last 1)).filter
      (fun x => ∀ j ∈ Finset.univ,
        past180gen j + x ∈ twoMulFinset ((A180gen (N := N)) (Fin.last 1))) =
      ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx0 : x = 0 := by
      rw [hlastX] at hx
      exact Finset.mem_singleton.mp hx.1
    have hmem := hx.2 0 (Finset.mem_univ 0)
    rw [twoMul180gen, hx0] at hmem
    simp only [past180gen] at hmem
    rw [add_zero] at hmem
    exact h10 (Finset.mem_singleton.mp hmem)
  unfold betaS176
  rw [hfilt]
  simp

theorem X180gen_last_nonempty {N : ℕ} :
    ((X180gen (N := N)) (Fin.last 1)).Nonempty := by
  rw [show (X180gen (N := N)) (Fin.last 1) = {0} by simp [X180gen]]
  exact Finset.singleton_nonempty 0

/-- **Obstruction: `KHyp176 N` is false for every `N ≥ 2`.**  At `k = 1`
with the blocks above, `β₀₁ = pairDensity … 0 1 = 1/2` while
`β_univ(past) = 0` for the good past `past ≡ 1`; the relative error is
`1`, so no `σ ≤ 1/(4·1) = 1/4` can satisfy `KHyp176`.  In this family
`|X_last|/N = |2Ã_last|/N = 1/N` (both density floors fail), and the
Parseval factor `√((N/|X_last|)(N/|2Ã_last|)) = N` is large. -/
theorem not_kHyp176_180 {N : ℕ} (hN : 2 ≤ N) : ¬ KHyp176 N := by
  intro hK
  obtain ⟨σ, _hσ0, hσle, hσ⟩ := hK 1 (X180gen (N := N)) (A180gen (N := N))
    (past180gen (N := N)) (past180gen_good (N := N)) X180gen_last_nonempty
  have huniv := hσ Finset.univ
  rw [betaS180gen_univ hN, Fin.prod_univ_one] at huniv
  have hpd : pairDensity (X180gen (N := N)) (A180gen (N := N))
      (Fin.castSucc (0 : Fin 1)) (Fin.last 1) = 1 / 2 :=
    pairDensity180gen hN
  rw [hpd] at huniv
  have hσ14 : σ ≤ 1 / 4 := by
    have h := hσle
    norm_num at h ⊢
    linarith
  have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [habs] at huniv
  linarith

/-- Densities in the counterexample family: both floors are `1/N`. -/
theorem counterexample_densities180 {N : ℕ} (hN : 2 ≤ N) :
    (((X180gen (N := N)) (Fin.last 1)).card : ℝ) / (N : ℝ) = 1 / (N : ℝ) ∧
    (((twoMulFinset ((A180gen (N := N)) (Fin.last 1))).card : ℝ) / (N : ℝ)) =
      1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hc1 : ((X180gen (N := N)) (Fin.last 1)).card = 1 := by
    rw [show (X180gen (N := N)) (Fin.last 1) = {0} by simp [X180gen]]
    simp
  have hc2 : (twoMulFinset ((A180gen (N := N)) (Fin.last 1))).card = 1 := by
    rw [twoMul180gen]
    simp
  rw [hc1, hc2]
  norm_num

/-! ## §3. The weaker univ-only sufficient form -/

/-- **Weaker sufficient form at `S = univ`** (strictly weaker than
`KHyp176`, which quantifies over all `S` with relative error
`σ ≤ 1/(4k)`): for every good past,
`β_univ(past) ≥ (3/4) ∏_{j} β_{jk}`.  Only this form is consumed by
`PerIndexCond171` / `graph_count171`. -/
def UnivLower180 (N : ℕ) : Prop :=
  ∀ (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N),
    past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) →
    (X (Fin.last k)).Nonempty →
    (3 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) ≤
      betaS176 X Ã past Finset.univ

/-- `UnivLower180` implies the unfolded body of `PerIndexCond171`. -/
theorem perIndexCond171_of_univLower180 {N : ℕ} (hU : UnivLower180 N) :
    PerIndexCond171 N := by
  intro k X Ã past hpast
  by_cases hX0 : (X (Fin.last k)).card = 0
  · have hLHS : (1 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
          ((X (Fin.last k)).card : ℝ) = 0 := by
      simp [hX0]
    rw [hLHS]
    exact Nat.cast_nonneg _
  · have hXne : (X (Fin.last k)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hX0)
    have hU' := hU k X Ã past hpast hXne
    have hprodnn : (0 : ℝ) ≤ ∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k) :=
      Finset.prod_nonneg fun j _ => pairDensity_nonneg X Ã _ _
    have hfilter_eq : (X (Fin.last k)).filter
          (fun x => ∀ j ∈ Finset.univ,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))
        = (X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k))) := by
      apply Finset.filter_congr
      intro x _
      simp
    have hcount_eq : betaS176 X Ã past Finset.univ *
          ((X (Fin.last k)).card : ℝ)
        = (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k,
              past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
      unfold betaS176
      rw [hfilter_eq]
      exact div_mul_cancel₀ _ (by exact_mod_cast hX0)
    calc (1 / 4 : ℝ) * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ)
        ≤ (3 / 4 : ℝ) * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ hprodnn
          norm_num
      _ ≤ betaS176 X Ã past Finset.univ *
            ((X (Fin.last k)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hU' (Nat.cast_nonneg _)
      _ = (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k,
              past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) :=
          hcount_eq

/-- Gram bound from the univ-only lower bound (via in-tree
`graph_count171`, packaged as `gram_of_perIndexCond171`). -/
theorem gram_of_univLower180 {N : ℕ} [NeZero N] (hU : UnivLower180 N)
    {k : ℕ} (hk : 1 ≤ k) (X Ã : Fin k → Finset (ZMod N))
    (hÃ2 : ∀ j, 2 ≤ (Ã j).card) :
    GramProductBound X Ã (pairDensity X Ã) :=
  gram_of_perIndexCond171 (perIndexCond171_of_univLower180 hU) hk X Ã hÃ2

/-- `KHyp176` implies `UnivLower180` (only `S = univ` is used). -/
theorem univLower180_of_kHyp176 {N : ℕ} (hK : KHyp176 N) : UnivLower180 N := by
  intro k X Ã past hpast hXne
  obtain ⟨σ, hσ0, hσle, hσ⟩ := hK k X Ã past hpast hXne
  have huniv := hσ Finset.univ
  have hprodnn : (0 : ℝ) ≤ ∏ j ∈ Finset.univ,
      pairDensity X Ã (Fin.castSucc j) (Fin.last k) :=
    Finset.prod_nonneg fun j _ => pairDensity_nonneg X Ã _ _
  have hβ_ge : (1 - σ) * (∏ j ∈ Finset.univ,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k))
      ≤ betaS176 X Ã past Finset.univ := by
    have habs := (abs_le.mp huniv).1
    linarith
  have hσ14 : σ ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp only [Nat.cast_zero, mul_zero, div_zero] at hσle
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hle : (1 : ℝ) / (4 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  calc (3 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k))
      = (3 / 4 : ℝ) * (∏ j ∈ Finset.univ,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) := rfl
    _ ≤ (1 - σ) * (∏ j ∈ Finset.univ,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) :=
        mul_le_mul_of_nonneg_right (by linarith) hprodnn
    _ ≤ betaS176 X Ã past Finset.univ := hβ_ge

/-! ## §3b. The averaged replacement (what `graph_count171` actually consumes)

Reading `graph_count_aux171` (MidpointCount.lean:30280) verbatim: in the
succ step the pointwise hypothesis is used only at line 30322
(`hσ171 (m+1) X Ã past hpast`) to get `hinner`, and `hinner` is used only
through `Finset.sum_le_sum hinner` to prove the *summed* inequality
`hsum` (lines 30336–30364): the constant
`(1/4)·(∏β)·|X_last|` times the number of good pasts is `≤` the sum over
good pasts of the fiber sizes, which by `prodGoodTuples_succ171` equals
`|prodGoodTuples X Ã|`.  No other use of pointwise-in-past is made.  Hence
the averaged form below suffices verbatim for the whole induction. -/

/-- **Averaged per-index hypothesis** `AvgPerIndex180`: the summed form of
`PerIndexCond171` over good pasts with the counting measure on
`prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)` — exactly the
inequality `hsum` in `graph_count_aux171`. -/
def AvgPerIndex180 (N : ℕ) : Prop :=
  ∀ (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)),
    (1 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((X (Fin.last k)).card : ℝ) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) ≤
      ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ)

/-- Pointwise `PerIndexCond171` implies the averaged form (sum the
pointwise inequality over good pasts).  The converse is false in general
(§2 / §2b counterexample). -/
theorem avgPerIndex180_of_perIndexCond171 {N : ℕ}
    (h : PerIndexCond171 N) : AvgPerIndex180 N := by
  intro k X Ã
  have hconst : (∑ _past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        (1 / 4 : ℝ) * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ)) =
      (1 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
          ((X (Fin.last k)).card : ℝ) *
          ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  calc (1 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
          ((X (Fin.last k)).card : ℝ) *
          ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)
      = ∑ _past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (1 / 4 : ℝ) * (∏ j : Fin k,
              pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
              ((X (Fin.last k)).card : ℝ) := hconst.symm
    _ ≤ ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k,
              past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) :=
        Finset.sum_le_sum (fun past hpast => h k X Ã past hpast)

/-- Averaged `β`-form of the step inequality (for `X_last` nonempty):
`(1/4)(∏β)·(#good pasts) ≤ ∑_{good past} β_univ(past)`.  This is the
`AvgPerIndex180` inequality divided by `|X_last|`, using
`betaS176 … univ · |X_last| =` fiber card. -/
theorem avgBeta180_of_avgPerIndex180 {N k : ℕ}
    (hAvg : AvgPerIndex180 N) (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hlast : (X (Fin.last k)).Nonempty) :
    (1 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) ≤
      ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        betaS176 X Ã past Finset.univ := by
  have hcardpos : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hlast
  have hfiber : ∀ past : Fin k → ZMod N,
      betaS176 X Ã past Finset.univ * ((X (Fin.last k)).card : ℝ) =
        (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
    intro past
    unfold betaS176
    have hfilter_eq : (X (Fin.last k)).filter
          (fun x => ∀ j ∈ Finset.univ,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))
        = (X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k))) := by
      apply Finset.filter_congr
      intro x _
      simp
    rw [hfilter_eq]
    exact div_mul_cancel₀ _ hcardpos.ne'
  have hsumfib : (∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ)) =
      (∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
        betaS176 X Ã past Finset.univ) * ((X (Fin.last k)).card : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro past _
    rw [hfiber past]
  have hstep := hAvg k X Ã
  rw [hsumfib] at hstep
  have heq : (1 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((X (Fin.last k)).card : ℝ) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) =
      ((1 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)) *
        ((X (Fin.last k)).card : ℝ) := by ring
  rw [heq] at hstep
  exact le_of_mul_le_mul_right hstep hcardpos

/-- **Graph count from the averaged hypothesis** (adaptation of in-tree
`graph_count_aux171`; the only change is that `hsum` is now the averaged
hypothesis itself instead of a sum of pointwise bounds). -/
theorem graph_count_aux180 {N : ℕ} [NeZero N] (hAvg : AvgPerIndex180 N) :
    ∀ (m : ℕ) (X Ã : Fin (m + 1) → Finset (ZMod N)),
      (∏ p : CollisionPair (m + 1), pairDensity X Ã p.i p.j) *
          (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ m ≤
        ((prodGoodTuples X Ã).card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro X Ã
    have hEmpty : IsEmpty (CollisionPair 1) :=
      ⟨fun p => absurd p.hij (by
        rw [Subsingleton.elim p.i p.j]
        exact lt_irrefl _)⟩
    have hprodColl : (∏ p : CollisionPair 1, pairDensity X Ã p.i p.j) = 1 :=
      Fintype.prod_empty _
    have hgood : prodGoodTuples X Ã = Fintype.piFinset X := by
      ext x
      simp only [prodGoodTuples, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h, -⟩
        exact h
      · intro h
        refine ⟨h, fun i j hij => ?_⟩
        exfalso
        have hijeq : i = j :=
          Fin.ext (by have hi := i.is_lt; have hj := j.is_lt; omega)
        rw [hijeq] at hij
        exact lt_irrefl _ hij
    have hcard : ((prodGoodTuples X Ã).card : ℝ) = ((X 0).card : ℝ) := by
      rw [hgood, Fintype.card_piFinset, Fin.prod_univ_one]
    rw [hprodColl, Fin.prod_univ_one, hcard]
    simp
  | succ m ih =>
    intro X Ã
    have hdecompR : ((prodGoodTuples X Ã).card : ℝ) =
        ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (((X (Fin.last (m + 1))).filter
            (fun x => ∀ j : Fin (m + 1),
              past j + x ∈ twoMulFinset (Ã (Fin.last (m + 1))))).card : ℝ) := by
      rw [prodGoodTuples_succ171 X Ã]
      exact Nat.cast_sum _ _
    have hsum : (1 / 4 : ℝ) * (∏ j : Fin (m + 1),
            pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
            ((X (Fin.last (m + 1))).card : ℝ) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) ≤
          ((prodGoodTuples X Ã).card : ℝ) := by
      rw [hdecompR]
      exact hAvg (m + 1) X Ã
    have hCnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (∏ j : Fin (m + 1),
          pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
          ((X (Fin.last (m + 1))).card : ℝ) := by
      apply mul_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg (by norm_num)
      exact Finset.prod_nonneg fun j _ => pairDensity_nonneg X Ã _ _
    have ih' : (∏ p : CollisionPair (m + 1),
            pairDensity X Ã (Fin.castSucc p.i) (Fin.castSucc p.j)) *
          (∏ i : Fin (m + 1), ((X (Fin.castSucc i)).card : ℝ)) / (4 : ℝ) ^ m ≤
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) :=
      ih (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)
    have halg : (∏ p : CollisionPair (m + 1 + 1), pairDensity X Ã p.i p.j) *
            (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (m + 1) =
        ((1 / 4 : ℝ) * (∏ j : Fin (m + 1),
            pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
            ((X (Fin.last (m + 1))).card : ℝ)) *
          ((∏ p : CollisionPair (m + 1),
              pairDensity X Ã (Fin.castSucc p.i) (Fin.castSucc p.j)) *
            (∏ i : Fin (m + 1), ((X (Fin.castSucc i)).card : ℝ)) / (4 : ℝ) ^ m) := by
      rw [prod_identity171 (pairDensity X Ã),
        Fin.prod_univ_castSucc (fun i : Fin (m + 1 + 1) => ((X i).card : ℝ))]
      field_simp
      ring
    calc (∏ p : CollisionPair (m + 1 + 1), pairDensity X Ã p.i p.j) *
            (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (m + 1)
        = ((1 / 4 : ℝ) * (∏ j : Fin (m + 1),
              pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
              ((X (Fin.last (m + 1))).card : ℝ)) *
            ((∏ p : CollisionPair (m + 1),
                pairDensity X Ã (Fin.castSucc p.i) (Fin.castSucc p.j)) *
              (∏ i : Fin (m + 1), ((X (Fin.castSucc i)).card : ℝ)) / (4 : ℝ) ^ m) :=
          halg
      _ ≤ ((1 / 4 : ℝ) * (∏ j : Fin (m + 1),
              pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
              ((X (Fin.last (m + 1))).card : ℝ)) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) :=
          mul_le_mul_of_nonneg_left ih' hCnn
      _ = (1 / 4 : ℝ) * (∏ j : Fin (m + 1),
              pairDensity X Ã (Fin.castSucc j) (Fin.last (m + 1))) *
              ((X (Fin.last (m + 1))).card : ℝ) *
              ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) := by
            ring
      _ ≤ ((prodGoodTuples X Ã).card : ℝ) := hsum

/-- Graph-count conclusion from `AvgPerIndex180` (`k ≥ 1` form). -/
theorem graph_count180 {N : ℕ} [NeZero N] (hAvg : AvgPerIndex180 N) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (X Ã : Fin k → Finset (ZMod N)),
      (∏ p : CollisionPair k, pairDensity X Ã p.i p.j) *
          (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (k - 1) ≤
        ((prodGoodTuples X Ã).card : ℝ) := by
  intro k hk X Ã
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using graph_count_aux180 hAvg m X Ã

/-- **Gram bound from the averaged hypothesis.**  This is exactly the
conclusion `PerIndexCond171` feeds into `gram_of_perIndexCond171`, now
from the strictly weaker averaged input. -/
theorem gram_of_avgPerIndex180 {N : ℕ} [NeZero N] (hAvg : AvgPerIndex180 N)
    {k : ℕ} (hk : 1 ≤ k) (X Ã : Fin k → Finset (ZMod N))
    (_hÃ2 : ∀ j, 2 ≤ (Ã j).card) :
    GramProductBound X Ã (pairDensity X Ã) :=
  graph_count180 hAvg k hk X Ã

/-! ## §2b. The `ZMod 3` counterexample, by `decide`, and the averaged bound there

`N = 3`, `k = 1`, `X₀ = {0,1}`, `X₁ = {0}`, `Ã ≡ {0}`, past `= ![1]`.
The past is good (`by decide`), `β₀₁ = 1/2`, but the conditioned density
at this past is `0` (relative error `1 > 1/4`): the pointwise
`UnivLower180`/`KHyp176` fails.  The *averaged* inequality, however,
holds: the two good pasts contribute fibers `1` and `0`, sum `1 ≥ 1/4`. -/

/-- `ZMod 3` counterexample blocks: `X₀ = {0,1}`, `X₁ = {0}`. -/
def X180z3 : Fin 2 → Finset (ZMod 3) := ![{0, 1}, {0}]

/-- `ZMod 3` counterexample targets: `Ã ≡ {0}`. -/
def A180z3 : Fin 2 → Finset (ZMod 3) := fun _ => {0}

theorem past180z3_good :
    (![1] : Fin 1 → ZMod 3) ∈ prodGoodTuples (X180z3 ∘ Fin.castSucc)
      (A180z3 ∘ Fin.castSucc) := by decide

theorem pairDensity180z3 : pairDensity X180z3 A180z3 0 1 = 1 / 2 := by
  have hfilt :
      (((X180z3 0 ×ˢ X180z3 1).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A180z3 1))).card = 1) := by decide
  have hc0 : (X180z3 0).card = 2 := by decide
  have hc1 : (X180z3 1).card = 1 := by decide
  unfold pairDensity
  rw [hfilt, hc0, hc1]
  norm_num

theorem betaS180z3_univ :
    betaS176 X180z3 A180z3 ![1] Finset.univ = 0 := by
  have hfilt : ((X180z3 (Fin.last 1)).filter
      (fun x => ∀ j ∈ Finset.univ,
        (![1] : Fin 1 → ZMod 3) j + x ∈ twoMulFinset (A180z3 (Fin.last 1)))).card = 0 := by
    decide
  unfold betaS176
  rw [hfilt]
  simp

/-- Pointwise univ lower bound fails at the `ZMod 3` past. -/
theorem not_pointwise_z3 :
    ¬ (3 / 4 : ℝ) * (∏ j : Fin 1,
        pairDensity X180z3 A180z3 (Fin.castSucc j) (Fin.last 1)) ≤
      betaS176 X180z3 A180z3 ![1] Finset.univ := by
  have hpd : pairDensity X180z3 A180z3 (Fin.castSucc (0 : Fin 1)) (Fin.last 1) =
      1 / 2 := pairDensity180z3
  rw [betaS180z3_univ, Fin.prod_univ_one, hpd]
  norm_num

/-- The averaged step inequality **holds** at the same family:
the fiber sum over the two good pasts is `1`, and the averaged RHS is
`(1/4)·(1/2)·1·2 = 1/4`. -/
theorem avgPerIndex180_at_z3 :
    (1 / 4 : ℝ) * (∏ j : Fin 1,
        pairDensity X180z3 A180z3 (Fin.castSucc j) (Fin.last 1)) *
        ((X180z3 (Fin.last 1)).card : ℝ) *
        ((prodGoodTuples (X180z3 ∘ Fin.castSucc)
          (A180z3 ∘ Fin.castSucc)).card : ℝ) ≤
      ∑ past ∈ prodGoodTuples (X180z3 ∘ Fin.castSucc) (A180z3 ∘ Fin.castSucc),
        (((X180z3 (Fin.last 1)).filter
          (fun x => ∀ j : Fin 1,
            past j + x ∈ twoMulFinset (A180z3 (Fin.last 1)))).card : ℝ) := by
  have hgood : (prodGoodTuples (X180z3 ∘ Fin.castSucc)
      (A180z3 ∘ Fin.castSucc)).card = 2 := by decide
  have hfibnat : (∑ past ∈ prodGoodTuples (X180z3 ∘ Fin.castSucc)
        (A180z3 ∘ Fin.castSucc),
        ((X180z3 (Fin.last 1)).filter
          (fun x => ∀ j : Fin 1,
            past j + x ∈ twoMulFinset (A180z3 (Fin.last 1)))).card) = 1 := by
    decide
  have hfib : (∑ past ∈ prodGoodTuples (X180z3 ∘ Fin.castSucc)
        (A180z3 ∘ Fin.castSucc),
        (((X180z3 (Fin.last 1)).filter
          (fun x => ∀ j : Fin 1,
            past j + x ∈ twoMulFinset (A180z3 (Fin.last 1)))).card : ℝ)) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hfibnat
    push_cast at h
    exact h
  have hcard1 : ((X180z3 (Fin.last 1)).card : ℝ) = 1 := by
    have h : (X180z3 (Fin.last 1)).card = 1 := by decide
    rw [h]
    norm_num
  have hpd : pairDensity X180z3 A180z3 (Fin.castSucc (0 : Fin 1)) (Fin.last 1) =
      1 / 2 := pairDensity180z3
  rw [Fin.prod_univ_one, hpd, hcard1, hgood, hfib]
  norm_num

/-! ## §4. Unconditional Fourier expansions for the last block -/

/-- **Singleton Fourier bound:** `|β_j - β̃_last| ≤ singleTail180`, where
`β_j = pairDensity X Ã (castSucc j) (last k)` and
`β̃_last = betaTilde139 Ã (last k) = |2Ã_last|/N`.  This is the
`ψ`-expansion of `pairDensity` (the `k=1` star case of the
`gram163_eq`/`term151` expansion), split at `ψ=0`, with
`‖μ̂_{X_j}(ψ)‖ ≤ 1` absorbed into the tail. -/
theorem abs_pairDensity_sub_betaTilde_le_singleTail180 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} {j : Fin k}
    (hj : (X (Fin.castSucc j)).Nonempty) (hlast : (X (Fin.last k)).Nonempty) :
    |pairDensity X Ã (Fin.castSucc j) (Fin.last k) -
        betaTilde139 Ã (Fin.last k)| ≤ singleTail180 X Ã := by
  classical
  set B := twoMulFinset (Ã (Fin.last k)) with hBdef
  have hsumind : (∑ u ∈ X (Fin.castSucc j), ∑ x ∈ X (Fin.last k),
        ind139 B (u + x)) =
      ((((X (Fin.castSucc j) ×ˢ X (Fin.last k)).filter
        (fun p => p.1 + p.2 ∈ B)).card : ℕ) : ℂ) := by
    have hprod : (∑ u ∈ X (Fin.castSucc j), ∑ x ∈ X (Fin.last k),
          ind139 B (u + x)) =
        ∑ p ∈ X (Fin.castSucc j) ×ˢ X (Fin.last k), ind139 B (p.1 + p.2) :=
      (Finset.sum_product _ _ (fun p => ind139 B (p.1 + p.2))).symm
    rw [hprod, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro p _
    unfold ind139
    by_cases hp : p.1 + p.2 ∈ B <;> simp [hp]
  have hexpterm : ∀ u x : ZMod N, ind139 B (u + x) =
      ∑ ψ : AddChar (ZMod N) ℂ,
        fourierCoeff (ind139 B) ψ * ψ u * ψ x := by
    intro u x
    rw [fourier_inversion (ind139 B) (u + x)]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [AddChar.map_add_eq_mul ψ u x]
    ring
  have htriple : (∑ u ∈ X (Fin.castSucc j), ∑ x ∈ X (Fin.last k),
        ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind139 B) ψ * ψ u * ψ x) =
      ∑ ψ : AddChar (ZMod N) ℂ, fourierCoeff (ind139 B) ψ *
        (∑ u ∈ X (Fin.castSucc j), ψ u) * (∑ x ∈ X (Fin.last k), ψ x) := by
    calc (∑ u ∈ X (Fin.castSucc j), ∑ x ∈ X (Fin.last k),
          ∑ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (ind139 B) ψ * ψ u * ψ x)
        = ∑ u ∈ X (Fin.castSucc j), ∑ ψ : AddChar (ZMod N) ℂ,
            ∑ x ∈ X (Fin.last k),
              fourierCoeff (ind139 B) ψ * ψ u * ψ x :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ ψ : AddChar (ZMod N) ℂ, ∑ u ∈ X (Fin.castSucc j),
            ∑ x ∈ X (Fin.last k),
              fourierCoeff (ind139 B) ψ * ψ u * ψ x :=
          Finset.sum_comm
      _ = ∑ ψ : AddChar (ZMod N) ℂ, fourierCoeff (ind139 B) ψ *
            (∑ u ∈ X (Fin.castSucc j), ψ u) *
            (∑ x ∈ X (Fin.last k), ψ x) := by
          apply Finset.sum_congr rfl
          intro ψ _
          calc (∑ u ∈ X (Fin.castSucc j), ∑ x ∈ X (Fin.last k),
                fourierCoeff (ind139 B) ψ * ψ u * ψ x)
              = (∑ u ∈ X (Fin.castSucc j),
                  fourierCoeff (ind139 B) ψ * ψ u) *
                (∑ x ∈ X (Fin.last k), ψ x) :=
                (Finset.sum_mul_sum _ _ _ _).symm
            _ = fourierCoeff (ind139 B) ψ *
                  (∑ u ∈ X (Fin.castSucc j), ψ u) *
                  (∑ x ∈ X (Fin.last k), ψ x) := by
                rw [← Finset.mul_sum]
  have hexpand : ((pairDensity X Ã (Fin.castSucc j) (Fin.last k) : ℝ) : ℂ) =
      ∑ ψ : AddChar (ZMod N) ℂ, fourierCoeff (ind139 B) ψ *
        blockFourier139 X (Fin.castSucc j) ψ *
        blockFourier139 X (Fin.last k) ψ := by
    have hpdcast : ((pairDensity X Ã (Fin.castSucc j) (Fin.last k) : ℝ) : ℂ) =
        ((((X (Fin.castSucc j) ×ˢ X (Fin.last k)).filter
          (fun p => p.1 + p.2 ∈ B)).card : ℂ)) /
          (((X (Fin.castSucc j)).card : ℂ) * ((X (Fin.last k)).card : ℂ)) := by
      unfold pairDensity
      rw [← hBdef]
      push_cast
      ring
    rw [hpdcast, ← hsumind]
    simp_rw [hexpterm]
    rw [htriple, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ψ _
    unfold blockFourier139
    rw [mul_inv]
    ring
  have h0 : fourierCoeff (ind139 B) 0 *
        blockFourier139 X (Fin.castSucc j) 0 *
        blockFourier139 X (Fin.last k) 0 =
      ((betaTilde139 Ã (Fin.last k) : ℝ) : ℂ) := by
    have hβcast : ((betaTilde139 Ã (Fin.last k) : ℝ) : ℂ) =
        (((B.card : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      rw [hBdef]
      rfl
    rw [hβcast, blockFourier139_zero_char hj, blockFourier139_zero_char hlast,
      fourierCoeff_ind139_zero151]
    simp
  have hdiffC : (((pairDensity X Ã (Fin.castSucc j) (Fin.last k) -
        betaTilde139 Ã (Fin.last k)) : ℝ) : ℂ) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        fourierCoeff (ind139 B) ψ *
          blockFourier139 X (Fin.castSucc j) ψ *
          blockFourier139 X (Fin.last k) ψ := by
    rw [Complex.ofReal_sub, hexpand]
    have herase := Finset.add_sum_erase Finset.univ
      (fun ψ : AddChar (ZMod N) ℂ => fourierCoeff (ind139 B) ψ *
        blockFourier139 X (Fin.castSucc j) ψ *
        blockFourier139 X (Fin.last k) ψ)
      (Finset.mem_univ (0 : AddChar (ZMod N) ℂ))
    have hfiltereq : Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) =
        Finset.univ.erase (0 : AddChar (ZMod N) ℂ) := by
      ext ψ
      simp
    rw [hfiltereq, ← h0, ← herase]
    exact add_sub_cancel_left _ _
  calc |pairDensity X Ã (Fin.castSucc j) (Fin.last k) -
          betaTilde139 Ã (Fin.last k)|
      = ‖(((pairDensity X Ã (Fin.castSucc j) (Fin.last k) -
          betaTilde139 Ã (Fin.last k)) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind139 B) ψ *
            blockFourier139 X (Fin.castSucc j) ψ *
            blockFourier139 X (Fin.last k) ψ‖ := by
        rw [hdiffC]
        exact norm_sum_le _ _
    _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind139 B) ψ‖ *
            ‖blockFourier139 X (Fin.last k) ψ‖ := by
        apply Finset.sum_le_sum
        intro ψ _
        have hbfj := norm_blockFourier139_le_one180 hj ψ
        rw [norm_mul, norm_mul]
        calc ‖fourierCoeff (ind139 B) ψ‖ *
              ‖blockFourier139 X (Fin.castSucc j) ψ‖ *
              ‖blockFourier139 X (Fin.last k) ψ‖
            = ‖fourierCoeff (ind139 B) ψ‖ *
              (‖blockFourier139 X (Fin.castSucc j) ψ‖ *
                ‖blockFourier139 X (Fin.last k) ψ‖) := by ring
          _ ≤ ‖fourierCoeff (ind139 B) ψ‖ *
                (1 * ‖blockFourier139 X (Fin.last k) ψ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbfj (norm_nonneg _))
                (norm_nonneg _)
          _ = ‖fourierCoeff (ind139 B) ψ‖ *
                ‖blockFourier139 X (Fin.last k) ψ‖ := by ring
    _ = singleTail180 X Ã := rfl

/-- **Joint Fourier bound:** for every `S` and every past,
`|β_S(past) - β̃_last^{|S|}| ≤ jointTail180 S`, where
`β̃_last = |2Ã_last|/N`.  This is the expansion of
`∏_{j∈S} 1_{2Ã_last}(past_j + x)` over character assignments
`φ : ↥S → dual` (the star analogue of `gram163_eq`/`term151`), split at
the zero assignment; past phases have modulus `1`. -/
theorem abs_betaS_sub_pow_le_jointTail180 {N k : ℕ} [NeZero N]
    {X Ã : Fin (k + 1) → Finset (ZMod N)} {past : Fin k → ZMod N}
    (hlast : (X (Fin.last k)).Nonempty) (S : Finset (Fin k)) :
    |betaS176 X Ã past S -
        (betaTilde139 Ã (Fin.last k)) ^ S.card| ≤ jointTail180 X Ã S := by
  classical
  set B := twoMulFinset (Ã (Fin.last k)) with hBdef
  have hcardposR : (0 : ℝ) < ((X (Fin.last k)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hlast
  have hcardneC : (((X (Fin.last k)).card : ℂ)) ≠ 0 := by
    exact_mod_cast hcardposR.ne'
  have hprodind : ∀ x : ZMod N, ∏ j ∈ S, ind139 B (past j + x) =
      if ∀ j ∈ S, past j + x ∈ B then (1 : ℂ) else 0 := by
    intro x
    by_cases hall : ∀ j ∈ S, past j + x ∈ B
    · rw [ite_eq_left hall]
      apply Finset.prod_eq_one
      intro j hj
      unfold ind139
      rw [ite_eq_left (hall j hj)]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j, hjS, hjB⟩ := hall
      apply Finset.prod_eq_zero hjS
      unfold ind139
      rw [ite_eq_right hjB]
  have hsumind : (∑ x ∈ X (Fin.last k), ∏ j ∈ S, ind139 B (past j + x)) =
      ((((X (Fin.last k)).filter
        (fun x => ∀ j ∈ S, past j + x ∈ B)).card : ℕ) : ℂ) := by
    calc (∑ x ∈ X (Fin.last k), ∏ j ∈ S, ind139 B (past j + x))
        = ∑ x ∈ X (Fin.last k),
            (if ∀ j ∈ S, past j + x ∈ B then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl (fun x _ => hprodind x)
      _ = ((((X (Fin.last k)).filter
            (fun x => ∀ j ∈ S, past j + x ∈ B)).card : ℕ) : ℂ) :=
          Finset.sum_boole _ _
  have hexpprod : ∀ x : ZMod N, ∏ j ∈ S, ind139 B (past j + x) =
      ∑ φ : ↥S → AddChar (ZMod N) ℂ,
        ∏ j : ↥S, fourierCoeff (ind139 B) (φ j) * (φ j) (past j.val + x) := by
    intro x
    have h1 : ∀ j ∈ S, ind139 B (past j + x) =
        ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind139 B) ψ * ψ (past j + x) :=
      fun j _ => fourier_inversion (ind139 B) (past j + x)
    rw [Finset.prod_congr rfl h1, ← Finset.prod_coe_sort, Fintype.prod_sum]
  have hsplit : ∀ (φ : ↥S → AddChar (ZMod N) ℂ) (x : ZMod N),
      (∏ j : ↥S, fourierCoeff (ind139 B) (φ j) * (φ j) (past j.val + x)) =
        (∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
          (∏ j : ↥S, (φ j) (past j.val)) * (∏ j : ↥S, (φ j) x) := by
    intro φ x
    calc (∏ j : ↥S, fourierCoeff (ind139 B) (φ j) * (φ j) (past j.val + x))
        = ∏ j : ↥S, fourierCoeff (ind139 B) (φ j) *
            ((φ j) (past j.val) * (φ j) x) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [AddChar.map_add_eq_mul]
      _ = (∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
            (∏ j : ↥S, (φ j) (past j.val)) * (∏ j : ↥S, (φ j) x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
  have hsumφ : ∀ (φ : ↥S → AddChar (ZMod N) ℂ) (x : ZMod N),
      (∏ j : ↥S, (φ j) x) = ((∑ j : ↥S, φ j) x) :=
    fun φ x => (AddChar.sum_apply Finset.univ φ x).symm
  have hbfsum : ∀ ψ : AddChar (ZMod N) ℂ,
      (∑ x ∈ X (Fin.last k), ψ x) =
        ((X (Fin.last k)).card : ℂ) * blockFourier139 X (Fin.last k) ψ := by
    intro ψ
    unfold blockFourier139
    rw [← mul_assoc, mul_inv_cancel₀ hcardneC, one_mul]
  have hexpand : ((betaS176 X Ã past S : ℝ) : ℂ) =
      ∑ φ : ↥S → AddChar (ZMod N) ℂ,
        (∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
          (∏ j : ↥S, (φ j) (past j.val)) *
          blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j) := by
    have hcast : ((betaS176 X Ã past S : ℝ) : ℂ) =
        (((X (Fin.last k)).card : ℂ))⁻¹ *
          ∑ x ∈ X (Fin.last k), ∏ j ∈ S, ind139 B (past j + x) := by
      unfold betaS176
      rw [← hBdef]
      push_cast
      rw [← hsumind, div_eq_mul_inv, mul_comm]
    rw [hcast]
    simp_rw [hexpprod, hsplit, hsumφ]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro φ _
    rw [← Finset.mul_sum, hbfsum]
    unfold blockFourier139
    field_simp
  have hβcast : ((betaTilde139 Ã (Fin.last k) : ℝ) : ℂ) =
      (((B.card : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    rw [hBdef]
    rfl
  have h0 : (∏ j : ↥S, fourierCoeff (ind139 B)
          ((0 : ↥S → AddChar (ZMod N) ℂ) j)) *
        (∏ j : ↥S, ((0 : ↥S → AddChar (ZMod N) ℂ) j) (past j.val)) *
        blockFourier139 X (Fin.last k)
          (∑ j : ↥S, (0 : ↥S → AddChar (ZMod N) ℂ) j) =
      (((betaTilde139 Ã (Fin.last k)) ^ S.card : ℝ) : ℂ) := by
    push_cast
    rw [hβcast]
    simp_rw [Pi.zero_apply, fourierCoeff_ind139_zero151]
    simp [blockFourier139_zero_char hlast, div_pow]
  have hdiffC : (((betaS176 X Ã past S -
        (betaTilde139 Ã (Fin.last k)) ^ S.card) : ℝ) : ℂ) =
      ∑ φ ∈ Finset.univ.filter (fun φ : ↥S → AddChar (ZMod N) ℂ => φ ≠ 0),
        (∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
          (∏ j : ↥S, (φ j) (past j.val)) *
          blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j) := by
    rw [Complex.ofReal_sub, hexpand]
    have herase := Finset.add_sum_erase Finset.univ
      (fun φ : ↥S → AddChar (ZMod N) ℂ =>
        (∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
          (∏ j : ↥S, (φ j) (past j.val)) *
          blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j))
      (Finset.mem_univ (0 : ↥S → AddChar (ZMod N) ℂ))
    have hfiltereq : Finset.univ.filter
        (fun φ : ↥S → AddChar (ZMod N) ℂ => φ ≠ 0) =
        Finset.univ.erase (0 : ↥S → AddChar (ZMod N) ℂ) := by
      ext φ
      simp
    rw [hfiltereq, ← h0, ← herase]
    exact add_sub_cancel_left _ _
  have hnormterm : ∀ φ : ↥S → AddChar (ZMod N) ℂ,
      ‖(∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
          (∏ j : ↥S, (φ j) (past j.val)) *
          blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j)‖ =
        (∏ j : ↥S, ‖fourierCoeff (ind139 B) (φ j)‖) *
          ‖blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j)‖ := by
    intro φ
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    simp [AddChar.norm_apply]
  calc |betaS176 X Ã past S - (betaTilde139 Ã (Fin.last k)) ^ S.card|
      = ‖(((betaS176 X Ã past S -
          (betaTilde139 Ã (Fin.last k)) ^ S.card) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ φ ∈ Finset.univ.filter (fun φ : ↥S → AddChar (ZMod N) ℂ => φ ≠ 0),
          ‖(∏ j : ↥S, fourierCoeff (ind139 B) (φ j)) *
            (∏ j : ↥S, (φ j) (past j.val)) *
            blockFourier139 X (Fin.last k) (∑ j : ↥S, φ j)‖ := by
        rw [hdiffC]
        exact norm_sum_le _ _
    _ = jointTail180 X Ã S := by
        unfold jointTail180
        apply Finset.sum_congr rfl
        intro φ _
        rw [hnormterm φ]

/-! ## §5. Restricted `KHyp176` from ℓ¹ tail floors

The pointwise statement is restored under the explicit per-tuple ℓ¹
tail floors `TailSmall180` (joint tail `≤ β̃^{|S|}/(16k)`, singleton tail
`≤ β̃/(16k²)`).  These are the floors that exclude the §2/§2b
counterexamples: there `β̃ = 1/3`, `jointTail = singleTail = 2/3`
(`singleTail180_z3` below), while the floors demand `≤ 1/48`.  Density
floors alone do not imply them: the counterexample has densities
`|X_last|/N = |2Ã_last|/N = 1/3`, and by §1 the Parseval square-root
factor is always `≥ 1`. -/

theorem one_sub_pow_ge180 (m : ℕ) {ε : ℝ} (_h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - (m : ℝ) * ε ≤ (1 - ε) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1ε : (0 : ℝ) ≤ 1 - ε := by linarith
    calc 1 - ((m + 1 : ℕ) : ℝ) * ε
        = (1 - (m : ℝ) * ε) * (1 - ε) - (m : ℝ) * ε ^ 2 := by
          push_cast
          ring
      _ ≤ (1 - (m : ℝ) * ε) * (1 - ε) := by
          have hnn : (0 : ℝ) ≤ (m : ℝ) * ε ^ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
          linarith
      _ ≤ (1 - ε) ^ m * (1 - ε) := mul_le_mul_of_nonneg_right ih h1ε
      _ = (1 - ε) ^ (m + 1) := (pow_succ _ _).symm

theorem one_add_pow_le180 (m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hm : (m : ℝ) * x ≤ 1 / 2) : (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : (m : ℝ) * x ≤ 1 / 2 := by
      have hle : (m : ℝ) * x ≤ ((m + 1 : ℕ) : ℝ) * x := by
        apply mul_le_mul_of_nonneg_right _ hx
        exact_mod_cast Nat.le_succ m
      exact le_trans hle hm
    have ih' := ih hm'
    calc (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ _ _
      _ ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
      _ = (1 + 2 * ((m + 1 : ℕ) : ℝ) * x) - (x * (1 - 2 * (m : ℝ) * x)) := by
          push_cast
          ring
      _ ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) * x :=
          sub_le_self _ (mul_nonneg hx (by linarith [hm']))

theorem prod_abs_sub_pow_le180 {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ)
    {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hclose : ∀ j ∈ S, |a j - b| ≤ ε * b) :
    |∏ j ∈ S, a j - b ^ S.card| ≤ (S.card : ℝ) * ε * ((1 + ε) * b) ^ S.card := by
  revert ha hclose
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert j s hj ih =>
    intro ha hclose
    have ha_s : ∀ i ∈ s, 0 ≤ a i :=
      fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hclose_s : ∀ i ∈ s, |a i - b| ≤ ε * b :=
      fun i hi => hclose i (Finset.mem_insert_of_mem hi)
    have ih' := ih ha_s hclose_s
    have haj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hajclose : |a j - b| ≤ ε * b := hclose j (Finset.mem_insert_self j s)
    have hajle : a j ≤ (1 + ε) * b := by
      have h2 := (abs_le.mp hajclose).2
      have heq : (1 + ε) * b = b + ε * b := by ring
      rw [heq]
      linarith
    have hbm : (0 : ℝ) ≤ b ^ s.card := pow_nonneg hb _
    have h1εb : (0 : ℝ) ≤ (1 + ε) * b := by
      apply mul_nonneg _ hb
      linarith
    have hble : b ≤ (1 + ε) * b := by
      calc b = 1 * b := by ring
        _ ≤ (1 + ε) * b :=
            mul_le_mul_of_nonneg_right (by linarith) hb
    calc |∏ i ∈ insert j s, a i - b ^ (insert j s).card|
        = |a j * (∏ i ∈ s, a i) - b * b ^ s.card| := by
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
            pow_succ']
      _ ≤ |a j * (∏ i ∈ s, a i) - a j * b ^ s.card| +
            |a j * b ^ s.card - b * b ^ s.card| :=
          abs_sub_le _ _ _
      _ = a j * |∏ i ∈ s, a i - b ^ s.card| + b ^ s.card * |a j - b| := by
          have e1 : a j * (∏ i ∈ s, a i) - a j * b ^ s.card =
              a j * ((∏ i ∈ s, a i) - b ^ s.card) := by ring
          have e2 : a j * b ^ s.card - b * b ^ s.card =
              b ^ s.card * (a j - b) := by ring
          rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg haj0,
            abs_of_nonneg hbm]
      _ ≤ ((1 + ε) * b) * ((s.card : ℝ) * ε * ((1 + ε) * b) ^ s.card) +
            b ^ s.card * (ε * b) :=
          add_le_add (mul_le_mul hajle ih' (abs_nonneg _) h1εb)
            (mul_le_mul_of_nonneg_left hajclose hbm)
      _ ≤ ((1 + ε) * b) ^ (s.card + 1) * (s.card : ℝ) * ε +
            ((1 + ε) * b) ^ (s.card + 1) * ε := by
          apply add_le_add
          · have heq : ((1 + ε) * b) *
                ((s.card : ℝ) * ε * ((1 + ε) * b) ^ s.card) =
                ((1 + ε) * b) ^ (s.card + 1) * (s.card : ℝ) * ε := by
              rw [pow_succ]
              ring
            exact le_of_eq heq
          · calc b ^ s.card * (ε * b) = ε * b ^ (s.card + 1) := by
                  rw [pow_succ']
                  ring
              _ ≤ ε * ((1 + ε) * b) ^ (s.card + 1) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hb hble _) hε
              _ = ((1 + ε) * b) ^ (s.card + 1) * ε := by ring
      _ = ((insert j s).card : ℝ) * ε *
            ((1 + ε) * b) ^ (insert j s).card := by
          rw [Finset.card_insert_of_notMem hj, pow_succ]
          push_cast
          ring

/-- **Per-tuple ℓ¹ tail floors** for the last block (the restriction
excluding §2/§2b): joint tail `≤ (1/(16k)) β̃^{|S|}` for all `S`, and
singleton tail `≤ β̃/(16k²)`. -/
def TailSmall180 {N k : ℕ} [NeZero N] (X Ã : Fin (k + 1) → Finset (ZMod N)) :
    Prop :=
  (∀ S : Finset (Fin k), jointTail180 X Ã S ≤
      (1 / (16 * (k : ℝ))) * (betaTilde139 Ã (Fin.last k)) ^ S.card) ∧
    (∀ _j : Fin k, singleTail180 X Ã ≤
      (1 / (16 * (k : ℝ) ^ 2)) * betaTilde139 Ã (Fin.last k))

/-- **Restricted `KHyp176` body** under `TailSmall180`: for this tuple
(good past, nonempty last block), there is `σ ≤ 1/(4k)` with the
multiplicative error bound for every `S`.  Proof: unconditional Fourier
bounds (§4) + `prod_abs_sub_pow_le180` + the numeric bounds
`(1+ε)^m ≤ 2`, `(1-ε)^m ≥ 15/16` for `ε = 1/(16k²)`, `m ≤ k ≤ 16k²ε⁻¹`
formally `mε ≤ 1/(16k)`. -/
theorem kHyp_body_of_tailSmall180 {N : ℕ} [NeZero N] {k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N)
    (hpast : past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc))
    (hlast : (X (Fin.last k)).Nonempty) (hT : TailSmall180 X Ã) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / (4 * (k : ℝ)) ∧
      ∀ S : Finset (Fin k),
        |betaS176 X Ã past S -
            ∏ j ∈ S, pairDensity X Ã (Fin.castSucc j) (Fin.last k)|
          ≤ σ * ∏ j ∈ S, pairDensity X Ã (Fin.castSucc j) (Fin.last k) := by
  classical
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨0, le_refl 0, by simp, ?_⟩
    intro S
    have hS : S = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun j _ => Fin.elim0 j)
    subst hS
    have hβ : betaS176 X Ã past ∅ = 1 := by
      unfold betaS176
      rw [Finset.filter_true_of_mem]
      · exact div_self (by
          exact_mod_cast (Finset.card_pos.mpr hlast).ne')
      · intro x _ j hj
        exact absurd hj (Finset.notMem_empty j)
    rw [hβ]
    simp
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    have hkposR : (0 : ℝ) < (k : ℝ) := by linarith
    have hkne : (k : ℝ) ≠ 0 := hkposR.ne'
    set βt : ℝ := betaTilde139 Ã (Fin.last k) with hβtdef
    set ε : ℝ := 1 / (16 * (k : ℝ) ^ 2) with hεdef
    set η : ℝ := 1 / (16 * (k : ℝ)) with hηdef
    have hεnn : 0 ≤ ε := by
      rw [hεdef]
      positivity
    have hεle1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      nlinarith [hkR]
    have hβtnn : 0 ≤ βt := by
      rw [hβtdef]
      unfold betaTilde139
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hXj : ∀ j : Fin k, (X (Fin.castSucc j)).Nonempty := by
      intro j
      exact ⟨past j, (mem_prodGoodTuples.mp hpast).1 j⟩
    have hsingle : ∀ j : Fin k,
        |pairDensity X Ã (Fin.castSucc j) (Fin.last k) - βt| ≤ ε * βt := by
      intro j
      exact le_trans
        (abs_pairDensity_sub_betaTilde_le_singleTail180 (hXj j) hlast)
        (hT.2 j)
    refine ⟨1 / (4 * (k : ℝ)), by positivity, le_refl _, ?_⟩
    intro S
    set m : ℕ := S.card with hmdef
    set Q : ℝ := βt ^ m with hQdef
    set P : ℝ := ∏ j ∈ S, pairDensity X Ã (Fin.castSucc j) (Fin.last k) with hPdef
    have hmleR : (m : ℝ) ≤ (k : ℝ) := by
      have h := Finset.card_le_univ S
      rw [Fintype.card_fin] at h
      rw [hmdef]
      exact_mod_cast h
    have hβS : |betaS176 X Ã past S - Q| ≤ η * Q := by
      have h1 := abs_betaS_sub_pow_le_jointTail180 (Ã := Ã) (past := past) hlast S
      have h2 := hT.1 S
      exact le_trans h1 h2
    have hprodclose : |P - Q| ≤ (m : ℝ) * ε * (1 + ε) ^ m * Q := by
      have h := prod_abs_sub_pow_le180 S
        (fun j => pairDensity X Ã (Fin.castSucc j) (Fin.last k))
        hβtnn hεnn
        (fun j _ => pairDensity_nonneg X Ã _ _)
        (fun j _ => hsingle j)
      have heq : ((1 + ε) * βt) ^ m = (1 + ε) ^ m * Q := by
        rw [hQdef, mul_pow]
      rw [heq] at h
      have heq2 : (m : ℝ) * ε * ((1 + ε) ^ m * Q) =
          (m : ℝ) * ε * (1 + ε) ^ m * Q := by ring
      rw [heq2] at h
      exact h
    have hPlower : (1 - ε) ^ m * Q ≤ P := by
      have hge : ∀ j ∈ S, (1 - ε) * βt ≤
          pairDensity X Ã (Fin.castSucc j) (Fin.last k) := by
        intro j _
        have h2 := (abs_le.mp (hsingle j)).1
        have heq : (1 - ε) * βt = βt - ε * βt := by ring
        rw [heq]
        linarith
      have hprod : ∏ _j ∈ S, ((1 - ε) * βt) ≤ P :=
        Finset.prod_le_prod₀
          (fun j _ => mul_nonneg (by linarith) hβtnn) hge
      rw [Finset.prod_const] at hprod
      have heq : ((1 - ε) * βt) ^ m = (1 - ε) ^ m * Q := by
        rw [hQdef, mul_pow]
      rw [← hmdef] at hprod
      rw [heq] at hprod
      exact hprod
    have hmε : (m : ℝ) * ε ≤ 1 / (16 * (k : ℝ)) := by
      calc (m : ℝ) * ε ≤ (k : ℝ) * ε :=
            mul_le_mul_of_nonneg_right hmleR hεnn
        _ = 1 / (16 * (k : ℝ)) := by
            rw [hεdef]
            field_simp
    have hmε16 : (m : ℝ) * ε ≤ 1 / 16 := by
      refine le_trans hmε ?_
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hkR])
    have hpow1 : (1 + ε) ^ m ≤ 2 :=
      le_trans (one_add_pow_le180 m hεnn
        (le_trans hmε16 (by norm_num))) (by linarith [hmε16])
    have hpow2 : (15 : ℝ) / 16 ≤ (1 - ε) ^ m :=
      le_trans (by linarith [hmε16])
        (one_sub_pow_ge180 m hεnn hεle1)
    have hterm : (m : ℝ) * ε * (1 + ε) ^ m ≤ 1 / (8 * (k : ℝ)) := by
      calc (m : ℝ) * ε * (1 + ε) ^ m ≤ (1 / (16 * (k : ℝ))) * 2 :=
            mul_le_mul hmε hpow1
              (pow_nonneg (by linarith [hεnn]) m) (by positivity)
        _ = 1 / (8 * (k : ℝ)) := by field_simp; norm_num
    have hcoeff : η + (m : ℝ) * ε * (1 + ε) ^ m ≤
        (1 / (4 * (k : ℝ))) * (1 - ε) ^ m := by
      calc η + (m : ℝ) * ε * (1 + ε) ^ m
          ≤ 1 / (16 * (k : ℝ)) + 1 / (8 * (k : ℝ)) := by
            rw [hηdef]
            linarith [hterm]
        _ = 3 / (16 * (k : ℝ)) := by field_simp; ring
        _ ≤ (1 / (4 * (k : ℝ))) * (1 - ε) ^ m := by
            have h1 : (1 / (4 * (k : ℝ))) * (15 / 16) ≤
                (1 / (4 * (k : ℝ))) * (1 - ε) ^ m :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
            have h2 : (1 / (4 * (k : ℝ))) * (15 / 16) =
                15 / (64 * (k : ℝ)) := by field_simp; ring
            have h3 : (3 : ℝ) / (16 * (k : ℝ)) =
                12 / (64 * (k : ℝ)) := by field_simp; ring
            have h4 : (12 : ℝ) / (64 * (k : ℝ)) ≤
                15 / (64 * (k : ℝ)) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
            rw [h3]
            exact le_trans h4 (le_trans h2.ge h1)
    have hQnn : 0 ≤ Q := pow_nonneg hβtnn m
    calc |betaS176 X Ã past S - P|
        ≤ |betaS176 X Ã past S - Q| + |Q - P| := abs_sub_le _ _ _
      _ ≤ η * Q + (m : ℝ) * ε * (1 + ε) ^ m * Q :=
          add_le_add hβS (by rw [abs_sub_comm Q P]; exact hprodclose)
      _ = (η + (m : ℝ) * ε * (1 + ε) ^ m) * Q := by ring
      _ ≤ ((1 / (4 * (k : ℝ))) * (1 - ε) ^ m) * Q :=
          mul_le_mul_of_nonneg_right hcoeff hQnn
      _ = (1 / (4 * (k : ℝ))) * ((1 - ε) ^ m * Q) := by ring
      _ ≤ (1 / (4 * (k : ℝ))) * P :=
          mul_le_mul_of_nonneg_left hPlower (by positivity)

/-- Universal ℓ¹-tail form of the restricted hypothesis. -/
def FourierTailSmall180 {N : ℕ} [NeZero N] : Prop :=
  ∀ (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N),
    past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) →
    (X (Fin.last k)).Nonempty → TailSmall180 X Ã

/-- **`KHyp176` from `FourierTailSmall180`** (full `KHyp176`, all `S`). -/
theorem kHyp176_of_fourierTailSmall180 {N : ℕ} [NeZero N]
    (h : FourierTailSmall180 (N := N)) : KHyp176 N := by
  intro k X Ã past hpast hlast
  exact kHyp_body_of_tailSmall180 X Ã past hpast hlast
    (h k X Ã past hpast hlast)

/-- Univ-only lower bound under the tail floors (restricted form):
`β_univ(past) ≥ (3/4) ∏β_{jk}`. -/
theorem univLower_of_tailSmall180 {N : ℕ} [NeZero N] {k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N)
    (hpast : past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc))
    (hlast : (X (Fin.last k)).Nonempty) (hT : TailSmall180 X Ã) :
    (3 / 4 : ℝ) * (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) ≤
      betaS176 X Ã past Finset.univ := by
  obtain ⟨σ, hσ0, hσle, hσ⟩ :=
    kHyp_body_of_tailSmall180 X Ã past hpast hlast hT
  have huniv := hσ Finset.univ
  have hprodnn : (0 : ℝ) ≤ ∏ j ∈ Finset.univ,
      pairDensity X Ã (Fin.castSucc j) (Fin.last k) :=
    Finset.prod_nonneg fun j _ => pairDensity_nonneg X Ã _ _
  have hσ14 : σ ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp only [Nat.cast_zero, mul_zero, div_zero] at hσle
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hle : (1 : ℝ) / (4 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hβ_ge : (1 - σ) * (∏ j ∈ Finset.univ,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k))
      ≤ betaS176 X Ã past Finset.univ := by
    have habs := (abs_le.mp huniv).1
    linarith
  calc (3 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k))
      = (3 / 4 : ℝ) * (∏ j ∈ Finset.univ,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) := rfl
    _ ≤ (1 - σ) * (∏ j ∈ Finset.univ,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) :=
        mul_le_mul_of_nonneg_right (by linarith) hprodnn
    _ ≤ betaS176 X Ã past Finset.univ := hβ_ge

/-! ## §5b. The tail floors fail at `ZMod 3` (density floors do not exclude it) -/

theorem singleTail180_z3 : singleTail180 X180z3 A180z3 = 2 / 3 := by
  classical
  have hB : twoMulFinset (A180z3 (Fin.last 1)) = {0} := by decide
  have hXlast : X180z3 (Fin.last 1) = {0} := by decide
  have hhat : ∀ ψ : AddChar (ZMod 3) ℂ,
      ‖fourierCoeff (ind139 (twoMulFinset (A180z3 (Fin.last 1)))) ψ‖ = 1 / 3 := by
    intro ψ
    rw [hB]
    have hsum : (∑ x : ZMod 3, ind139 ({0} : Finset (ZMod 3)) x *
        (starRingEnd ℂ) (ψ x)) = 1 := by
      calc (∑ x : ZMod 3, ind139 ({0} : Finset (ZMod 3)) x *
            (starRingEnd ℂ) (ψ x))
          = ind139 ({0} : Finset (ZMod 3)) 0 * (starRingEnd ℂ) (ψ 0) :=
            Finset.sum_eq_single (0 : ZMod 3)
              (fun x _ hx0 => by
                have hx : x ∉ ({0} : Finset (ZMod 3)) := by
                  simpa using hx0
                simp [ind139, hx])
              (fun hcon => absurd (Finset.mem_univ (0 : ZMod 3)) hcon)
        _ = 1 := by simp [ind139]
    have hcoeff : fourierCoeff (ind139 ({0} : Finset (ZMod 3))) ψ =
        (1 / 3 : ℂ) := by
      unfold fourierCoeff
      rw [hsum, ZMod.card 3]
      norm_num
    rw [hcoeff]
    norm_num
  have hbf : ∀ ψ : AddChar (ZMod 3) ℂ,
      blockFourier139 X180z3 (Fin.last 1) ψ = 1 := by
    intro ψ
    unfold blockFourier139
    rw [hXlast]
    simp
  have hfcard : (Finset.univ.filter
      (fun ψ : AddChar (ZMod 3) ℂ => ψ ≠ 0)).card = 2 := by
    have hcard : Fintype.card (AddChar (ZMod 3) ℂ) = 3 := by
      rw [AddChar.card_eq, ZMod.card 3]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AddChar (ZMod 3) ℂ)))
      (p := fun ψ : AddChar (ZMod 3) ℂ => ψ ≠ 0)
    have hneg : (Finset.univ.filter
        (fun ψ : AddChar (ZMod 3) ℂ => ¬ ψ ≠ 0)) = {0} := by
      ext ψ
      simp
    rw [hneg] at h
    rw [Finset.card_univ, hcard] at h
    simp at h
    omega
  unfold singleTail180
  have hterm : ∀ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod 3) ℂ => ψ ≠ 0),
      ‖fourierCoeff (ind139 (twoMulFinset (A180z3 (Fin.last 1)))) ψ‖ *
        ‖blockFourier139 X180z3 (Fin.last 1) ψ‖ = 1 / 3 := by
    intro ψ _
    rw [hhat ψ, hbf ψ]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfcard]
  norm_num

/-- `TailSmall180` **fails** at the `ZMod 3` family: singleton tail
`2/3 ≰ β̃/16 = (1/3)/16`, although the density floors
`|X_last|/3 = |2Ã_last|/3 = 1/3` are the same order.  Hence density
floors alone cannot exclude the counterexample; the ℓ¹ tail floor is
the needed restriction. -/
theorem not_tailSmall180_z3 : ¬ TailSmall180 X180z3 A180z3 := by
  intro hT
  have h := hT.2 (0 : Fin 1)
  rw [singleTail180_z3] at h
  have hβ : betaTilde139 A180z3 (Fin.last 1) = 1 / 3 := by
    unfold betaTilde139
    have hc : (twoMulFinset (A180z3 (Fin.last 1))).card = 1 := by decide
    rw [hc]
    norm_num
  rw [hβ] at h
  norm_num at h

end Sub180KHyp

end Erdos787Analytic
