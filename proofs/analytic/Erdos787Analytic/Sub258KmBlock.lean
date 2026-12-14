import Erdos787Analytic.Sub241KMFormal

/-!
# Sub256: KM Lemma 4.2 at `k = 2` — the median sifting selection

Scratch only: `C:\Temp\opencode\sub256_km_block.lean` (+ report
`C:\Temp\opencode\sub256_km_block.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub256_km_block.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What this discharges / feeds (exactly)

`KMInput230 C` (Sub230) / `KMInput241 C` (Sub241) is a single universal
supersaturation statement for `T ⊆ [0,M] ⊆ ℤ`; it has no conjuncts to
discharge separately, and **nothing here proves or discharges
`KMInput230`**.  This file formalizes the next self-contained ingredient
in its Kelley--Meka proof (arXiv:2302.05537, §4): the `k = 2` case of
KM Lemma 4.2 (counting sifting over a general finite abelian group
`G`), whose remaining gap was explicitly flagged in Sub241
(`sub241_kmformal.lean` §7 comment and `Sub241KMReport.md` §3:
"Remaining for full Lem 4.2 at `k=2`: median bound + Prop 4.1(iii)
combination").

Concretely, building only on the tree-proved Sub241 ingredients
(`sum_card_siftSet241`, `sum_sq_siftSet241`, `sum_sift_weighted241`,
`weighted_pigeonhole_ge241`), this file proves:

* `sum_sq_siftSet_le_of_card_le256` — the median bound
  `∑_{s : |A'(s)| ≤ M} |A'(s)|² ≤ M·|A|²` (KM §4, proof of Lem 4.2);
* `exists_sift_median256` — KM Lemma 4.2 at `k = 2` in counting form:
  some shift `s` has
  `|A'(s)| ≥ (Σ_x R_A⁻(x)²) / (2·|A|²)` and
  `(Σ_{a,b ∈ A'(s)} f(a−b)) / |A'(s)|²
     ≤ 2·(Σ_x R_A⁻(x)²·f(x)) / (Σ_x R_A⁻(x)²)`
  for every `f ≥ 0`;
* `exists_sift_median_cross256` — the same two bounds cross-multiplied
  (division-free form, for downstream `nlinarith`/multiply-through use).

This is a *feeder* for `KMInput230`, not a discharger of any conjunct:
in the KM proof chain it is the `k = 2` sifting selection consumed by
the density form (Lem 4.4), the robust-witness corollaries
(Cor 4.5 / Cor 4.13 local variant, not formalized here), and ultimately
Thm 4.6/4.10 (§4) and Lem 8.4 (§8).  General `k ≥ 3` (tuple shifts),
Lem 4.4/4.7/4.11 and Cor 4.5/4.13 remain open; see the report for the
remaining §§4–8 proof map with line estimates.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal

namespace Erdos787Analytic.Sub258KmBlock

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The total sifting energy `∑_x R_A⁻(x)²` is positive for nonempty `A`:
the `s = 0` term of `∑_s |A'(s)|²` already contributes `|A|² > 0`
(`A'(0) = A`). -/
theorem sum_sq_rMinus_pos256 (A : Finset G) (hA : A.Nonempty) :
    0 < ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 := by
  classical
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hsqR : (∑ s : G, ((siftSet241 A s).card : ℝ) ^ 2)
      = ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 := by
    have h := sum_sq_siftSet241 A
    exact_mod_cast h
  have hsift0 : siftSet241 A 0 = A := by
    ext a
    simp [siftSet241]
  have hsingle := Finset.single_le_sum
    (f := fun s : G => ((siftSet241 A s).card : ℝ) ^ 2)
    (fun s _ => by positivity) (Finset.mem_univ (0 : G))
  rw [hsift0] at hsingle
  have h0pos : (0 : ℝ) < ((A.card : ℝ)) ^ 2 := by positivity
  rw [← hsqR]
  exact lt_of_lt_of_le h0pos hsingle

/-- **Median bound (KM §4, proof of Lemma 4.2)**:
`∑_{s : |A'(s)| ≤ M} |A'(s)|² ≤ M·|A|²`.
Proof: each summand `|A'(s)|² ≤ M·|A'(s)|` on the filtered set, then
`∑_s |A'(s)| = |A|²` (`sum_card_siftSet241`, Sub241). -/
theorem sum_sq_siftSet_le_of_card_le256 (A : Finset G) {M : ℝ} (hM : 0 ≤ M) :
    (∑ s ∈ Finset.univ.filter
        (fun s => ((siftSet241 A s).card : ℝ) ≤ M),
      ((siftSet241 A s).card : ℝ) ^ 2)
      ≤ M * (A.card : ℝ) ^ 2 := by
  classical
  have hsumcardR : (∑ s : G, ((siftSet241 A s).card : ℝ)) = (A.card : ℝ) ^ 2 := by
    have h := sum_card_siftSet241 A
    exact_mod_cast h
  calc (∑ s ∈ Finset.univ.filter
          (fun s => ((siftSet241 A s).card : ℝ) ≤ M),
        ((siftSet241 A s).card : ℝ) ^ 2)
      ≤ ∑ s ∈ Finset.univ.filter
          (fun s => ((siftSet241 A s).card : ℝ) ≤ M),
        M * ((siftSet241 A s).card : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hle : ((siftSet241 A s).card : ℝ) ≤ M :=
          (Finset.mem_filter.mp hs).2
        have hnn : (0 : ℝ) ≤ ((siftSet241 A s).card : ℝ) :=
          Nat.cast_nonneg _
        have h := mul_le_mul_of_nonneg_right hle hnn
        rw [pow_two]
        exact h
    _ = M * (∑ s ∈ Finset.univ.filter
          (fun s => ((siftSet241 A s).card : ℝ) ≤ M),
        ((siftSet241 A s).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ M * (∑ s : G, ((siftSet241 A s).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => Nat.cast_nonneg _)
    _ = M * (A.card : ℝ) ^ 2 := by rw [hsumcardR]

/-- **KM Lemma 4.2 at `k = 2` (counting sifting, median selection)**.
For nonempty `A ⊆ G` and any `f : G → ℝ` with `f ≥ 0`, there is a shift
`s ∈ G` whose sifted set `A'(s) = A ∩ (A+s)` (Sub241 `siftSet241`)
satisfies both

* size: `|A'(s)| ≥ (∑_x R_A⁻(x)²) / (2·|A|²)`, and
* weight: `(Σ_{a,b ∈ A'(s)} f(a−b)) / |A'(s)|²
    ≤ 2·(Σ_x R_A⁻(x)²·f(x)) / (Σ_x R_A⁻(x)²)`.

Proof (KM §4): with `S₂ = ∑_x R_A⁻(x)²` and threshold
`T = S₂/(2·|A|²)`, the median bound
`sum_sq_siftSet_le_of_card_le256` (plus Sub241 identity I
`∑_s|A'(s)| = |A|²`) shows the shifts with `|A'(s)|² ≥ T²` carry at
least half of `∑_s|A'(s)|² = S₂` (identity II, `sum_sq_siftSet241`);
Prop 4.1(iii) (`weighted_pigeonhole_ge241`, Sub241) applied to
`g(s) = Σ_{a,b∈A'(s)} f(a−b)`, `h(s) = |A'(s)|²` with `τ = 1/2` then
gives the weight bound, using `∑_s g(s) = Σ_x R_A⁻(x)²f(x)`
(`sum_sift_weighted241`, Sub241). -/
theorem exists_sift_median256 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : G,
      (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2) / (2 * (A.card : ℝ) ^ 2)
        ≤ ((siftSet241 A s).card : ℝ)
      ∧ (∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
          / (((siftSet241 A s).card : ℝ) ^ 2)
        ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x)
          / (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2) := by
  classical
  set S2 : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 with hS2def
  set Wtot : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x with hWtotdef
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hS2pos : 0 < S2 := sum_sq_rMinus_pos256 A hA
  have hsumh : (∑ s : G, ((siftSet241 A s).card : ℝ) ^ 2) = S2 := by
    rw [hS2def]
    have h := sum_sq_siftSet241 A
    exact_mod_cast h
  have hsumg : (∑ s : G, ∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
      = Wtot := sum_sift_weighted241 A f
  set T : ℝ := S2 / (2 * (A.card : ℝ) ^ 2) with hTdef
  have hTpos : 0 < T := by
    rw [hTdef]
    positivity
  -- The "large" shifts (`|A'(s)|² ≥ T²`) carry at least half of `S₂`.
  have hlarge : (1 / 2 : ℝ) * (∑ s : G, ((siftSet241 A s).card : ℝ) ^ 2)
      ≤ ∑ s ∈ Finset.univ.filter
          (fun s => T ^ 2 ≤ ((siftSet241 A s).card : ℝ) ^ 2),
        ((siftSet241 A s).card : ℝ) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s => T ^ 2 ≤ ((siftSet241 A s).card : ℝ) ^ 2)
      (fun s => ((siftSet241 A s).card : ℝ) ^ 2)
    rw [hsumh] at hsplit
    have hsub : Finset.univ.filter
          (fun s => ¬ T ^ 2 ≤ ((siftSet241 A s).card : ℝ) ^ 2)
        ⊆ Finset.univ.filter
          (fun s => ((siftSet241 A s).card : ℝ) ≤ T) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨hs.1, ?_⟩
      have hnot : ((siftSet241 A s).card : ℝ) ^ 2 < T ^ 2 :=
        lt_of_not_ge hs.2
      by_contra hcon
      have hlt : T < ((siftSet241 A s).card : ℝ) := lt_of_not_ge hcon
      have hpow : T ^ 2 < (((siftSet241 A s).card : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hlt hTpos.le (by norm_num)
      linarith [hnot, hpow]
    have hsmall_le_not : (∑ s ∈ Finset.univ.filter
          (fun s => ¬ T ^ 2 ≤ ((siftSet241 A s).card : ℝ) ^ 2),
        ((siftSet241 A s).card : ℝ) ^ 2)
        ≤ ∑ s ∈ Finset.univ.filter
          (fun s => ((siftSet241 A s).card : ℝ) ≤ T),
        ((siftSet241 A s).card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun s _ _ => by positivity)
    have hsmall_le : (∑ s ∈ Finset.univ.filter
          (fun s => ¬ T ^ 2 ≤ ((siftSet241 A s).card : ℝ) ^ 2),
        ((siftSet241 A s).card : ℝ) ^ 2) ≤ S2 / 2 := by
      have hmed := sum_sq_siftSet_le_of_card_le256 A hTpos.le
      have hTeq : T * (A.card : ℝ) ^ 2 = S2 / 2 := by
        rw [hTdef]
        field_simp
      rw [hTeq] at hmed
      exact le_trans hsmall_le_not hmed
    rw [hsumh]
    linarith [hsplit, hsmall_le]
  -- Prop 4.1(iii) selection.
  obtain ⟨s, _hs, hHs, hWs⟩ := weighted_pigeonhole_ge241 Finset.univ
    (fun s => ∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
    (fun s => ((siftSet241 A s).card : ℝ) ^ 2)
    (fun s _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hf (a - b))
    (fun s _ => by positivity)
    (by rw [hsumh]; exact hS2pos)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    hlarge
  rw [hsumg, hsumh] at hWs
  -- Size bound: `T ≤ |A'(s)|`.
  have hsize : T ≤ ((siftSet241 A s).card : ℝ) := by
    by_contra hcon
    have hlt : ((siftSet241 A s).card : ℝ) < T := lt_of_not_ge hcon
    have hpow : (((siftSet241 A s).card : ℝ)) ^ 2 < T ^ 2 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
    linarith [hHs, hpow]
  have hcardpos : (0 : ℝ) < ((siftSet241 A s).card : ℝ) :=
    lt_of_lt_of_le hTpos hsize
  refine ⟨s, hsize, ?_⟩
  rw [div_le_iff₀ (pow_pos hcardpos 2)]
  -- `hWs` uses `τ = 1/2` in the form `((∑g)/(∑h))/τ`; rewrite the coefficient.
  have hWs' : (∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
      ≤ (2 * Wtot / S2) * (((siftSet241 A s).card : ℝ) ^ 2) := by
    have heq : (Wtot / S2) / (1 / 2 : ℝ) = 2 * Wtot / S2 := by
      field_simp
    rw [heq] at hWs
    exact hWs
  exact hWs'

/-- **Cross-multiplied form of KM Lemma 4.2 at `k = 2`** (division-free):
some shift `s` satisfies
`S₂ ≤ 2·|A|²·|A'(s)|` and
`(Σ_{a,b∈A'(s)} f(a−b))·S₂ ≤ 2·(Σ_x R_A⁻(x)²·f(x))·|A'(s)|²`,
where `S₂ = ∑_x R_A⁻(x)²`.  This is the form convenient for
multiply-through arguments downstream; it follows from
`exists_sift_median256` by clearing the (positive) denominators. -/
theorem exists_sift_median_cross256 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : G,
      (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2)
        ≤ 2 * (A.card : ℝ) ^ 2 * ((siftSet241 A s).card : ℝ)
      ∧ (∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
          * (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2)
        ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x)
          * (((siftSet241 A s).card : ℝ) ^ 2) := by
  classical
  obtain ⟨s, hsize, hweight⟩ := exists_sift_median256 A hA f hf
  set S2 : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 with hS2def
  set Wtot : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x with hWtotdef
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hS2pos : 0 < S2 := sum_sq_rMinus_pos256 A hA
  have hdenpos : (0 : ℝ) < 2 * (A.card : ℝ) ^ 2 := by positivity
  have hTpos : (0 : ℝ) < S2 / (2 * (A.card : ℝ) ^ 2) :=
    div_pos hS2pos hdenpos
  have hcardpos : (0 : ℝ) < ((siftSet241 A s).card : ℝ) :=
    lt_of_lt_of_le hTpos hsize
  refine ⟨s, ?_, ?_⟩
  · have h := (div_le_iff₀ hdenpos).mp hsize
    -- `h : S2 ≤ |A'(s)| * (2 * |A|²)`; rearrange.
    have heq : ((siftSet241 A s).card : ℝ) * (2 * (A.card : ℝ) ^ 2)
        = 2 * (A.card : ℝ) ^ 2 * ((siftSet241 A s).card : ℝ) := by ring
    rw [heq] at h
    exact h
  · have h1 := (div_le_iff₀ (pow_pos hcardpos 2)).mp hweight
    -- `h1 : W s ≤ (2 * Wtot / S2) * |A'(s)|²`; multiply through by `S2 > 0`.
    have h2 := mul_le_mul_of_nonneg_right h1 hS2pos.le
    have heq : (2 * Wtot / S2) * (((siftSet241 A s).card : ℝ) ^ 2) * S2
        = 2 * Wtot * (((siftSet241 A s).card : ℝ) ^ 2) := by
      field_simp
    rw [heq] at h2
    exact h2

end Erdos787Analytic.Sub258KmBlock

#print axioms Erdos787Analytic.Sub258KmBlock.sum_sq_rMinus_pos256
#print axioms Erdos787Analytic.Sub258KmBlock.sum_sq_siftSet_le_of_card_le256
#print axioms Erdos787Analytic.Sub258KmBlock.exists_sift_median256
#print axioms Erdos787Analytic.Sub258KmBlock.exists_sift_median_cross256
