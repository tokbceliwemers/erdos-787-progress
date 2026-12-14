import Erdos787Analytic.Sub216L2Pair

/-!
# Sub218: quantitative positivity of `Part216` (SignedMain216)

Scratch only: `C:\Temp\opencode\sub218_signedmain.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub218_signedmain.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Imports `Erdos787Analytic.Sub216L2Pair` (built; Sub215/216 oleans present).

## Verdict (see §4–§5 for the exact statement proved)

`SignedMain216` is **not** proved unconditionally here. What is proved:

* (§1) the **exact** orthogonality rewrite, summed over good fibres:
  ```
  Part216 = (|M_D|/N) · Σ_{y∈good_r} Triple_y / |E_y|,
  Triple_y = #{t∈2S, a,b∈E_y : a+b-t ∈ ann(M_D)}
  ```
  (`errPart215_mainSet215_eq_triple218`, `part216_eq_weightedTriple218`).
  This is the verbatim content of Sub216 `exists_errPart_mainSet216` /
  `sum_mainSet216` with the unspecified real `c` replaced by the explicit
  triple count. **Correction to the naive `N_y` form:** the exact count is
  the `t`-weighted triple count above, i.e.
  `Triple_y = Σ_{a,b∈E_y} |2S ∩ (a+b+ann(M_D))|`, not merely
  `N_y = #{a,b∈E_y : a+b∈2S+ann(M_D)}`. One does have `N_y ≤ Triple_y`
  (each admissible pair contributes ≥1 value of `t`), and
  `pair(E_y) ≤ N_y` (§3), hence the lossy bounds
  `Part216 ≥ (|M_D|/N)·Σ N_y/|E_y| ≥ (|M_D|/N)·Σ pair(E_y)/|E_y|`;
  but the numerics (`sub218_numeric.py`, below) show the unweighted `N_y`
  route loses exactly the average weight
  `Triple_y/N_y = (average |2S∩coset| over hit cosets)`, which is `|S|`
  for random `S` (`M_D={0}`, route ratio `0.002`), `105` for the subgroup
  case (`0.0095`), `1111` for the periodic case (`0.0009`), and `1` only
  when `ann(M_D)={0}` (interval, `M_D` = everything). Likewise the
  `pair(E_y)` route loses a further factor `≈α⁻¹·(|M_D|/N)⁻¹`-worth; both
  naive routes are therefore **not** sufficient, and the `t`-weighting in
  `Triple_y` is essential. This resolves the counting discrepancy in the
  task statement §2: with `Triple_y` (not `N_y`) the expected size is
  `|E_y|²·|S|/|M_D|`, and `(|M_D|/N)·Triple_y/|E_y| ≈ α|E_y|` as required.

* (§4) the exact remaining inequality at produced scale, in triple form:
  ```
  TripleTau218 :  (3/4)·α·τ(r)·#good_r ≤ (|M_D|/N)·Σ_{y∈good} Triple_y/|E_y|
  ```
  i.e. (by §1) `Part216 ≥ (3/4)·α·τ(r)·#good_r`. Proved here:
  `SignedMain216 ⇒ TripleTau218` (strictly weaker: it only needs the
  `τ(r)`-scale, not `-¼ατ(r)#good` against the full main term
  `Σα|E_y| ≥ ατ(r)#good`), and, under the explicit scale hypothesis
  `τ(r) ≤ N/2`, Sub215's `hMainAll` (level form) `⇒ TripleTau218`
  (so `TripleTau218` is weaker than `hMainAll` at that scale; at produced
  scale `τ(1)=tau1Canon S ≤ |S|/2 ≤ N/2` and `τ(r) ≤ τ(1)` for `2K≥1` —
  both proved in §6, `tau1Canon_le_half_N218`, `tau44_le_half_N218`).
  Also proved: the per-fibre strengthening
  `TriplePerFibre218` (`|M_D|·Triple_y ≥ (3/4)|S||E_y|²` for every good
  `y`) `⇒ TripleTau218`; this per-fibre form is **not** claimed in
  general (for arbitrary `T⊆S` it is false — coset-concentrated `T` with
  `|T| ≪ |S|/|M_D|` gives ratio `|M_D||T|/|S| ≪ 3/4`; see header numerics
  discussion in the report), it is included only as a proved sufficient
  hierarchy step.

* (§5) **sufficiency**: `TripleTau218` (level `r`) + `TailGain216`
  (level `r`, i.e. Sub216 (A); Sub217 territory) + `2 ≤ αK` imply
  `Rem216` at level `r` (`rem216_level_of_tripleTau_tailGain218`), hence
  the averaged pair bound at level `r`
  (`avgPair_level_of_tripleTau_tailGain218`, via Sub216
  `avgPair_level_of_rem216`), hence `OffDiagPair214` at produced tuples
  (§6 `offDiagPair_levels_of_tripleTau_tailGain218`, via Sub216
  `offDiagPair_levels_of_rem216` and its `αK ≥ 8`). So after §1, the **only**
  remaining quantitative input for (B) is exactly `TripleTau218` in
  triple form — strictly weaker than `SignedMain216` and than `hMainAll`.

* (Numerics, `sub218_numeric.py` + `sub218_brute_good.py`, FFT brute
  force, `Mspan` = span of
  the `1/2`-large spectrum as in Sub216): `Part/(ατ(r)#good)` =
  `40.0` (interval500, `N=10007`, `r=1`), `40.4`/`1614` (interval50
  `N=1009`, `r=1`/`r=2`), `2.00` (random500, `Mspan={0}`, `Re(main)=0`),
  `18.0` (subgroup945, `Re/(ατ#g)=16`), `6.00` (periodic9999,
  `x mod 9 ∈ {0,1,2}`, `|Mspan|=9`, `ann` of size `1111`,
  `Re/(ατ#g)=4`); `Part/main0` = `20.0, 20.2, 1.00, 9.00, 3.00`
  respectively, and the minimum per-fibre ratio
  `R_y = |Mspan|·Triple_y/(|S||E_y|²)` over good `y` was
  `20.0, 20.2, 1.00, 9.00, 3.00` — i.e. in every computed case the
  per-fibre bound holds with ratio `≥1` (hence `≥3/4`), while the
  summed `TripleTau218` needs only `Part/(ατ#g) ≥ 3/4`. A broader
  small-case search over good fibres with the Chang span
  (`sub218_brute_good.py`: random/interval/periodic/subgroup `S`,
  `N ≤ 1009`, `r ≤ 2`) found worst summed ratio `Part/(ατ#g) = 2.00`
  (no failures) and worst per-fibre `R_y = 0.80` over good fibres
  (still `> 3/4`), whereas arbitrary (non-Chang) subgroups `L` with
  singleton fibres give `R_y = 0.375` (`sub218_brute.py`) — so any
  per-fibre proof must use both goodness (`|E_y| ≥ τ(r)`) and the Chang
  property of `D`; the summed `TripleTau218` is the safe exact form.
  Mechanism in
  these cases: `Triple_y` is the `ann(M_D)`-smoothed pair count; when
  `ann` is large (`M_D` small) the `t`-weight `|2S∩c| ≈ |S|/|M_D|` on
  hit cosets supplies the missing factor (§3), and when `ann={0}`
  (`M_D` = all characters, interval) `Triple_y = pair(E_y)` is already
  `≈ α⁻¹·α|E_y|² = |E_y|²·(|S|/N)·20` because the fibres `E_y` are
  intervals on which `a+b∈2S` holds for a positive proportion `≈1` of
  pairs, vs the `α`-proportion expected for random `E_y`. No general
  proof of `TripleTau218` beyond the implications above is claimed;
  identifying that mechanism for arbitrary produced `S` (e.g. via a
  Bohr-set density for `span(D)` fibres, or a quotient-equidistribution
  bound for `E_y` over `ann(M_D)`-cosets using `ψ∉M_D` tail control) is
  the remaining step, exactly `TripleTau218`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub218SignedMain

set_option maxRecDepth 8192

/-! ## §1. Exact triple-count rewrite of the main-set partial sum -/

/-- Triple count over the annihilator cosets:
`Triple_y = #{t∈2S, a,b∈T : a+b-t ∈ ann(M_D)}` (as a real sum of
indicators, matching Sub216's `c`). -/
noncomputable def tripleCount218 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
    (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0)

theorem tripleCount218_nonneg {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    0 ≤ tripleCount218 S T D := by
  classical
  unfold tripleCount218
  apply Finset.sum_nonneg
  intro t _
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs <;> norm_num

/-- **Exact form of the main-set partial pair count**:
`errPart_{M_D}(T) = ((|M_D|/N)·Triple(T) : ℂ)`. This is Sub216
`exists_errPart_mainSet216` with `c` made explicit (proof adapted from
Sub216 §6, using its `sum_mainSet216`, `fourierCoeff_ind215_eq_sum216`,
`conj_fourierCoeff_ind215216`, `sum_mul_sum216`). -/
theorem errPart215_mainSet215_eq_triple218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    errPart215 S T (mainSet215 D)
      = ((((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D : ℝ) : ℂ) := by
  classical
  have hexp : ∀ ψ : AddChar (ZMod N) ℂ,
      (N : ℂ) ^ 2 * (fourierCoeff (ind215 S) (ψ + ψ)
          * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2)
        = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
            ∑ a ∈ T, ∑ b ∈ T, ψ (a + b - t) := by
    intro ψ
    have h2S : fourierCoeff (ind215 S) (ψ + ψ)
        = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ψ (-t) := by
      rw [← fourierCoeff_twoS38 hNodd S ψ, fourierCoeff_ind215_eq_sum216]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      simpa using (AddChar.map_neg_eq_conj ψ t).symm
    rw [h2S, conj_fourierCoeff_ind215216 T ψ]
    have hprod := sum_mul_sum216 ψ S T
    calc (N : ℂ) ^ 2 * ((((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ψ (-t))
          * ((((N : ℂ))⁻¹ * ∑ a ∈ T, ψ a)) ^ 2)
        = ((N : ℂ))⁻¹ * (((∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ψ (-t))
            * (∑ a ∈ T, ψ a)) * (∑ b ∈ T, ψ b)) := by
          field_simp
      _ = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
            ∑ a ∈ T, ∑ b ∈ T, ψ (a + b - t) := by rw [hprod]
  have hswap : (∑ ψ ∈ mainSet215 D,
        ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T, ψ (a + b - t))
      = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
          ∑ ψ ∈ mainSet215 D, ψ (a + b - t) := by
    calc (∑ ψ ∈ mainSet215 D,
          ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T, ψ (a + b - t))
        = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ ψ ∈ mainSet215 D,
            ∑ a ∈ T, ∑ b ∈ T, ψ (a + b - t) := Finset.sum_comm
      _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ ψ ∈ mainSet215 D,
            ∑ b ∈ T, ψ (a + b - t) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_comm
      _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
            ∑ ψ ∈ mainSet215 D, ψ (a + b - t) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  calc errPart215 S T (mainSet215 D)
      = (N : ℂ) ^ 2 * ∑ ψ ∈ mainSet215 D,
          fourierCoeff (ind215 S) (ψ + ψ)
            * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2 := rfl
    _ = ((N : ℂ))⁻¹ * ∑ ψ ∈ mainSet215 D,
          ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
            ψ (a + b - t) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        exact hexp ψ
    _ = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
          ∑ ψ ∈ mainSet215 D, ψ (a + b - t) := by rw [hswap]
    _ = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
          (if a + b - t ∈ annihilator216 D then ((mainSet215 D).card : ℂ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact sum_mainSet216 D (a + b - t)
    _ = ((((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D : ℝ) : ℂ) := by
        unfold tripleCount218
        push_cast
        simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : a + b - t ∈ annihilator216 D <;> simp [hb, div_eq_inv_mul, mul_comm]

/-- Weighted triple sum over good fibres:
`Σ_{y∈good_r} Triple_y · |E_y|⁻¹`. -/
noncomputable def weightedTriple218 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
      * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹

/-- **Exact rewrite of `Part216`**: `Part216 = (|M_D|/N)·Σ_{good} Triple_y/|E_y|`.
Proof: `Part216 = Re(errSumPart_{M_D})` (split `{0}` off, Sub216 §6) and
§1 applied fibrewise. -/
theorem part216_eq_weightedTriple218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    part216 S τ₁ K r D
      = ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D := by
  classical
  have hunion : ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) ∪ {0}
      = mainSet215 D := by
    ext ψ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (⟨hM, _⟩ | rfl)
      · exact hM
      · exact zero_mem_mainSet215 D
    · intro hM
      by_cases h0 : ψ = 0
      · subst h0
        exact Or.inr rfl
      · exact Or.inl ⟨hM, h0⟩
  have hdisj : Disjoint ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) {0} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hEqC : errSumPart215 S τ₁ K r (mainSet215 D)
      = errSumPart215 S τ₁ K r ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
        + ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((S.card : ℝ) / (N : ℝ))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) : ℝ) : ℂ) := by
    have hper : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) (mainSet215 D)
          = errPart215 S (Sub38ExtensionEnergy.extSet38 S r y)
              ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
            + errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) {0} := by
      intro y _
      unfold errPart215
      rw [← mul_add, ← Finset.sum_union hdisj, hunion]
    unfold errSumPart215
    have hsum_eq : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) (mainSet215 D))
        = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
              * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y)
                  ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
            + (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
              * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) {0}) :=
      Finset.sum_congr rfl (fun y hy => by rw [hper y hy, mul_add])
    rw [hsum_eq, Finset.sum_add_distrib]
    congr 1
    have hreal : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * (((S.card : ℝ) / (N : ℝ))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2))
        = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((S.card : ℝ) / (N : ℝ))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hE : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
      · simp [hE]
      · field_simp
    calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) {0})
        = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (↑((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
              * (((S.card : ℝ) / (N : ℝ))
                * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)) : ℂ) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [errPart_zero216 (S := S)]
          push_cast
          ring
      _ = ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
              * (((S.card : ℝ) / (N : ℝ))
                * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sum]
      _ = ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((S.card : ℝ) / (N : ℝ))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) : ℝ) : ℂ) := by
          rw [hreal]
  have hre : (errSumPart215 S τ₁ K r (mainSet215 D)).re
      = (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
        + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((S.card : ℝ) / (N : ℝ))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    rw [hEqC, Complex.add_re, Complex.ofReal_re]
  have hMre : (errSumPart215 S τ₁ K r (mainSet215 D)).re
      = ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D := by
    unfold errSumPart215 weightedTriple218
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [errPart215_mainSet215_eq_triple218 hNodd S _ D, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  unfold part216
  linarith [hre, hMre]

/-! ## §3. Unweighted coset-pair count `N_y` and pair count, bounded by the triple count -/

theorem zero_mem_annihilator218 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (0 : ZMod N) ∈ annihilator216 D := by
  classical
  unfold annihilator216
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ 0, fun ψ _ => by simp⟩

/-- `2S + ann(M_D)` as a finset (image of the product). -/
noncomputable def twoSPlusAnn218 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : Finset (ZMod N) :=
  (Sub38ExtensionEnergy.twoS38 S ×ˢ annihilator216 D).image (fun p => p.1 + p.2)

theorem mem_twoSPlusAnn218_iff {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) (x : ZMod N) :
    x ∈ twoSPlusAnn218 S D
      ↔ ∃ t ∈ Sub38ExtensionEnergy.twoS38 S, ∃ h ∈ annihilator216 D, x = t + h := by
  classical
  unfold twoSPlusAnn218
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨t, h⟩, ⟨ht, hh⟩, rfl⟩
    exact ⟨t, ht, h, hh, rfl⟩
  · rintro ⟨t, ht, h, hh, rfl⟩
    exact ⟨(t, h), ⟨ht, hh⟩, rfl⟩

/-- Unweighted coset-pair count
`N_y = #{(a,b)∈T² : a+b ∈ 2S+ann(M_D)}`. -/
noncomputable def pairCosetCount218 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : ℕ :=
  ((T ×ˢ T).filter (fun p => p.1 + p.2 ∈ twoSPlusAnn218 S D)).card

/-- `pair(E_y) ≤ N_y`: `2S ⊆ 2S+ann(M_D)` since `0 ∈ ann`. -/
theorem pairEnergy_le_pairCoset218 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) (D : Finset (AddChar (ZMod N) ℂ)) :
    Sub38ExtensionEnergy.pairEnergy38 S r y
      ≤ pairCosetCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D := by
  classical
  unfold Sub38ExtensionEnergy.pairEnergy38 pairCosetCount218
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨z, hz, hz2⟩ := hp.2
  refine ⟨hp.1, ?_⟩
  rw [mem_twoSPlusAnn218_iff]
  exact ⟨z + z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, 0, zero_mem_annihilator218 D, by
    rw [hz2]; simp⟩

/-- **`N_y ≤ Triple_y`**: each coset-admissible pair `(a,b)` contributes at
least one `t∈2S` with `a+b-t∈ann(M_D)` to the triple count. This is the
exact loss of the unweighted route: `Triple_y` weights the pair by
`|2S ∩ (a+b+ann)|`, `N_y` only by `1`. -/
theorem pairCosetCount_le_tripleCount218 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (pairCosetCount218 S T D : ℝ) ≤ tripleCount218 S T D := by
  classical
  have hterm : ∀ a ∈ T, ∀ b ∈ T,
      (if a + b ∈ twoSPlusAnn218 S D then (1 : ℝ) else 0)
        ≤ ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
            (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
    intro a _ b _
    by_cases h : a + b ∈ twoSPlusAnn218 S D
    · obtain ⟨t, ht, hhh, hhhann, heq⟩ := (mem_twoSPlusAnn218_iff S D (a + b)).mp h
      have ht1 : (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) = 1 := by
        have hmem : a + b - t ∈ annihilator216 D := by
          rw [heq, add_sub_cancel_left]
          exact hhhann
        exact ite_eq_left hmem
      calc (if a + b ∈ twoSPlusAnn218 S D then (1 : ℝ) else 0)
          = (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
            rw [ite_eq_left h, ht1]
        _ ≤ ∑ t' ∈ Sub38ExtensionEnergy.twoS38 S,
              (if a + b - t' ∈ annihilator216 D then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun t' =>
              if a + b - t' ∈ annihilator216 D then (1 : ℝ) else 0)
              (fun t' _ => by split_ifs <;> norm_num) ht
    · rw [ite_eq_right h]
      apply Finset.sum_nonneg
      intro t _
      split_ifs <;> norm_num
  have hswap : (∑ a ∈ T, ∑ b ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
        (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0))
      = tripleCount218 S T D := by
    unfold tripleCount218
    calc (∑ a ∈ T, ∑ b ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0))
        = ∑ a ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ b ∈ T,
            (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
      _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
            (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := Finset.sum_comm
  have hcard : ((pairCosetCount218 S T D : ℕ) : ℝ)
      = ∑ a ∈ T, ∑ b ∈ T, (if a + b ∈ twoSPlusAnn218 S D then (1 : ℝ) else 0) := by
    unfold pairCosetCount218
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
  rw [hcard, ← hswap]
  exact Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hterm a ha b hb))

/-- `pair(E_y) ≤ Triple_y` (real form). -/
theorem pairEnergy_le_tripleCount218 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) (D : Finset (AddChar (ZMod N) ℂ)) :
    ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      ≤ tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D :=
  le_trans (by exact_mod_cast pairEnergy_le_pairCoset218 S r y D)
    (pairCosetCount_le_tripleCount218 S _ D)

/-- Lossy unweighted lower bound for `Part216` via `N_y`:
`Part216 ≥ (|M_D|/N)·Σ_{good} N_y/|E_y|`. Numerically this loses the
factor `Triple_y/N_y` (average `|2S∩coset|` over hit cosets), which is
`≫1` whenever `ann(M_D)` is large; see header. -/
theorem part216_ge_pairCoset218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (pairCosetCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D : ℝ)
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
      ≤ part216 S τ₁ K r D := by
  classical
  rw [part216_eq_weightedTriple218 hNodd S τ₁ K r D]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold weightedTriple218
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right (pairCosetCount_le_tripleCount218 S _ D)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Lossy lower bound for `Part216` via `pair(E_y)` (the circular route):
`Part216 ≥ (|M_D|/N)·Σ_{good} pair(E_y)/|E_y|`. -/
theorem part216_ge_pairEnergy218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
      ≤ part216 S τ₁ K r D := by
  classical
  rw [part216_eq_weightedTriple218 hNodd S τ₁ K r D]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold weightedTriple218
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right (pairEnergy_le_tripleCount218 S r y D)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ## §4. The exact remaining inequality `TripleTau218` and hierarchy -/

/-- **Exact remaining inequality (B′) in triple form**:
`(3/4)·α·τ(r)·#good_r ≤ (|M_D|/N)·Σ_{y∈good_r} Triple_y/|E_y|` for all
`1 ≤ r`. By §1 this is exactly `Part216 ≥ (3/4)·α·τ(r)·#good_r`. -/
def TripleTau218 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D

/-- Per-fibre strengthening (sufficient, not claimed in general):
`|M_D|·Triple_y ≥ (3/4)·|S|·|E_y|²` for every good `y`. -/
def TriplePerFibre218 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    (3 / 4) * (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
      ≤ ((mainSet215 D).card : ℝ)
        * tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D

/-- `TripleTau218` in `Part216` form (via §1). -/
theorem tripleTau218_iff_part218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    TripleTau218 S τ₁ K D
      ↔ ∀ r : ℕ, 1 ≤ r →
          (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            ≤ part216 S τ₁ K r D := by
  classical
  constructor
  · intro h r hr
    rw [part216_eq_weightedTriple218 hNodd S τ₁ K r D]
    exact h r hr
  · intro h r hr
    rw [← part216_eq_weightedTriple218 hNodd S τ₁ K r D]
    exact h r hr

/-- **`SignedMain216 ⇒ TripleTau218`** (so `TripleTau218` is strictly
weaker than (B)): `Part216 = Σα|E_y| + Re(main) ≥ ατ(r)#good - ¼ατ(r)#good`. -/
theorem tripleTau218_of_signedMain218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ))
    (hB : SignedMain216 S τ₁ K D) :
    TripleTau218 S τ₁ K D := by
  classical
  rw [tripleTau218_iff_part218 hNodd S τ₁ K D]
  intro r hr
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr
  have hBlev := hB r hr
  unfold part216
  linarith [hmain, hBlev]

/-- **Sub215 `hMainAll` (level form) `⇒ TripleTau218` (level) under the
scale hypothesis `τ(r) ≤ N/2`**: the `hMainAll` numeric clause gives
`Cmain ≤ α·#good·(τ(r) - N/2) ≤ 0`, hence
`Part216 ≥ ατ(r)#good - Cmain ≥ (3/4)ατ(r)#good`. At produced scale
`τ(r) ≤ τ₁ = tau1Canon S ≤ |S|/2 ≤ N/2` (for `2K ≥ 1`), so this is the
produced-scale hierarchy `hMainAll ⇒ TripleTau218`. -/
theorem part216_ge_of_hMainAll218 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ))
    (hτle : Sub44Propagation.tau44 τ₁ K r ≤ (N : ℝ) / 2)
    (hMainAll_r : ∃ Cmain : ℝ,
      -Cmain ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
      ∧ 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            - Cmain - (N : ℝ) * (((S.card : ℝ) / (N : ℝ)) / 2)
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D := by
  classical
  obtain ⟨Cmain, hMain, hNum⟩ := hMainAll_r
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hαgoodnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ))
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg hαnn (Nat.cast_nonneg _)
  have htargetnn : (0 : ℝ) ≤ 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (Sub44Propagation.tau44_pos hτ₁pos hK (r + 1)).le) (Nat.cast_nonneg _)
  have heqN : (N : ℝ) * (((S.card : ℝ) / (N : ℝ)) / 2)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (((S.card : ℝ) / (N : ℝ))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) * ((N : ℝ) / 2) := by
    field_simp
  have heqατ : ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (((S.card : ℝ) / (N : ℝ))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        * Sub44Propagation.tau44 τ₁ K r := by ring
  rw [heqN, heqατ] at hNum
  have hατle : (((S.card : ℝ) / (N : ℝ))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        * Sub44Propagation.tau44 τ₁ K r
      ≤ (((S.card : ℝ) / (N : ℝ))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) * ((N : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hτle hαgoodnn
  have hCmainle : Cmain ≤ 0 := by linarith [hNum, htargetnn, hατle]
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr
  have hατnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn (Sub44Propagation.tau44_pos hτ₁pos hK r).le)
      (Nat.cast_nonneg _)
  unfold part216
  linarith [hmain, hMain, hCmainle, hατnn]

/-- **`TriplePerFibre218 ⇒ TripleTau218`**: per-fibre
`|M_D|·Triple_y ≥ (3/4)|S||E_y|²` gives
`(3/4)α|E_y| ≤ (|M_D|/N)·Triple_y/|E_y|` fibrewise; summing and using
`Σα|E_y| ≥ ατ(r)#good` gives `TripleTau218`. -/
theorem tripleTau218_of_triplePerFibre218 {N : ℕ} [NeZero N] (_hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ))
    (hper : TriplePerFibre218 S τ₁ K D) :
    TripleTau218 S τ₁ K D := by
  classical
  intro r hr
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr
  have hmain3 := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [Finset.mul_sum] at hmain3
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (3 / 4) * (((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        ≤ (((mainSet215 D).card : ℝ) / (N : ℝ))
          * (tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹) := by
    intro y hy
    have hp := hper r hr y hy
    by_cases hE : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · simp [hE]
    · have hfactor : (0 : ℝ) ≤ ((N : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by positivity
      have hmul := mul_le_mul_of_nonneg_right hp hfactor
      have heqL : (3 / 4) * (((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
          = ((3 / 4) * (S.card : ℝ)
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
            * ((N : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
        field_simp
      have heqR : (((mainSet215 D).card : ℝ) / (N : ℝ))
            * (tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
          = (((mainSet215 D).card : ℝ)
              * tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D)
            * ((N : ℝ) * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
        field_simp
      rw [heqL, heqR]
      exact hmul
  calc (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (3 / 4) * (((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := hmain3
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((mainSet215 D).card : ℝ) / (N : ℝ))
            * (tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹) :=
        Finset.sum_le_sum hterm
    _ = ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D := by
        unfold weightedTriple218
        rw [Finset.mul_sum]

/-! ## §5. Sufficiency: `TripleTau218` + tail gain `⇒ Rem216 ⇒ AvgPair` -/

/-- Target bound `2τ(r+1)#good ≤ ½ατ(r)#good` under `2 ≤ αK`
(copied from Sub216 `rem216_of_tailGain_signed216`). -/
theorem target_le_half218 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (hαK : (2 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (1 / 2) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hτrpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hK r
  have hfactor : Sub44Propagation.tau44 τ₁ K r / K
      ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 2 := by
    rw [div_le_iff₀ hK]
    have h1 : Sub44Propagation.tau44 τ₁ K r * 1
        ≤ Sub44Propagation.tau44 τ₁ K r
            * (((S.card : ℝ) / (N : ℝ)) * K / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hαK]) hτrpos.le
    calc Sub44Propagation.tau44 τ₁ K r
        = Sub44Propagation.tau44 τ₁ K r * 1 := by ring
      _ ≤ Sub44Propagation.tau44 τ₁ K r
            * (((S.card : ℝ) / (N : ℝ)) * K / 2) := h1
      _ = ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 2 * K := by ring
  rw [two_mul_tau44_succ215 hK hr]
  calc Sub44Propagation.tau44 τ₁ K r / K
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 2)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ = (1 / 2) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring

/-- **Sufficiency at level `r`**: `TripleTau218` (level form,
`Part216 ≥ ¾ατ(r)#good`) + tail gain (A) `TailCS216 ≤ ¼ατ(r)#good`
under `2 ≤ αK` imply `Rem216` at level `r`. This replaces Sub216's
use of `SignedMain216` by the strictly weaker `TripleTau218`. -/
theorem rem216_level_of_tripleTau_tailGain218 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ))
    (hαK : (2 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hTriple : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ part216 S τ₁ K r D)
    (hA : tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        + tail216 S τ₁ K r D ≤ part216 S τ₁ K r D := by
  classical
  have htarget := target_le_half218 hτ₁pos hK hr hαK
  have htail : tail216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    le_trans (by unfold tail216; exact min_le_left _ _) hA
  linarith [htarget, htail, hTriple]

/-- **Averaged pair bound at level `r` from `TripleTau218` + tail gain**
(via `Rem216` and Sub216 `avgPair_level_of_rem216`). -/
theorem avgPair_level_of_tripleTau_tailGain218 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2)
    (hαK : (2 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hTriple : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ part216 S τ₁ K r D)
    (hA : tailCS216 S τ₁ K r D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
  avgPair_level_of_rem216 hNodd hSpos hτ₁pos hK hr D hDtail
    (rem216_level_of_tripleTau_tailGain218 hτ₁pos hK hr D hαK hTriple hA)

/-- `Rem216` at every level `1 ≤ r` from `TripleTau218` + `TailGain216`
under `2 ≤ αK` (converting the triple form to `Part216` form via §1). -/
theorem rem216_of_tripleTau218_tailGain216 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hαK : (2 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hTriple : TripleTau218 S τ₁ K D) (hA : TailGain216 S τ₁ K D) :
    ∀ r : ℕ, 1 ≤ r →
      2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          + tail216 S τ₁ K r D ≤ part216 S τ₁ K r D := by
  classical
  intro r hr
  have hTriplePart := (tripleTau218_iff_part218 hNodd S τ₁ K D).mp hTriple r hr
  exact rem216_level_of_tripleTau_tailGain218 hτ₁pos hK hr D hαK hTriplePart (hA r hr)

/-! ## §6. Produced-scale scale facts and assembly to `OffDiagPair214` -/

/-- Produced scale: `τ₁ = tau1Canon S ≤ |S|/2 ≤ N/2`, from
`midRepSum44 S ≤ |S|²` (Sub57 `midRepSum44_le_sq_card`, the proof behind
`tau1Canon_le_card` strengthened by the factor `2`). -/
theorem tau1Canon_le_half_N218 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Sub57FinalAssembly.tau1Canon S ≤ (N : ℝ) / 2 := by
  classical
  have hScardle : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  by_cases hS0 : S.card = 0
  · have hSeq : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSeq
    simp [Sub57FinalAssembly.tau1Canon, Sub44Propagation.midRepSum44]
    linarith [hScardle]
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hle := Sub57FinalAssembly.midRepSum44_le_sq_card (T := S)
    have hprod_le : (S.card : ℝ) * (S.card : ℝ) ≤ (N : ℝ) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hScardle (Nat.cast_nonneg _)
    have hpos : (0 : ℝ) < 2 * (S.card : ℝ) := by
      apply mul_pos (by norm_num)
      exact_mod_cast hSpos
    unfold Sub57FinalAssembly.tau1Canon
    rw [div_le_iff₀ hpos]
    nlinarith [hle, hprod_le]

/-- `τ(r) ≤ N/2` for `1 ≤ r` from `τ₁ ≤ N/2` and `2K ≥ 1`
(denominator `(2K)^(r-1) ≥ 1`). -/
theorem tau44_le_half_N218 {N : ℕ} [NeZero N] {τ₁ K : ℝ}
    (hτ₁nn : 0 ≤ τ₁) (hτ₁le : τ₁ ≤ (N : ℝ) / 2) (hK2 : 1 ≤ 2 * K) (r : ℕ) :
    Sub44Propagation.tau44 τ₁ K r ≤ (N : ℝ) / 2 := by
  classical
  have hden : (1 : ℝ) ≤ (2 * K) ^ (r - 1) := one_le_pow₀ hK2
  have hdiv : τ₁ / (2 * K) ^ (r - 1) ≤ τ₁ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 * K) ^ (r - 1))]
    calc τ₁ = τ₁ * 1 := by ring
      _ ≤ τ₁ * (2 * K) ^ (r - 1) := mul_le_mul_of_nonneg_left hden hτ₁nn
  unfold Sub44Propagation.tau44
  exact le_trans hdiv hτ₁le

/-- **Produced-tuple assembly**: `TripleTau218` + `TailGain216`
(with `D`, `hDtail` from Sub215 `exists_chang215`, and `αK ≥ 8` proved
in Sub216) imply `OffDiagPair214` at produced tuples, levels `r < kf`,
via §5 `Rem216` and Sub216 `offDiagPair_levels_of_rem216`. -/
theorem offDiagPair_levels_of_tripleTau_tailGain218 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 (X''.image f)) ψ‖
        ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
    (hTriple : TripleTau218 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) D)
    (hA : TailGain216 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) D) :
    ∀ r : ℕ, r < kf →
      (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1) - 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
            (((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  apply offDiagPair_levels_of_rem216 hprod D hDtail
  intro r hr1 _
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact rem216_of_tripleTau218_tailGain216 hNodd hτpos hKpos D (by linarith [hαK8])
    hTriple hA r hr1

end Erdos787Analytic.Sub218SignedMain

#print axioms Erdos787Analytic.Sub218SignedMain.errPart215_mainSet215_eq_triple218
#print axioms Erdos787Analytic.Sub218SignedMain.part216_eq_weightedTriple218
#print axioms Erdos787Analytic.Sub218SignedMain.pairCosetCount_le_tripleCount218
#print axioms Erdos787Analytic.Sub218SignedMain.pairEnergy_le_tripleCount218
#print axioms Erdos787Analytic.Sub218SignedMain.part216_ge_pairCoset218
#print axioms Erdos787Analytic.Sub218SignedMain.part216_ge_pairEnergy218
#print axioms Erdos787Analytic.Sub218SignedMain.tripleTau218_of_signedMain218
#print axioms Erdos787Analytic.Sub218SignedMain.part216_ge_of_hMainAll218
#print axioms Erdos787Analytic.Sub218SignedMain.tripleTau218_of_triplePerFibre218
#print axioms Erdos787Analytic.Sub218SignedMain.rem216_level_of_tripleTau_tailGain218
#print axioms Erdos787Analytic.Sub218SignedMain.avgPair_level_of_tripleTau_tailGain218
#print axioms Erdos787Analytic.Sub218SignedMain.rem216_of_tripleTau218_tailGain216
#print axioms Erdos787Analytic.Sub218SignedMain.tau1Canon_le_half_N218
#print axioms Erdos787Analytic.Sub218SignedMain.tau44_le_half_N218
#print axioms Erdos787Analytic.Sub218SignedMain.offDiagPair_levels_of_tripleTau_tailGain218
