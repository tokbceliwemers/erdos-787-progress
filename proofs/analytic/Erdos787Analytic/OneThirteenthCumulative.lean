import Erdos787Analytic.OneThirteenthScale
import Erdos787Analytic.ConfigurationExtraction
import Erdos787Analytic.ConfigurationCount
import Erdos787Analytic.SamplerTailInterface
import Erdos787Analytic.ChernoffStep
import Erdos787Analytic.HoeffdingBernoulli
import Erdos787Analytic.BoundedMGF
import Erdos787Analytic.SubGaussianProduct
import Erdos787Analytic.SamplerBernsteinTail
import Erdos787Analytic.SamplerEmpiricalBernstein
import Erdos787Analytic.SamplerTupleCounting
import Erdos787Analytic.SamplerMomentBound
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BohrCovering
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.FourierSmoothing
import Erdos787Analytic.RelativeChang
import Erdos787Analytic.RelativeEntropy
import Erdos787Analytic.RelativeCloseness
import Erdos787Analytic.RelativeMeasure
import Erdos787Analytic.BohrWeight
import Erdos787Analytic.SandersAssembly
import Erdos787Analytic.SamplerAverage
import Erdos787Analytic.SamplerAssembly
import Erdos787Analytic.A5DefectInterface
import Erdos787Analytic.FiniteFourier
import Erdos787Analytic.FourierConvolution
import Erdos787Analytic.ChangDissociated
import Erdos787Analytic.FiniteEntropy
import Erdos787Analytic.CoordinateFibers
import Erdos787Analytic.ChangEntropyIncrement
import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub148DyadicChain
import Erdos787Analytic.Sub154FreshGamma
import Erdos787Analytic.Sub156HlogpGap
import Erdos787Analytic.Sub160AlignedIteration
import Erdos787Analytic.Sub162FuelBound
import Erdos787Analytic.Sub161HstepDischarge
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub168Iteration162
import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub171Hp1Int
import Erdos787Analytic.Sub179Mid167
import Erdos787Analytic.Sub180KhypAvg
import Erdos787Analytic.Sub181HtHrep
import Erdos787Analytic.Sub183HmcardHunif
import Erdos787Analytic.Sub201FinalG
import Erdos787Analytic.Sub248AssemblyTA
import Erdos787Analytic.Sub262AssemblyB
import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub308Mink2
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub302KmAssembly

/-!
# Cumulative conditional 1/13 statement

This module assembles the machine-checked links of the `1/13` chain into one
conditional theorem.  The links are:

* `OneThirteenthScale.one_thirteenth_lower_bound`: from the named analytic
  input `HasOneThirteenthTransfer` (the near-ambient transfer output of the
  synthesis) and a scale choice, the final exponent
  `(log n)^(14/13) (log log n)^(-22/13)`;
* `ConfigurationExtraction.exists_injective_of_card_gt`: from a configuration
  count exceeding the collision reserve, an injective midpoint-good tuple;
* `ConfigurationCount.configuration_count_lower`: the sequential
  configuration count with per-level densities `β`.

Every remaining analytic input is an explicit named hypothesis; no axiom is
introduced and no analytic theorem (Beker A.5, Chang--Sanders, the
conditioned trichotomy, or the SSV transfer) is asserted.  Consequently this
is a conditional statement, not a proof of the `1/13` bound from first
principles.
-/

/-!
Sub178 integration note (scratch copy of the sub174 split, not yet adopted):

* Imports added for the separate modules `Sub161HstepDischarge`,
  `Sub166AssemblyScale`, `Sub168Iteration162`, `Sub169Hp1Midpoint`,
  `Sub171Hp1Int`.  (`Sub162FuelBound` was already imported by sub174;
  `MidpointCount` already provides the spliced Sub163'/Sub165/
  Sub172/Sub173/Sub176 headlines.)
* 17 conjuncts appended at the tail of the B half (and, identically, at
  the tail of the combiner statement, whose text is A-text followed by
  B-text): iteration161, fuel_bound162, corollary162,
  gram_dichotomy163_or, blocks_bridge165_of_sub80,
  config_with_blocks165, final_conditional166, iteration162, hp1_169,
  final_conditional169, hp1_171, hp1_171_exp, prodcompare_refuted172,
  gram_from_graph172', embed_midpoint173, perIndexCond176,
  bonferroni176.  Each statement is spliced in before the existing
  `))) :=` anchor by closing the previous last conjunct and joining
  with `∧ (...)` at top level, keeping the closing paren; each new
  conjunct is individually paren-balanced and the B/combiner
  statement segments remain paren-balanced to 0.
* Split accounting shifts only in B: A stays conjuncts 1-173,
  B grows 174-345 (172) to 174-362 (189), total 345 -> 362.
  The combiner proof projection line is therefore updated in
  accounting but NOT in syntax: in the sub174 split it is
  `exact ⟨hA.1, ..., hA.<173rd>, hB⟩` (173 `hA.` projections plus
  the single terminal component `hB`, the whole B conjunction);
  with B (and the combiner statement tail) extended identically,
  `hB` now denotes the 189-conjunct B conjunction, so the line
  needs no textual change.  The B proof tuple gains the 17 matching
  components after `Sub160AlignedIteration.iteration160`.
Adopted from the Sub178 scratch integration; the 17 new conjuncts were
elaboration-checked in isolation before adoption.
-/

/-!
Sub189 integration note (scratch patch, not yet adopted):

* Imports added for the separate modules `Sub179Mid167`,
  `Sub180KhypAvg`, `Sub181HtHrep`, `Sub183HmcardHunif`.
  (Namespaces: `Sub180KHyp`, `Sub181HtHrep`, `Sub183HMcardHunif`.)
* 14 conjuncts appended at the tail of the B half (and, identically, at
  the tail of the combiner statement): not_mid167Hyp179,
  mid167_of_small179, mid167_of_localized_uniform_translated179,
  not_kHyp176_180, graph_count180, gram_of_avgPerIndex180,
  avgPerIndex180_at_z3, sub80_with_ht181, hRep166_stage181,
  final_conditional_stage181_exp, p_le_mul_pow_rho0160_factor8_183,
  not_hMcard8_singleton1009, ternary_not_hUnif183,
  init160_weak_and_half183.  Each statement is spliced in after the
  previous last conjunct (bonferroni176, unfolded) by closing it and
  joining with a top-level conjunction, keeping the closing anchor;
  each new conjunct is individually paren-balanced and the B/combiner
  statement segments remain paren-balanced to 0.
* Split accounting shifts only in B: A stays conjuncts 1-173,
  B grows 174-362 (189) to 174-376 (203), total 362 -> 376.
  The combiner proof projection line is unchanged in syntax: `hB`
  now denotes the 203-conjunct B conjunction.  The B proof tuple
  gains the 14 matching components after
  `Sub176Bonferroni.bonferroni176`.
-/

/-!
Sub281 integration note (integrated; was drafted in scratch as
`sub281_cumulative.lean` under namespace `Sub281Cumulative` to avoid
duplicate-declaration clash with the in-tree oleans, then renamed back
to `Erdos787Analytic` on integration):
* Imports added for the separate modules `Sub201FinalG`,
  `Sub248AssemblyTA`, `Sub262AssemblyB`, `Sub366Bridge`,
  `Sub361Capstone6`, `Sub317Sampling`, `Sub308Mink2`,
  `Sub338PrimeStrong`, `Sub334IiivFix`, `Sub330M1aResid`,
  `Sub302KmAssembly`.
* 11 conjuncts appended at the tail of the B half (and, identically, at
  the tail of the combiner statement): final_lower_bound201_explicit,
  g787_lower_boundTA248, g787_lower_boundB257, integer_bound,
  kmInput230le_unconditional277, lpSampling267_proved268,
  exists_succMinData264C266, log_T271Strong273_le273,
  iiiV270_proved_c0, m1a_closed271, kmInput230_of_inputs265.
  Each statement is spliced in after the previous last conjunct by
  joining with a top-level conjunction before the `:=` anchor;
  each new conjunct is individually paren-balanced.
* Split accounting shifts only in B: A stays conjuncts 1-173,
  B grows 174-376 (203) to 174-387 (214), total 376 -> 387.
  The combiner proof projection line is unchanged in syntax: `hB`
  now denotes the 214-conjunct B conjunction.  The B proof tuple
  gains the 11 matching components after
  `Sub183HMcardHunif.init160_weak_and_half183`.
-/

namespace Erdos787Analytic

open Classical
open scoped Pointwise

set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
/-- Cumulative conditional `1/13` statement. -/
theorem one_thirteenth_cumulative_A174
    {x M C : ℝ} (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (htransfer : HasOneThirteenthTransfer C x M)
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : (r : ℕ) → (Fin r → G) → G → Prop)
    (β : (r : ℕ) → Fin r → ℝ) (hβ0 : ∀ r j, 0 ≤ β r j)
    (k : ℕ)
    (hP : ∀ r < k, ∀ y ∈ goodTuples P r,
      (∏ j : Fin r, β r j) * (Fintype.card G : ℝ) ≤
        2 * ((Finset.univ.filter (fun a => P r y a)).card : ℝ))
    (S : Finset (Fin k → G))
    (hS : k * k * Fintype.card G ^ (k - 1) < S.card)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    {p : ℕ} (hp : 1 ≤ p) {Kt ζ : ℝ} (hK0 : 0 ≤ Kt) (hζ : 0 < ζ)
    (hmoment : EmpiricalTailMoment w E p Kt) (hKζ : 2 * Kt ≤ ζ)
    (Z : Ω → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (hmgf : SubGaussianMGF w Z σ2)
    (p : unitInterval) {t' : ℝ} (ht' : 0 < t')
    (v : ℝ) {lam : ℝ} (hlam : |lam| ≤ 1) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0) (hv : v = ∑ ω, w ω * Z ω ^ 2)
    (hvupper : ∑ ω, w ω * Z ω ^ 2 ≤ v)
    (S' : Finset Ω) {eps : ℝ}
    (ha5 : BekerA5Output eps
      (∑ ω, w ω * (1 - (if ω ∈ S' then (1 : ℝ) else 0))))
    {t : ℝ} (ht : 0 < t)
    (h2v : 0 < ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    (ht2 : t ≤ ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    {a5d a5c pairing smoothed nu delta aa kk : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (haa : 0 < aa) (hkk0 : 0 ≤ kk)
    (hd : 1 - eps / 8 ≤ a5d) (hc : 1 + 3 * eps / 4 ≤ a5c)
    (hpair : a5d * a5c ≤ pairing)
    (hvar : |smoothed - pairing| ≤ (nu + delta) * kk)
    (hsum : nu + delta ≤ eps * aa / 32) (hkk : kk ≤ 1 / aa)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (fH : H → ℂ) {eta : ℝ} (heta : 0 < eta)
    (gH : H → ℂ) (aH : H) (rH : ℕ) :
      ((1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∃ t ∈ S, Function.Injective t) ∧
      ((∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) *
          (Fintype.card G : ℝ) ^ k ≤
        2 ^ k * ((goodTuples P k).card : ℝ)) ∧
      ((1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω ≤
        Real.exp (-(t ^ 2) / (2 * σ2))) ∧
      (∑ b ∈ Finset.univ.filter
          (fun b : Bool => t' ≤ (if b then (1 : ℝ) else 0) - (p : ℝ)),
          (if b then (p : ℝ) else 1 - (p : ℝ)) ≤ Real.exp (-2 * t' ^ 2)) ∧
      (∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v)) ∧
      SamplerDefectConclusion eps (∑ ω ∈ S', w ω) ∧
      SubGaussianMGF (fun p : Ω × Ω => w p.1 * w p.2)
        (fun p => Z p.1 + Z p.2) (σ2 + σ2) ∧
      (∑ x ∈ Finset.univ.filter
          (fun x : Fin 1 → Ω => t ≤ sumCoordinate (fun _ : Fin 1 => Z) x),
          productWeight (fun _ : Fin 1 => w) x ≤
        Real.exp (-(t ^ 2) /
          (2 * (∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)))) ∧
      (∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v)) ∧
      SubGaussianMGFOn w Z (2 * v) 1 ∧
      (1 + eps / 2 ≤ smoothed) ∧
      (∀ x : H, fH x =
        ∑ ψ : AddChar H ℂ, fourierCoeff fH ψ * ψ x) ∧
      (∑ ψ : AddChar H ℂ, ‖fourierCoeff fH ψ‖ ^ 2 =
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (((Finset.univ.filter
          (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖)).card : ℝ) *
            eta ^ 2 ≤
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ ψ : AddChar H ℂ, fourierCoeff (convExp fH gH) ψ =
        fourierCoeff fH ψ * fourierCoeff gH ψ) ∧
      (∀ ψ : AddChar H ℂ,
        fourierCoeff (fun z => fH (z - aH)) ψ =
          (starRingEnd ℂ) (ψ aH) * fourierCoeff fH ψ) ∧
      (∀ (r : ℕ) (ψ : AddChar H ℂ),
        fourierCoeff (iterConv fH r) ψ = (fourierCoeff fH ψ) ^ r) ∧
      (∀ ψ : AddChar H ℂ, ‖fourierCoeff fH ψ‖ ≤ 1 / 2 →
        ‖fourierCoeff (iterConv fH rH) ψ‖ ≤ (1 / 2) ^ rH) ∧
      (∃ D : Finset (AddChar H ℂ),
        D ⊆ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) ∧
        DissociatedSet D ∧
        (∀ D' : Finset (AddChar H ℂ),
          D' ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) →
          DissociatedSet D' → D ⊆ D' → D' = D) ∧
        (∀ χ ∈ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖),
          χ ∈ AddSubgroup.closure (↑D : Set (AddChar H ℂ)))) ∧
      (∀ D : Finset (AddChar H ℂ),
        D ⊆ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) →
        DissociatedSet D →
        2 ^ D.card ≤ Fintype.card H ∧
        D.card ≤ Nat.log2 (Fintype.card H) ∧
        (D.card : ℝ) * eta ^ 2 ≤
          (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ D : Finset (AddChar H ℂ), DissociatedSet D →
        ∑ S ∈ D.powerset, ‖fourierCoeff fH (∑ ψ ∈ S, ψ)‖ ^ 2 ≤
          (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ A : Finset H, A.Nonempty →
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖densityOfSubset A x‖ ^ 2 =
          (Fintype.card H : ℝ) / (A.card : ℝ)) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ γ : AddChar H ℂ,
        ‖fourierCoeff (densityOfSubset A) γ‖ ≤ 1) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ γ δ : AddChar H ℂ,
        (1 + ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
            (1 + ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ≤
          ‖fourierCoeff (densityOfSubset A) 0‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) (γ + δ)‖ ^ 2) ∧
      (∀ (A : Finset H), A.Nonempty →
        (∀ (D' : Finset (AddChar H ℂ)) (γ : AddChar H ℂ),
          γ ∉ D' → DissociatedSet (insert γ D') →
          (‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
              (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ≤
            ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) →
        ∀ D : Finset (AddChar H ℂ), DissociatedSet D →
          ∏ ψ ∈ D, (1 + ‖fourierCoeff (densityOfSubset A) ψ‖ ^ 2 / 2) ≤
            ∑ S ∈ D.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ∧
      (∀ (A : Finset H) (D' : Finset (AddChar H ℂ)) (γ : AddChar H ℂ),
        (∑ S ∈ D'.powerset,
            ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2 ≤ 2) →
        (‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
            (∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ≤
          ∑ S ∈ D'.powerset,
            ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ), γ ∉ D' → DissociatedSet (insert γ D') →
          ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ) -
                (starRingEnd ℂ) (fourierCoeff (densityOfSubset A) γ) *
                  fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ), γ ∉ D' → DissociatedSet (insert γ D') →
          (Real.sqrt (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) -
              ‖fourierCoeff (densityOfSubset A) γ‖ *
                Real.sqrt (∑ S ∈ D'.powerset,
                  ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2)) ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ),
          ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ) -
                fourierCoeff (densityOfSubset A) γ *
                  fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ),
          (Real.sqrt (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) -
              ‖fourierCoeff (densityOfSubset A) γ‖ *
                Real.sqrt (∑ S ∈ D'.powerset,
                  ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2)) ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 → 0 ≤ relEntropy p q) ∧
      (∀ D' : Finset (AddChar H ℂ), DissociatedSet D' →
        entropy (fun χ => if χ ∈ D'.powerset.image (fun S => ∑ ψ ∈ S, ψ)
            then ((2 ^ D'.card : ℝ))⁻¹ else 0) =
          (D'.card : ℝ) * Real.log 2) ∧
      (∀ x : ℝ, 1 ≤ x → 2 * (x - 1) / (x + 1) ≤ Real.log x) ∧
      (∀ (b a1 a2 : ℝ), 0 < b → b < 1 → 0 < a1 → a1 < a2 → a2 < 1 →
        Real.log (a1 * (1 - b) / (b * (1 - a1))) - 4 * (a1 - b) ≤
          Real.log (a2 * (1 - b) / (b * (1 - a2))) - 4 * (a2 - b)) ∧
      (∀ (a b : ℝ), 0 < b → b < 1 → 0 < a → a < 1 →
        2 * (a - b) ^ 2 ≤
          a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        (∑ i, |p i - q i|) ^ 2 / 2 ≤ relEntropy p q) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        ∀ z : H → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∑ i, (q i : ℂ) * z i) = 0 →
          ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2 ≤ relEntropy p q) ∧
      (∀ (p : H → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ z : H → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∑ i, z i) = 0 →
          entropy p ≤
            Real.log (Fintype.card H) - ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ),
        ((Finset.univ.image (coordMap γ)).card * (coordKer γ).card =
          Fintype.card H) ∧
        (∀ v ∈ Finset.univ.image (coordMap γ),
          (∑ _x ∈ Finset.univ.filter (fun x => coordMap γ x = v),
              ((Fintype.card H : ℝ))⁻¹) =
            (((Finset.univ.image (coordMap γ)).card : ℝ))⁻¹)) ∧
      (∀ (Φ : H → H) (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        relEntropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)
          (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), q i) ≤
          relEntropy p q) ∧
      (∀ (A : Finset H), A.Nonempty →
        relEntropy (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0)
          (fun _ => ((Fintype.card H : ℝ))⁻¹) =
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ Z : H → ℂ,
          ‖∑ i, (p i : ℂ) * Z i‖ ^ 2 ≤
            ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ Z : H → ℂ, (∀ i, ‖Z i‖ ≤ 1) →
        (∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), Z i = 0) →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            entropy (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
              p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j))) ≤
          ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
            (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) ∨ (∀ y ∈ coordKer γ, δ y = 1)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) →
        ∀ v, ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x = 0) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∀ y ∈ coordKer γ, δ y = 1) →
        ∀ x z : H, coordMap γ z = coordMap γ x → δ z = δ x) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (Z : H → τ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        entropy (fun q : κ × τ =>
            ∑ i ∈ Finset.univ.filter (fun i => Φ i = q.1 ∧ Z i = q.2), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) +
            ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              entropy (fun z =>
                (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ Z i = z), p i) /
                  (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x0 : H),
        (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ =
          (coordKer γ).image (fun y => δ x0 * δ y)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x0 : H),
        ((Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ).card =
          ((coordKer γ).image δ).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ x0 : H,
        ∑ z ∈ (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ,
          z = 0) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) →
        entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) ≤
          entropy p) ∧
      (∀ (τ : Type) [Fintype τ] [DecidableEq τ] (p : H → ℝ),
        (∀ i, 0 ≤ p i) → ∀ (B : Finset H) (Z : H → τ),
        0 < ∑ i ∈ B, p i →
        entropy (fun z => (∑ i ∈ B.filter (fun i => Z i = z), p i) /
            (∑ i ∈ B, p i)) ≤
          entropy (fun i : B => p i / (∑ j ∈ B, p j))) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (W : H → τ) (U : H → ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, ‖U i‖ ≤ 1) →
        (∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), U i = 0) →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            entropy (fun z =>
              (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ W i = z), p i) /
                (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ≤
          ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
            (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * U i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ v : (Finset.univ.image (coordMap γ)),
            (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
              Real.log ((Finset.univ.filter
                (fun i => coordMapImage γ i = v)).card)) =
          Real.log ((coordKer γ).card : ℝ)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖∑ i, (p i : ℂ) * (starRingEnd ℂ) (δ i)‖ ^ 2 / 2) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ δ : AddChar H ℂ,
        (∑ x, (((if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
            (starRingEnd ℂ) (δ x)) =
          fourierCoeff (densityOfSubset A) δ) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (e : κ → τ), Function.Injective e →
        ∀ (p : H → ℝ), (∀ i, 0 ≤ p i) →
        entropy (fun t => ∑ i ∈ Finset.univ.filter
            (fun i => e (Φ i) = t), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => Φ i = v), p i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x : H),
        coordMap (Fin.snoc γ δ) x = Fin.snoc (coordMap γ x) (δ x)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (coordKer γ).card =
          ((coordKer γ).image δ).card * (coordKer (Fin.snoc γ δ)).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (Finset.univ.image (coordMap (Fin.snoc γ δ))).card =
          (Finset.univ.image (coordMap γ)).card *
            ((coordKer γ).image δ).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        Real.log ((coordKer γ).card : ℝ) =
          Real.log (((coordKer γ).image δ).card : ℝ) +
            Real.log ((coordKer (Fin.snoc γ δ)).card : ℝ)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∀ y ∈ coordKer γ, δ y = 1) → ∀ (p : H → ℝ), (∀ i, 0 ≤ p i) →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i)) ∧
      (∀ (q : H → ℝ) (s : Finset H), (∀ i ∉ s, q i = 0) →
        entropy q = entropy (fun i : s => q i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
            entropy (fun z : (Finset.univ.image δ) =>
              (∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v ∧ charImage δ i = z), p i) /
                (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i))) ≤
          Real.log (((coordKer γ).image δ).card : ℝ) -
            (1 / 2) * ∑ v, (∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter
                  (fun i => coordMapImage γ i = v),
                  (p i : ℂ) * (starRingEnd ℂ) (δ i)) /
                ((∑ i ∈ Finset.univ.filter
                  (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log (((coordKer γ).image δ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (p : H → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 0 ≤ entropy p) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ) (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v),
            (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
          (∑ i, activeFourierTerm γ A i) ≤
            Real.log (((Finset.univ.image (coordMap γ)).card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [Nonempty κ] (p : κ → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        relEntropy p (fun _ => ((Fintype.card κ : ℝ))⁻¹) =
          Real.log (Fintype.card κ : ℝ) - entropy p) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) -
            entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        (∑ i, activeFourierTerm γ A i) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        ∀ η : ℝ, 0 ≤ η →
        (∀ i, η ≤ ‖fourierCoeff (densityOfSubset A) (γ i)‖) →
        (∑ i, activeIndicator γ i) * (η ^ 2 / 2) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [Nonempty κ] (q : κ → ℝ),
        (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → ∀ (z : κ → ℂ),
        (∀ i, ‖z i‖ = 1) → (∑ i, z i) = 0 → ∀ c : ℂ, ‖c‖ = 1 →
        (1 + ‖∑ i, (q i : ℂ) * (starRingEnd ℂ) (z i)‖ ^ 2) /
            (Fintype.card κ : ℝ) ≤
          ∑ i, (q i) ^ 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
          chiSq (Fin.snoc γ δ) A - chiSq γ A) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        Function.Injective γ → (∀ i, γ i ≠ 0) → δ ≠ 0 →
        (∀ i, δ ≠ γ i) → (∀ y ∈ coordKer γ, δ y = 1) →
        ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) +
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 ≤
          chiSq γ A / 2) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ), Function.Injective γ →
        (∀ i, γ i ≠ 0) → ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
          chiSq γ A / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        chiSq γ A + 1 ≤ (Fintype.card H : ℝ) / (A.card : ℝ)) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ), Function.Injective γ →
        (∀ i, γ i ≠ 0) → ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ)) + chiSq γ A / 2) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (σ : Finset (AddChar H ℂ)),
        DissociatedSet σ →
        (∑ γ ∈ σ, ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2) ≤
          2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (σ : Finset (AddChar H ℂ)),
        DissociatedSet σ → ∀ (η : ℝ), 0 ≤ η →
        (∀ γ ∈ σ, η ≤ ‖fourierCoeff (densityOfSubset A) γ‖) →
        (σ.card : ℝ) * η ^ 2 ≤
          2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (η : ℝ), 0 ≤ η →
        ∃ D : Finset (AddChar H ℂ),
          D ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖) ∧
          DissociatedSet D ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖),
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar H ℂ))) ∧
          (D.card : ℝ) * η ^ 2 ≤
            2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω' → ℝ),
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ (Y : Ω' → ℝ),
        (∀ a, 0 ≤ Y a) → (∀ a, Y a ≤ 1) → ∀ {f : ℝ}, (∑ a, w a * Y a = f) →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u τ : ℝ}, 0 ≤ u → u ≤ 1 → 0 < τ →
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω' =>
            τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0),
            productWeight (fun _ => w) x ≤
          2 * Real.exp (-(m : ℝ) * u * τ)) ∧
      (∀ {u fx fxt fa0 eax eax0 : ℝ}, u < 1 →
        |fa0 - fx| ≤ u * fx + eax0 → |fa0 - fxt| ≤ u * fxt + eax →
        fxt ≤ ((1 + u) / (1 - u)) * fx + (eax0 + eax) / (1 - u)) ∧
      (∀ {u ε : ℝ} {F : ℕ → ℝ} {r : ℕ}, 0 ≤ u → u ≤ 1 / 2 → 0 ≤ ε → 1 ≤ r →
        (∀ j, F (j + 1) ≤ ((1 + u) / (1 - u)) * F j +
          (2 * (ε / (1000 * (r : ℝ)))) / (1 - u)) →
        ((1 + u) / (1 - u)) ^ r ≤ 3 / 2 → F 0 ≤ ε / 16 → 0 ≤ F 0 → F r ≤ ε / 8) ∧
      (∀ {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α},
        s.Nonempty → ∀ (φ : α → β),
        ∃ b ∈ s.image φ, (s.card : ℝ) ≤
          ((s.image φ).card : ℝ) * ((s.filter (fun a => φ a = b)).card : ℝ)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
        {Good : Finset (Fin m → G)} {B0 : Finset G},
        B0.Nonempty → Good.Nonempty → ∀ {U V : ℝ}, 0 < U →
        (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) ≤ U →
        V ≤ (Good.card : ℝ) →
        ∃ b ∈ (Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2),
          V / U ≤ ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) /
            (B0.card : ℝ)) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {w : Ω' → ℝ},
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ {E : Ω' → ℝ},
        (∀ a, 0 ≤ E a) → (∀ a, E a ≤ 1) → ∀ {s : ℝ}, 0 < s →
        ∀ {p : ℕ}, 1 ≤ p →
        (∀ τ : ℝ, 0 < τ →
          ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
            2 * Real.exp (-s * τ)) →
        ∑ a, w a * (E a) ^ p ≤ (120 * (p : ℝ) / s) ^ p) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω' → ℝ),
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ (Y : Ω' → ℝ),
        (∀ a, 0 ≤ Y a) → (∀ a, Y a ≤ 1) → ∀ {f : ℝ}, (∑ a, w a * Y a = f) →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        ∀ {p : ℕ}, 1 ≤ p →
        EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
          (fun x : Fin m → Ω' =>
            max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0)
          p (120 * (p : ℝ) / ((m : ℝ) * u))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 2 →
        ((ρ / 10) ^ Γ.card) * (Fintype.card H : ℝ) ≤
          ((bohrSet Γ ρ).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X.Nonempty → X ⊆ bohrSet Γ ρ → ∀ {γ : AddChar H ℂ}, γ ∈ Γ →
        ‖((X.card : ℂ))⁻¹ * (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - 1‖ ≤ ρ) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
          ‖fourierCoeff (densityOfSubset A2) χ‖) ≤
          (Fintype.card H : ℝ) /
            Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        ((bohrSet Γ (2 * ρ)).card : ℝ) ≤
          (10 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ →
        ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
          ∀ t : ℝ, ρ / 2 ≤ t → t ≤ ρ →
            ((bohrSet Γ t).card : ℝ) / t ^ Γ.card ≤
              ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' δ : ℝ}, 0 < ρ' → 0 < δ →
        δ ≤ 1 / (100 * (Γ.card : ℝ)) →
        ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) / ((1 + δ) * ρ') ^ Γ.card ≤
          ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card →
        ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) ≤
          (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ').card : ℝ)) ∧
      (∀ {s : Finset (ℝ × ℝ)} {A B : ℝ}, A ≤ B →
        (∀ p ∈ s, p.1 ≤ p.2) → CoversIcc s A B →
        ∃ u ⊆ s, (∀ p ∈ u, ∀ q ∈ u, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧
          (B - A) / 2 ≤ ∑ p ∈ u, (p.2 - p.1)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {κ : ℝ × ℝ → ℝ} (s : Finset (ℝ × ℝ))
        (hs : s.Nonempty),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ p.2) →
        (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) →
        (∀ p ∈ s, 0 ≤ κ p) →
        (∀ p ∈ s, κ p ≤ ((bohrSet Γ p.2).card : ℝ) / ((bohrSet Γ p.1).card : ℝ)) →
        ∏ p ∈ s, κ p ≤
          ((bohrSet Γ ((s.image Prod.snd).max' (hs.image Prod.snd))).card : ℝ) /
            ((bohrSet Γ ((s.image Prod.fst).min' (hs.image Prod.fst))).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ → ρ ≤ 2 →
        ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ') ∧
      (∀ {f : H → ℂ} {t x : H},
        ‖f (x + t) - f x‖ ≤ ∑ γ, ‖fourierCoeff f γ‖ * ‖γ t - 1‖) ∧
      (∀ {μX F : H → ℂ} {r : ℕ} {t x : H},
        ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
          ∑ γ, ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖) ∧
      (∀ {μX F : H → ℂ} {r : ℕ} {t x : H} {Spec : Finset (AddChar H ℂ)} {ν : ℝ},
        0 ≤ ν → (∀ γ, ‖fourierCoeff μX γ‖ ≤ 1) →
        (∀ γ ∈ Spec, ‖γ t - 1‖ ≤ ν) →
        (∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) →
        ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
          (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {σ : Finset (AddChar H ℂ)}, DissociatedSet σ →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ γ ∈ σ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (σ.card : ℝ) * δ ^ 2 ≤
          2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
            (Γ.card : ℝ) * Real.log (10 / ρ))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {δ : ℝ}, 0 ≤ δ →
        ∃ σ : Finset (AddChar H ℂ),
          σ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          DissociatedSet σ ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            χ ∈ AddSubgroup.closure (↑σ : Set (AddChar H ℂ))) ∧
          (σ.card : ℝ) * δ ^ 2 ≤
            2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
              (Γ.card : ℝ) * Real.log (10 / ρ))) ∧
      (∀ {B0 : Finset H} {K : ℝ} {Λ : Finset (AddChar H ℂ)}
          {c : AddChar H ℂ → ℝ} {ω : AddChar H ℂ → ℂ},
        B0.Nonempty → IsDissociatedWrt B0 K Λ →
        (∀ γ ∈ Λ, 0 ≤ c γ) → (∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) →
        ((B0.card : ℝ))⁻¹ *
            (∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
          Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ)) ∧
      (∀ {B0 X : Finset H}, X ⊆ B0 → X.Nonempty → B0.Nonempty →
        ∀ {Λ : Finset (AddChar H ℂ)}, IsDissociatedWrt B0 1 Λ →
        ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
          2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2) ∧
      (∀ {B0 X : Finset H}, X ⊆ B0 → X.Nonempty → B0.Nonempty →
        ∀ {Λ : Finset (AddChar H ℂ)}, IsDissociatedWrt B0 1 Λ →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (Λ.card : ℝ) * δ ^ 2 ≤
          2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {δ : ℝ}, 0 ≤ δ → ∀ {ν : ℝ}, 0 < ν →
        ∃ σ : Finset (AddChar H ℂ),
          σ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          DissociatedSet σ ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            χ ∈ AddSubgroup.closure (↑σ : Set (AddChar H ℂ))) ∧
          (σ.card : ℝ) * δ ^ 2 ≤
            2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
              (Γ.card : ℝ) * Real.log (10 / ρ)) ∧
          ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
            ((2 * σ.card + 2 : ℕ) : ℝ) * ρ' ≤ ν ∧
            ∀ γ ∈ Finset.univ.filter
                (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
              ∀ t ∈ bohrSet (Γ ∪ σ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ {w : H → ℝ} {K : ℝ} {Λ : Finset (AddChar H ℂ)}
          {c : AddChar H ℂ → ℝ} {ω : AddChar H ℂ → ℂ},
        (∀ x, 0 ≤ w x) → IsDissociatedWrtMeasure w K Λ →
        (∀ γ ∈ Λ, 0 ≤ c γ) → (∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) →
        (∑ x, w x * Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
          Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ)) ∧
      (∀ {w : H → ℝ} {X : Finset H} {c₀ K : ℝ} {Λ : Finset (AddChar H ℂ)},
        (∀ x, 0 ≤ w x) → X.Nonempty → 0 < c₀ → (∀ x ∈ X, c₀ ≤ w x) →
        IsDissociatedWrtMeasure w K Λ →
        ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
          2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K) ∧
      (∀ {w : H → ℝ} {X : Finset H} {c₀ K : ℝ} {Λ : Finset (AddChar H ℂ)} {δ : ℝ},
        (∀ x, 0 ≤ w x) → X.Nonempty → 0 < c₀ → (∀ x ∈ X, c₀ ≤ w x) →
        IsDissociatedWrtMeasure w K Λ → 0 ≤ δ →
        (∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (Λ.card : ℝ) * δ ^ 2 ≤
          2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K) ∧
      (∀ {w : H → ℝ} {S Δ : Finset (AddChar H ℂ)} {θ : ℝ} {ω : AddChar H ℂ → ℂ},
        (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
        (∀ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
          (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0) →
        0 ≤ θ → (∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ) →
        (∀ γ, ‖ω γ‖ ≤ 1) →
        (∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re))) ≤
          1 + θ * (2 : ℝ) ^ Δ.card) ∧
      (∀ {w : H → ℝ} {S Δ : Finset (AddChar H ℂ)} {θ : ℝ},
        (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
        (∀ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
          (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0) →
        0 ≤ θ → (∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ) →
        θ * (2 : ℝ) ^ Δ.card ≤ 1 →
        IsDissociatedWrtMeasure w (Real.log 2) Δ) ∧
      (∀ {S Spec : Finset (AddChar H ℂ)},
        ∃ Δ : Finset (AddChar H ℂ), Δ ⊆ Spec ∧ IsDissociatedModulo S Δ ∧
          (∀ Δ' : Finset (AddChar H ℂ), Δ' ⊆ Spec →
            IsDissociatedModulo S Δ' → Δ ⊆ Δ' → Δ' = Δ)) ∧
      (∀ {S Δ Spec : Finset (AddChar H ℂ)} {χ : AddChar H ℂ},
        IsDissociatedModulo S Δ →
        (∀ Δ' : Finset (AddChar H ℂ), Δ' ⊆ Spec →
          IsDissociatedModulo S Δ' → Δ ⊆ Δ' → Δ' = Δ) →
        Δ ⊆ Spec → (0 : AddChar H ℂ) ∈ S → (∀ φ ∈ S, -φ ∈ S) →
        χ ∈ Spec →
        ∃ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) ∧
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
          ∃ φ ∈ S, χ = (∑ γ ∈ Δ, ε γ • γ) + φ) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ} {m : ℕ} (x : H),
        0 ≤ bohrWeight Γ ρplus ρ' m x) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ},
        (bohrSet Γ ρplus).Nonempty → (bohrSet Γ ρ').Nonempty →
        ∀ {m : ℕ}, (∑ x, bohrWeight Γ ρplus ρ' m x) = 1) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ},
        (bohrSet Γ ρ').Nonempty → (0 : AddChar H ℂ) ∈ bohrLargeSpec Γ ρ') ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ} {ξ : AddChar H ℂ},
        ξ ∈ bohrLargeSpec Γ ρ' → (-ξ) ∈ bohrLargeSpec Γ ρ') ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ ρ' ρplus : ℝ} {m : ℕ},
        ρ + (m : ℝ) * ρ' ≤ ρplus → (bohrSet Γ ρ').Nonempty →
        ∀ {x : H}, x ∈ bohrSet Γ ρ →
        bohrWeight Γ ρplus ρ' m x = ((bohrSet Γ ρplus).card : ℝ)⁻¹) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ} {m : ℕ} {ξ : AddChar H ℂ},
        (bohrSet Γ ρplus).Nonempty → (bohrSet Γ ρ').Nonempty →
        ξ ∉ bohrLargeSpec Γ ρ' →
        ‖weightFourier (bohrWeight Γ ρplus ρ' m) ξ‖ ≤ (1 / 2 : ℝ) ^ m) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ},
        0 ≤ ρ' → IsRegularBohr Γ ρ' →
        ∀ {η : ℝ}, 0 < η → η ≤ 1 / (100 * (Γ.card : ℝ)) →
        ∀ {φ : AddChar H ℂ}, φ ∈ bohrLargeSpec Γ ρ' →
        ∀ {t : H}, t ∈ bohrSet Γ (η * ρ') →
        ‖φ t - 1‖ ≤ 400 * (Γ.card : ℝ) * η) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ},
        0 < ρ → ρ ≤ 2 → IsRegularBohr Γ ρ → 0 < (Γ.card : ℝ) →
        ∀ {X : Finset H}, X ⊆ bohrSet Γ ρ → X.Nonempty →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 →
        ∃ Δ : Finset (AddChar H ℂ),
          Δ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ =>
                δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          (Δ.card : ℝ) * δ ^ 2 ≤
            2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2 ∧
          ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
            ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
            ((ρ * ν * δ ^ 2) /
              (1000000 * (Γ.card : ℝ) ^ 2 *
                (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) /
                  (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ'' ∧
            ∀ γ ∈ Finset.univ.filter
                (fun ψ : AddChar H ℂ =>
                  δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
              ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) ∧
      (∀ {s t : Finset H} {E : H → ℝ} {p : ℕ} {ζ : ℝ},
        s ⊆ t → s.Nonempty → t.Nonempty → (∀ x ∈ t, 0 ≤ E x) →
        p ≠ 0 → 0 ≤ ζ →
        ((t.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p ≤ ζ ^ p →
        ((t.card : ℝ) / (s.card : ℝ)) ≤ Real.exp p →
        ((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x ≤ Real.exp 1 * ζ) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : Finset H} {wT : ι → ℝ}
          {E : ι → H → ℝ} {p : ℕ} {K ζ : ℝ},
        X.Nonempty → (∀ a, 0 ≤ wT a) → (∑ a, wT a) = 1 →
        (∀ a x, 0 ≤ E a x) → 0 ≤ K → 0 < ζ →
        (∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p) →
        2 * K ^ p ≤ ζ ^ p →
        (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
          (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p ≤ ζ ^ p), wT a) ∧
      (∀ {D Q B0 Bsharp : Finset H},
        D.Nonempty → B0.Nonempty → Bsharp.Nonempty →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        ∀ {p : ℕ}, 1 ≤ p → ∀ {ζ : ℝ}, 0 < ζ →
        2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p →
        ∃ b : Fin m → H, ∃ T ⊆ B0,
          (1 / 2) * (((D.card : ℝ)) /
            (((D ×ˢ B0).image (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) ∧
          ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
              ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤
            ζ ^ p ∧ (∀ j, b j - s ∈ D)) ∧
      (∀ {m : ℕ} {u : ℝ} {D Q Bsharp A1 : Finset H} {p : ℕ} {r : ℕ}
          {ε ζ : ℝ} {b : Fin m → H} {s0 : H} {T : Finset H} {t : ℕ → H},
        0 ≤ u → u ≤ 1 / 2 → p ≠ 0 → 1 ≤ r → 0 ≤ ε →
        ζ = ε / (1000 * (r : ℝ)) → 0 ≤ ζ →
        ((1 + u) / (1 - u)) ^ r ≤ 3 / 2 → s0 ∈ T →
        A1.Nonempty → Bsharp.Nonempty →
        ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤ Real.exp p →
        (∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤ ζ ^ p) →
        (∀ j < r, t j + s0 ∈ T) →
        (∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16 →
        ((A1.card : ℝ))⁻¹ *
          ∑ x ∈ A1, samplerF D Q (x + ∑ i ∈ Finset.range r, t i) ≤ ε / 8) ∧
      (∀ {D Q X A1 : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) →
        1 - ε / 8 ≤ ∑ tt : Fin r → H,
          productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ *
              ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)))) ∧
      (∀ {X : Finset H} {F : H → ℂ},
        X.Nonempty → ∀ (r : ℕ) (x : H),
        (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) =
          convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x)) ∧
      (∀ {X D Q A1 : Finset H} {r : ℕ},
        X.Nonempty →
        ((∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) : ℝ) : ℂ) =
          ((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
            convExp (iterConv (densityOfSubset X) r)
              (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x)) ∧
      (∀ {ε d c ν a : ℝ} {Γ Δ : Finset (AddChar H ℂ)} {ρ'' : ℝ}
          {X A1 A2 : Finset H} {r : ℕ} {x : H},
        0 ≤ ε → ε ≤ 1 → 0 < a → 1 - ε / 8 ≤ d → 1 + 3 * ε / 4 ≤ c →
        0 ≤ ν → 0 ≤ ρ'' →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        X.Nonempty → A1.Nonempty → A2.Nonempty →
        d * c ≤ (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re →
        ν + 2 * (1 / 2 : ℝ) ^ r ≤ ε * a / 32 →
        (Fintype.card H : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) ≤
          1 / a →
        1 + ε / 2 ≤ ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
            convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              (x + t))).re) ∧
      (∀ {ν : ℝ}, 0 < ν → ∃ r : ℕ, 2 * (1 / 2 : ℝ) ^ r ≤ ν) ∧
      (∀ {ε d c : ℝ} {Bfin X A1 A2 : Finset H} {Γ Δ : Finset (AddChar H ℂ)}
          {ρ'' ν : ℝ} {r : ℕ} {x : H},
        0 ≤ ε → ε ≤ 1 → 1 - ε / 8 ≤ d → 1 + 3 * ε / 4 ≤ c →
        Bfin.Nonempty → A1 ⊆ Bfin → A2 ⊆ Bfin →
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        d * c ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re) ∧
      (∀ {ε c : ℝ} {Bfin X A1 A2 : Finset H} {Γ Δ : Finset (AddChar H ℂ)}
          {ρ'' ν : ℝ} {r : ℕ} {x : H} {D Q : Finset H},
        0 ≤ ε → ε ≤ 1 → 1 + 3 * ε / 4 ≤ c →
        Bfin.Nonempty → A1 ⊆ Bfin → A2 ⊆ Bfin →
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) →
        (1 - ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
            convExp (iterConv (densityOfSubset X) r)
              (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re) * c ≤
          ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
            (convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              x).re →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re) ∧
      (∀ {m : ℕ} {D Q B1 Bsharp A1 : Finset H} {ε : ℝ} {r : ℕ}
          {b : Fin m → H} {s0 : H} {T : Finset H} {tt : Fin r → H},
        B1.Nonempty → A1 ⊆ B1 → (Bsharp.card : ℝ) ≤ 2 * (B1.card : ℝ) →
        0 ≤ ε → 1 ≤ r → s0 ∈ T → A1.Nonempty → Bsharp.Nonempty →
        (∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m (1 / (100 * (r : ℝ))) D Q
            (fun j => b j - s) x) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊) →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ T.image (· - s0)) →
          ∀ j ≤ r, A1.image
            (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
              Bsharp) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16 →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) ∧
      (∀ {A1 A2 Q : Finset H},
        A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF (A2.image Neg.neg) Q x =
          ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0)) ∧
      (∀ {A1 Bsharp : Finset H} {Γ0 : Finset (AddChar H ℂ)} {ρ0 : ℝ} {r : ℕ}
          {t : ℕ → H},
        0 ≤ ρ0 → (∀ j < r, t j ∈ bohrSet Γ0 ρ0) →
        (∀ a ∈ A1, ∀ u ∈ bohrSet Γ0 ((2 * (r : ℝ)) * ρ0), a + u ∈ Bsharp) →
        ∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ2 lam : ℝ} {D : Finset H},
        0 ≤ ρ2 → IsRegularBohr Γ ρ2 → 0 < lam →
        lam ≤ 1 / (100 * (Γ.card : ℝ)) → D ⊆ bohrSet Γ ρ2 →
        (((D ×ˢ bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ2).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2' θ : ℝ} {a u : H},
        a ∈ bohrSet Γ ρ1 → u ∈ bohrSet Γ ρ2' →
        ρ1 + ρ2' ≤ (1 + θ) * ρ1 → a + u ∈ bohrSet Γ ((1 + θ) * ρ1)) ∧
      (∀ {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ},
        0 < ρ1 → 0 ≤ θ → 0 ≤ lam → ρ2 ≤ θ * ρ1 →
        lam ≤ c2 / ((r : ℝ) * d) → 0 < (r : ℝ) → 0 < d → 2 * c2 ≤ d →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1) ∧
      (∀ {Bfin A1 A2 : Finset H} {ε : ℝ} {x : H},
        0 < (Bfin.card : ℝ) / (Fintype.card H : ℝ) →
        x ∈ goodSet Bfin A1 A2 ε →
        1 + 3 * ε / 4 ≤
          (((Bfin.card : ℝ) / (Fintype.card H : ℝ))⁻¹ *
            (convExp (densityOfSubset A1)
              (fun z => densityOfSubset A2 (-z)) x).re)) ∧
      (∀ {f : H → ℂ} {B' : Finset H} {Kbound : ℝ} {w : H → ℝ},
        0 ≤ Kbound →
        (∀ x : H, ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x‖ ≤ Kbound) →
        (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ 1 →
        ‖(∑ x, (w x : ℂ) * (((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t))) -
          (∑ x, (w x : ℂ) * f x)‖ ≤ Kbound) ∧
      (∀ {A1 A2 S : Finset H},
        A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x) =
          ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0)) ∧
      (∀ {F : H → ℂ} {S : Finset H} {μB c0 m : ℝ} {w : H → ℝ},
        0 ≤ μB → 0 ≤ c0 → (∀ y, 0 ≤ (F y).re) →
        (∀ y ∈ S, c0 * μB ≤ (F y).re) → (∀ x, 0 ≤ w x) →
        m ≤ ∑ x, w x * (if x ∈ S then (1 : ℝ) else 0) →
        c0 * μB * m ≤ ∑ x, w x * (F x).re) ∧
      (∀ {X A1 A2 S : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty → A2.Nonempty →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        1 - ε / 8 ≤ ∑ x : H,
          (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
            (∑ y : H, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
            (if x ∈ S then (1 : ℝ) else 0)) ∧
      (∀ {X : Finset H} {F : H → ℂ},
        X.Nonempty → ∀ (r : ℕ) (x : H),
        convExp (iterConv (densityOfSubset X) r) F x =
          ∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x - ∑ j, tt j)) ∧
      (∀ {X : Finset H} {S : Finset H} {μB c0 : ℝ} {F : H → ℂ} {w : H → ℝ}
          {r : ℕ} {m : ℝ},
        X.Nonempty → 0 ≤ μB → 0 ≤ c0 → (∀ y, 0 ≤ (F y).re) →
        (∀ y ∈ S, c0 * μB ≤ (F y).re) → (∀ x, 0 ≤ w x) →
        m ≤ ∑ y, (∑ tt : Fin r → H,
            productWeight (fun _ : Fin r => probDensity X) tt * w (y + ∑ j, tt j)) *
          (if y ∈ S then (1 : ℝ) else 0) →
        c0 * μB * m ≤
          ∑ x, w x * (convExp (iterConv (densityOfSubset X) r) F x).re) ∧
      (∀ {A1 A2 : Finset H} (y : H),
        0 ≤ (convExp (densityOfSubset A1)
          (fun z => densityOfSubset A2 (-z)) y).re) ∧
      (∀ {X A1 A2 S Bfin : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ε →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) * (1 - ε / 8) ≤
          ∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) *
            (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re)) ∧
      (∀ {X : Finset H} {F : H → ℂ} (hX : X.Nonempty) (r : ℕ) (x : H),
        (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) =
          convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x)) ∧
      (∀ {X : Finset H} {F : H → ℂ} {ν : ℝ} {B' : Finset H}
          {Spec : Finset (AddChar H ℂ)} {r : ℕ} {x : H},
        X.Nonempty → 0 ≤ ν → B'.Nonempty → (∀ t ∈ B', -t ∈ B') →
        (∀ γ, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1) →
        (∀ γ ∈ Spec, ∀ t ∈ B', ‖γ t - 1‖ ≤ ν) →
        (∀ γ ∉ Spec, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1 / 2) →
        (∀ z, F z = (((F z).re : ℝ) : ℂ)) →
        ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B',
            (∑ tt : Fin r → H,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                F (x + t + ∑ j, tt j))) -
          (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j))‖ ≤
          (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖)) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z =
          (((convExp (densityOfSubset A1)
            (fun w => densityOfSubset A2 (-w)) z).re : ℝ) : ℂ)) ∧
      (∀ {X A1 A2 S : Finset H} {μB : ℝ} {r : ℕ} {ε : ℝ},
        0 ≤ μB → X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ε →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) * μB ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        (1 + 3 * ε / 4) * μB * (1 - ε / 8) ≤
          ∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) *
            (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re)) ∧
      (∀ {ε : ℝ} {Bfin X A1 A2 S : Finset H}
          {Γ Δ : Finset (AddChar H ℂ)} {ρ'' ν : ℝ} {r : ℕ},
        0 ≤ ε → ε ≤ 1 → Bfin.Nonempty → X.Nonempty → A1.Nonempty →
        A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) *
            ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) *
            (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹ ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                    (x + t + ∑ j, tt j))))).re) ∧
      (∀ {A1 A2 : Finset H} {c : ℝ} {x : H}, x ∈ highSet A1 A2 c →
        c ≤ (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {w : ℝ} {T : Finset H} {s0 y : H},
        T ⊆ bohrSet Γ w → s0 ∈ T → y ∈ T.image (· - s0) →
        y ∈ bohrSet Γ (2 * w)) ∧
      (∀ {A1 A2 Q : Finset H} {ε : ℝ}, A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) ≤ ε / 16 →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) Q x ≤ ε / 16) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ : ℝ} {A1 T : Finset H}
          {s0 : H} {r : ℕ} {tt : Fin r → H},
        0 ≤ ρ2 → 0 ≤ lam → A1 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) → s0 ∈ T →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ∀ j ≤ r, A1.image
            (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
          bohrSet Γ ((1 + θ) * ρ1)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T S : Finset H} {s0 : H} {b : Fin m → H} {tt : Fin r → H},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → A1.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 → T ⊆ bohrSet Γ (lam * ρ2) → s0 ∈ T →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        0 ≤ ε → 1 ≤ r →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg) (Finset.univ \ S)
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 S : Finset H},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → A1.Nonempty → A2.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        0 < ε → 1 ≤ r → 1 ≤ m →
        2 * (120 * (⌈Real.log
            (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
            ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) →
        ∃ (b : Fin m → H) (s0 : H) (T : Finset H), s0 ∈ T ∧
          T ⊆ bohrSet Γ (lam * ρ2) ∧
          (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
            ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
              (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
          ∀ tt : Fin r → H, (∀ j, tt j ∈ T.image (· - s0)) →
            ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
              samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
                ε / 8) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T : Finset H} {s0 : H} {b : Fin m → H}
          {Γ₁ Δ : Finset (AddChar H ℂ)} {ρ'' ν : ℝ},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → 0 ≤ ε → ε ≤ 1 → 1 ≤ r →
        A1.Nonempty → A2.Nonempty → s0 ∈ T → A1 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹))
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
              (densityOfSubset (T.image (· - s0))) γ‖),
          ∀ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
          (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (Γ₁ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                    (x + t + ∑ j, tt j))))).re) ∧
      (∀ {p : ℕ} {u ζ : ℝ}, 1 ≤ p → 0 < u → 0 < ζ →
        ∃ m : ℕ, 1 ≤ m ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p) ∧
      (∀ {p : ℕ} {ε : ℝ} {r : ℕ}, 1 ≤ p → 0 < ε → (0 : ℝ) < (r : ℝ) →
        ∃ m : ℕ, 1 ≤ m ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
            (ε / (1000 * (r : ℝ))) ^ p) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ},
        0 < ρ1 → IsRegularBohr Γ ρ1 → 0 < θ →
        θ ≤ 1 / (100 * (Γ.card : ℝ)) → 0 ≤ lam → ρ2 ≤ θ * ρ1 →
        lam ≤ c2 / ((r : ℝ) * d) → (0 : ℝ) < (r : ℝ) → 0 < d → 2 * c2 ≤ d →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 ∧
          ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
            2 * ((bohrSet Γ ρ1).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {w : ℝ} {T : Finset H} {s0 : H},
        T ⊆ bohrSet Γ w → s0 ∈ T →
        T.image (· - s0) ⊆ bohrSet Γ (2 * w)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' ν : ℝ} {X : Finset H},
        0 < ρ' → ρ' ≤ 2 → IsRegularBohr Γ ρ' → 0 < (Γ.card : ℝ) →
        X ⊆ bohrSet Γ ρ' → X.Nonempty → 0 < ν → ν ≤ 1 →
        ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ),
          (∀ γ ∈ Finset.univ.filter
              (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
            ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) ∧
          0 < ρ'' ∧ ρ'' ≤ ρ' ∧
          ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
          (Δ.card : ℝ) * (1 / 2 : ℝ) ^ 2 ≤
            2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2 ∧
          ((ρ' * ν * (1 / 2 : ℝ) ^ 2) /
            (1000000 * (Γ.card : ℝ) ^ 2 *
              (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
                2 * Real.log 2)))) ≤ ρ'') ∧
      (∀ {A1 A2 S : Finset H} {ε : ℝ}, A1.Nonempty → A2.Nonempty →
        1 - ε / 16 ≤ ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (∑ x : H, ∑ y : H, probDensity A2 y * probDensity A1 (x + y)) = 1) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        (convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z).re =
          (Fintype.card H : ℝ) *
            ∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ∧
      (∀ {p : H → ℝ} {θ e1 e2 : ℝ},
        (∀ z, 0 ≤ p z) → ∑ z, p z = 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ e1 →
        ∑ z, p z ^ 2 = e1 → ∑ z, p z ^ 3 ≤ e2 → 0 < e2 →
        (1 - θ) ^ 2 * e1 ^ 2 / e2 ≤
          ∑ z ∈ Finset.univ.filter (fun z => θ * e1 ≤ p z), p z) ∧
      (∀ {A1 A2 S : Finset H},
        ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) =
          ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) *
            (if z ∈ S then (1 : ℝ) else 0)) :=
  ⟨one_thirteenth_lower_bound hx hy hxbig hC0 hC htransfer,
    exists_injective_of_card_gt S hS,
    configuration_count_lower P β hβ0 k hP,
    half_good_of_tail_moment w hw0 hw1 E hE hp hK0 hζ hmoment hKζ,
    tail_of_subgaussian w hw0 Z hσ ht hmgf,
    bernoulli_tail p ht',
    exp_moment_le_of_bounded w hw0 hw1 Z hZ hmean v hv hlam,
    sampler_defect_of_a5 w hw1 S' ha5,
    subGaussianMGF_prod w hw0 w hw0 Z Z hmgf hmgf,
    sampler_bernstein_tail 1 (fun _ : Fin 1 => w) (fun _ a => hw0 a)
      (fun _ => hw1) (fun _ : Fin 1 => Z) (fun _ a => hZ a)
      (fun _ => hmean) (fun _ : Fin 1 => v) (fun _ => hv) ht h2v ht2,
    exp_moment_le_of_bounded_le w hw0 hw1 Z hZ hmean v hvupper hlam,
    subGaussianMGFOn_of_bounded_le w hw0 hw1 Z hZ hmean v hvupper,
    a5_smoothed_lower_of_fourier heps0 heps1 haa hkk0 hd hc hpair hvar hsum hkk,
    fun x => fourier_inversion fH x,
    fourier_parseval fH,
    card_largeSpectrum_le fH heta,
    fun ψ => fourierCoeff_convExp fH gH ψ,
    fun ψ => fourierCoeff_translate fH aH ψ,
    fun r ψ => fourierCoeff_iterConv fH ψ r,
    fun ψ hψ => norm_fourierCoeff_iterConv_le fH ψ rH hψ,
    largeSpectrum_subset_span_maximal_dissociated fH eta,
    fun D hDsub hDdis => ⟨two_pow_card_le_of_dissociated hDdis,
      card_le_log_two_of_dissociated hDdis,
      card_mul_sq_le_of_subset_largeSpectrum fH heta.le hDsub⟩,
    fun D hDdis => sum_norm_fourierCoeff_subsetSum_le fH hDdis,
    fun A hA => parsevalRHS_densityOfSubset hA,
    fun A hA γ => norm_fourierCoeff_densityOfSubset_le_one hA γ,
    fun A hA γ δ => product_bound_pair hA γ δ,
    fun A hA hshift D hDdis => product_bound_of_shift hA hshift hDdis,
    fun A D' γ hB => shift_le_of_sum_le_two D' γ hB,
    fun A hA D' hD' γ hγD hdis => sum_norm_sub_mul_le hA hD' γ hγD hdis,
    fun A hA D' hD' γ hγD hdis => sq_sqrt_sub_le hA hD' γ hγD hdis,
    fun A hA D' hD' γ => sum_norm_add_mul_le hA hD' γ,
    fun A hA D' hD' γ => sq_sqrt_sub_le_add hA hD' γ,
    fun p q hp hq hp1 hq1 => relEntropy_nonneg p q hp hq hp1 hq1,
    fun D' hD' => entropy_uniform_subsetSums hD',
    fun x hx => log_ge_padé hx,
    fun b a1 a2 hb0 hb1 ha1 h12 ha2 => binaryKL_deriv_mono hb0 hb1 ha1 h12 ha2,
    fun a b hb0 hb1 ha0 ha1 => binaryKL_ge hb0 hb1 ha0 ha1,
    fun p q hp hq hp1 hq1 => relEntropy_ge_half_sq_sum_abs_sub p q hp hq hp1 hq1,
    fun p q hp hq hp1 hq1 z hz hsumz =>
      sq_abs_sum_mul_le_relEntropy p q hp hq hp1 hq1 z hz hsumz,
    fun p hp hp1 z hz hsumz => entropy_le_log_card_sub p hp hp1 z hz hsumz,
    fun k γ => ⟨card_image_mul_card_ker γ,
      fun v hv => uniform_pushforward_coordMap γ hv⟩,
    fun Φ p q hp hq hp1 hq1 => relEntropy_map_le Φ p q hp hq hp1 hq1,
    fun A hA => relEntropy_subset_uniform hA,
    fun {κ} _ _ Φ p hp hp1 Z => sq_abs_sum_le_sum_sq_abs_condMean p hp hp1 Φ Z,
    fun {κ} _ _ Φ p hp hp1 Z hZ hsum => sum_mul_entropy_cond_le p hp hp1 Φ Z hZ hsum,
    fun k γ δ => exists_mem_ker_ne_one_or_forall_mem_ker_eq_one (γ := γ) (δ := δ),
    fun k γ δ h v => sum_char_eq_zero_of_exists_mem_ker_ne_one h v,
    fun k γ δ h x z hz => char_eq_of_forall_mem_ker_eq_one h hz,
    fun {κ} _ _ {τ} _ _ Φ Z p hp hp1 =>
      entropy_prod_eq_add_entropy_cond p hp hp1 Φ Z,
    fun k γ δ x0 => image_char_on_fiber γ δ x0,
    fun k γ δ x0 => card_image_char_on_fiber γ δ x0,
    fun k γ δ h x0 => sum_image_char_eq_zero_on_fiber h x0,
    fun {κ} _ _ Φ p hp => entropy_map_le Φ p hp,
    fun {τ} _ _ p hp B Z hB => entropy_cond_map_le p hp B Z hB,
    fun {κ} _ _ {τ} _ _ Φ W U p hp hp1 hU hsum =>
      sum_mul_entropy_condZ_le p hp hp1 Φ W U hU hsum,
    fun k γ p hp hp1 => sum_mul_log_card_coordFiber γ p hp hp1,
    fun k γ δ hδ p hp hp1 => entropy_coordMapImage_charImage_le hδ p hp hp1,
    fun A hA δ => sum_uniformSubset_mul_conj_eq_fourierCoeff hA δ,
    fun k γ δ hδ A hA => entropy_coordMapImage_charImage_le_uniformSubset hδ hA,
    fun {κ} _ _ {τ} _ _ Φ e he p hp => entropy_map_comp_injective Φ e he p hp,
    fun k γ δ x => coordMap_snoc γ δ x,
    fun k γ δ p hp => entropy_joint_eq_entropy_coordMap_snoc γ δ p hp,
    fun k γ δ hδ A hA => entropy_coordMapImage_snoc_le_uniformSubset hδ hA,
    fun k γ δ => card_coordKer_eq_card_image_mul_card_coordKer_snoc γ δ,
    fun k γ δ => card_image_coordMap_snoc γ δ,
    fun k γ δ => log_card_coordKer_snoc γ δ,
    fun k γ δ hδ p hp => entropy_coordMapImage_snoc_eq_of_forall_mem_ker hδ p hp,
    fun q s hs => entropy_eq_entropy_of_support_subset q s hs,
    fun k γ δ hδ p hp hp1 => sum_mul_entropy_charValue_le hδ p hp hp1,
    fun k γ δ hδ A hA => entropy_coordMapImage_snoc_le_sharp_uniformSubset hδ hA,
    fun p hp hp1 => entropy_nonneg p hp hp1,
    fun d γ A hA => entropy_add_sum_activeFourierTerm_le_log_card_image d γ hA,
    fun {κ} _ _ p hp hp1 => relEntropy_uniform_eq_log_card_sub_entropy p hp hp1,
    fun k γ A hA => log_card_image_sub_entropy_coordMapImage_uniformSubset_le hA,
    fun k γ A hA => sum_activeFourierTerm_le_log_div hA,
    fun k γ A hA η hη hspec => sum_activeIndicator_mul_sq_le_log_div hA hη hspec,
    fun {κ} _ _ q hq hq1 z hz hsumz c hc =>
      sum_sq_ge_one_add_sq_div_card q hq hq1 z hz hsumz c hc,
    fun k γ δ hδ A hA => chiSq_snoc_sub_ge hδ hA,
    fun k γ δ hinj hne hδne hnotin htriv A hA =>
      sum_norm_sq_half_add_le_chiSq_half hinj hne hδne hnotin htriv hA,
    fun d γ hinj hne A hA => sum_norm_sq_half_le_chiSq_half d γ hinj hne hA,
    fun k γ A hA => chiSq_add_one_le hA,
    fun d γ hinj hne A hA => sum_norm_sq_half_le_log_add_chiSq_half hinj hne hA,
    fun A hA σ hdis => sum_norm_sq_fourierCoeff_le_two_mul_log hA hdis,
    fun A hA σ hdis η hη hspec =>
      card_mul_sq_le_two_mul_log_of_dissociated hA hdis hη hspec,
    fun A hA η hη => exists_dissociated_span_largeSpectrum_card_le hA hη,
    fun {Ω'} _ _ w hw0 hw1 Y hY0 hY1 {f} hf {m} hm {u τ} hu0 hu1 hτ =>
      empirical_bernstein_tail w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 hτ,
    fun {u fx fxt fa0 eax eax0} hu h1 h2 => shift_le_of_abs_le hu h1 h2,
    fun {u ε F r} hu0 hu1 hε hr hstep hqpow hF0 hF0nn =>
      iterate_shift_le_eps hu0 hu1 hε hr hstep hqpow hF0 hF0nn,
    fun {α β} _ _ {s} hs φ => exists_card_image_mul_fiber_ge hs φ,
    fun {G} _ _ {m Good B0} hB0 hGood {U V} hU hIm hGoodV =>
      exists_shift_tuple_ratio_ge hB0 hGood hU hIm hGoodV,
    fun {Ω'} _ _ {w} hw0 hw1 {E} hE0 hE1 {s} hs {p} hp htail =>
      moment_le_of_tail hw0 hw1 hE0 hE1 hs hp htail,
    fun {Ω'} _ _ w hw0 hw1 Y hY0 hY1 {f} hf {m} hm {u} hu0 hu1 {p} hp =>
      empirical_moment_le w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 hp,
    fun {Γ ρ} h1 h2 => pow_card_mul_le_card_bohrSet h1 h2,
    fun {Γ ρ X} hXne hX {γ} hγ => norm_avg_char_sub_one_le hXne hX hγ,
    fun {A1 A2} h1 h2 => sum_norm_mul_norm_fourier_le h1 h2,
    fun {Γ ρ} h1 h2 => card_bohrSet_two_mul_le h1 h2,
    fun {Γ ρ} hρ0 => exists_bohrSet_ratio_max hρ0,
    fun {Γ ρ' δ} h1 h2 h3 h4 => card_bohrSet_dilate_le_of_ratio_max h1 h2 h3 h4,
    fun {s A B} hAB hvalid hcov =>
      exists_disjoint_subfamily_total_ge_half hAB hvalid hcov,
    fun {Γ κ} s hs h1 h2 h3 h4 => prod_le_ratio_of_disjoint s hs h1 h2 h3 h4,
    fun {Γ ρ} h1 h2 => exists_isRegularBohr_dilate h1 h2,
    fun {f t x} => norm_sub_translate_le,
    fun {μX F r t x} => norm_sub_translate_conv_iter_le,
    fun {μX F r t x Spec ν} hν hμX hSpec hoff =>
      norm_sub_translate_conv_iter_le_split hν hμX hSpec hoff,
    fun {Γ ρ X} hX hXne hρ0 hρ2 {σ} hσdis {δ} hδ hspec =>
      card_mul_sq_le_relative hX hXne hρ0 hρ2 hσdis hδ hspec,
    fun {Γ ρ X} hX hXne hρ0 hρ2 {δ} hδ =>
      exists_dissociated_span_relative hX hXne hρ0 hρ2 hδ,
    fun {B0 K Λ c ω} hB0 hΛ hc hω =>
      avg_exp_sum_le_of_dissociated hB0 hΛ hc hω,
    fun {B0 X} hX hXne hB0 {Λ} hΛ =>
      sum_sq_le_of_isDissociatedWrt hX hXne hB0 hΛ,
    fun {B0 X} hX hXne hB0 {Λ} hΛ {δ} hδ hspec =>
      card_mul_sq_le_of_isDissociatedWrt hX hXne hB0 hΛ hδ hspec,
    fun {Γ ρ X} hX hXne hρ0 hρ2 {δ} hδ {ν} hν =>
      exists_dissociated_bohr_closeness_relative hX hXne hρ0 hρ2 hδ hν,
    fun {w K Λ c ω} hw hΛ hc hω =>
      avg_exp_sum_le_of_isDissociatedMeasure hw hΛ hc hω,
    fun {w X c₀ K Λ} hw hXne hc₀ hwX hΛ =>
      sum_sq_le_of_isDissociatedMeasure hw hXne hc₀ hwX hΛ,
    fun {w X c₀ K Λ δ} hw hXne hc₀ hwX hΛ hδ hspec =>
      card_mul_sq_le_of_isDissociatedMeasure hw hXne hc₀ hwX hΛ hδ hspec,
    fun {w S Δ θ ω} hw hw1 hdiss hθ0 hθ hω =>
      sum_weighted_riesz_le_of_dissociatedModulo hw hw1 hdiss hθ0 hθ hω,
    fun {w S Δ θ} hw hw1 hdiss hθ0 hθ hbound =>
      isDissociatedMeasure_log_two_of_dissociatedModulo hw hw1 hdiss hθ0 hθ hbound,
    fun {S Spec} => exists_maximal_isDissociatedModulo S Spec,
    fun {S Δ Spec χ} hdis hmax hΔsub h0S hSneg hχ =>
      exists_rep_modulo_of_maximal hdis hmax hΔsub h0S hSneg hχ,
    fun {Γ ρplus ρ' m} x => bohrWeight_nonneg Γ ρplus ρ' m x,
    fun {Γ ρplus ρ'} hplus h' {m} => sum_bohrWeight hplus h' m,
    fun {Γ ρ'} h' => zero_mem_bohrLargeSpec h',
    fun {Γ ρ' ξ} hξ => neg_mem_bohrLargeSpec hξ,
    fun {Γ ρ ρ' ρplus m} hplus h' {x} hx => bohrWeight_eq_inv_card m hplus h' hx,
    fun {Γ ρplus ρ' m ξ} hplus h' hξ =>
      norm_weightFourier_bohrWeight_le_of_notMem hplus h' m hξ,
    fun {Γ ρ'} hρ'0 hreg {η} hη0 hηle {φ} hφ {t} ht =>
      norm_sub_one_le_of_mem_bohrLargeSpec hρ'0 hreg hη0 hηle hφ ht,
    fun {Γ ρ} hρ0 hρ2 hregB hdpos {X} hX hXne {δ} hδ hδ1 {ν} hν hν1 =>
      exists_dissociated_bohr_closeness_clean hρ0 hρ2 hregB hdpos hX hXne hδ
        hδ1 hν hν1,
    fun {s t E p ζ} hst hs ht hE hp hζ h hratio =>
      avg_le_exp_mul_of_subset_avg_pow hst hs ht hE p hp hζ h hratio,
    fun {ι} _ _ {X wT E p K ζ} hX hwT0 hwT1 hE hK0 hζ hmoment hKζ =>
      half_good_avg_pow hX hwT0 hwT1 hE p hK0 hζ hmoment hKζ,
    fun {D Q B0 Bsharp} hD hB0 hBsharp {m} hm {u} hu0 hu1 {p} hp {ζ} hζ hKζ =>
      exists_good_shift_set hD hB0 hBsharp hm hu0 hu1 hp hζ hKζ,
    fun {m u D Q Bsharp A1 p r ε ζ b s0 T t} hu0 hu1 hp hr hε hζeq hζnn
        hqpow hs0T hA1 hBsharp hratio hgood ht hsub hF0 =>
      avg_samplerF_iterate_le hu0 hu1 hp hr hε hζeq hζnn hqpow hs0T hA1
        hBsharp hratio hgood ht hsub hF0,
    fun {D Q X A1 r ε} hX hA1 hiter => defect_mass_ge hX hA1 hiter,
    fun {X F} hX r x => tuple_avg_eq_convExp_reflect hX r x,
    fun {X D Q A1 r} hX => tuple_avg_samplerF_eq_pairing hX,
    fun {ε d c ν a Γ Δ ρ'' X A1 A2 r x} hε0 hε1 ha hd hc hν hρ''nn hclose
        hXne hA1ne hA2ne hpair hsum hK =>
      a5_smoothed_lower_pointwise hε0 hε1 ha hd hc hν hρ''nn hclose hXne
        hA1ne hA2ne hpair hsum hK,
    fun {ν} hν => exists_nat_two_mul_half_pow_le hν,
    fun {ε d c Bfin X A1 A2 Γ Δ ρ'' ν r x} hε0 hε1 hd hc hBne hA1B hA2B
        hXne hA1ne hA2ne hρ''nn hνeq hclose hrν hpair =>
      a5_smoothed_lower_numeric hε0 hε1 hd hc hBne hA1B hA2B hXne hA1ne
        hA2ne hρ''nn hνeq hclose hrν hpair,
    fun {ε c Bfin X A1 A2 Γ Δ ρ'' ν r x D Q} hε0 hε1 hc hBne hA1B hA2B
        hXne hA1ne hA2ne hρ''nn hνeq hclose hrν hiter hpair =>
      a5_smoothed_lower_numeric_inst hε0 hε1 hc hBne hA1B hA2B hXne hA1ne
        hA2ne hρ''nn hνeq hclose hrν hiter hpair,
    fun {m D Q B1 Bsharp A1 ε r b s0 T tt} hB1 hA1B1 hBsharp_le hε hr hs0T
        hA1 hBsharp hgood hsub hF0 htt =>
      avg_samplerF_sum_le_of_a5 hB1 hA1B1 hBsharp_le hε hr hs0T hA1 hBsharp
        hgood hsub hF0 htt,
    fun {A1 A2 Q} hA1 hA2 => avg_samplerF_eq_pairing hA1 hA2,
    fun {A1 Bsharp Γ0 ρ0 r t} hρ0nn ht h3 j hj =>
      image_add_partial_subset_bohr hρ0nn ht h3 j hj,
    fun {Γ ρ2 lam D} hρ2nn hreg hlam0 hlamle hD =>
      card_image_add_bohr_le_two hρ2nn hreg hlam0 hlamle hD,
    fun {Γ ρ1 ρ2' θ a u} ha hu h => add_mem_bohrSet_of_le ha hu h,
    fun {ρ1 ρ2 lam θ c2 d r} hρ1 hθ hlamnn hρ2 hlam hr hd hc2 =>
      width_add_le hρ1 hθ hlamnn hρ2 hlam hr hd hc2,
    fun {Bfin A1 A2 ε x} hB hx =>
      one_add_three_eps_div_four_le_of_mem_goodSet hB hx,
    fun {f B' Kbound w} hK0 hvar hw0 hw1 =>
      norm_weighted_variation_le hK0 hvar hw0 hw1,
    fun {A1 A2 S} hA1 hA2 => avg_one_sub_samplerF_eq_pairing hA1 hA2,
    fun {F S μB c0 m w} hμB hc0 hFnn hS hw0 hwmass =>
      weighted_pairing_ge hμB hc0 hFnn hS hw0 hwmass,
    fun {X A1 A2 S r ε} hX hA1 hA2 hiter => smoothed_mass_ge hX hA1 hA2 hiter,
    fun {X F} hX r x => convExp_iter_eq_tuple_avg hX r x,
    fun {X S μB c0 F w r m} hX hμB hc0 hFnn hS hw0 hwmass =>
      smoothed_pairing_ge hX hμB hc0 hFnn hS hw0 hwmass,
    fun {A1 A2} y => re_convExp_density_nonneg y,
    fun {X A1 A2 S Bfin r ε} hX hA1 hA2 hε hiter hS =>
      pairing_Beker_ge hX hA1 hA2 hε hiter hS,
    fun {X F} hX r x => tuple_avg_eq_convExp_reflect_neg hX r x,
    fun {X ν B' Spec F r x} hX hν hB'ne hB'neg hμX hclose hoff hFreal =>
      norm_avg_tuple_variation_le hX hν hB'ne hB'neg hμX hclose hoff hFreal,
    fun {A1 A2} z => convExp_density_reflect_isReal z,
    fun {X A1 A2 S μB r ε} hμB hX hA1 hA2 hε hiter hS =>
      pairing_Beker_ge_gen hμB hX hA1 hA2 hε hiter hS,
    fun {ε Bfin X A1 A2 S Γ Δ ρ'' ν r} hε0 hε1 hBne hXne hA1ne hA2ne hρ''nn
        hνeq hclose hrν hiter hS =>
      a5_smoothed_lower_averaged hε0 hε1 hBne hXne hA1ne hA2ne hρ''nn hνeq
        hclose hrν hiter hS,
    fun {A1 A2 c x} hx => le_re_of_mem_highSet hx,
    fun {Γ w T s0 y} hT hs0 hy =>
      mem_bohrSet_two_mul_of_mem_image_sub hT hs0 hy,
    fun {A1 A2 Q ε} hA1 hA2 hpair => hF0_of_pairing_le hA1 hA2 hpair,
    fun {Γ ρ1 ρ2 lam θ A1 T s0 r tt} hρ2nn hlamnn hA1B1 hTB hs0T hwidth htt =>
      sampler_setup_hsub hρ2nn hlamnn hA1B1 hTB hs0T hwidth htt,
    fun {Γ ρ1 ρ2 lam θ ε r m A1 A2 T S s0 b tt} hρ1nn hθnn hρ2nn hlamnn
        hA1ne hA1B1 hTB hs0T hwidth hBsharp_le hε hr hgood hF0 htt =>
      sampler_setup_hiter hρ1nn hθnn hρ2nn hlamnn hA1ne hA1B1 hTB hs0T hwidth
        hBsharp_le hε hr hgood hF0 htt,
    fun {Γ ρ1 ρ2 lam θ ε r m A1 A2 S} hρ1nn hθnn hρ2nn hlamnn hA1ne hA2ne
        hA1B1 hwidth hBsharp_le hεpos hr hm hKζ hF0 =>
      sampler_hiter_of_good_shift hρ1nn hθnn hρ2nn hlamnn hA1ne hA2ne hA1B1
        hwidth hBsharp_le hεpos hr hm hKζ hF0,
    fun {Γ ρ1 ρ2 lam θ ε r m A1 A2 T s0 b Γ₁ Δ ρ'' ν} hρ1nn hθnn hρ2nn hlamnn
        hε0 hε1 hr hA1ne hA2ne hs0T hA1B1 hTB hwidth hBsharp_le hgood hF0
        hρ''nn hνeq hclose hrν =>
      a5_smoothed_lower_of_setup hρ1nn hθnn hρ2nn hlamnn hε0 hε1 hr hA1ne
        hA2ne hs0T hA1B1 hTB hwidth hBsharp_le hgood hF0 hρ''nn hνeq hclose
        hrν,
    fun {p u ζ} hp hu hζ => exists_moment_param hp hu hζ,
    fun {p ε r} hp hε hr => exists_moment_param_a5 hp hε hr,
    fun {Γ ρ1 ρ2 lam θ c2 d r} hρ1 hreg hθ0 hθle hlamnn hρ2 hlam hr hd hc2 =>
      setup_budgets_of_regular hρ1 hreg hθ0 hθle hlamnn hρ2 hlam hr hd hc2,
    fun {Γ w T s0} hT hs0 => image_sub_subset_bohr_two_mul hT hs0,
    fun {Γ ρ' ν X} hρ'0 hρ'2 hreg hdpos hX hXne hν hν1 =>
      exists_closeness_of_setup hρ'0 hρ'2 hreg hdpos hX hXne hν hν1,
    fun {A1 A2 S ε} hA1 hA2 hmass => hF0_of_mass_ge hA1 hA2 hmass,
    fun {A1 A2} hA1 hA2 => sum_probDensity_conv_eq_one hA1 hA2,
    fun {A1 A2} z => convExp_density_reflect_re z,
    fun {p θ e1 e2} hp0 hp1 hθ0 hθ1 he1nn he1 he2 he2pos =>
      mass_superlevel_ge hp0 hp1 hθ0 hθ1 he1nn he1 he2 he2pos,
    fun {A1 A2 S} => double_avg_eq_wmu_mass⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
/-- Cumulative conditional `1/13` statement. -/
theorem one_thirteenth_cumulative_B174
    {x M C : ℝ} (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (htransfer : HasOneThirteenthTransfer C x M)
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : (r : ℕ) → (Fin r → G) → G → Prop)
    (β : (r : ℕ) → Fin r → ℝ) (hβ0 : ∀ r j, 0 ≤ β r j)
    (k : ℕ)
    (hP : ∀ r < k, ∀ y ∈ goodTuples P r,
      (∏ j : Fin r, β r j) * (Fintype.card G : ℝ) ≤
        2 * ((Finset.univ.filter (fun a => P r y a)).card : ℝ))
    (S : Finset (Fin k → G))
    (hS : k * k * Fintype.card G ^ (k - 1) < S.card)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    {p : ℕ} (hp : 1 ≤ p) {Kt ζ : ℝ} (hK0 : 0 ≤ Kt) (hζ : 0 < ζ)
    (hmoment : EmpiricalTailMoment w E p Kt) (hKζ : 2 * Kt ≤ ζ)
    (Z : Ω → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (hmgf : SubGaussianMGF w Z σ2)
    (p : unitInterval) {t' : ℝ} (ht' : 0 < t')
    (v : ℝ) {lam : ℝ} (hlam : |lam| ≤ 1) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0) (hv : v = ∑ ω, w ω * Z ω ^ 2)
    (hvupper : ∑ ω, w ω * Z ω ^ 2 ≤ v)
    (S' : Finset Ω) {eps : ℝ}
    (ha5 : BekerA5Output eps
      (∑ ω, w ω * (1 - (if ω ∈ S' then (1 : ℝ) else 0))))
    {t : ℝ} (ht : 0 < t)
    (h2v : 0 < ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    (ht2 : t ≤ ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    {a5d a5c pairing smoothed nu delta aa kk : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (haa : 0 < aa) (hkk0 : 0 ≤ kk)
    (hd : 1 - eps / 8 ≤ a5d) (hc : 1 + 3 * eps / 4 ≤ a5c)
    (hpair : a5d * a5c ≤ pairing)
    (hvar : |smoothed - pairing| ≤ (nu + delta) * kk)
    (hsum : nu + delta ≤ eps * aa / 32) (hkk : kk ≤ 1 / aa)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (fH : H → ℂ) {eta : ℝ} (heta : 0 < eta)
    (gH : H → ℂ) (aH : H) (rH : ℕ) :
      (∀ {A1 A2 Bfin : Finset H} {ε θ e1 e2 : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty →
        0 ≤ θ → θ ≤ 1 → 0 ≤ e1 → 0 < e2 →
        ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2 = e1 →
        ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3 ≤ e2 →
        θ * e1 = (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2 →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹)) x ≤ ε / 16) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T : Finset H} {s0 : H} {b : Fin m → H},
        0 ≤ ρ1 → 0 ≤ θ → 0 < ρ2 → 0 < lam → 0 ≤ ε → ε ≤ 1 → 0 < ε →
        1 ≤ r → Γ.Nonempty → 4 * lam * ρ2 ≤ 2 →
        A1.Nonempty → A2.Nonempty → s0 ∈ T →
        A1 ⊆ bohrSet Γ ρ1 → A2 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹))
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
          (∀ γ ∈ Finset.univ.filter
              (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
                (densityOfSubset (T.image (· - s0))) γ‖),
            ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
              (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
          1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
            (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
              ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                  ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                    convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                      (x + t + ∑ j, tt j))))).re) ∧
      (∀ {A1 A2 : Finset H}, A2.Nonempty → ∀ z : H,
        (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ≤
          ((A1.card : ℝ))⁻¹) ∧
      (∀ {A1 A2 : Finset H}, A2.Nonempty →
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3) ≤
          (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) /
            ((A1.card : ℝ))) ∧
      (∀ {Bcard e1 ε : ℝ}, 0 < Bcard → 0 < e1 → 0 ≤ ε →
        (1 + 3 * ε / 4) / Bcard ≤ e1 →
        ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * e1 = (1 + 3 * ε / 4) / Bcard) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 : Finset H},
        0 ≤ ρ1 → 0 ≤ θ → 0 < ρ2 → 0 < lam → 0 ≤ ε → ε ≤ 1 → 0 < ε →
        1 ≤ r → 1 ≤ m → Γ.Nonempty → 4 * lam * ρ2 ≤ 2 →
        A1.Nonempty → A2.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 → A2 ⊆ bohrSet Γ ρ1 →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        2 * (120 * (⌈Real.log
            (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
            ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        ∃ (b : Fin m → H) (s0 : H) (T : Finset H), s0 ∈ T ∧
          T ⊆ bohrSet Γ (lam * ρ2) ∧
          (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
            ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
              (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
          ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
            (∀ γ ∈ Finset.univ.filter
                (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
                  (densityOfSubset (T.image (· - s0))) γ‖),
              ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
                (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                  ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
            1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
              (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
                ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                  (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                    ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                      convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                        (x + t + ∑ j, tt j))))).re) ∧
      (∀ {e1 e2 a ε θ : ℝ}, 0 < e1 → 0 < e2 → 0 < a →
        e2 ≤ e1 / a → 1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * a →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∀ θ : ℝ,
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
            ((A1.card : ℝ))) →
        (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3)) ∨
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∀ θ : ℝ,
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
            ((A1.card : ℝ))) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹)) x ≤ ε / 16) ∨
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (1 : ℝ) ≤ ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ) *
          (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2)) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
        (Bfin.card : ℝ) / (1 + 3 * ε / 4) <
          ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ)) ∧
      (∀ {Bcard Acard e1 ε θ : ℝ}, 0 < Bcard → 0 < Acard → 0 < e1 → 0 ≤ ε →
        θ * e1 = (1 + 3 * ε / 4) / Bcard →
        1 - ε / 16 ≤ (e1 - (1 + 3 * ε / 4) / Bcard) ^ 2 * Acard / e1 →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * Acard) ∧
      (∀ {A1 A2 B1 : Finset H} {ε : ℝ},
        B1.Nonempty → A1 ⊆ B1 → A2 ⊆ B1 → A1.Nonempty → A2.Nonempty →
        0 < ε → ε ≤ 1 →
        ∃ ν : ℝ, ν = ε * Real.sqrt
            (((A1.card : ℝ) / (B1.card : ℝ)) *
              ((A2.card : ℝ) / (B1.card : ℝ))) / 64 ∧
          0 < ν ∧ ν ≤ 1 ∧ ∃ r : ℕ, 1 ≤ r ∧ 2 * (1 / 2 : ℝ) ^ r ≤ ν) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        ((∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
            (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∨
        (((1 + 3 * ε / 4) / (Bfin.card : ℝ) ≤
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2)) ∧
          (((∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) -
              (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ^ 2 * (A1.card : ℝ) /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
            1 - ε / 16)) ∨
        (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3))) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        1 / (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ≤
          ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ)) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ≤
          Real.sqrt (∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) ^ 2)) ∧
      (∀ (T : Finset H) (s0 : H), (T.image (· - s0)).card = T.card) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        2 * (B0.card : ℝ) / (T.card : ℝ) ≤ 4 / q ^ m) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q → q ≤ 1 →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤
          (m : ℝ) * Real.log (2 / q) + Real.log 4) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ} {s0 : H},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q → q ≤ 1 →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound = (m : ℝ) * Real.log (2 / q) + Real.log 4) ∧
      (∀ {C x : ℝ} (k : ℕ),
        oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) ↔
          C * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ x / 2) ∧
      (∀ {C C' x M : ℝ}, C ≤ C' → HasOneThirteenthTransfer C x M →
        HasOneThirteenthTransfer C' x M) ∧
      (∀ {c x M C : ℝ}, 0 < c → 0 < x → 2 ≤ Real.log x →
        2 ≤ oneThirteenthScale x → 0 ≤ C → C ≤ 1 / 1024 →
        HasOneThirteenthTransferScaled c C x M →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {x M C : ℝ}, 0 < x → 2 ≤ Real.log x → 2 ≤ oneThirteenthScale x →
        0 ≤ C → C ≤ 1 / 1024 →
        HasOneThirteenthTransferAt C x M (Nat.floor (oneThirteenthScale x)) →
        (1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {x M : ℝ}, 0 < x → 0 < Real.log x →
        ¬ HasOneThirteenthTransfer 0 x M) ∧
      (∀ {c x M C : ℝ}, 0 < c → 0 < x → 2 ≤ Real.log x →
        2 ≤ oneThirteenthScale x → 0 ≤ C → C ≤ 1 / 1024 →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x)) ≤ M →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {D B0 : Finset H}, D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (D.card : ℝ) /
            (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ∧
          (D.card : ℝ) /
            (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤ 1) ∧
      (∀ {D B0 T : Finset H} {m : ℕ} {s0 : H},
        D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) →
        (1 / 2 : ℝ) *
            ((D.card : ℝ) /
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound = (m : ℝ) * Real.log (2 *
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) /
              (D.card : ℝ)) +
            Real.log 4) ∧
      (∀ {α : Type*} [LinearOrder α] {V : Finset α} {R : α → α → Prop}
          [DecidableRel R] {k : ℕ},
        (∀ a b, R a b ↔ R b a) → 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ R a b) →
        (V.card : ℝ) ^ 2 / (3 * k) ≤
          (((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)).card : ℝ)) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        (V.card : ℝ) ^ 2 / (3 * k) ≤
          (((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ)) ∧
      (∀ {p : ℕ} {ε : ℝ} {r : ℕ}, 1 ≤ p → 0 < ε → (0 : ℝ) < (r : ℝ) →
        ∃ m : ℕ, 1 ≤ m ∧
          (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
            (ε / (1000 * (r : ℝ))) ^ p) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
          {K : ℚ≥0}, A.Nonempty →
        ((A - B).card : ℚ≥0) ≤ K * (A.card : ℚ≥0) →
        (((2 • B - 2 • B).card : ℚ≥0)) ≤ K ^ 4 * (A.card : ℚ≥0)) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ y ∈ intConflictSums V Y,
          (V.card : ℝ) / (6 * (k : ℝ)) ≤ (intRepCount V Y y : ℝ)) ∧
      (∀ {X Y Y0 : Finset ℤ} {d : ℕ}, Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        Y0.card ≤ d + (Y0 ∩ X).card ∧
          ∀ a ∈ Y0 ∩ X, ∀ b ∈ Y0 ∩ X, a + b ∉ Y) ∧
      (∀ {D B0 B2 T : Finset H} {m : ℕ} {s0 : H} {α1 α2 ε : ℝ} {r : ℕ},
        D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) →
        (1 / 2 : ℝ) *
            ((D.card : ℝ) /
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) →
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤
            2 * (B2.card : ℝ) →
        0 < α2 → α2 ≤ 1 → α2 * (B2.card : ℝ) ≤ (D.card : ℝ) →
        0 < α1 → α1 ≤ 1 →
        (m : ℝ) ≤ 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2 →
        0 < ε →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound ≤ (24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε + 2) *
              Real.log (4 / α2) + Real.log 4) ∧
      (∀ {V Y : Finset ℤ} {k : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ y ∈ Y, ∃ A' ⊆ V, ∃ B' ⊆ V,
          A' = sub7RepFirst V y ∧ B' = sub7RepSecond V y
          ∧ (V.card : ℝ) / (6 * (k : ℝ)) ≤ (A'.card : ℝ)
          ∧ (V.card : ℝ) / (6 * (k : ℝ)) ≤ (B'.card : ℝ)
          ∧ A'.card = intRepCount V Y y ∧ B'.card = intRepCount V Y y
          ∧ (∀ a ∈ A', a ∈ V ∧ y - a ∈ V ∧ a < y - a ∧ a ≠ y - a
              ∧ (a, y - a) ∈ intConflictPairs V Y)
          ∧ (∀ b ∈ B', b ∈ V ∧ y - b ∈ V ∧ y - b < b ∧ y - b ≠ b
              ∧ (y - b, b) ∈ intConflictPairs V Y)
          ∧ (∀ a ∈ A', ∀ b ∈ B', a + b = y ↔ b = y - a)) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → 0 < Fintype.card α →
        ∃ U' : Finset α,
          (((∑ v : α, (sub7Neigh R v).card : ℝ) / (Fintype.card α : ℝ)) ^ 2
              / (Fintype.card α : ℝ) - (β : ℝ) ^ 2) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        2 * (V.card : ℝ) ^ 3 / (9 * (k : ℝ) ^ 2) ≤
          ∑ y ∈ ordConflictSums V Y, ((ordRepCount V Y y : ℝ)) ^ 2) ∧
      (∀ {X Y Y0 : Finset ℤ} {d k C2 : ℕ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card →
        (((Y0 ∩ X).card : ℝ) ^ 2 / (2 * (3 * (k : ℝ) / 2)))
            ≤ ((intConflictPairs (Y0 ∩ X) Y).card : ℝ)
          ∧ (intConflictSums (Y0 ∩ X) Y).card ≤ C2 * (Y0 ∩ X).card
          ∧ (∀ a ∈ Y0 ∩ X, ∀ b ∈ Y0 ∩ X, a + b ∉ Y)) ∧
      (∀ {V Y : Finset ℤ} {k : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ((sub8Pairs V Y).card : ℝ) / 2
            ≤ ∑ y ∈ sub8Popular V Y, (sub8RepCount V Y y : ℝ)
          ∧ (V.card : ℝ) / (8 * (3 * (k : ℝ) / 2))
            ≤ ((sub8Adeg V Y).card : ℝ)
          ∧ ((sub8Popular V Y).card : ℝ) ≤ 2 * (V.card : ℝ)
          ∧ ∃ b₀ ∈ V, ∃ Acomm ⊆ sub8Adeg V Y,
              ((sub8Adeg V Y).card : ℝ) / (8 * (3 * (k : ℝ) / 2))
                ≤ ((Acomm.card) : ℝ)
              ∧ (V.card : ℝ) / (64 * (3 * (k : ℝ) / 2) ^ 2)
                ≤ ((Acomm.card) : ℝ)
              ∧ (∀ a ∈ Acomm, a + b₀ ∈ sub8Popular V Y)
              ∧ Acomm - Acomm
                ⊆ sub8Popular V Y - sub8Popular V Y
              ∧ (((Acomm - Acomm).card) : ℝ)
                ≤ (2 * (V.card : ℝ)) ^ 2) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] {A : Set α}
          {B : Set β} {f : α → β} {a b c : α},
        IsAddFreimanIso 2 A B f → a ∈ A → b ∈ A → c ∈ A →
        f a + f b = f c + f c → a + b = c + c) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        2 * (V.card : ℝ) ^ 3 / (9 * (k : ℝ) ^ 2)
          ≤ (Finset.addEnergy V V : ℝ)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 9 * k ^ 2 ≤ 2 * V.card →
        ∃ β : ℕ, ∃ U' : Finset ℤ, ∃ Usub : Finset V,
          U' = Usub.image Subtype.val ∧
          U' ⊆ V ∧
          1 ≤ β ∧
          (β : ℝ) ^ 2 ≤ 2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ∧
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ) ∧
          (∀ a ∈ Usub, ∀ b ∈ Usub, β ≤ sub7Codeg (sub10ConflictR Y) a b) ∧
          (∀ u ∈ U', ∀ w ∈ U', β ≤ sub10IntCodeg V Y u w) ∧
          (U' - U' ⊆ Y - Y) ∧
          ((U' - U').card : ℝ) ≤ 4 * (V.card : ℝ) ^ 2 ∧
          (((U' - U').card : ℝ) / (U'.card : ℝ) ≤ 18 * (V.card : ℝ) * (k : ℝ) ^ 2)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G),
        (X - X).card * X.card ≤ (X + X).card * (X + X).card) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] [DecidableEq β]
          {A : Set α} {B : Set β} {f : α → β} {s : Finset α},
        IsAddFreimanIso 2 A B f → (s : Set α) ⊆ A →
        (s.image f).card = s.card) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] {A : Set α}
          {B : Set β} {f : α → β} {a b c : α},
        IsAddFreimanIso 2 A B f → a ∈ A → b ∈ A → c ∈ A →
        (f a + f b = f c + f c ↔ a + b = c + c)) ∧
      (∀ {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R],
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 0 < Fintype.card α →
        ∃ y : Fin t → α,
          ((∑ v : α, ((sub7Neigh R v).card : ℝ) ^ t) / (Fintype.card α : ℝ) ^ t)
            ≤ ((Finset.univ.filter (fun v => ∀ i, R (y i) v)).card : ℝ)) ∧
      (∀ {V Y U' : Finset ℤ}, U' ⊆ V →
        (∑ u ∈ U', ∑ w ∈ U', sub10IntCodeg V Y u w) ≤ Y.card ^ 2 * V.card) ∧
      (∀ {V Y : Finset ℤ} {k τ : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 9 * k ^ 2 ≤ 2 * V.card → 0 < τ →
        (∀ U' ⊆ V,
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ) →
          ∀ u ∈ U', ∀ w ∈ U', ∃ v ∈ V,
            u + v ∈ (sub8Sums V Y).filter (fun y => τ ≤ sub8RepCount V Y y) ∧
            w + v ∈ (sub8Sums V Y).filter (fun y => τ ≤ sub8RepCount V Y y)) →
        ∃ U' ⊆ V,
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ)
          ∧ ((U' - U').card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 < Fintype.card α →
        ∃ U' : Finset α,
          ((∑ v : α, ((sub7Neigh R v).card : ℝ) ^ t)
              / (Fintype.card α : ℝ) ^ t
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 < Fintype.card α →
        ∃ U' : Finset α,
          ((((∑ v : α, ((sub7Neigh R v).card : ℝ)) / (Fintype.card α : ℝ)) ^ t
              / (Fintype.card α : ℝ) ^ (t - 1)
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w)) ∧
      (∀ {V Y U' : Finset ℤ} {τ β : ℕ},
        0 < τ → 0 < β → 0 < U'.card →
        (∀ u ∈ U', ∀ w ∈ U',
          β ≤ (V.filter fun v => u + v ∈ sub17Popular V Y τ
            ∧ w + v ∈ sub17Popular V Y τ).card) →
        U' - U' ⊆ sub17Popular V Y τ - sub17Popular V Y τ
          ∧ (β : ℝ) * (U'.card : ℝ) ^ 2
            ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 * (V.card : ℝ)
          ∧ ((U' - U').card : ℝ) ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2
          ∧ ((U' - U').card : ℝ) / (U'.card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2 / (U'.card : ℝ)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t →
        ∃ U' : Finset ℤ, U' ⊆ V ∧
          ((2 * (V.card : ℝ) / (3 * (k : ℝ))) ^ t / (V.card : ℝ) ^ (t - 1)
              - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub10IntCodeg V Y u w) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t → 1 ≤ β →
        ∃ U' ⊆ V, ∃ τ : ℕ,
          0 < τ
          ∧ τ = ⌈((sub8Pairs V Y).card : ℝ) /
              (2 * ((sub8Sums V Y).card : ℝ))⌉₊
          ∧ ((sub8Pairs V Y).card : ℝ) / (τ : ℝ)
              ≤ 2 * ((sub8Sums V Y).card : ℝ)
          ∧ sub8Popular V Y ⊆ sub17Popular V Y τ
          ∧ ((sub8Pairs V Y).card : ℝ) / 2
              ≤ ∑ y ∈ sub17Popular V Y τ, (sub8RepCount V Y y : ℝ)
          ∧ (sub8Sums V Y).card ≤ 2 * V.card
          ∧ ((V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t
              - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ (∀ u ∈ U', ∀ w ∈ U', β ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)
          ∧ (∀ u ∈ U', ∀ w ∈ U', ∃ v ∈ V,
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Finset G} {K : ℝ},
        ((X - X).card : ℝ) ≤ K * (X.card : ℝ) →
        ((X + X).card : ℝ) ≤ K ^ 2 * (X.card : ℝ)) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ} {dbar : ℝ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 ≤ dbar → 0 < Fintype.card α →
        dbar * (Fintype.card α : ℝ) ≤
          ∑ v : α, ((sub7Neigh R v).card : ℝ) →
        ∃ U' : Finset α,
          (dbar ^ t / (Fintype.card α : ℝ) ^ (t - 1)
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t → 1 ≤ β →
        0 < (V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t
          - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2) →
        ∃ U' : Finset ℤ, ∃ τ : ℕ, U' ⊆ V ∧ 0 < τ ∧ 0 < U'.card ∧
          U' - U' ⊆ sub17Popular V Y τ - sub17Popular V Y τ ∧
          (β : ℝ) * (U'.card : ℝ) ^ 2
            ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 * (V.card : ℝ) ∧
          ((U' - U').card : ℝ) ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 ∧
          ((U' - U').card : ℝ) / (U'.card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2 / (U'.card : ℝ)) ∧
      (∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
          {R : α → β → Prop} [DecidableRel R] {b0 : ℕ},
        ∀ (t : ℕ), 2 ≤ t → 0 < Fintype.card β → 0 < Fintype.card α →
        ∃ A' : Finset α,
          (((∑ a : α, ((bipDegL R a : ℝ))) ^ t
                / ((Fintype.card α : ℝ) ^ (t - 1) * (Fintype.card β : ℝ) ^ t)
              - (b0 : ℝ) ^ t * (Fintype.card α : ℝ) ^ 2
                / (Fintype.card β : ℝ) ^ t) ≤ (A'.card : ℝ))
          ∧ ∀ a ∈ A', ∀ a' ∈ A', b0 ≤ bipCodeg R a a') ∧
      (∀ {V Y A' : Finset ℤ} {τ : ℕ} {Rq : ℝ},
        0 < A'.card →
        (∀ a ∈ A', ∀ a' ∈ A', ∃ b ∈ V,
          a + b ∈ sub17Popular V Y τ ∧ a' + b ∈ sub17Popular V Y τ) →
        ((sub17Popular V Y τ).card : ℝ) ^ 2 ≤ Rq * (A'.card : ℝ) →
        ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ Rq) ∧
      (∀ {V Y U' : Finset ℤ} {τ : ℕ},
        (∑ u ∈ U', ∑ w ∈ U',
            (V.filter fun v => u + v ∈ sub17Popular V Y τ
              ∧ w + v ∈ sub17Popular V Y τ).card)
          = ∑ v ∈ V, ((U'.filter fun u => u + v ∈ sub17Popular V Y τ).card) ^ 2) ∧
      (∀ {Y X' : Finset ℤ} {D : ℕ},
        (∀ y0 ∈ X', (X'.filter fun y => y + y0 ∈ Y).card ≤ D) →
        ∃ Y0 ⊆ X', (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) ∧
          (X'.card : ℝ) ≤ ((D : ℝ) + 1) * (Y0.card : ℝ) +
            ((X'.filter fun y => y + y ∈ Y).card : ℝ)) ∧
      (∀ {k C2 d : ℕ} {X Y Y0 : Finset ℤ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card →
        ∃ X' ⊆ Y0 ∩ X,
          ((Y0 ∩ X).card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
            ∧ ((X' + X').card : ℝ)
              ≤ (2 ^ 30 * (C2 : ℝ) ^ 6 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)
            ∧ ∀ a ∈ X', ∀ b ∈ X', a + b ∉ Y) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t₁ β₁ t b1 : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t₁ → 1 ≤ β₁ → 2 ≤ t →
        0 < (V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t₁
          - (β₁ : ℝ) ^ t₁ / (V.card : ℝ) ^ (t₁ - 2) →
        ∃ τ : ℕ, ∃ U' : Finset ℤ, ∃ U'' : Finset ℤ,
          0 < τ
          ∧ τ = ⌈((sub8Pairs V Y).card : ℝ)
              / (2 * ((sub8Sums V Y).card : ℝ))⌉₊
          ∧ ((sub8Pairs V Y).card : ℝ) / (τ : ℝ)
              ≤ 2 * ((sub8Sums V Y).card : ℝ)
          ∧ sub8Popular V Y ⊆ sub17Popular V Y τ
          ∧ U' ⊆ V
          ∧ ((V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t₁
              - (β₁ : ℝ) ^ t₁ / (V.card : ℝ) ^ (t₁ - 2)) ≤ (U'.card : ℝ)
          ∧ (∀ u ∈ U', ∀ w ∈ U', β₁ ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)
          ∧ U'' ⊆ U'
          ∧ U'' ⊆ V
          ∧ (((β₁ : ℝ) ^ t * (U'.card : ℝ)
                - (b1 : ℝ) ^ t * (U'.card : ℝ) ^ 2)
              / (V.card : ℝ) ^ t ≤ (U''.card : ℝ))
          ∧ (∀ u ∈ U'', ∀ w ∈ U'', b1 ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ X' ⊆ V, (V.card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
          ∧ (((X' + X').card) : ℝ)
            ≤ (2 ^ 36 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)) ∧
      (∀ {U A : Finset ℤ} {k c C₁ : ℝ},
        0 < k → 0 < c → 0 < C₁ → c ≤ k → 1 ≤ C₁ * k ^ 13 →
        0 < U.card → (0 : ℤ) ∉ U → A ⊆ U →
        (c / k) * (U.card : ℝ) ≤ (A.card : ℝ) →
        ((A + A).card : ℝ) ≤ (C₁ * k ^ 13) * (A.card : ℝ) →
        ∃ Y0 ⊆ U, c ^ 2 / (400 * C₁ ^ 2) * (U.card : ℝ) / (k ^ 28)
            ≤ (Y0.card : ℝ)
          ∧ ∀ y ∈ Y0, y + y ∉ U) ∧
      (∀ {X Y Y0 : Finset ℤ} {d : ℕ}, Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ y ∈ Y0, y + y ∉ Y) →
        Y0.card ≤ d + (Y0 ∩ X).card ∧
          ∀ y ∈ Y0 ∩ X, y + y ∉ Y) ∧
      (∀ {k C2 d : ℕ} {X Y Y0 : Finset ℤ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ y ∈ Y0, y + y ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card → C2 ≤ k ^ 28 →
        ∃ X' ⊆ Y0 ∩ X,
          ((Y0 ∩ X).card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
            ∧ ((X' + X').card : ℝ)
              ≤ (2 ^ 17 * 3 ^ 13 * (k : ℝ) ^ 181) * (X'.card : ℝ)
            ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {X' : Finset ℤ} {N : ℕ}, X'.Nonempty → Odd N →
        4 * (2 • X' - 2 • X').card < N →
        ∃ X'' ⊆ X', (X'.card : ℝ) / 2 ≤ (X''.card : ℝ)
          ∧ ∃ f : ℤ → ZMod N, IsAddFreimanIso 2 (↑X'' : Set ℤ)
              (↑(X''.image f) : Set (ZMod N)) f) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X' : Finset G} {M : ℚ≥0},
        X'.Nonempty →
        ((X' + X').card : ℚ≥0) ≤ M * (X'.card : ℚ≥0) →
        (((2 • X' - 2 • X').card : ℚ≥0)) ≤ M ^ 4 * (X'.card : ℚ≥0)) ∧
      (∀ {k : ℕ} {X Y : Finset ℤ} {d C2 : ℕ} {c : ℝ},
        0 < k → 0 < c → c ≤ (k : ℝ) → C2 ≤ k ^ 28 →
        X ⊆ Y → 3 * k ≤ X.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * X.card → (0 : ℤ) ∉ Y → (Y \ X).card ≤ d →
        0 < Y.card →
        (c / (k : ℝ)) * (Y.card : ℝ) ≤ (X.card : ℝ) / (6 * (k : ℝ)) →
        (3 * (k : ℝ))
          ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ) →
        (Y.card : ℝ)
          ≤ (C2 : ℝ) * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ)) →
        ∃ Y0 X', Y0 ⊆ Y ∧ (∀ y ∈ Y0, y + y ∉ Y) ∧ X' ⊆ Y0 ∩ X
          ∧ ((Y0 ∩ X).card : ℝ) / (6 * (k : ℝ)) ≤ (X'.card : ℝ)
          ∧ ((X' + X').card : ℝ)
            ≤ (2 ^ 17 * 3 ^ 13 * (k : ℝ) ^ 181) * (X'.card : ℝ)
          ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {X' Y2 Y : Finset ℤ} {N : ℕ},
        X' ⊆ Y2 → (∀ y ∈ Y2, y + y ∉ Y) → X'.Nonempty → Odd N →
        4 * (2 • X' - 2 • X').card < N →
        ∃ X'' ⊆ X', (X'.card : ℝ) / 2 ≤ (X''.card : ℝ)
          ∧ ∀ f : ℤ → ZMod N,
              IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
              (∃ x1 ∈ X'', ∃ x2 ∈ X'', ∃ z ∈ X'',
                f x1 + f x2 = f z + f z ∧ x1 + x2 ∈ Y) → False) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X' : Finset G} {M : ℝ},
        X'.Nonempty →
        ((X' + X').card : ℝ) ≤ M * (X'.card : ℝ) →
        (((2 • X' - 2 • X').card : ℝ)) ≤ M ^ 4 * (X'.card : ℝ)) ∧
      (∀ {k : ℕ} {X Y : Finset ℤ} {d C2 : ℕ} {c : ℝ},
        0 < k → 0 < c → c ≤ (k : ℝ) →
        X ⊆ Y → 3 * k ≤ X.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * X.card → (0 : ℤ) ∉ Y → (Y \ X).card ≤ d →
        0 < Y.card →
        (c / (k : ℝ)) * (Y.card : ℝ) ≤ (X.card : ℝ) / (6 * (k : ℝ)) →
        (3 * (k : ℝ))
          ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ) →
        (Y.card : ℝ)
          ≤ (C2 : ℝ) * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ)) →
        ∃ Y0 X', Y0 ⊆ Y ∧ (∀ y ∈ Y0, y + y ∉ Y) ∧ X' ⊆ Y0 ∩ X
          ∧ ((Y0 ∩ X).card : ℝ) / (6 * (k : ℝ)) ≤ (X'.card : ℝ)
          ∧ ((X' + X').card : ℝ)
            ≤ (2 ^ 30 * (C2 : ℝ) ^ 6 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)
          ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {N : ℕ} [NeZero N] {X X'' Y2 Y : Finset ℤ} {f : ℤ → ZMod N}
          {k : ℕ} {δ η : ℝ},
        X'' ⊆ X → X'' ⊆ Y2 →
        (∀ y ∈ Y2, y + y ∉ Y) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        0 ≤ δ → 0 ≤ η →
        δ * (N : ℝ) ≤ ((X''.image f).card : ℝ) →
        (∀ r, 0 < r → r < k →
          ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred (X''.image f)) r,
            (η ^ r / 2) * (N : ℝ) ≤
              (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred (X''.image f) r y a)).card : ℝ))) →
        (k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1) <
          (∏ r ∈ Finset.range k, if r = 0 then δ else η ^ r / 2) *
            (N : ℝ) ^ k → False) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {y : Fin 1 → ZMod N},
        (Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S 1 y a)).card
          = (S ∩ ((S.image fun z => z + z) - {y 0})).card) ∧
      (∀ {k d : ℕ} {Xcard Ycard : ℝ},
        0 < k → 0 < Ycard → 0 < Xcard →
        Ycard ≤ (1 + 1 / (k : ℝ) ^ 29) * Xcard →
        Xcard ≤ Ycard → (d : ℝ) ≤ Ycard - Xcard →
        (3 * (k : ℝ)) + (d : ℝ)
          ≤ (1 / 12 : ℝ) ^ 2
              / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * Ycard / (k : ℝ) ^ 28 →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (k : ℝ) →
        ∃ (c : ℝ) (C2 : ℕ), 0 < c ∧ c ≤ (k : ℝ)
          ∧ C2 = ⌈(800 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 28) / c ^ 2⌉₊
          ∧ (c / (k : ℝ)) * Ycard ≤ Xcard / (6 * (k : ℝ))
          ∧ (3 * (k : ℝ))
              ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ)
          ∧ Ycard ≤ (C2 : ℝ)
              * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ))) ∧
      (¬ ∃ C : ℝ, ∀ (A : Finset ℤ) (w : ℤ), w ∈ A →
        (A.card : ℝ) ^ 2 ≤ C * (Nw A w : ℝ) * ((A + A).card : ℝ)) ∧
      (∀ {X' : Finset ℤ}, X'.Nonempty →
        ∃ (N : ℕ) (X'' : Finset ℤ) (f : ℤ → ZMod N),
          Odd N ∧ 4 * (2 • X' - 2 • X').card < N ∧
          N ≤ 8 * (2 • X' - 2 • X').card + 1 ∧
          X'' ⊆ X' ∧ (X'.card : ℝ) / 2 ≤ (X''.card : ℝ) ∧
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ σ : ℕ → ℝ} {k : ℕ},
        (∀ r < k, 0 ≤ σ r) →
        (∀ r < k, ∀ y ∈ goodPrefixes S τ r,
          σ r * (N : ℝ) ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) →
        (k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k, σ r) * (N : ℝ) ^ k →
        ∃ x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k, Function.Injective x
          ∧ (∀ i, x i ∈ S)
          ∧ ∀ i j : Fin k, i < j →
            ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {p : ℕ} [NeZero p] [Fact (Nat.Prime p)] {S : Finset (ZMod p)},
        2 ≤ S.card →
        ∃ u : (ZMod p)ˣ,
          (S.card : ℝ) ^ 3 / (4 * (p : ℝ))
            ≤ ∑ z ∈ S, (sub35Rep S ((u : ZMod p) * z) : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)},
        Odd N →
        (∑ y0 ∈ S, (midpointExt1 S y0 : ℝ))
          = ∑ z ∈ S, (sub35Rep S (z + z) : ℝ)) ∧
      (∀ {k d : ℕ} {Xcard Ycard : ℝ},
        0 < k → 0 < Ycard → 0 < Xcard →
        Ycard ≤ (1 + 1 / (k : ℝ) ^ 29) * Xcard →
        Xcard ≤ Ycard → (d : ℝ) ≤ Ycard - Xcard →
        ((3 * (k : ℝ)) + (d : ℝ))
            * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
            * (k : ℝ) ^ 28 * 144 ≤ Xcard →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        ∃ (c : ℝ) (C2 : ℕ), 0 < c ∧ c ≤ (k : ℝ)
          ∧ C2 = ⌈(800 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 28) / c ^ 2⌉₊
          ∧ (c / (k : ℝ)) * Ycard ≤ Xcard / (6 * (k : ℝ))
          ∧ (3 * (k : ℝ))
              ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ)
          ∧ Ycard ≤ (C2 : ℝ)
              * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ))) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ} {r : ℕ} {σ : ℝ},
        τ (r + 1) < (S.card : ℝ) →
        (∀ y ∈ goodPrefixes S τ r,
          2 * (σ * (N : ℝ))
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).card : ℝ))) →
        (∀ y ∈ goodPrefixes S τ r,
          (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).card : ℝ)
              * ((S.card : ℝ) + τ (r + 1)) / 2
            ≤ ∑ a ∈ Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a),
                (midpointExtCount S (r + 1) (Fin.snoc y a) : ℝ))) →
        ∀ y ∈ goodPrefixes S τ r,
          σ * (N : ℝ)
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                  ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) ∧
      (∀ {X' : Finset ℤ} {M : ℝ}, X'.Nonempty → 1 ≤ M →
        ((X' + X').card : ℝ) ≤ M * (X'.card : ℝ) →
        ∃ (N : ℕ) (X'' : Finset ℤ) (f : ℤ → ZMod N),
          Odd N ∧ X'' ⊆ X' ∧ (X'.card : ℝ) / 2 ≤ (X''.card : ℝ) ∧
          IsAddFreimanIso 2 (↑X'' : Set ℤ)
            (↑(X''.image f) : Set (ZMod N)) f ∧
          (1 / (17 * M ^ 4)) * (N : ℝ)
            ≤ ((X''.image f).card : ℝ)) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        Sub39FinalAssembly.ThresholdData k X Y d →
        Sub39FinalAssembly.SeqExtInputFor k → False) ∧
      (∀ {c x M : ℝ},
        (M < c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
            (x / Real.log x)) →
          ∃ X Y : Finset ℤ, ∃ d : ℕ,
            Sub39FinalAssembly.ThresholdData
              (Nat.floor (oneThirteenthScale x)) X Y d) →
        Sub39FinalAssembly.SeqExtInputFor
          (Nat.floor (oneThirteenthScale x)) →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
          (x / Real.log x)) ≤ M) ∧
      (∃ (τ : ℕ → ℝ) (r : ℕ) (y : Fin r → ZMod 7),
        y ∈ goodPrefixes Sub38ExtensionEnergy.sub38CounterS7 τ r
          ∧ (((Sub38ExtensionEnergy.sub38CounterS7
                + Sub38ExtensionEnergy.sub38CounterS7).card : ℝ)
              ≤ 2 * (Sub38ExtensionEnergy.sub38CounterS7.card : ℝ))
          ∧ ¬ (((Sub38ExtensionEnergy.extSet38
                  Sub38ExtensionEnergy.sub38CounterS7 r y).card : ℝ)
              * ((Sub38ExtensionEnergy.sub38CounterS7.card : ℝ)
                  + τ (r + 1)) / 2
            ≤ (Sub38ExtensionEnergy.pairEnergy38
                Sub38ExtensionEnergy.sub38CounterS7 r y : ℝ))) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ} {r : ℕ} {σ : ℝ},
        (∀ y ∈ goodPrefixes S τ r,
          0 < (Sub38ExtensionEnergy.extSet38 S r y).card) →
        (∀ y ∈ goodPrefixes S τ r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * (2 * τ (r + 1))
            ≤ (Sub38ExtensionEnergy.pairEnergy38 S r y : ℝ)) →
        (∀ y ∈ goodPrefixes S τ r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * (2 * (σ * (N : ℝ)))
            ≤ (Sub38ExtensionEnergy.pairEnergy38 S r y : ℝ)) →
        ∀ y ∈ goodPrefixes S τ r,
          σ * (N : ℝ)
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                  ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
          [DecidableEq α] [DecidableEq β]
          {A : Set α} {B : Set β} {f : α → β} {M : ℝ},
        IsAddFreimanIso 2 A B f →
        ∀ {s : Finset α}, (s : Set α) ⊆ A →
          ((s + s).card : ℝ) ≤ M * (s.card : ℝ) →
          (((s.image f) + (s.image f)).card : ℝ)
            ≤ M * ((s.image f).card : ℝ)) ∧
      (∀ {δ η : ℝ} {k : ℕ}, 1 ≤ k →
        (∏ r ∈ Finset.range k, (if r = 0 then δ else η ^ r / 2))
          = δ * η ^ (∑ r ∈ Finset.range k, r) / 2 ^ (k - 1)) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        Sub39FinalAssembly.ThresholdData k X Y d →
        Sub41GoodPrefixBridge.GoodPrefInputFor k → False) ∧
      (∀ {k : ℕ},
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k →
        Sub41GoodPrefixBridge.GoodPrefInputFor k) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k : ℕ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        ∀ t : ℕ,
          (∃ S : Finset ℤ, S.card = k * t ∧
              Sub42PrefixBridge.SumFreeWrt S A ∧ S ⊆ Z t) ∨
          (∃ i S, 0 < i ∧ i ≤ t ∧ S ⊆ Z (i - 1) ∧
              Sub42PrefixBridge.SumFreeWrt S A ∧
              ¬ Sub42PrefixBridge.StageBlockExists Z k i S)) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t M D : ℕ} {T : ℝ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (∀ S : Finset ℤ, S ⊆ A → Sub42PrefixBridge.SumFreeWrt S A →
          S.card ≤ M) →
        T < ((k * t : ℕ) : ℝ) →
        ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) →
        (M : ℝ) < T →
        Sub42PrefixBridge.StageFailureNearAmbientData A Z k D) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        0 < k → X ⊆ Y → (0 : ℤ) ∉ Y → 3 * k ≤ X.card → 0 < Y.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        (Y.card : ℝ) ≤ (1 + 1 / (k : ℝ) ^ 29) * (X.card : ℝ) →
        (Y \ X).card ≤ d →
        (d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (X.card : ℝ) →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {c x M : ℝ},
        (M < c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
            (x / Real.log x)) →
          ∃ X Y : Finset ℤ, ∃ d : ℕ,
            Sub39FinalAssembly.ThresholdData
              (Nat.floor (oneThirteenthScale x)) X Y d) →
        Sub41GoodPrefixBridge.GoodPrefInputFor
          (Nat.floor (oneThirteenthScale x)) →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
          (x / Real.log x)) ≤ M) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k D : ℕ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (D : ℝ) →
        Sub42PrefixBridge.StageFailureNearAmbientData A Z k D →
        ∃ i S X Y d, X = Sub42PrefixBridge.stageCandidate Z i S ∧
          Y = Z i ∧ Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {k : ℕ} {C M : ℝ} {a : ℕ},
        0 < C * M ^ a →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          Odd N ∧ 0 < (X''.image f).card ∧
          ∃ A τ₁ : ℝ, 0 < τ₁
            ∧ A ≤ ∑ y₀ ∈ X''.image f, (midpointExt1 (X''.image f) y₀ : ℝ)
            ∧ τ₁ = A / (2 * ((X''.image f).card : ℝ))
            ∧ Sub44Propagation.MidAvg44 (X''.image f) τ₁ C M a
            ∧ ((k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
              < (∏ r ∈ Finset.range k,
                  Sub44Propagation.sigma44 τ₁ (C * M ^ a) N r) * (N : ℝ) ^ k)) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {k : ℕ} {N M δ : ℝ} {sig : ℕ → ℝ},
        2 ≤ k → 1 ≤ M → M ≤ (k : ℝ) ^ 181 →
        1 / (17 * M ^ 4) ≤ δ →
        (∀ r : ℕ, r < k → δ / (2 * (2 * M ^ 2) ^ r) ≤ sig r) →
        oneThirteenthThreshold (1 / 1024) k ≤ N →
        (k : ℝ) ^ 2 * N ^ (k - 1)
          < (∏ r ∈ Finset.range k, sig r) * N ^ k) ∧
      (∀ (A : Finset ℤ) (D Q : ℕ), 1 ≤ Q →
        ∃ Z : ℕ → Finset ℤ,
          Sub42PrefixBridge.PrefixFamily A Z ∧
          (∀ i, (Z i).card = min A.card (2 * D * Q ^ i)) ∧
          ∀ i, 2 * D * Q ^ i ≤ A.card → (Z i).card = 2 * D * Q ^ i) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t D : ℕ} {T Mr : ℝ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (∀ S : Finset ℤ, S ⊆ A → Sub42PrefixBridge.SumFreeWrt S A →
          (S.card : ℝ) ≤ Mr) →
        T < ((k * t : ℕ) : ℝ) →
        ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (D : ℝ) →
        Mr < T →
        ∃ X Y : Finset ℤ, ∃ d : ℕ,
          Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {k : ℕ} {Nnat : ℕ} {M δ τ₁ : ℝ},
        2 ≤ k → 1 ≤ M → M ≤ (k : ℝ) ^ 181 →
        1 / (17 * M ^ 4) ≤ δ →
        δ * (Nnat : ℝ) / (2 * M ^ 2) ≤ τ₁ →
        oneThirteenthThreshold (1 / 1024) k ≤ (Nnat : ℝ) →
        (k : ℝ) ^ 2 * (Nnat : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k,
              Sub44Propagation.sigma44 τ₁ (M ^ 2) Nnat r)
            * (Nnat : ℝ) ^ k) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t D : ℕ},
        1 ≤ k →
        (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i) →
        (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card
            ≤ 2 * (Z (i - 1)).card) →
        (∀ i, 0 < i → i ≤ t →
          4 * ((Z (i - 1)).card : ℝ) * (k : ℝ) ^ 29 ≤ ((Z i).card : ℝ)) →
        (∀ i, 0 < i → i ≤ t → 2 * D ≤ (Z i).card) →
        (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) ∧
      (∀ {Xp : Finset ℤ}, Xp.Nonempty → ∀ {D : ℝ}, 1 ≤ D →
        ((Xp + Xp).card : ℝ) ≤ D * (Xp.card : ℝ) →
        ∀ {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N},
          Odd N → N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
          X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          Odd N ∧ 0 < (X''.image f).card ∧ (X''.image f).Nonempty
            ∧ (X''.image f).card = X''.card ∧ 0 < X''.card
            ∧ (((X''.image f) + (X''.image f)).card : ℝ)
                ≤ (2 * D) * ((X''.image f).card : ℝ)
            ∧ (1 / (17 * D ^ 4)) * (N : ℝ)
                ≤ ((X''.image f).card : ℝ)
            ∧ ∃ A τ₁ : ℝ,
                A = Sub51EmbeddingPackage.midRepSum51 (X''.image f)
                ∧ τ₁ = A / (2 * (((X''.image f).card : ℝ)))
                ∧ 0 < τ₁
                ∧ (((X''.image f).card : ℝ) ≤ A)
                ∧ A ≤ ∑ y₀ ∈ X''.image f,
                    (midpointExt1 (X''.image f) y₀ : ℝ)
                ∧ A = ∑ y₀ ∈ X''.image f,
                    (midpointExt1 (X''.image f) y₀ : ℝ)) ∧
      (∀ {D Q n : ℕ}, 1 ≤ D → 2 ≤ Q → 2 * D ≤ n →
        ∃ t : ℕ, 2 * D * Q ^ t ≤ n ∧ n < 2 * D * Q ^ (t + 1)
          ∧ Real.log ((n : ℝ) / (2 * (D : ℝ))) / Real.log (Q : ℝ) - 1
              < (t : ℝ)
          ∧ (Real.log (n : ℝ) - Real.log (2 * (D : ℝ)))
                / Real.log (Q : ℝ) - 1 ≤ (t : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N], Odd N → ∀ (S : Finset (ZMod N)) (U : ℝ),
        0 ≤ U →
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
          ‖fourierCoeff (Sub40Midpoint.ind40 S) ψ‖ ≤ U) →
        (S.card : ℝ) ^ 3 / (N : ℝ) - U * (N : ℝ) * (S.card : ℝ)
          ≤ (Sub40Midpoint.P40 S : ℝ)) ∧
      (∀ {B t : ℕ}, 0 < B →
        ∃ S : Finset (ZMod (2 * (2 * B) ^ t + 1)),
          B ^ t ≤ (t * (B - 1) ^ 2 + 1) * S.card
            ∧ (S + S).card ≤ (2 * B - 1) ^ t
            ∧ Sub40Midpoint.P40 S = S.card) ∧
      (∀ (A : Finset ℤ), ∃ A' : Finset ℤ, (∀ a ∈ A', 0 < a)
        ∧ (((A.card : ℝ) - 1) / 2 ≤ (A'.card : ℝ))
        ∧ (∀ S : Finset ℤ, S ⊆ A' → Sub42PrefixBridge.SumFreeWrt S A' →
            ∃ S' : Finset ℤ, S' ⊆ A ∧ S'.card = S.card
              ∧ Sub42PrefixBridge.SumFreeWrt S' A)) ∧
      (∃ X0 : ℝ, ∀ x ≥ X0,
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ (Nat.floor (oneThirteenthScale x) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      (∀ {C : ℝ}, 0 < C → ∀ a : ℕ, ∃ m : ℕ,
        ((Sub58MidAvgCounterexample.Tset m).card : ℝ) ^ 2
            / (C * (3 : ℝ) ^ a)
          > (Sub58MidAvgCounterexample.midpointCount
              (Sub58MidAvgCounterexample.Tset m) : ℝ)) ∧
      (∀ {D Q n t k : ℕ} {x c : ℝ},
        1 ≤ D → 2 ≤ Q → 0 < n → n < 2 * D * Q ^ (t + 1) →
        Real.log (n : ℝ) = x → 1 ≤ k →
        2 ≤ Real.log x → Real.log (Q : ℝ) ≤ 100 * Real.log x →
        Real.log (2 * (D : ℝ)) ≤ x / 2 + 2 →
        400 * Real.log x + 8 < x →
        0 < c → c ≤ 1 / 400 →
        c * ((k : ℝ) * (x / Real.log x)) < ((k * t : ℕ) : ℝ)) ∧
      (∀ {k : ℕ} {x : ℝ}, 1 ≤ k → 2 ≤ Real.log x → (k : ℝ) ≤ x →
        oneThirteenthThreshold (1 / 1024) k ≤ Real.sqrt (Real.exp x) →
        oneThirteenthThreshold (1 / 1024) k ≤ (Sub63QDChoice.D63 k : ℝ)
          ∧ 1 ≤ Sub63QDChoice.D63 k
          ∧ Real.log (2 * (Sub63QDChoice.D63 k : ℝ)) ≤ x / 2 + 2
          ∧ 4 * (k : ℝ) ^ 29 ≤ (Sub63QDChoice.Q63 k x : ℝ)
          ∧ 2 ≤ Sub63QDChoice.Q63 k x
          ∧ Real.log (Sub63QDChoice.Q63 k x : ℝ)
              ≤ 100 * Real.log x) ∧
      (∀ {k : ℕ} {C M : ℝ} {a : ℕ},
        0 < C * M ^ a →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          Odd N ∧ 0 < (X''.image f).card ∧
          ∃ A τ₁ : ℝ, 0 < τ₁
            ∧ A ≤ ∑ y₀ ∈ X''.image f, (midpointExt1 (X''.image f) y₀ : ℝ)
            ∧ τ₁ = A / (2 * ((X''.image f).card : ℝ))
            ∧ Sub59MidAvgExt.MidAvgExtRep44 (X''.image f) τ₁ C M a
            ∧ ((k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
              < (∏ r ∈ Finset.range k,
                  Sub44Propagation.sigma44 τ₁ (C * M ^ a) N r)
                * (N : ℝ) ^ k)) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {x c Mr Mdbl : ℝ} {A : Finset ℤ} {Z : ℕ → Finset ℤ} {t Dst : ℕ},
        0 < c → 0 < x → 2 ≤ Real.log x → 2 ≤ oneThirteenthScale x →
        ((∀ a ∈ A, 0 < a) ∧
          Sub42PrefixBridge.PrefixFamily A Z ∧
          (∀ S : Finset ℤ, S ⊆ A →
            Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr) ∧
          (c * (((Nat.floor (oneThirteenthScale x) : ℝ)) * (x / Real.log x))
            < (((Nat.floor (oneThirteenthScale x) * t : ℕ)) : ℝ)) ∧
          ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
              Sub42PrefixBridge.SumFreeWrt S A →
              ((Z i).card : ℝ) ≤
                (1 + 1 / ((Nat.floor (oneThirteenthScale x) : ℝ)) ^ 29) *
                  ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
            (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
              Sub42PrefixBridge.SumFreeWrt S A →
              Dst ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) ∧
          ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℝ))) ∧
          (oneThirteenthThreshold (1 / 1024)
              (Nat.floor (oneThirteenthScale x)) ≤ (Dst : ℝ)) ∧
          (2 ≤ Nat.floor (oneThirteenthScale x))) →
        ((1 ≤ Mdbl) ∧
          (Mdbl ≤ ((Nat.floor (oneThirteenthScale x) : ℝ)) ^ 181) ∧
          (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
            X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
            IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
            ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) →
            Odd N ∧ Xp.Nonempty ∧
            (oneThirteenthThreshold (1 / 1024)
                (Nat.floor (oneThirteenthScale x)) ≤ (N : ℝ)) ∧
            ((1 / (17 * Mdbl ^ 4)) * (N : ℝ)
              ≤ ((X''.image f).card : ℝ)) ∧
            Sub44Propagation.MidAvg44 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f)) 1 Mdbl 2)) →
        c * (((Nat.floor (oneThirteenthScale x) : ℝ)) * (x / Real.log x))
            ≤ Mr ∧
          (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
            ≤ Mr) ∧
      (∀ {D Q n t k : ℕ} {L x c : ℝ},
        1 ≤ D → 2 ≤ Q → 0 < n → n < 2 * D * Q ^ (t + 1) →
        1 ≤ L → Real.log (Q : ℝ) ≤ L → Real.log (2 * (D : ℝ)) ≤ L →
        Real.log (n : ℝ) = x → 1 ≤ k →
        2 ≤ Real.log x → L ≤ 100 * Real.log x →
        400 * Real.log x < x → 0 < c → c ≤ 1 / 400 →
        c * ((k : ℝ) * (x / Real.log x)) < ((k * t : ℕ) : ℝ)) ∧
      (∀ {n D Q k : ℕ},
        1 ≤ D → 2 ≤ Q → 1 ≤ k → 4 * (k : ℝ) ^ 29 ≤ (Q : ℝ) →
        2 * D ≤ n →
        ∃ t : ℕ, 2 * D * Q ^ t ≤ n ∧ n < 2 * D * Q ^ (t + 1) ∧
          ∃ Z : ℕ → Finset ℤ,
            Sub42PrefixBridge.PrefixFamily (Finset.Icc (1 : ℤ) (n : ℤ)) Z ∧
            (∀ i, 0 < i → i ≤ t → (Z i).card = 2 * D * Q ^ i) ∧
            (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i) ∧
            ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S (Finset.Icc (1 : ℤ) (n : ℤ)) →
                ((Z i).card : ℝ) ≤
                  (1 + 1 / (k : ℝ) ^ 29) *
                    ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
              (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S (Finset.Icc (1 : ℤ) (n : ℤ)) →
                D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))) ∧
      (∀ (C : ℝ), 0 < C → ∀ a : ℕ,
        ∃ m p : ℕ, ∃ _hp : p.Prime,
          ∃ S T : Finset (ZMod p),
            S = (Sub64MidAvgZModCounterexample.Sset m).image
                (fun n : ℕ => (n : ZMod p))
              ∧ T = (Sub64MidAvgZModCounterexample.Tset m).image
                (fun n : ℕ => (n : ZMod p))
              ∧ 2 * 3 ^ m < p ∧ T ⊆ S
              ∧ (((S + S).card) : ℝ) ≤ 3 * ((S.card) : ℝ)
              ∧ ((S.card) : ℝ) = (3 : ℝ) ^ m
              ∧ ((T.card) : ℝ) = (2 : ℝ) ^ m
              ∧ Sub44Propagation.tau44 1 (C * (3 : ℝ) ^ a) m
                  ≤ ((T.card) : ℝ)
              ∧ ((T.card) : ℝ) ^ 2 / (C * (3 : ℝ) ^ a)
                  > Sub44Propagation.midRepSum44 T
              ∧ ¬ Sub44Propagation.MidAvg44 S 1 C 3 a) ∧
      (∀ {a b : ℤ} {E : Finset ℤ}, E ⊆ Finset.Icc a b →
        (((E.card : ℝ) - 1) / 2) * (E.card : ℝ)
          ≤ (Sub66IntervalPairEnergy.pairEnergyInt E (Finset.Icc a b) : ℝ)) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (k : ℝ) →
        Real.log (Sub69MdblBound.Mdbl k) ≤ 181 * (k : ℝ)) ∧
      (∀ {k : ℕ} {N M δ C0 B : ℝ} {sig : ℕ → ℝ},
        2 ≤ k → 0 < N → 1 ≤ M → Real.log M ≤ 181 * (k : ℝ) →
        1 / (17 * M ^ 4) ≤ δ → (k : ℝ) ^ 13 ≤ Real.log N →
        0 < C0 → 0 < B → 1 ≤ B →
        Real.log C0 ≤ 363 * (k : ℝ) → Real.log B ≤ 1 + 363 * (k : ℝ) →
        (∀ r : ℕ, r < k → δ / (C0 * B ^ r) ≤ sig r) →
        (k : ℝ) ^ 2 * N ^ (k - 1)
          < (∏ r ∈ Finset.range k, sig r) * N ^ k) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
          {S : Finset G}, S.Nonempty →
        bohrSet (Sub67Bogolyubov.densitySpectrum S
            (Real.sqrt ((S.card : ℝ) / (Fintype.card G : ℝ)) / 2)) (1 / 2)
          ⊆ 2 • S - 2 • S) ∧
      (∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ},
        0 ≤ ρ → 2 ≤ N → 1 ≤ Γ.card →
        ∃ K : ℕ, 1 ≤ K ∧ K ^ Γ.card < N ∧ N ≤ (K + 1) ^ Γ.card ∧
          ∃ x : ZMod N, x ≠ 0 ∧
            ∀ j : ℕ, j ≤ ⌊ρ * (K : ℝ) / (2 * Real.pi)⌋₊ →
              j • x ∈ bohrSet Γ ρ) ∧
      (∀ {L : ℕ} {E T : Finset ℤ},
        E ⊆ T → T ⊆ Finset.Icc (0 : ℤ) ((L : ℤ) - 1) →
        4 ≤ E.card →
        (L : ℝ) - (T.card : ℝ) ≤ (E.card : ℝ) ^ 2 / (16 * (L : ℝ)) →
        ∀ {τ F : ℝ}, 0 ≤ τ → τ ≤ (E.card : ℝ) → 1 ≤ F →
          (L : ℝ) ≤ F * (T.card : ℝ) →
          (E.card : ℝ) * τ ^ 3 / (128 * F ^ 2 * (T.card : ℝ) ^ 2)
            ≤ (Sub73IntervalGoodMid.pairEnergyInt E T : ℝ)) ∧
      (∀ {ιt : Type*} [DecidableEq ιt] {ι : Finset ιt}
          {J : ιt → Finset ℤ} {a' b' : ιt → ℤ} {E S : Finset ℤ} {L : ℕ},
        E ⊆ S →
        (∀ i ∈ ι, ∀ j ∈ ι, i ≠ j → Disjoint (J i) (J j)) →
        (∀ i ∈ ι, J i ⊆ Finset.Icc (a' i) (b' i)) →
        (∀ i ∈ ι, (Finset.Icc (a' i) (b' i)).card ≤ L) →
        (∀ i ∈ ι, Finset.Icc (a' i) (b' i) ⊆ S ∩ J i) →
        ((E.card : ℝ) / 2 ≤ ∑ i ∈ ι.filter
            (fun i => 16 * L ^ 2 ≤ (E ∩ J i).card ^ 3),
            ((E ∩ J i).card : ℝ)) →
        (E.card : ℝ) ^ 2 ≤ 16 * (ι.card : ℝ) ^ 2
          * (Sub74ChunkCover.pairEnergyInt E S : ℝ)) ∧
      (∀ {Xp : Finset ℤ}, Xp.Nonempty → ∀ {kf : ℕ}, 2 ≤ kf →
        (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) →
        ((Xp + Xp).card : ℝ)
          ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
        ∀ {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N},
          X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 →
          Odd N →
          oneThirteenthThreshold (1 / 1024) kf ≤ (N : ℝ) →
          (((X''.image f).card : ℝ) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
            ≤ Sub44Propagation.midRepSum44 (X''.image f)) →
          Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
            (Sub69MdblBound.Mdbl kf) 2 →
          Odd N ∧ Xp.Nonempty
            ∧ (oneThirteenthThreshold (1 / 1024) kf ≤ (N : ℝ))
            ∧ ((1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
              ≤ ((X''.image f).card : ℝ))
            ∧ (((X''.image f).card : ℝ)^2 / (Sub69MdblBound.Mdbl kf)^2
              ≤ Sub44Propagation.midRepSum44 (X''.image f))
            ∧ Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
              (Sub69MdblBound.Mdbl kf) 2
            ∧ ((1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
                / (2 * (Sub69MdblBound.Mdbl kf)^2)
              ≤ Sub57FinalAssembly.tau1Canon (X''.image f))
            ∧ ((kf : ℝ)^2 * (N : ℝ)^(kf - 1)
              < (∏ r ∈ Finset.range kf,
                  Sub44Propagation.sigma44
                    (Sub57FinalAssembly.tau1Canon (X''.image f))
                    ((Sub69MdblBound.Mdbl kf)^2) N r) * (N : ℝ)^kf)
            ∧ ((1 : ℝ) ≤ Sub69MdblBound.Mdbl kf)
            ∧ (Real.log (Sub69MdblBound.Mdbl kf)
                ≤ 181 * (kf : ℝ))) ∧
      (∀ {k : ℕ} {Xp X'' : Finset ℤ} {N : ℕ} [NeZero N] {f : ℤ → ZMod N},
        2 ≤ k → X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        oneThirteenthThreshold (1 / 1024) k
          ≤ ((691200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 29) * (Xp.card : ℝ) →
        (k : ℝ) ^ 13 ≤ Real.log (N : ℝ)) ∧
      (∀ {x c Mr : ℝ}, 640000 ≤ x →
        ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) →
        0 < c → c ≤ 1 / 800 →
        (∀ S : Finset ℤ,
          S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          (S.card : ℝ) ≤ Mr) →
        ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
          (∀ a ∈ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ), 0 < a)
          ∧ Sub42PrefixBridge.PrefixFamily
              (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
          ∧ (∀ S : Finset ℤ,
              S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
              Sub42PrefixBridge.SumFreeWrt S
                (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
              (S.card : ℝ) ≤ Mr)
          ∧ (c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
                * (x / Real.log x))
              < (((Nat.floor (oneThirteenthScale x) * t : ℕ)) : ℝ))
          ∧ ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S
                  (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
                ((Z i).card : ℝ) ≤
                  (1 + 1 / (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)) ^ 29) *
                    ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
              (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S
                  (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
                Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                  ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))
          ∧ ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
          ∧ (oneThirteenthThreshold (1 / 1024)
                (Nat.floor (oneThirteenthScale x))
              ≤ ((Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x)) : ℕ)
                  : ℝ))
          ∧ (2 ≤ Nat.floor (oneThirteenthScale x))
          ∧ (2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ t
              ≤ Nat.floor (Real.exp x))
          ∧ (Nat.floor (Real.exp x)
              < 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x
                  ^ (t + 1))
          ∧ (∀ i, 0 < i → i ≤ t →
              (Z i).card = 2 * Sub63QDChoice.D63
                  (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
          ∧ (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i)) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ C M : ℝ} {a : ℕ},
        Odd N → 0 < S.card → 0 < C * M ^ a →
        (((∀ s : ℕ, ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ (C * M ^ a))
              (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
                * (2 * Sub44Propagation.tau44 τ₁ (C * M ^ a) (s + 1 + 1))
              ≤ (Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℝ))
          ∧ ((S.card : ℝ) * (2 * τ₁)
              ≤ (Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N)
                  : ℝ)))
        ∨
        ((∀ s : ℕ, ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ (C * M ^ a))
              (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) ^ 2
                / (C * M ^ a)
              ≤ Sub44Propagation.midRepSum44
                  (Sub38ExtensionEnergy.extSet38 S (s + 1) y))
          ∧ (∃ A : ℝ, A ≤ ∑ y₀ ∈ S, (midpointExt1 S y₀ : ℝ)
              ∧ τ₁ = A / (2 * (S.card : ℝ))))) →
        Sub59MidAvgExt.MidAvgExt44 S τ₁ C M a) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {K0 : ℝ} {L : ℕ}
          {lift : Finset (ZMod N) → Finset ℤ},
        0 < K0 →
        (∀ T : Finset (ZMod N), T ⊆ S →
          (lift T).card = T.card ∧
          lift T ⊆ Finset.Icc 0 ((L : ℤ) - 1) ∧
          Sub44Propagation.midRepSum44 T
            = Sub85MidAvgExtAssemble2.PInt85 (lift T)) →
        (∀ (s : ℕ) (T' : Finset ℤ),
          T' ⊆ Finset.Icc 0 ((L : ℤ) - 1) →
          Sub44Propagation.tau44 ((S.card : ℝ) / (2 * K0)) K0 (s + 1)
            ≤ (T'.card : ℝ) →
          (T'.card : ℝ) ^ 2 / K0 ≤ Sub85MidAvgExtAssemble2.PInt85 T') →
        Sub59MidAvgExt.MidAvgExtRep44 S ((S.card : ℝ) / (2 * K0)) K0 1 0) ∧
      (∀ {x c Mr : ℝ}, 640000 ≤ x →
        ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) →
        0 < c → c ≤ 1 / 800 →
        (∀ S : Finset ℤ,
          S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          (S.card : ℝ) ≤ Mr) →
        (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
          Xp.Nonempty →
          ((Xp + Xp).card : ℝ)
            ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
              * (Xp.card : ℝ) →
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
          (((X''.image f).card : ℝ) ^ 2
            / (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
            ≤ Sub44Propagation.midRepSum44 (X''.image f))) →
        (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
          Xp.Nonempty →
          ((Xp + Xp).card : ℝ)
            ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
              * (Xp.card : ℝ) →
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
          Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
            (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2) →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {N k : ℕ} [NeZero N], Odd N →
        ∀ {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
          {β : Fin k → Fin k → ℝ} {m : ℕ},
          (∀ i j, 0 ≤ β i j) →
          (∀ i, X i ⊆ S) → (∀ j, Atilde j ⊆ S) →
          0 < m → (∀ i, m ≤ (X i).card) →
          ((∏ p : CollisionPair k, β p.i p.j) *
              (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (k - 1)
            ≤ ((Sub91SamplerGlue.prodGoodTuples X Atilde).card : ℝ)) →
          ((k : ℝ) * (k : ℝ) / (m : ℝ) <
            (∏ p : CollisionPair k, β p.i p.j) / (4 : ℝ) ^ (k - 1)) →
          ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
            ∀ i j : Fin k, i < j →
              ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {N k : ℕ} [NeZero N], Odd N →
        ∀ {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
          {β : Fin k → Fin k → ℝ} {m : ℕ},
          (∀ i j, 0 ≤ β i j) →
          (∀ i, X i ⊆ S) → (∀ j, Atilde j ⊆ S) →
          0 < m → (∀ i, m ≤ (X i).card) →
          Sub99SamplerProduct.GramProductBound X Atilde β →
          ((k : ℝ) * (k : ℝ) / (m : ℝ) <
            (∏ p : CollisionPair k, β p.i p.j) / (4 : ℝ) ^ (k - 1)) →
          ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
            ∀ i j : Fin k, i < j →
              ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {k : ℕ} {L C₂ : ℝ}, 0 < L →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          0 < (X''.image f).card ∧
          (∀ (r : ℕ) (y : Fin r → ZMod N),
            y ∈ goodPrefixes (X''.image f)
                (Sub103FinalTauSeq.tau103
                  (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂) r →
            ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
                * (2 * Sub103FinalTauSeq.tau103
                    (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂ (r + 1))
              ≤ (Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℝ)) ∧
          ((k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1) <
            ∏ r ∈ Finset.range k, Sub103FinalTauSeq.tau103
              (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂ (r + 1))) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {N : ℕ} [NeZero N], 2 ≤ N →
        ∀ {S : Finset (ZMod N)}, S.Nonempty →
        ∀ {M : ℝ}, 1 ≤ M →
        ((S + S).card : ℝ) ≤ M * (S.card : ℝ) →
        ∀ {delta : ℝ}, delta = (S.card : ℝ) / (N : ℝ) →
        1 / (17 * M ^ 4) ≤ delta →
        ∃ (x0 : ZMod N) (ell : ℕ) (T : Finset (ZMod N)),
          x0 ≠ 0 ∧ S ⊆ T + Sub76Freiman.progdiff x0 ell ∧
          (∀ s ∈ S, ∃ t ∈ T, ∃ j : ℤ, |j| ≤ (ell : ℤ) ∧ s = t + j • x0) ∧
          (T.card : ℝ) * (ell : ℝ) ≤ M ^ 5 * (S.card : ℝ) ∧
          (T.card : ℝ) * (ell : ℝ) ≤ M ^ 6 * (S.card : ℝ) ∧
          (T.card : ℝ) * ((ell : ℝ) + 1) ≤ M ^ 5 * (S.card : ℝ) ∧
          ell ≤ N ∧ (2 * (ell : ℝ)) ≤ 34 * M ^ 4 * (S.card : ℝ) ∧
          ∃ D : Finset (AddChar (ZMod N) ℂ),
            (D.card : ℝ) ≤ 8 * Real.log (1 / delta) / delta ∧
            bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S ∧
            ∃ ell0 : ℕ, ell ≤ ell0 ∧
              (∀ j : ℕ, j ≤ ell0 →
                j • x0 ∈ bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))) ∧
              (1 / (2 * ((D.card : ℝ) + 1)))
                  * (N : ℝ) ^ ((1 : ℝ) / (D.card : ℝ)) / (4 * Real.pi) - 1
                ≤ (ell0 : ℝ)) ∧
      (∀ {τ₁ L C₂ : ℝ} {N k : ℕ},
        0 < τ₁ → 0 < L → 1 ≤ N → 1 ≤ k → 0 < C₂ →
        1 ≤ Real.log (2 * L / τ₁) →
        (k : ℝ) * Real.log (2 * L)
          < C₂ ^ (2 ^ k - 1) * (Real.log (2 * L / τ₁)) ^ (2 ^ k) →
        ¬ ((k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k,
              Sub100TauSequence.tau100 τ₁ L C₂ (r + 1) / (N : ℝ))
            * (N : ℝ) ^ k)) ∧
      (Sub113HalfSpectrumPerturb.T567p.card = 48
        ∧ Sub113HalfSpectrumPerturb.P40 Sub113HalfSpectrumPerturb.T567p = 48
        ∧ ¬ (((48 : ℝ) / 567) * (48 : ℝ) ^ 2 / 4
            ≤ (Sub113HalfSpectrumPerturb.P40
                Sub113HalfSpectrumPerturb.T567p : ℝ))
        ∧ ∀ ψ : AddChar (ZMod 567) ℂ, ψ ≠ 0 →
            ‖Sub113HalfSpectrumPerturb.muHat567p ψ‖ < Real.sqrt 2 / 3) ∧
      (∀ {c α0 L0 P0 Tcard : ℝ}, 0 < c → c ≤ 1 / 2 →
        Sub116RothMultIteration.IncrementHypothesisMult c L0 →
        Sub116RothMultIteration.DenseCubeHypothesis L0 →
        0 < α0 → α0 ≤ 1 / 2 → 1 ≤ L0 → Tcard = α0 * L0 →
        Tcard ^ 2 * Real.exp (-((5761 / c ^ 6) * (Real.log (2 / α0)) ^ 3)) / 64
          ≤ P0) ∧
      (∀ (k : ℕ), 2 ≤ k →
        Real.log (Sub69MdblBound.Mdbl k) ≤ 250 * Real.log (k : ℝ) + 700) ∧
      (∀ {k α Mdbl C : ℝ},
        (2 : ℝ) ^ 88 ≤ k → 2 ≤ k → 1 ≤ Mdbl →
        Real.log Mdbl ≤ 250 * Real.log k + 700 →
        0 < α → α ≥ 1 / (34 * Mdbl ^ 4) →
        0 ≤ C → C ≤ 10 ^ 8 →
        C * (Real.log (2 / α)) ^ 3 ≤ 363 * k) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (hBdef : B = bohrSet Γ ρ) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (_hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B.card : ℝ))
    (hMsat133 : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
      (∃ (ψ : AddChar (ZMod p) ℂ) (ψ₁ : AddChar (ZMod p) ℂ)
          (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ₁ = ψ + ψ ∧ ψ₁ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ₁ ≠ 0 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 <
          ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) ψ₁‖ ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
          ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ∧
        B'' = B.filter (fun y => z - y ∈ bohrSet {ψ₁} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ₁} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
        (p : ℝ) / 20 ≤ ((bohrSet {ψ₁} (1 / 2 : ℝ)).card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) *
            (1 + ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ^ 2 / 4)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) *
            (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) ^ 2 / 64)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) / 20 ≤ (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) / 20 ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hoddp : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ)
    {T B : Finset (ZMod p)}
    (hBdef : B = bohrSet Γ (1 / (21 * (((Γ.card : ℝ)) + 1))))
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B.card : ℝ))
    (hM2 : 2 ≤ (Sub108LocalizedGamma.signedSpan108 Γ).card) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
      (∃ (χ : AddChar (ZMod p) ℂ) (T'' B' : Finset (ZMod p)) (z : ZMod p),
        χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
        B' = B.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B' ⊆ B ∧ T'' ⊆ B' ∧
        (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) * (1 + (((T.card : ℝ) / (p : ℝ)) ^ 2) / 32)
          ≤ (T''.card : ℝ) / (B'.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 <
          ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) χ‖) ∨
      (∃ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
        ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
          (((B'' = B.filter (fun x => 0 ≤ (ψ x).re)) ∧
              (T'' = T.filter (fun x => 0 ≤ (ψ x).re)) ∧
              (∀ x ∈ B'', ‖ψ x - 1‖ ≤ 1 / 4) ∧
              (∀ x ∈ B'', 31 / 32 ≤ (ψ x).re)) ∨
            ((B'' = B.filter (fun x => (ψ x).re < 0)) ∧
              (T'' = T.filter (fun x => (ψ x).re < 0)) ∧
              (∀ x ∈ B'', ‖ψ x + 1‖ ≤ 1 / 4) ∧
              (∀ x ∈ B'', (ψ x).re ≤ -31 / 32))) ∧
          ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) / 2 ≤ (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) * ((T''.card : ℝ) / (T.card : ℝ)) ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              (31 / 32 + |(∑ x ∈ T, (ψ x).re) / (T.card : ℝ)|) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
          (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T : Finset (ZMod p)} (hT : T.Nonempty) ,
    ((T.card : ℝ) ^ 3 / (2 * (p : ℝ)) ≤ (Sub40Midpoint.P40 T : ℝ)) ∨
      (∃ ψ : AddChar (ZMod p) ℂ, ψ ≠ 0 ∧
        ((T.card : ℝ) / (p : ℝ)) ^ 2 / 2 <
          ‖fourierCoeff (Sub40Midpoint.ind40 T) ψ‖)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (_hpodd : Odd p)
    {T : Finset (ZMod p)} (hT : T.Nonempty)
    (_hαle : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    {ψ0 : AddChar (ZMod p) ℂ} (hψ0ne : ψ0 ≠ 0)
    (hψ0 : ((T.card : ℝ) / (p : ℝ)) / 2 <
      ‖fourierCoeff (densityOfSubset T) ψ0‖ ^ 2) ,
    ∃ (z : ZMod p) (T' B' : Finset (ZMod p)),
      B' = Finset.univ.filter
          (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      B' = (bohrSet {ψ0} (1 / 2 : ℝ)).image (fun b => z - b) ∧
      T' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T' = T ∩ B' ∧
      T' ⊆ T ∧ T' ⊆ B' ∧
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + ((T.card : ℝ) / (p : ℝ)) / 8) ≤
        Sub71Midpoint.densityBohr71 T (bohrSet {ψ0} (1 / 2 : ℝ)) z ∧
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + ((T.card : ℝ) / (p : ℝ)) / 8) ≤
        (T'.card : ℝ) / (B'.card : ℝ) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {ψ0} (1 / 2 : ℝ)).card : ℝ) ∧
      (p : ℝ) / 20 ≤ (B'.card : ℝ) ∧
      Sub40Midpoint.P40 T' ≤ Sub40Midpoint.P40 T ∧
      ((Sub40Midpoint.P40 T' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hH : Sub134RothAssembly.Hlocβ12) (hTne : T.Nonempty)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2) ,
    ((T.card : ℝ) ^ 2 * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {T B : Finset (ZMod p)} (hT : T.Nonempty) (hB : B.Nonempty)
    {ψ0 : AddChar (ZMod p) ℂ} (hψ0 : ψ0 ≠ 0) ,
    ∃ x : ZMod p,
      ((T.card : ℝ) / (p : ℝ)) *
        (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B) ψ0‖ ^ 2) ≤
        Sub127L2kEnergy.dens127 T B x) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    (Tseq Bseq : ℕ → Finset (ZMod p))
    (Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)) (g h : ℕ → ℕ) (N : ℕ)
    (hTne : ∀ i, i ≤ N → (Tseq i).Nonempty)
    (hTsubB : ∀ i, i ≤ N → Tseq i ⊆ Bseq i)
    (hTsub : ∀ i, i < N → Tseq (i + 1) ⊆ Tseq i)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hstep : ∀ i, i < N →
      (g (i + 1) = g i + 1 ∧ h (i + 1) = h i ∧
        Sub128IterationFinal.amb128 (Tseq i) * (1 + (Sub128IterationFinal.amb128 (Tseq i)) ^ 2 / 32) ≤
          Sub128IterationFinal.rel128 (Tseq (i + 1)) (Bseq (i + 1)) ∧
        Sub128IterationFinal.rel128 (Tseq i) (Bseq i) * (Bseq i).card / 20 ≤
          (Bseq (i + 1)).card ∧
        (Γseq (i + 1)).card = (Γseq i).card + 1) ∨
      (g (i + 1) = g i ∧ h (i + 1) = h i + 1 ∧
        ((Tseq i).card : ℝ) / 2 ≤ ((Tseq (i + 1)).card : ℝ) ∧
        Sub128IterationFinal.rel128 (Tseq i) (Bseq i) * (Bseq i).card / 2 ≤
          (Bseq (i + 1)).card ∧
        (Γseq (i + 1)).card = (Γseq i).card + 1))
    (hterm : (Tseq N).card ^ 2 * Sub128IterationFinal.rel128 (Tseq N) (Bseq N) /
        (4 * (8 : ℝ) ^ (Γseq N).card) ≤ ((Sub40Midpoint.P40 (Tseq N) : ℕ) : ℝ))
    (hp16 : 16 ≤ p)
    (hα0le : Sub128IterationFinal.amb128 (Tseq 0) ≤ 1 / 2)
    (hgpow : (2 : ℝ) ^ g N ≤ 2 * Real.log (p : ℝ))
    (hhN : (h N : ℝ) ≤ Real.log (p : ℝ))
    (hΓ0le : ((Γseq 0).card : ℝ) ≤ Real.log (p : ℝ)) ,
    ((Tseq 0).card : ℝ) ^ 2 *
        Real.exp (-(100 * Real.log (p : ℝ) *
          (Real.log (p : ℝ) + Real.log (2 / Sub128IterationFinal.amb128 (Tseq 0))))) / 64 ≤
      ((Sub40Midpoint.P40 (Tseq 0) : ℕ) : ℝ) ∧
    g N + h N = N ∧ N ≤ p ∧ (Γseq N).card = (Γseq 0).card + N ∧
    Real.log (1 / Sub128IterationFinal.amb128 (Tseq N)) + Real.log 20 ≤
      (2 : ℝ) ^ g N * (Real.log (1 / Sub128IterationFinal.amb128 (Tseq 0)) + Real.log 20 +
        (h N : ℝ) * Real.log 2) ∧
    (g N : ℝ) ≤ 2 * Real.log (p : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B C : Finset (ZMod p)}
    {ψ₁ : AddChar (ZMod p) ℂ}
    (hBdef : B = bohrSet Γ ρ) (hCdef : C = bohrSet {ψ₁} (1 / 2 : ℝ))
    (_hsub : T ⊆ B) (hTne : T.Nonempty) (hρ0 : 0 ≤ ρ)
    (hψ₁ne : ψ₁ ≠ 0) (hψ₁diff : ψ₁ ≠ -ψ₁)
    (hsmallM138 : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ ≠ ψ₁ → ψ ≠ -ψ₁ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        ((T.card : ℝ) / (B.card : ℝ)) / 2) ,
    (((T.card : ℝ) / (p : ℝ)) ^ 2) *
        (1 + 2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ^ 2 *
            ‖Erdos787Analytic.fourierCoeff (densityOfSubset C) ψ₁‖ ^ 2 -
          Sub138LocalizedIncrement.errBound138 Γ ψ₁ ((T.card : ℝ) / (B.card : ℝ)) C B) ≤
      ((B.card : ℝ))⁻¹ * ∑ x ∈ B, (Sub71Midpoint.densityBohr71 T C x) ^ 2) ∧
      (∀ {N k : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
    {β : Fin k → Fin k → ℝ} {mn : ℕ} {α Mdbl : ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hXS : ∀ i, X i ⊆ S) (hAtildeS : ∀ j, Atilde j ⊆ S)
    (hmpos : 0 < mn) (hm : ∀ i, mn ≤ (X i).card)
    (hGram : Sub99SamplerProduct.GramProductBound X Atilde β)
    (hk88 : (2 : ℝ) ^ 88 ≤ (k : ℝ)) (hk2 : 2 ≤ (k : ℝ)) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log (k : ℝ) + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) (hαle : α ≤ 4)
    (hβge : ∀ i j : Fin k, i < j → α / 4 ≤ β i j)
    (hmlog : 2000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) < Real.log (mn : ℝ)) ,
    ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
      ∀ i j : Fin k, i < j →
        ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} {Γ0 : Finset (AddChar (ZMod p) ℂ)}
    {ρ0 α0 : ℝ}
    (hH : Sub134RothAssembly128.Hlocβ128)
    (hMcard8_all134 : ∀ (s : ℕ) (Γ' : Finset (AddChar (ZMod p) ℂ))
        (ρ' : ℝ) (B' : Finset (ZMod p)),
      Γ0 ⊆ Γ' → Γ'.card ≤ Γ0.card + s → ρ' = ρ0 / (2 : ℝ) ^ s →
      B' = bohrSet Γ' ρ' → B'.Nonempty →
      (p : ℝ) ≤ (8 : ℝ) ^ Γ'.card * ((Sub108LocalizedGamma.signedSpan108 Γ').card : ℝ)
        * (B'.card : ℝ))
    (hρ0def : ρ0 = 1 / (16 * ((Γ0.card : ℝ) + 1)))
    (hTne : T.Nonempty)
    (hTsub0 : T ⊆ bohrSet Γ0 ρ0)
    (hα0eq : α0 = (T.card : ℝ) / (p : ℝ))
    (hα0le : α0 ≤ 1 / 2)
    (hΓ0 : (Γ0.card : ℝ) ≤ 8 * Real.log (2 / α0) + 1) ,
    ((T.card : ℝ) ^ 2 * Real.exp (-(10000 * (Real.log (2 / α0)) ^ 2)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp (-(10000 * (Real.log (2 / α0)) ^ 2))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    {ψ0 : AddChar (ZMod p) ℂ}
    (_hBdef : B = bohrSet Γ ρ) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (_hψ0M : ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ)
    (hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hlarge : ((T.card : ℝ) / (B.card : ℝ)) / 2 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖)
    (hBsmall131 : ‖Erdos787Analytic.fourierCoeff (densityOfSubset B) ψ0‖ ≤
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖ / 4) ,
    ∃ (T'' B'' : Finset (ZMod p)) (z : ZMod p),
      B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
      ((T.card : ℝ) / (B.card : ℝ)) *
          (1 + ((T.card : ℝ) / (B.card : ℝ)) / 32)
        ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
      ((T.card : ℝ) / (B.card : ℝ)) *
          (1 + ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖ / 16)
        ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (B.card : ℝ)) ^ 2) * (B.card : ℝ) / 512
        ≤ (B''.card : ℝ) ∧
      (B.card : ℝ) * Real.exp
          (-(1920 * (Real.log (2 / ((T.card : ℝ) / (B.card : ℝ)))) ^ 2))
        ≤ (B''.card : ℝ) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {ψ0} (1 / 2 : ℝ)).card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hH : Sub140TracedIteration.Hstep140') (hMcard8_all140 : Sub140TracedIteration.HMcard8All140 T)
    (hTne : T.Nonempty)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2) ,
    ((T.card : ℝ) ^ 2 * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T Bp : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBsub : Bp ⊆ bohrSet Γ ρ)
    (hsub : T ⊆ Bp) (hTne : T.Nonempty)
    (hβle : (T.card : ℝ) / (Bp.card : ℝ) ≤ 1 / 2)
    (_hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hχne : χ ≠ 0)
    (htrig : ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖)
    (hReg141 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hsmallM141 : ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ →
      ψ ≠ χ → ψ ≠ -χ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        (((T.card : ℝ) / (Bp.card : ℝ)) / 2))
    (hErr141 : Sub138LocalizedIncrement.errBound138 Γ χ ((T.card : ℝ) / (Bp.card : ℝ))
        (bohrSet {χ} (1 / 2 : ℝ)) Bp ≤
      (2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ^ 2 *
        ‖Erdos787Analytic.fourierCoeff
          (densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)
    (hEq141 : ∑ t ∈ T,
        ((Bp.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
      (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (Bp.card : ℝ) *
        ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2b141 : ∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
        Sub141IncrementStep.tracedCount141 Bp (bohrSet {χ} (1 / 2 : ℝ)) x ≤
      (65 / 64) * (∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
        ((Bp.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) / (p : ℝ))) ,
    ∃ x ∈ Bp, ∃ (T'' B'' : Finset (ZMod p)),
      B'' = Bp.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ Bp ∧ T'' ⊆ B'' ∧ B'' ⊆ bohrSet Γ ρ ∧
      (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
      ((T.card : ℝ) / (Bp.card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) / 800 ≤ (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) ,
    DissociatedSet {γ} ∧
    ∃ η : AddChar (ZMod p) ℂ, η ∉ Sub108LocalizedGamma.signedSpan108 {γ} ∧
      (3 : ℝ) / 4 <
        ‖Erdos787Analytic.fourierCoeff
          (densityOfSubset (bohrSet {γ} (1 / 42 : ℝ))) η‖) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (χ : AddChar (ZMod p) ℂ)
    (C T Bp : Finset (ZMod p)) (hBp : Bp.Nonempty) (hC : C.Nonempty) ,
    Sub142Equidistribution.Hstep142' Γ χ C T Bp) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) {ρ' : ℝ}
    (hρ'0 : 0 ≤ ρ') (hρ'le : ρ' ≤ 1 / 8)
    (hB2 : 2 ≤ (bohrSet {γ} ρ').card) ,
    ∃ (B' T : Finset (ZMod p)) (χ : AddChar (ZMod p) ℂ),
      B' = bohrSet {γ} ρ' ∧ T = {0} ∧ χ = γ + γ ∧
      T ⊆ B' ∧ B' ⊆ bohrSet {γ} ρ' ∧
      (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2 ∧
      χ ∉ Sub108LocalizedGamma.signedSpan108 {γ} ∧ χ ≠ 0 ∧ DissociatedSet {γ} ∧
      ((Sub108LocalizedGamma.signedSpan108 {γ}).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ∧
      ¬ (∑ t ∈ T,
          ((B'.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
        (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (B'.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ))) ∧
      ¬ (∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 B' (bohrSet {χ} (1 / 2 : ℝ)) x ≤
        (65 / 64) * (∑ x ∈ B',
          (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          (((B'.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) / (p : ℝ))) ∧
      ¬ (Sub138LocalizedIncrement.errBound138 {γ} χ ((T.card : ℝ) / (B'.card : ℝ))
          (bohrSet {χ} (1 / 2 : ℝ)) B' ≤
        (2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ^ 2 *
          ‖Erdos787Analytic.fourierCoeff
            (densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B'.card : ℝ))
    (hβle : (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2)
    (hsmallM143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ ≠ χ → ψ ≠ -χ →
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ‖ ≤
          (((T.card : ℝ) / (B'.card : ℝ)) / 2))
    (hErr143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      Sub138LocalizedIncrement.errBound138 Γ χ ((T.card : ℝ) / (B'.card : ℝ))
          (bohrSet {χ} (1 / 2 : ℝ)) B' ≤
        (2 * ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ^ 2 *
          ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)
    (hEq143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∑ t ∈ T,
          ((B'.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
        (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (B'.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2b143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 B' (bohrSet {χ} (1 / 2 : ℝ)) x ≤
        (65 / 64) * (∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          ((B'.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) / (p : ℝ)))
    (hBsmall143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B') χ‖ ≤
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ / 4) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B'.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
          (2 : ℝ) ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) ∧
          z ∈ B' ∧
          B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧ B'' ⊆ bohrSet Γ ρ ∧
          (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
                (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) * (1 + 1 / 32)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 800 ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
          B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff
                (Erdos787Analytic.densityOfSubset T) χ‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff
                (Erdos787Analytic.densityOfSubset T) χ‖ / 256
            ≤ (B''.card : ℝ) ∧
          (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 1024 ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
            B'' ⊆ B' ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
            (((B'' = B'.filter (fun x => 0 ≤ (ψ x).re)) ∧
                (T'' = T.filter (fun x => 0 ≤ (ψ x).re)) ∧
                (∀ x ∈ B'', ‖ψ x - 1‖ ≤ 1 / 4) ∧
                (∀ x ∈ B'', 31 / 32 ≤ (ψ x).re)) ∨
              ((B'' = B'.filter (fun x => (ψ x).re < 0)) ∧
                (T'' = T.filter (fun x => (ψ x).re < 0)) ∧
                (∀ x ∈ B'', ‖ψ x + 1‖ ≤ 1 / 4) ∧
                (∀ x ∈ B'', (ψ x).re ≤ -31 / 32))) ∧
            ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 2 ≤ (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) / 2 ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) * ((T''.card : ℝ) / (T.card : ℝ)) ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) *
                (31 / 32 + |(∑ x ∈ T, (ψ x).re) / (T.card : ℝ)|) / 2 ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (B'' ⊆ B'.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
            (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T Bp : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBsub : Bp ⊆ bohrSet Γ (1 / (21 * ((Γ.card : ℝ) + 1))))
    (hsub : T ⊆ Bp) (hTne : T.Nonempty) (hBpne : Bp.Nonempty)
    (hβle : (T.card : ℝ) / (Bp.card : ℝ) ≤ 1 / 2)
    (hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hχne : χ ≠ 0)
    (hΓdis : DissociatedSet Γ)
    (hReg144 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hVar144 : (Bp.card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) *
        (((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ^ 2) *
        (1 + 3 * (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
      ∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2)
    (hEqK144 : ∑ t ∈ T,
        ((Bp.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
      ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
        (((T.card : ℝ) / (p : ℝ)) * (Bp.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2bK144 : ∑ x ∈ Bp,
        (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 Bp (bohrSet {χ} (1 / 2 : ℝ)) x ≤
      ((p : ℝ) / (Bp.card : ℝ)) *
        ((∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          (((Bp.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) /
            (p : ℝ))))
    (hhK144 : ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
        ((p : ℝ) / (Bp.card : ℝ)) *
        (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
      (1 + 3 * (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) / 2) ,
    ∃ x ∈ Bp, ∃ (T'' B'' : Finset (ZMod p)),
      B'' = Bp.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ Bp ∧ T'' ⊆ B'' ∧
      B'' ⊆ bohrSet Γ (1 / (21 * ((Γ.card : ℝ) + 1))) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
      ((T.card : ℝ) / (Bp.card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) /
        (2 * ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ))) ≤
        (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) /
        (800 * ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
          ((p : ℝ) / (Bp.card : ℝ))) ≤
        (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T Bp C : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBpSub : Bp ⊆ bohrSet Γ ρ) (hBpne : Bp.Nonempty) (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hCdef : C = bohrSet {χ} (1 / 2 : ℝ))
    (hTne : T.Nonempty) (hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ)
    (hχne : χ ≠ 0) (hχdiff : χ ≠ -χ)
    (HsmallM145 : ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ →
      ψ ≠ χ → ψ ≠ -χ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        (((T.card : ℝ) / (Bp.card : ℝ)) / 2))
    (hMM145 : Sub145L2Error.s2_145 T C ((Sub145L2Error.Mf145 Γ).erase 0) ≤ 1 / 16)
    (htrig : ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖)
    (hReg145 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hNum145 : Sub145L2Error.errL2Explicit145 Γ T C χ ((T.card : ℝ) / (Bp.card : ℝ)) <
      (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 * (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 64) ,
    ∃ x ∈ Bp,
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 256) ≤
        Sub71Midpoint.densityBohr71 T C x) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B'.card : ℝ)) ,
    ((∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
        ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ≤
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4) ∧
      (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B'.card : ℝ)) /
          (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
    ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ0 ≠ 0 ∧
        (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        ‖fourierCoeff (densityOfSubset B') ψ0‖ ≤
          ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4 ∧
        B'' = B'.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 16)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) * (1 + 1 / 32)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) ψ0‖ / 256
          ≤ (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 1024
          ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
    ∨ (∃ ψ0 : AddChar (ZMod p) ℂ,
        ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ0 ≠ 0 ∧
        (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        (1 / 8 : ℝ) < ‖fourierCoeff (densityOfSubset B') ψ0‖ ∧
        ψ0 ∈ Sub146SectorSpec.specB146 B' ∧ DissociatedSet (insert ψ0 Γ))
    ∨ ((∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
          ‖fourierCoeff (densityOfSubset T) χ‖ ∧
        ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
        ‖fourierCoeff (densityOfSubset B') χ‖ ≤
          ‖fourierCoeff (densityOfSubset T) χ‖ / 4 ∧
        B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) χ‖ / 16)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 64)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) χ‖ / 256
          ≤ (B''.card : ℝ) ∧
        (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 1024 ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ χ : AddChar (ZMod p) ℂ,
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖fourierCoeff (densityOfSubset T) χ‖ ∧
          ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
          (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 16 <
            ‖fourierCoeff (densityOfSubset B') χ‖ ∧
          χ ∈ Sub146SectorSpec.spec146 B'
            ((((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 16) ∧
          DissociatedSet (insert χ Γ))
      ∨ (∃ ψ : AddChar (ZMod p) ℂ, ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
          ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          B'' ⊆ B' ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
          ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
          (((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 2
            ≤ (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B'.card : ℝ)) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (B'' ⊆ B'.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀le : β₀ ≤ 1 / 2) ,
    ¬ ∃ C : ℝ, ∀ (β t b m q : ℕ → ℝ) (g : ℕ → ℕ) (r : ℕ → ℝ) (K : ℕ) (pR : ℝ),
      β 0 = β₀ →
      (∀ i ≤ K, β i = t i / b i) →
      (∀ i ≤ K, q i = m i * (t i / pR)) →
      (∀ i ≤ K, 1 ≤ t i ∧ β i ≤ 1 / 2) →
      (∀ i < K, Sub147StepCount.HalfStep147 β t b m q g r i) →
      (K : ℝ) ≤ C * (Real.log (2 / β₀) + 1)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hHstep : Sub149SectorIteration.Hstep149)
    (hSpecCmp149 : ∀ B' : Finset (ZMod p), Sub149SectorIteration.SpecCmp149 Finset.univ B')
    (b0 a0 : ℕ)
    (hb0 : (b0 : ℝ) ≤ 1024 * Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))
        * Real.log (2 + Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) + 1024)
    (ha0reach : (1 / 2 : ℝ)
      < ((T0.card : ℝ) / (p : ℝ)) * (33 / 32 : ℝ) ^ a0 * (1 / 2 : ℝ) ^ b0)
    (ha0bound : (a0 : ℝ)
      ≤ 33 * (Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ)) + 2)
    (hLoss149 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B' T : Finset (ZMod p)),
      Sub149SectorIteration.Inv149 Γ B' → T ⊆ B' → T.Nonempty →
      Real.exp (-(Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ)))
        ≤ (T.card : ℝ) / (B'.card : ℝ) ∧
      Real.exp (-(2 * (Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ))))
        ≤ ((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ))) ,
    ((T0.card : ℝ) ^ 2
        * Real.exp (-(Sub149SectorIteration.lossL149 (Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) a0 b0)) / 64
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ)
        * Real.exp (-(Sub149SectorIteration.lossL149 (Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) a0 b0))
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ (K : ℕ) ,
    ∃ p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @Sub148DyadicChain.ChainProps148 p hF hNZ K) ∧
      (∀ (C : ℝ) ,
    ∃ K p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @Sub148DyadicChain.ChainProps148 p hF hNZ K ∧
      C * (Real.log (2 / (((Sub148DyadicChain.T148 (p := p) K 0).card : ℝ) / (p : ℝ))) + 1) < (K : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T : Finset (ZMod p)}
    {ψ0 : AddChar (ZMod p) ℂ}
    (hTsub : T ⊆ bohrSet Γ ρ) (hTne : T.Nonempty)
    (_hψ0M : ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hψ0ne : ψ0 ≠ 0) (hψ0diff : ψ0 ≠ -ψ0)
    (hm : (1 / 2 : ℝ) < ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖)
    (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 1 / 2)
    (_hβle : (T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ) ≤ 1 / 2)
    (_hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hOverlap : Sub150UntracedSector.hOverlap150 T (Sub150UntracedSector.W150 Γ ψ0 ρ) (bohrSet Γ ρ) (Sub150UntracedSector.C150 ψ0 ρ))
    (hErr150 : Sub150UntracedSector.errRaw150 T (Sub150UntracedSector.C150 ψ0 ρ) (Sub150UntracedSector.W150 Γ ψ0 ρ) ψ0 ≤ 1 / 64) ,
    ∃ z ∈ Sub150UntracedSector.W150 Γ ψ0 ρ, ∃ (T'' B'' : Finset (ZMod p)),
      T'' = T.filter (fun y => z - y ∈ Sub150UntracedSector.C150 ψ0 ρ) ∧
      B'' = (bohrSet Γ ρ).filter (fun y => z - y ∈ Sub150UntracedSector.C150 ψ0 ρ) ∧
      T'' ⊆ T ∧ B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ B'' ∧
      B'' ⊆ bohrSet (insert ψ0 Γ) ρ ∧
      ((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) * (1 + 1 / 64) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {N k : ℕ} [NeZero N]
    {X Atilde : Fin k → Finset (ZMod N)} {δ' : ℝ}
    (_hClose151 : ∀ i j : Fin k, i < j → δ' / 4 ≤ Sub99SamplerProduct.pairDensity X Atilde i j)
    (hXne : ∀ l, (X l).Nonempty)
    (hProdCompare151 : Sub139GramBound.ProdCompare139 X Atilde)
    (hSpecSplit151 : Sub151GramSpectrum.tail151 X Atilde ≤ 1 / 2) ,
    Sub99SamplerProduct.GramProductBound X Atilde (Sub99SamplerProduct.pairDensity X Atilde)) ∧
      (∀ {x c Mr : ℝ}
    {N0 k0 : ℕ} [NeZero N0] {S0 : Finset (ZMod N0)}
    {Xb Ab : Fin k0 → Finset (ZMod N0)} {βb : Fin k0 → Fin k0 → ℝ}
    {mn : ℕ} {αb Mdblb : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hk88kf : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hRep : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
        (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2)
    (hNprime152 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N]
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N → N.Prime)
    (hIterData152 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N]
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ [Fact N.Prime],
      ∃ a0 b0 : ℕ,
        Sub149SectorIteration.Hstep149 ∧
        (∀ B' : Finset (ZMod N),
          Sub149SectorIteration.SpecCmp149 Finset.univ B') ∧
        ((b0 : ℝ) ≤ 1024
            * Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
            * Real.log (2 + Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ))))
            + 1024) ∧
        ((1 / 2 : ℝ) < (((X''.image f).card : ℝ) / (N : ℝ))
            * (33 / 32 : ℝ) ^ a0 * (1 / 2 : ℝ) ^ b0) ∧
        ((a0 : ℝ) ≤ 33
            * (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ))) + (b0 : ℝ)) + 2) ∧
        (∀ (Γ : Finset (AddChar (ZMod N) ℂ)) (B' T : Finset (ZMod N)),
          Sub149SectorIteration.Inv149 Γ B' → T ⊆ B' → T.Nonempty →
          Real.exp (-(Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
              + (b0 : ℝ))) ≤ (T.card : ℝ) / (B'.card : ℝ) ∧
          Real.exp (-(2 * (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
              + (b0 : ℝ))))
            ≤ ((T.card : ℝ) / (N : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ))) ∧
        (((X''.image f).card : ℝ) / (N : ℝ) ≤ 1 / 2) ∧
        (1 / (34 * (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 4)
          ≤ ((X''.image f).card : ℝ) / (N : ℝ)) ∧
        ((((X''.image f).card : ℝ) ≤ 64) ∨
          ((((X''.image f).card : ℝ) ^ 2
              * Real.exp (-(Sub149SectorIteration.lossL149
                  (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))) a0 b0)) / 64
            ≤ ((Sub40Midpoint.P40 (X''.image f) : ℕ) : ℝ)))) ∧
        (64 * Real.exp (Sub149SectorIteration.lossL149
            (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))) a0 b0)
          ≤ (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2))
    (hN0odd : Odd N0)
    (hβb0 : ∀ i j, 0 ≤ βb i j)
    (hXbS : ∀ i, Xb i ⊆ S0) (hAbS : ∀ j, Ab j ⊆ S0)
    (hmnpos : 0 < mn) (hm : ∀ i, mn ≤ (Xb i).card)
    (hGram : Sub99SamplerProduct.GramProductBound Xb Ab βb)
    (hk88b : (2 : ℝ) ^ 88 ≤ (k0 : ℝ)) (hk2b : 2 ≤ (k0 : ℝ))
    (hMdblb1 : 1 ≤ Mdblb)
    (hlogMdblb : Real.log Mdblb ≤ 250 * Real.log (k0 : ℝ) + 700)
    (hαbpos : 0 < αb) (hαb : 1 / (34 * Mdblb ^ 4) ≤ αb) (hαble : αb ≤ 4)
    (hβbge : ∀ i j : Fin k0, i < j → αb / 4 ≤ βb i j)
    (hmlog : 2000 * (k0 : ℝ) ^ 2 * Real.log (k0 : ℝ) < Real.log (mn : ℝ)) ,
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
    {k Mdbl : ℝ}
    (hT0ne : T0.Nonempty) (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαlb : 1 / (34 * Mdbl ^ 4) ≤ (T0.card : ℝ) / (p : ℝ))
    (hlogp153 : Real.log (p : ℝ) ≤ 1050 * Real.log k)
    (hHstep : Erdos787Analytic.Sub149SectorIteration.Hstep149)
    (hSpecCmp149 : ∀ B' : Finset (ZMod p),
      Erdos787Analytic.Sub149SectorIteration.SpecCmp149 Finset.univ B')
    (hRank153 : Sub153Termination.Rank153 (p := p)) ,
    ((T0.card : ℝ) ^ 2 * Real.exp (-(363 * k)) / 64 ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(363 * k)) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T : Finset (ZMod p)}
    (hTsub : T ⊆ bohrSet Γ ρ) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * (((Γ.card : ℝ)) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hMax154 : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      χ ∈ Sub108LocalizedGamma.signedSpan108 Γ) ,
    ((T.card : ℝ) ^ 2 * (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ))) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
    (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
      χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      B'' = (bohrSet Γ ρ).filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ B'' ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) χ‖ / 16)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 64)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (T.card : ℝ) *
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ / 256
        ≤ (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
    (∃ χ : AddChar (ZMod p) ℂ,
      χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 16 <
        ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (bohrSet Γ ρ)) χ‖) ∨
    (∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 4 ∧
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
        (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
        ((3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T'') ψ‖))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (_hΓdis : DissociatedSet Γ)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (_hβle : (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2)
    (hUnif : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) (ψ + ψ)‖ ≤
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4) ,
    (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) *
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {k ℓ Lp : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) (hℓ : 0 ≤ ℓ) ,
    363 * k < Sub153Termination.Loss153 ℓ Lp) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev r α0 : ℝ} {T B : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hAlign : Sub159AlignedTrichotomy.AlignInv159 dev Γ B) (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hα0pos : 0 < α0) (_hα0le12 : α0 ≤ 1 / 2)
    (hαle : (T.card : ℝ) / (p : ℝ) ≤ α0)
    (_hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2) ,
    (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
      ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ≤
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4 ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ)) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024
            ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ)) / 16 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∧
          ((1 / 8 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∨
            α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) < 2) ∧
          ψ0 ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
            (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 16) ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              ((1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4) /
                (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖))
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
          ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) < 4 ∧
          ‖w‖ = 1 ∧
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (((∀ y ∈ B'', ‖ψ y - w‖ ≤ dev) ∧
              (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
            ((∀ y ∈ B'', ‖ψ y + w‖ ≤ dev) ∧
              (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
            ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          ((T.card : ℝ) * r / 1024 ≤ (B''.card : ℝ)) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ Γ) B'' ∧
          DissociatedSet (insert ψ Γ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    (hAlignInit : Sub160AlignedIteration.AlignInv159 (1 / 4) Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (hHstep : Sub160AlignedIteration.Hstep160)
    (hN160 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Sub160AlignedIteration.Inv160 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2) ,
    ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub160AlignedIteration.E160 (Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(Sub160AlignedIteration.E160 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    {dev0 : ℝ} (hdev00 : 0 ≤ dev0) (hdev0le : dev0 ≤ 1 / 42)
    (hAlignInit : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      dev0 Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (hN161 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Sub161HstepDischarge.Inv161 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2),
  ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub161HstepDischarge.E161 (Sub160AlignedIteration.ℓ160 T0))) / 8
    ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
  ∨ ((T0.card : ℝ) * Real.exp (-(Sub161HstepDischarge.E161 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {α0 ℓ : ℝ} {ρseq : ℕ → ℝ}
    {β α κ m M ssum tsum : ℕ → ℝ} {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstop : ∀ i, i < N → α0 * M i < 4)
    (hstep : ∀ i, i < N →
      Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i),
  (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Sub160AlignedIteration.Inv160 Γ0 Γ B)
    (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty),
  4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ∨
    (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2) ∧
      (∀ {N k : ℕ} [NeZero N] {X Atilde : Fin k → Finset (ZMod N)}
    {δ' : ℝ}
    (_hClose163 : ∀ i j : Fin k, i < j → δ' / 4 ≤ Sub99SamplerProduct.pairDensity X Atilde i j)
    (_hProd163 : Sub139GramBound.ProdCompare139 X Atilde)
    (hGraph163 : Sub163GramDichotomy.GraphAvgOfSmall163 X Atilde)
    (hCarrier163 : Sub163GramDichotomy.CarrierOfLarge163 X Atilde),
  Sub99SamplerProduct.GramProductBound X Atilde (Sub99SamplerProduct.pairDensity X Atilde) ∨ Sub163GramDichotomy.CarrierInc163 X Atilde) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.floor (Real.exp x) < p),
  ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
    Sub42PrefixBridge.PrefixFamily
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
      ∧ (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)
      ∧ (∀ i, 0 < i → i ≤ t →
          (Z i).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
      ∧ (∀ i, 0 < i → i ≤ t →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card)) ∧
      (∀ {kf t Nb p : ℕ} [Fact p.Prime]
    (hp : 2 * Nb < p) (hNb : 0 < Nb)
    {A : Finset ℤ} {Z : ℕ → Finset ℤ} {S : Finset ℤ}
    (hZbound : ∀ i, ∀ z ∈ Z i, |z| ≤ (Nb : ℤ))
    (hA2 : ∀ i, 0 < i → i ≤ t → ∀ S' : Finset ℤ, S' ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S' A →
        Sub63QDChoice.D63 kf ≤ (Sub42PrefixBridge.stageCandidate Z i S').card)
    (hSsub : ∀ i, 0 < i → i ≤ t → S ⊆ Z (i - 1))
    (hSfree : Sub42PrefixBridge.SumFreeWrt S A)
    (ht : kf ≤ t)
    {Smod : Finset (ZMod p)} {Atilde : Fin kf → Finset (ZMod p)}
    {β : Fin kf → Fin kf → ℝ} {α Mdbl xbig : ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hXS : ∀ i : Fin kf, Sub165BlocksBridge.bridgeBlocks165 Z S p (i.val + 1) ⊆ Smod)
    (hAtildeS : ∀ j, Atilde j ⊆ Smod)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ (kf : ℝ))
    (hxbig : (kf : ℝ) ^ 13 ≤ xbig)
    (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log (kf : ℝ) + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) (hαle : α ≤ 4)
    (hβge : ∀ i j : Fin kf, i < j → α / 4 ≤ β i j)
    (hGram : Sub99SamplerProduct.GramProductBound
      (fun i : Fin kf => Sub165BlocksBridge.bridgeBlocks165 Z S p (i.val + 1)) Atilde β),
  ∃ y : Fin kf → ZMod p, Function.Injective y ∧ (∀ i, y i ∈ Smod) ∧
    ∀ i j : Fin kf, i < j →
      ∃ z ∈ Smod, y i + y j = z + z ∧ y i ≠ z ∧ y j ≠ z) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1exp166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0),
  (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    {dev0 : ℝ} (hdev00 : 0 ≤ dev0) (hdev0le : dev0 ≤ 1 / 42)
    (hAlignInit : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      dev0 Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ)),
  ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub168Iteration162.E162 (Sub160AlignedIteration.ℓ160 T0))) / 8
    ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
  ∨ ((T0.card : ℝ) * Real.exp (-(Sub168Iteration162.E162 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensityDd : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ)),
  ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hk2_169 : 2 ≤ Nat.floor (oneThirteenthScale x))
    (hBnd169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensity169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (1 / (17 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4))
        * (N : ℝ) ≤ ((X''.image f).card : ℝ))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0),
  (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2),
  (((X''.image f).card : ℝ)) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (∀ {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ)),
  (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (¬ Sub139GramBound.ProdCompare139 Sub172ProdCompare.X172 Sub172ProdCompare.A172) ∧
      (∀ {N k : ℕ} {X Ã : Fin k → Finset (ZMod N)}
    {β : Fin k → Fin k → ℝ} (hk : 1 ≤ k)
    (hGraph172' :
      (4 : ℝ) ^ (-((k : ℤ) - 1)) * (∏ i, ((X i).card : ℝ)) *
          (∏ p : CollisionPair k, β p.i p.j) ≤
        ((Sub91SamplerGlue.prodGoodTuples X Ã).card : ℝ)),
  Sub99SamplerProduct.GramProductBound X Ã β) ∧
      (∀ {p L : ℕ} [NeZero p] [Fact p.Prime]
    (hp : 2 * (L + 1) < p) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 0 (L : ℤ))
    (hC10 : ((Finset.Icc 0 (L : ℤ)) \ A).card * 10 ≤ L + 1),
  ((A.card : ℝ)) ^ 2 / 5 ≤
    ((Sub40Midpoint.P40 (Sub71Midpoint.embedInt (p := p) A) : ℕ) : ℝ)) ∧
      (∀ {N : ℕ} (hK176 : Sub176Bonferroni.KHyp176 N)
    (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N),
  past ∈ Sub91SamplerGlue.prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) →
  (1 / 4 : ℝ) * (∏ j : Fin k,
      Sub99SamplerProduct.pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
      ((X (Fin.last k)).card : ℝ) ≤
    (((X (Fin.last k)).filter
      (fun x => ∀ j : Fin k,
        past j + x ∈ Sub91SamplerGlue.twoMulFinset (Ã (Fin.last k)))).card : ℝ)) ∧
      (∀ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : Finset α) (E : α → Finset β) (U : Finset β) (t : ℕ),
  ∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
      (∑ S ∈ ι.powersetCard s,
        (((U.filter fun x => ∀ j ∈ S, x ∉ E j).card : ℕ) : ℝ))
    ≤ (((U.filter fun x => ∀ i ∈ ι, x ∈ E i).card : ℕ) : ℝ)) ∧
      (¬ Erdos787Analytic.Sub169Hp1Midpoint.Mid167Hyp) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (_hTB : T ⊆ B) (hTne : T.Nonempty)
    (hsmall : ((T.card : ℝ) / (B.card : ℝ)) * (T.card : ℝ)
      ≤ 8 * (10 : ℝ) ^ (2 * Γ.card)), ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (z0 : ZMod p)
    (hBdef : B = (bohrSet Γ ρ).image (fun b => z0 + b))
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hUnifT : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ‖fourierCoeff (Sub40Midpoint.ind40 (T.image (fun y => y - z0))) (ψ + ψ)‖ ≤
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
          ((((T.image (fun y => y - z0)).card : ℝ) / (p : ℝ)) ^ 2) / 4), ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {N : ℕ} (hN : 2 ≤ N), ¬ Sub176Bonferroni.KHyp176 N) ∧
      (∀ {N : ℕ} [NeZero N] (hAvg : Sub180KHyp.AvgPerIndex180 N), ∀ (k : ℕ), 1 ≤ k → ∀ (X Ã : Fin k → Finset (ZMod N)),
      (∏ p : CollisionPair k, Sub99SamplerProduct.pairDensity X Ã p.i p.j) *
          (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (k - 1) ≤
        ((Sub91SamplerGlue.prodGoodTuples X Ã).card : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N] (hAvg : Sub180KHyp.AvgPerIndex180 N)
    {k : ℕ} (hk : 1 ≤ k) (X Ã : Fin k → Finset (ZMod N))
    (_hÃ2 : ∀ j, 2 ≤ (Ã j).card), Sub99SamplerProduct.GramProductBound X Ã (Sub99SamplerProduct.pairDensity X Ã)) ∧
      ((1 / 4 : ℝ) * (∏ j : Fin 1,
        Sub99SamplerProduct.pairDensity Sub180KHyp.X180z3 Sub180KHyp.A180z3 (Fin.castSucc j) (Fin.last 1)) *
        ((Sub180KHyp.X180z3 (Fin.last 1)).card : ℝ) *
        ((Sub91SamplerGlue.prodGoodTuples (Sub180KHyp.X180z3 ∘ Fin.castSucc)
          (Sub180KHyp.A180z3 ∘ Fin.castSucc)).card : ℝ) ≤
      ∑ past ∈ Sub91SamplerGlue.prodGoodTuples (Sub180KHyp.X180z3 ∘ Fin.castSucc) (Sub180KHyp.A180z3 ∘ Fin.castSucc),
        (((Sub180KHyp.X180z3 (Fin.last 1)).filter
          (fun x => ∀ j : Fin 1,
            past j + x ∈ Sub91SamplerGlue.twoMulFinset (Sub180KHyp.A180z3 (Fin.last 1)))).card : ℝ)) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.floor (Real.exp x) < p), ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
      Sub42PrefixBridge.PrefixFamily
          (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
      ∧ (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)
      ∧ (∀ i, 0 < i → i ≤ t →
          (Z i).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
      ∧ (∀ i, 0 < i → i ≤ t →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card)
      ∧ Nat.floor (oneThirteenthScale x) ≤ t
      ∧ 2 ≤ t
      ∧ (t : ℝ) ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 300
      ∧ 5 * (t : ℝ)
          ≤ (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
      ∧ 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ t
          ≤ Nat.floor (Real.exp x)
      ∧ Nat.floor (Real.exp x)
          < 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ (t + 1)
      ∧ 30 ≤ Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x
      ∧ 1 ≤ Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))) ∧
      (∀ {N kf : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ))
    (hExt : Sub181HtHrep.ExtStageOrSmall181 kf X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))), Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hProd : Sub181HtHrep.StageProdExp181 (x := x)), (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ), (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * (((105 : ℝ) / 4) * ((Γ.card : ℝ) + 1)) ^ Γ.card *
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card : ℝ)) ∧
      (¬ ((1009 : ℝ) ≤ (8 : ℝ) ^ (({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ)).card) *
      (((Sub108LocalizedGamma.signedSpan108 ({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))).card : ℝ)) *
      ((bohrSet ({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))
        (Erdos787Analytic.Sub160AlignedIteration.rho0160
          ({Sub148DyadicChain.gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ)))).card : ℝ)) ∧
    DissociatedSet ({Sub148DyadicChain.gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp : 3 ^ 10 < p), ¬ ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)),
      ‖fourierCoeff (Sub40Midpoint.ind40 (Sub183HMcardHunif.tern183Z (p := p))) (ψ + ψ)‖ ≤
        (((Sub108LocalizedGamma.signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ))).card : ℝ)) *
          ((((Sub183HMcardHunif.tern183Z (p := p)).card : ℝ) / (p : ℝ)) ^ 2) / 4) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2), ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      DissociatedSet Γ0 ∧
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ Sub108LocalizedGamma.signedSpan108 Γ0) ∧
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 ∧
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ∧
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b))
        ⊆ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ⊆ T0 ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).Nonempty ∧
      (p : ℝ) ≤ (210 * ((Γ0.card : ℝ) + 1)) ^ Γ0.card *
        ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).card : ℝ) ∧
      ((∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ0 ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
            ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) / (p : ℝ))) < 82 / 21) →
        ∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
              ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ^ 2) / 4 <
            ‖fourierCoeff (Sub40Midpoint.ind40
              ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).image (fun y => y - z0))) (ψ + ψ)‖)) ∧
      (∀ {n : ℕ} (hn : Erdos787Analytic.Sub201FinalG.N0201 ≤ n),
          (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
              * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
            ≤ ((Erdos787Analytic.Sub200Close.hostMaxOfHost200
                (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ)) ∧
      (∀ (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
          (hFibre : Erdos787Analytic.Sub233Assembly.WeightedFibreBound233),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ (hU : ∃ K0 : ℕ, ∀ kf : ℕ, K0 ≤ kf →
          ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
            Erdos787Analytic.Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
            Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
              (8 * Real.exp (363 * (kf : ℝ)))),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ {C : ℝ} (hc : 0 < C)
          (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
          (hw : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
          (h : Erdos787Analytic.Sub361Capstone6.KmInputs277 K63 Cprog Csize C10 Cd2 Cr Css),
          Erdos787Analytic.Sub302KmAssembly.KMInput230le265
              (Erdos787Analytic.Sub361Capstone6.Cexpl277 h)
            ∧ 0 < Erdos787Analytic.Sub361Capstone6.Cexpl277 h) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
          (p epsp K Dexp : ℝ) (kk : ℕ),
          Erdos787Analytic.Sub311SsP.LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
            p epsp K Erdos787Analytic.Sub317Sampling.C0268 Dexp kk) ∧
      (∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)}
          (hΓne : Γ.Nonempty) (hprim : ∃ γ ∈ Γ, addOrderOf γ = N),
          Nonempty (Erdos787Analytic.Sub308Mink2.SuccMinData264C266 Γ.card Γ)) ∧
      (∀ (r : ℕ),
          Real.log (Erdos787Analytic.Sub338PrimeStrong.T271Strong273 r)
            ≤ 40 * Real.log ((r : ℝ) + 2)) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
          (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
          (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
          (hregB : Erdos787Analytic.IsRegularBohr (Finset.univ.image γ) ρ)
          {X : Finset G} (hX : X.Nonempty)
          (hXB : X ⊆ Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ)
          {χ : AddChar G ℂ} (hχact : ∃ y ∈ Erdos787Analytic.coordKer γ, χ y ≠ 1)
          {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
          (hτ0coeff : τ0 ≤ ‖Erdos787Analytic.Sub296SandersRel.relCoeff264 X χ‖),
          ∀ ρ' : ℝ,
            Erdos787Analytic.Sub300RelTransfer.floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
              ρ' ≤ 2 * Erdos787Analytic.Sub300RelTransfer.floor265
                (Finset.univ.image γ) ρ τ0 X →
                Erdos787Analytic.IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
                  (0 < τ0 ^ 2 / 2 ∧
                    ((Fintype.card G : ℝ) /
                        ((Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
                      (1 + τ0 ^ 2 / 2) ≤
                      Erdos787Analytic.Sub325Iiiv2.weightedSum270 X
                        (Erdos787Analytic.bohrSet (insert χ (Finset.univ.image γ)) ρ') ∧
                    (X.card : ℝ) /
                        ((Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
                      1 / (1 + τ0 ^ 2 / 2))) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ} {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ}
          {K63n : ℕ}
          (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : Erdos787Analytic.IsRegularBohr Γ₀ ρ)
          (hdpos : 0 < (Γ₀.card : ℝ))
          (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
          (hEta : (Y.card : ℝ)
            ≤ ((Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16)).card : ℝ))
          (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
            ≤ (Y.card : ℝ)
              / ((Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16)).card : ℝ))
          (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
          (hdbl : ((Erdos787Analytic.Sub299Ss51.sumset265 X
              (Erdos787Analytic.bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
          (hd0 : 0 ≤ d0) (hDparle : (Dpar : ℝ) ≤ d0)
          (hK63ge : 512 * Erdos787Analytic.Sub330M1aResid.Css271 + 16 ≤ (K63n : ℝ))
          (htrig : Erdos787Analytic.Sub270Km44.innerExp259
              (Erdos787Analytic.Sub276Km5.convR260
                (Erdos787Analytic.Sub270Km44.densR259 X)
                (Erdos787Analytic.Sub270Km44.densR259 Y))
              (Erdos787Analytic.Sub288Km8.subInd262 A2 (1 / 16)) ≤ 1 / 128)
          (hPof : ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ →
              Erdos787Analytic.IsRegularBohr (Γ₀ ∪ Δ) ρ' →
                ∃ P : Finset G, P.Nonempty ∧ P ⊆ Erdos787Analytic.bohrSet (Γ₀ ∪ Δ) ρ'),
          ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' P P' : Finset G)
            (z : G) (t : G),
            T ⊆ Erdos787Analytic.bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
            0 < ρ' ∧ ρ' ≤ ρ ∧ Erdos787Analytic.IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
            ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
              + 4 * (2 * Erdos787Analytic.Sub330M1aResid.Css271
                  * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
            (((ρ * ν * (1 / 2 : ℝ) ^ 2)
                / (1000000 * (Γ₀.card : ℝ) ^ 2
                  * (1 + (2 * Erdos787Analytic.Sub330M1aResid.Css271
                      * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
            (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
                / (8000000 * (Γ₀.card : ℝ) ^ 2
                  * (1 + (2 * Erdos787Analytic.Sub330M1aResid.Css271
                      * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
            (∀ t ∈ Erdos787Analytic.bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
              ‖Erdos787Analytic.convExp
                  (Erdos787Analytic.convExp
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 X)
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 Y))
                  (Erdos787Analytic.Sub292Km85Dyadic.indFun263
                    (Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16))) (x + t)
                - Erdos787Analytic.convExp
                  (Erdos787Analytic.convExp
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 X)
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 Y))
                  (Erdos787Analytic.Sub292Km85Dyadic.indFun263
                    (Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16))) x‖ ≤
                4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
                  * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
            ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 ∧
            0 < ν ∧ ν ≤ 1
              ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
            P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            Erdos787Analytic.Sub270Km44.innerExp259
              (Erdos787Analytic.Sub270Km44.densR259 P')
              (Erdos787Analytic.Sub288Km8.subInd262 A2 (1 / 16)) ≤ 1 / 64) ∧
      (∀ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
          (h : Erdos787Analytic.Sub302KmAssembly.KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css),
          Erdos787Analytic.Sub302KmAssembly.KMInput230le265
              (Erdos787Analytic.Sub302KmAssembly.Cexpl265 h)
            ∧ 0 < Erdos787Analytic.Sub302KmAssembly.Cexpl265 h) :=
  ⟨fun {A1 A2 Bfin ε θ e1 e2} hA1 hA2 hBne hθ0 hθ1 he1nn he2pos he1 he2
        hthresh hmassPZ =>
      hF0_of_moments hA1 hA2 hBne hθ0 hθ1 he1nn he2pos he1 he2 hthresh
        hmassPZ,
    fun {Γ ρ1 ρ2 lam θ ε r m A1 A2 T s0 b} hρ1nn hθnn hρ2pos hlampos hε0 hε1
        hεpos hr hΓ hρbig hA1ne hA2ne hs0T hA1B1 hA2B1 hTB hwidth hBsharp_le
        hgood hF0 hrν =>
      a5_smoothed_lower_endtoend hρ1nn hθnn hρ2pos hlampos hε0 hε1 hεpos hr hΓ
        hρbig hA1ne hA2ne hs0T hA1B1 hA2B1 hTB hwidth hBsharp_le hgood hF0
        hrν,
    fun {A1 A2} hA2 z => wmu_le_inv_card hA2 z,
    fun {A1 A2} hA2 => sum_wmu_cube_le hA2,
    fun {Bcard e1 ε} hB he1 hε hbranch =>
      exists_theta_threshold hB he1 hε hbranch,
    fun {Γ ρ1 ρ2 lam θ ε r m A1 A2} hρ1nn hθnn hρ2pos hlampos hε0 hε1 hεpos hr
        hm hΓ hρbig hA1ne hA2ne hA1B1 hA2B1 hwidth hBsharp_le hKζ hF0 hrν =>
      a5_smoothed_lower_of_good_shift_endtoend hρ1nn hθnn hρ2pos hlampos hε0
        hε1 hεpos hr hm hΓ hρbig hA1ne hA2ne hA1B1 hA2B1 hwidth hBsharp_le hKζ
        hF0 hrν,
    fun {e1 e2 a ε θ} he1 he2pos ha he2le hrate =>
      pz_mass_rate_of_cube_le he1 he2pos ha he2le hrate,
    fun {A1 A2 Bfin ε} hA1 hA2 hBne hε0 hrate =>
      moment_dichotomy hA1 hA2 hBne hε0 hrate,
    fun {A1 A2 Bfin ε} hA1 hA2 hBne hε0 hrate =>
      hF0_or_uniform hA1 hA2 hBne hε0 hrate,
    fun {A1 A2} hA1 hA2 => one_le_card_support_mul_sum_sq hA1 hA2,
    fun {A1 A2 Bfin ε} hA1 hA2 hBne hε0 huniform =>
      card_support_gt_of_uniform hA1 hA2 hBne hε0 huniform,
    fun {Bcard Acard e1 ε θ} hB hA he1 hε hθ hstrong =>
      rate_of_strong_e1 hB hA he1 hε hθ hstrong,
    fun {A1 A2 B1 ε} hB1 hA1B1 hA2B1 hA1ne hA2ne hεpos hε1 =>
      exists_nu_spec hB1 hA1B1 hA2B1 hA1ne hA2ne hεpos hε1,
    fun {A1 A2 Bfin ε} hA1 hA2 hBne hε0 =>
      three_way_moment_dichotomy hA1 hA2 hBne hε0,
    fun {A1 A2} hA1 hA2 => card_support_ge_inv hA1 hA2,
    fun {A1 A2} z => wmu_le_sqrt_sum_sq z,
    fun T s0 => card_image_sub_right_eq T s0,
    fun {T B0 m q} hTpos hB0pos hq0 hratio =>
      two_mul_card_div_card_le_of_ratio hTpos hB0pos hq0 hratio,
    fun {T B0 m q} hTpos hB0pos hq0 hq1 hratio =>
      log_two_mul_card_div_card_le_of_ratio hTpos hB0pos hq0 hq1 hratio,
    fun {T B0 m q s0} hTpos hB0pos hq0 hq1 hratio =>
      orbit_compression_budget hTpos hB0pos hq0 hq1 hratio,
    fun {C x} k => sub3_threshold_le_sqrt_exp_iff k,
    fun {C C' x M} hCC' h => sub3_has_mono_C hCC' h,
    fun {c x M C} hc hx hy hxbig hC0 hC hscaled =>
      sub3_one_thirteenth_lower_bound_of_scaled hc hx hy hxbig hC0 hC hscaled,
    fun {x M C} hx hy hxbig hC0 hC hat =>
      sub3_one_thirteenth_lower_bound_of_at_floor hx hy hxbig hC0 hC hat,
    fun {x M} hx hy => sub3_not_has_of_C_eq_zero hx hy,
    fun {c x M C} hc hx hy hxbig hC0 hC hk =>
      sub3_scaled_lower_bound_of_at_floor hc hx hy hxbig hC0 hC hk,
    fun {D B0} hD hB0 h0B0 => q_glue hD hB0 h0B0,
    fun {D B0 T m s0} hD hB0 h0B0 hTpos hB0pos hratio =>
      orbit_budget_instantiated_card_form hD hB0 h0B0 hTpos hB0pos hratio,
    fun {α} {_} {V R} {_} {k} hR hk hV hno =>
      conflict_pairs_ge_of_symmetric hR hk hV hno,
    fun {k} hk {V Y} hV hno => conflict_pairs_ge hk hV hno,
    fun {p ε r} hp hε hr => exists_moment_param_a5_bounded_simplified hp hε hr,
    fun {G} {_} {_} {A B} {K} hA hK =>
      card_two_nsmul_sub_two_nsmul_le_of_doubling hA hK,
    fun {k} hk {V Y} hV hno hY =>
      exists_intRepCount_ge_of_no_k_sumfree hk hV hno hY,
    fun {X Y Y0 d} hY0 hdiff h2Y0 => retention_Y2 hY0 hdiff h2Y0,
    fun {D B0 B2 T m s0 α1 α2 ε r} hDne hB0ne h0B0 hTpos hB0pos hratio hDB0le
        hα2pos hα2le hDge hα1pos hα1le hm hε =>
      explicit_budget_bound_audit11_log_alpha1 hDne hB0ne h0B0 hTpos hB0pos
        hratio hDB0le hα2pos hα2le hDge hα1pos hα1le hm hε,
    fun {V Y k} hk hV hno hY =>
      sub7_exists_large_rep_projections hk hV hno hY,
    fun {α} {_} {_} {R} {_} {β} hR hn =>
      sub7_drc_two_average hR β hn,
    fun {k} hk {V Y} hV hno hY => sum_ordRepCount_sq_ge hk hV hno hY,
    fun {X Y Y0 d k C2} hk hY0 hdiff h2Y0 hY2card3k hnoX hC =>
      ssv46SecondCounting_general_C hk hY0 hdiff h2Y0 hY2card3k hnoX hC,
    fun {V Y k} hk hV hno hY => sub8_popular_extraction_int hk hV hno hY,
    fun {α β} {_} {_} {A B f} {a b c} hf ha hb hc h =>
      eq_add_of_freimanIso_map_add_eq hf ha hb hc h,
    fun {k} hk {V Y} hV hno hY =>
      Sub11Energy.addEnergy_ge_of_no_k_sumfree hk hV hno hY,
    fun {k} {V Y} hk hV hno hY hsizek =>
      exists_large_codegree_subset_with_diff_subset hk hV hno hY hsizek,
    fun {G} {_} {_} X => card_sub_self_mul_card_le_card_add_self_sq X,
    fun {α β} {_} {_} {_} {A B f} {s} hf hs =>
      Sub13Freiman.card_image_eq_card_of_freimanIso hf hs,
    fun {α β} {_} {_} {A B f} {a b c} hf ha hb hc =>
      Sub13Freiman.freimanIso_map_add_iff hf ha hb hc,
    fun {α} {_} {R} {_} hR t hn => sub12_exists_large_commonNeigh hR t hn,
    fun {V Y U'} hU' => sum_sub10IntCodeg_le hU',
    fun {V Y k τ} hk hV hno hY hsizek hτ hpop =>
      popular_diff_bound hk hV hno hY hsizek hτ hpop,
    fun {α} {_} {_} {R} {_} {β} hR t ht hn => sub14_drc_gen hR t ht β hn,
    fun {α} {_} {_} {R} {_} {β} hR t ht hn => sub16_drc_average_mean hR t ht β hn,
    fun {V Y U' τ β} hτ hβ hU'pos hcodeg =>
      diff_ratio_bound_of_popular_codegree hτ hβ hU'pos hcodeg,
    fun {k} {V Y} {t β} hk hV hno _hY ht =>
      exists_codegree_subset_conflict_avg hk hV hno t ht β,
    fun {k} {V Y} {t β} hk hV hno hY ht hβ =>
      exists_popular_codegree_subset hk hV hno hY t ht β hβ,
    fun {G} {_} {_} {X} {K} hK => card_add_self_le_of_card_sub_self_le_real hK,
    fun {α} {_} {_} {R} {_} {β} {dbar} hR t ht hdbar hn havg =>
      exists_subset_codegree_iterate hR t ht β dbar hdbar hn havg,
    fun {k} {V Y} {t β} hk hV hno hY ht hβ hsizepos =>
      exists_popular_diff_ratio_bound hk hV hno hY t ht β hβ hsizepos,
    fun {α β} {_} {_} {_} {R} {_} {b0} t ht hnβ hnα =>
      bip_drc_average t ht b0 hnβ hnα,
    fun {V Y A'} {τ} {Rq} hApos hpop hR =>
      diff_ratio_le_of_P_sq_le_sub21 hApos hpop hR,
    fun {V Y U'} {τ} => sum_popular_codegree_eq_sum_deg_sq,
    fun {Y X'} {D} hbad => exists_sumfree_subset_of_bad_le hbad,
    fun {k C2 d} {X Y Y0} hk hY0 hdiff h2Y0 hY2card3k hnoX hC =>
      second_application hk hY0 hdiff h2Y0 hY2card3k hnoX hC,
    fun {k} {V Y} {t₁ β₁ t b1} hk hV hno hY ht₁ hβ₁ ht hsizepos₁ =>
      sub23_exists_second_round hk hV hno hY t₁ ht₁ β₁ hβ₁ t ht b1 hsizepos₁,
    fun {k} {V Y} hk hV hno hY =>
      SSV46FirstConclusion_of_no_k_sumfree hk hV hno hY,
    fun {U A} {k c C₁} hk hc hC₁ hc_le hβge hU h0U hAU hAcard hdouble =>
      sub24_ssv52_diagonal_k hk hc hC₁ hc_le hβge hU h0U hAU hAcard hdouble,
    fun {X Y Y0} {d} hY0 hdiff h2Y0 => retention_Y2_diagonal hY0 hdiff h2Y0,
    fun {k C2 d} {X Y Y0} hk hY0 hdiff h2Y0 hY2card3k hnoX hC hC2 =>
      second_application_kpow_diagonal hk hY0 hdiff h2Y0 hY2card3k hnoX hC hC2,
    fun {X'} {N} hX hNodd hN =>
      Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod hX hNodd hN,
    fun {G} {_} {_} {X'} {M} hX' hM =>
      card_two_nsmul_sub_two_nsmul_le_of_card_add_self hX' hM,
    fun {k} {X Y} {d C2} {c} hk hc hc_le hC2le hXY hV hno hYcard h0Y hdiff
        hYpos hcsize h3k hC2size =>
      ssv_assembly_second_application hk hc hc_le hC2le hXY hV hno hYcard h0Y
        hdiff hYpos hcsize h3k hC2size,
    fun {X' Y2 Y} {N} hX'Y2 havoid hX'ne hNodd hNbound =>
      Sub29Pullback.ssv_embedding_contradiction hX'Y2 havoid hX'ne hNodd hNbound,
    fun {G} {_} {_} {X'} {M} hX' hM =>
      card_two_nsmul_sub_two_nsmul_le_real hX' hM,
    fun {k} {X Y} {d C2} {c} hk hc hc_le hXY hV hno hYcard h0Y hdiff hYpos
        hcsize h3k hC2size =>
      ssv_assembly_general_C hk hc hc_le hXY hV hno hYcard h0Y hdiff hYpos
        hcsize h3k hC2size,
    fun {N} {_} {X X'' Y2 Y} {f} {k} {δ η} hsubX hsubY2 havoid hf hno hδ hη
        hSdens hExt hthresh =>
      Sub31ZModConfig.false_of_seq_density_and_no_sumfree hsubX hsubY2 havoid
        hf hno hδ hη hSdens hExt hthresh,
    fun {N} {_} {S} {y} => Sub31ZModConfig.card_filter_midpointGoodPred_one,
    fun {k d} {Xcard Ycard} hk hYpos hXpos hnear hXsubYX hdle hbig hkbig =>
      exists_assembly_parameters_of_threshold hk hYpos hXpos hnear hXsubYX hdle
        hbig hkbig,
    not_exists_pointwise_bound,
    fun {X'} hX' => exists_odd_N_and_embedding hX',
    fun {N} {_} {S} {τ σ} {k} hσ hStep hthresh =>
      exists_injective_midpoint_config_of_good_prefixes hσ hStep hthresh,
    fun {p} {_} {_} {S} hs => exists_unit_dilation_large_rep_cube hs,
    fun {N} {_} {S} hNodd => sum_midpointExt1_eq_sum_rep_two hNodd,
    fun {k d} {Xcard Ycard} hk hYpos hXpos hnear hXsubYX hdle hXraw hkbig =>
      assembly_hypotheses_of_threshold_of_Xcard_lower_bound hk hYpos hXpos
        hnear hXsubYX hdle hXraw hkbig,
    fun {N} {_} {S} {τ} {r} {σ} hτlt hExtLb hEnergy y hy =>
      Sub36Hext.sub36_hStep_of_energy_ge_sum hτlt hExtLb hEnergy y hy,
    fun {X'} {M} hX' hM1 hdouble =>
      exists_embedding_density_ge hX' hM1 hdouble,
    fun {k d} {X Y} hdata hSeq =>
      Sub39FinalAssembly.false_of_thresholdData_and_seqExtInput hdata hSeq,
    fun {c x M} hproduce hSeq =>
      Sub39FinalAssembly.scaled_floor_bound_of_thresholdData_of_lt
        hproduce hSeq,
    Sub38ExtensionEnergy.sub38CounterS7_smallDoubling_not_hEnergy,
    (by
      intro N _ S τ r σ hpos hτavg hσavg y hy
      exact Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
        hpos hτavg hσavg y hy),
    (by
      intro α β _ _ _ _ A B f M hf s hs hdbl
      exact Sub38ExtensionEnergy.card_add_le_of_freimanIso38 hf hs hdbl),
    fun {δ η} {k} hk => Sub39FinalAssembly.prod_range_eta_eq hk,
    fun {k d} {X Y} hdata hGood =>
      Sub41GoodPrefixBridge.false_of_thresholdData_and_goodPrefInput
        hdata hGood,
    fun {k} hEnergy =>
      Sub41GoodPrefixBridge.goodPrefInputFor_of_energyInput hEnergy,
    (by
      intro A Z k hApos hZ t
      exact Sub42PrefixBridge.greedy_or_stageFailure hApos hZ t),
    (by
      intro A Z k t M D T hApos hZ hMbound A1 A2 hlt
      exact Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold
        hApos hZ hMbound A1 A2 hlt),
    fun {k d} {X Y} hk hXY h0Y hV hYpos hno hnear hdiff hdle hthr hkbig =>
      Sub43ThresholdInstantiation.sub43_thresholdData_of_threshold_one1024
        hk hXY h0Y hV hYpos hno hnear hdiff hdle hthr hkbig,
    fun {c x M} hproduce hGood =>
      Sub45GoodPrefFloor.scaled_floor_bound_of_thresholdData_of_lt_goodPref
        hproduce hGood,
    (by
      intro A Z k D hApos hZ hkbig hDthr hdata
      exact Sub47StageToThreshold.sub47_exists_thresholdData_of_stageFailureNearAmbientData
        hApos hZ hkbig hDthr hdata),
    (by
      intro k C M a hK hinput
      exact Sub44Propagation.goodPrefEnergyInputFor_of_midAvg44 hK hinput),
    (by
      intro k N M δ sig hk hM1 hMk hδ hsig hNthr
      exact collision_reserve_product_lt_of_threshold hk hM1 hMk hδ hsig hNthr),
    (by
      intro A D Q hQ
      exact Sub48SortedPrefixes.exists_prefixFamily_two_mul_pow A D Q hQ),
    (by
      intro A Z k t D T Mr hApos hZ hMboundReal A1 A2 hkbig hDthr hlt
      exact Sub53HproduceAssemble.exists_thresholdData_of_Mr_lt_threshold
        hApos hZ hMboundReal A1 A2 hkbig hDthr hlt),
    (by
      intro k Nnat M δ τ₁ hk hM1 hMk hδ hτ₁ hNthr
      exact sigma44_collision_reserve_product_lt_of_threshold
        hk hM1 hMk hδ hτ₁ hNthr),
    (by
      intro A Z k t D hk hsub hrem hgrowth hDle
      exact Sub49StageCardinals.stageCandidate_A2_of_growth
        hk hsub hrem hgrowth hDle),
    (by
      intro Xp hXpne D hD1 hdouble N _ X'' f hNodd hNle hsub hhalf hf
      exact Sub51EmbeddingPackage.embedding_package_of_Nle_nat
        hXpne hD1 hdouble hNodd hNle hsub hhalf hf),
    (by
      intro D Q n hD hQ hge
      exact exists_stageCount_bounds_and_lower_bounds hD hQ hge),
    (by
      intro N _ hNodd S U hU0 hU
      exact Sub40Midpoint.fourier_P40_lower hNodd S U hU0 hU),
    (by
      intro B t hB
      exact Sub40Midpoint.exists_sphere_set hB),
    fun A => sub55_exists_positive_reduction_subset A,
    sub61_hkbig_and_two_le_eventually,
    (by
      intro C hC a
      exact Sub58MidAvgCounterexample.scaling_violation_div hC a),
    (by
      intro D Q n t k x c hD hQ hn hgt hx hk hlogx hlogQ hlog2D hxlarge hc hc400
      exact stageCount_A1_refined hD hQ hn hgt hx hk hlogx hlogQ hlog2D
        hxlarge hc hc400),
    (by
      intro k x hk hy hkx hthr
      exact Sub63QDChoice.qd63_all hk hy hkx hthr),
    (by
      intro k C M a hK hinput
      exact Sub59MidAvgExt.goodPrefEnergyInputFor_of_midAvgExtRep44 hK hinput),
    (by
      intro x c Mr Mdbl A Z t Dst hc hx hy hxbig hHost hMidPkg
      exact Sub57FinalAssembly.final_conditional_bound
        hc hx hy hxbig hHost hMidPkg),
    (by
      intro D Q n t k L x c hD hQ hn hgt hL hlogQ hlog2D hx hk hlogx hL100
        hxlarge hc0 hc
      exact stageCount_A1_of_numeric hD hQ hn hgt hL hlogQ hlog2D hx hk
        hlogx hL100 hxlarge hc0 hc),
    (by
      intro n D Q k hD hQ hk hQk hge
      exact exists_stageCount_and_prefixFamily_bundle_Icc hD hQ hk hQk hge),
    (by
      intro C hC a
      exact Sub64MidAvgZModCounterexample.midAvg44_false_instance C hC a),
    (by
      intro a b E hE
      exact Sub66IntervalPairEnergy.pairEnergyInt_Icc_ge hE),
    (by
      intro k hk hkbig
      exact Sub69MdblBound.log_Mdbl_le_181 hk hkbig),
    (by
      intro k N M δ C0 B sig hk hNpos hM1 hlogM hδ hlogN hC0pos hBpos hBge1
        hlogC0 hlogB hsig
      exact Sub72FinalExt2.collision_reserve_product_lt_gen_of_logM
        hk hNpos hM1 hlogM hδ hlogN hC0pos hBpos hBge1 hlogC0 hlogB hsig),
    (by
      intro G _ _ _ S hS
      exact Sub67Bogolyubov.bohrSet_densitySpectrum_sqrt_subset hS),
    (by
      intro N _ Γ ρ hρ hN hr
      exact exists_nsmul_mem_bohrSet_zmod_root hρ hN hr),
    (by
      intro L E T hET hTI hn4 hclose τ F hτ0 hτE hF hLF
      exact Sub73IntervalGoodMid.pairEnergyInt_ge_avg_form
        hET hTI hn4 hclose hτ0 hτE hF hLF),
    (by
      intro ιt _ ι J a' b' E S L hES hdisj hcardJ hlen hfull hbig
      exact Sub74ChunkCover.pairEnergyInt_ge_of_chunks_full
        hES hdisj hcardJ hlen hfull hbig),
    (by
      intro Xp hXpne kf hkf hkbig hdouble N _ X'' f hsub hhalf hf hNbound
        hNodd hNthr hP1 hRep
      exact embedding_hExtPkg_of_doubling_Dd hXpne hkf hkbig hdouble
        hsub hhalf hf hNbound hNodd hNthr hP1 hRep),
    (by
      intro k Xp X'' N _ f hk hsub hhalf hf hXp
      exact sub83_k_pow13_le_log_N_of_threshold_le_mul_card
        hk hsub hhalf hf hXp),
    (by
      intro x c Mr hx hx61 hc0 hc hMboundReal
      exact Sub80HHostDischarge.sub80_hhost_discharge_interval
        hx hx61 hc0 hc hMboundReal),
    (by
      intro N _ S τ₁ C M a hNodd hS hK hinterface
      exact Sub79MidAvgExtAssemble.midAvgExt44_of_interfaces
        hNodd hS hK hinterface),
    (by
      intro N _ S K0 L lift hK0 Htransfer HRoth
      exact Sub85MidAvgExtAssemble2.midAvgExtRep44_of_interfaces
        hK0 Htransfer HRoth),
    (by
      intro x c Mr hx hx61 hc0 hc hMboundReal hP1 hRep
      exact Sub87IntervalFinal.final_interval_bound
        hx hx61 hc0 hc hMboundReal hP1 hRep),
    (by
      intro N k _ hNodd S X Atilde β m hβ0 hXS hAtildeS hmpos hm hcount hthresh
      exact Sub91SamplerGlue.config_of_product_package
        hNodd hβ0 hXS hAtildeS hmpos hm hcount hthresh),
    (by
      intro N k _ hNodd S X Atilde β m hβ0 hXS hAtildeS hmpos hm hGram hthresh
      exact Sub99SamplerProduct.config_of_sampler
        hNodd hβ0 hXS hAtildeS hmpos hm hGram hthresh),
    (by
      intro k L C₂ hL hinput
      exact Sub103FinalTauSeq.goodPrefEnergyInputFor_of_tau103 hL hinput),
    (by
      intro N _ hN2 S hS M hM hdouble delta hdelta_eq hdelta
      exact Sub98BogolyubovDischarge.freiman_containment_unconditional
        hN2 hS hM hdouble hdelta_eq hdelta),
    (by
      intro τ₁ L C₂ N k hτ₁ hL hN hk hC₂ hu0 hfail
      exact Sub100TauSequence.not_threshold_of_doubly_exp_gt
        hτ₁ hL hN hk hC₂ hu0 hfail),
    Sub113HalfSpectrumPerturb.counterexample_perturb,
    (by
      intro c α0 L0 P0 Tcard hc0 hc1 hstep hdense hα0 hα0le hL0 hT
      exact Sub116RothMultIteration.main_bound_mult
        hc0 hc1 hstep hdense hα0 hα0le hL0 hT),
    (by
      intro k hk
      exact log_Mdbl_le_sharp k hk),
    (by
      intro k α Mdbl C hk88 hk2 hMdbl1 hlogMdbl hαpos hα hC0 hC
      exact budget_ineq hk88 hk2 hMdbl1 hlogMdbl hαpos hα hC0 hC),
    Sub133BetaIncrement.localized_beta_dichotomy133,
    Sub135DichotomyAssembly.dichotomy135,
    Sub136E4Dichotomy.e4_dichotomy136,
    Sub137E4Increment.e4_increment_step137,
    Sub134RothAssembly.roth_bound_Hlocβ12,
    Sub127L2kEnergy.exists_density_ge_increment127,
    Sub128IterationFinal.iteration_final128,
    Sub138LocalizedIncrement.localized_sq_average_ge138,
    Sub139GramBound.config_of_gram139,
    Sub134RothAssembly128.roth_bound_Hlocβ128,
    Sub131BetaIncrement.beta_increment_of_large_coeff,
    Sub140TracedIteration.traced_iteration140,
    Sub141IncrementStep.increment_step141,
    Sub142Equidistribution.not_decay142,
    Sub142Equidistribution.hstep142'_holds142,
    Sub142Equidistribution.obstruction142,
    Sub143TracedTrichotomy.traced_trichotomy143,
    Sub144KFactorIncrement.increment_step144,
    Sub145L2Error.l2_reaching145,
    Sub146SectorSpec.sector_step146,
    Sub147StepCount.no_step_bound147,
    Sub149SectorIteration.iteration149,
    Sub148DyadicChain.exists_dyadic_chain148,
    Sub148DyadicChain.length_vs_ell148,
    Sub150UntracedSector.sector_step150_untraced,
    Sub151GramSpectrum.gram_bound_spectrum151,
    Sub152FinalAssembly.final_conditional152,
    Sub153Termination.iteration153,
    Sub154FreshGamma.fresh_trichotomy154,
    Sub155AltAlpha.alt1_alpha155_strong,
    Sub156HlogpGap.not_budget_of_threshold156,
    Sub159AlignedTrichotomy.sector_trichotomy159,
    Sub160AlignedIteration.iteration160,
    Sub161HstepDischarge.iteration161,
    Sub162FuelBound.fuel_bound162,
    Sub162FuelBound.corollary162,
    Sub163GramDichotomy.gram_dichotomy163_or,
    Sub165BlocksBridge.blocks_bridge165_of_sub80,
    Sub165BlocksBridge.config_with_blocks165,
    Sub166AssemblyScale.final_conditional166,
    Sub168Iteration162.iteration162,
    Sub169Hp1Midpoint.hp1_169,
    Sub169Hp1Midpoint.final_conditional169,
    Sub171Hp1Int.hp1_171,
    Sub171Hp1Int.hp1_171_exp,
    Sub172ProdCompare.prodcompare_refuted172,
    Sub172ProdCompare.gram_from_graph172',
    embed_midpoint173,
    Sub176Bonferroni.perIndexCond176,
    Sub176Bonferroni.bonferroni176,
    Sub179Mid167.not_mid167Hyp179,
    Sub179Mid167.mid167_of_small179,
    Sub179Mid167.mid167_of_localized_uniform_translated179,
    Sub180KHyp.not_kHyp176_180,
    Sub180KHyp.graph_count180,
    Sub180KHyp.gram_of_avgPerIndex180,
    Sub180KHyp.avgPerIndex180_at_z3,
    Sub181HtHrep.sub80_with_ht181,
    Sub181HtHrep.hRep166_stage181,
    Sub181HtHrep.final_conditional_stage181_exp,
    Sub183HMcardHunif.p_le_mul_pow_rho0160_factor8_183,
    Sub183HMcardHunif.not_hMcard8_singleton1009,
    Sub183HMcardHunif.ternary_not_hUnif183,
    Sub183HMcardHunif.init160_weak_and_half183,
    Erdos787Analytic.Sub201FinalG.final_lower_bound201_explicit,
    Erdos787Analytic.Sub248AssemblyTA.g787_lower_boundTA248,
    Erdos787Analytic.Sub262AssemblyB.g787_lower_boundB257,
    Erdos787Analytic.Sub366Bridge.integer_bound,
    Erdos787Analytic.Sub361Capstone6.kmInput230le_unconditional277,
    Erdos787Analytic.Sub317Sampling.lpSampling267_proved268,
    Erdos787Analytic.Sub308Mink2.exists_succMinData264C266,
    Erdos787Analytic.Sub338PrimeStrong.log_T271Strong273_le273,
    Erdos787Analytic.Sub334IiivFix.iiiV270_proved_c0,
    Erdos787Analytic.Sub330M1aResid.m1a_closed271,
    Erdos787Analytic.Sub302KmAssembly.kmInput230_of_inputs265⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
/-- Cumulative conditional `1/13` statement. -/
theorem one_thirteenth_cumulative
    {x M C : ℝ} (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (htransfer : HasOneThirteenthTransfer C x M)
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : (r : ℕ) → (Fin r → G) → G → Prop)
    (β : (r : ℕ) → Fin r → ℝ) (hβ0 : ∀ r j, 0 ≤ β r j)
    (k : ℕ)
    (hP : ∀ r < k, ∀ y ∈ goodTuples P r,
      (∏ j : Fin r, β r j) * (Fintype.card G : ℝ) ≤
        2 * ((Finset.univ.filter (fun a => P r y a)).card : ℝ))
    (S : Finset (Fin k → G))
    (hS : k * k * Fintype.card G ^ (k - 1) < S.card)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    {p : ℕ} (hp : 1 ≤ p) {Kt ζ : ℝ} (hK0 : 0 ≤ Kt) (hζ : 0 < ζ)
    (hmoment : EmpiricalTailMoment w E p Kt) (hKζ : 2 * Kt ≤ ζ)
    (Z : Ω → ℝ) {σ2 t : ℝ} (hσ : 0 < σ2) (ht : 0 < t)
    (hmgf : SubGaussianMGF w Z σ2)
    (p : unitInterval) {t' : ℝ} (ht' : 0 < t')
    (v : ℝ) {lam : ℝ} (hlam : |lam| ≤ 1) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0) (hv : v = ∑ ω, w ω * Z ω ^ 2)
    (hvupper : ∑ ω, w ω * Z ω ^ 2 ≤ v)
    (S' : Finset Ω) {eps : ℝ}
    (ha5 : BekerA5Output eps
      (∑ ω, w ω * (1 - (if ω ∈ S' then (1 : ℝ) else 0))))
    {t : ℝ} (ht : 0 < t)
    (h2v : 0 < ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    (ht2 : t ≤ ∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)
    {a5d a5c pairing smoothed nu delta aa kk : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (haa : 0 < aa) (hkk0 : 0 ≤ kk)
    (hd : 1 - eps / 8 ≤ a5d) (hc : 1 + 3 * eps / 4 ≤ a5c)
    (hpair : a5d * a5c ≤ pairing)
    (hvar : |smoothed - pairing| ≤ (nu + delta) * kk)
    (hsum : nu + delta ≤ eps * aa / 32) (hkk : kk ≤ 1 / aa)
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (fH : H → ℂ) {eta : ℝ} (heta : 0 < eta)
    (gH : H → ℂ) (aH : H) (rH : ℕ) :
      ((1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∃ t ∈ S, Function.Injective t) ∧
      ((∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) *
          (Fintype.card G : ℝ) ^ k ≤
        2 ^ k * ((goodTuples P k).card : ℝ)) ∧
      ((1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω ≤
        Real.exp (-(t ^ 2) / (2 * σ2))) ∧
      (∑ b ∈ Finset.univ.filter
          (fun b : Bool => t' ≤ (if b then (1 : ℝ) else 0) - (p : ℝ)),
          (if b then (p : ℝ) else 1 - (p : ℝ)) ≤ Real.exp (-2 * t' ^ 2)) ∧
      (∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v)) ∧
      SamplerDefectConclusion eps (∑ ω ∈ S', w ω) ∧
      SubGaussianMGF (fun p : Ω × Ω => w p.1 * w p.2)
        (fun p => Z p.1 + Z p.2) (σ2 + σ2) ∧
      (∑ x ∈ Finset.univ.filter
          (fun x : Fin 1 → Ω => t ≤ sumCoordinate (fun _ : Fin 1 => Z) x),
          productWeight (fun _ : Fin 1 => w) x ≤
        Real.exp (-(t ^ 2) /
          (2 * (∑ i : Fin 1, 2 * (fun _ : Fin 1 => v) i)))) ∧
      (∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v)) ∧
      SubGaussianMGFOn w Z (2 * v) 1 ∧
      (1 + eps / 2 ≤ smoothed) ∧
      (∀ x : H, fH x =
        ∑ ψ : AddChar H ℂ, fourierCoeff fH ψ * ψ x) ∧
      (∑ ψ : AddChar H ℂ, ‖fourierCoeff fH ψ‖ ^ 2 =
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (((Finset.univ.filter
          (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖)).card : ℝ) *
            eta ^ 2 ≤
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ ψ : AddChar H ℂ, fourierCoeff (convExp fH gH) ψ =
        fourierCoeff fH ψ * fourierCoeff gH ψ) ∧
      (∀ ψ : AddChar H ℂ,
        fourierCoeff (fun z => fH (z - aH)) ψ =
          (starRingEnd ℂ) (ψ aH) * fourierCoeff fH ψ) ∧
      (∀ (r : ℕ) (ψ : AddChar H ℂ),
        fourierCoeff (iterConv fH r) ψ = (fourierCoeff fH ψ) ^ r) ∧
      (∀ ψ : AddChar H ℂ, ‖fourierCoeff fH ψ‖ ≤ 1 / 2 →
        ‖fourierCoeff (iterConv fH rH) ψ‖ ≤ (1 / 2) ^ rH) ∧
      (∃ D : Finset (AddChar H ℂ),
        D ⊆ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) ∧
        DissociatedSet D ∧
        (∀ D' : Finset (AddChar H ℂ),
          D' ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) →
          DissociatedSet D' → D ⊆ D' → D' = D) ∧
        (∀ χ ∈ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖),
          χ ∈ AddSubgroup.closure (↑D : Set (AddChar H ℂ)))) ∧
      (∀ D : Finset (AddChar H ℂ),
        D ⊆ Finset.univ.filter
            (fun ψ : AddChar H ℂ => eta ≤ ‖fourierCoeff fH ψ‖) →
        DissociatedSet D →
        2 ^ D.card ≤ Fintype.card H ∧
        D.card ≤ Nat.log2 (Fintype.card H) ∧
        (D.card : ℝ) * eta ^ 2 ≤
          (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ D : Finset (AddChar H ℂ), DissociatedSet D →
        ∑ S ∈ D.powerset, ‖fourierCoeff fH (∑ ψ ∈ S, ψ)‖ ^ 2 ≤
          (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖fH x‖ ^ 2) ∧
      (∀ A : Finset H, A.Nonempty →
        (Fintype.card H : ℝ)⁻¹ * ∑ x, ‖densityOfSubset A x‖ ^ 2 =
          (Fintype.card H : ℝ) / (A.card : ℝ)) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ γ : AddChar H ℂ,
        ‖fourierCoeff (densityOfSubset A) γ‖ ≤ 1) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ γ δ : AddChar H ℂ,
        (1 + ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
            (1 + ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ≤
          ‖fourierCoeff (densityOfSubset A) 0‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 +
            ‖fourierCoeff (densityOfSubset A) (γ + δ)‖ ^ 2) ∧
      (∀ (A : Finset H), A.Nonempty →
        (∀ (D' : Finset (AddChar H ℂ)) (γ : AddChar H ℂ),
          γ ∉ D' → DissociatedSet (insert γ D') →
          (‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
              (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ≤
            ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) →
        ∀ D : Finset (AddChar H ℂ), DissociatedSet D →
          ∏ ψ ∈ D, (1 + ‖fourierCoeff (densityOfSubset A) ψ‖ ^ 2 / 2) ≤
            ∑ S ∈ D.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ∧
      (∀ (A : Finset H) (D' : Finset (AddChar H ℂ)) (γ : AddChar H ℂ),
        (∑ S ∈ D'.powerset,
            ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2 ≤ 2) →
        (‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 / 2) *
            (∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) ≤
          ∑ S ∈ D'.powerset,
            ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ), γ ∉ D' → DissociatedSet (insert γ D') →
          ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ) -
                (starRingEnd ℂ) (fourierCoeff (densityOfSubset A) γ) *
                  fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ), γ ∉ D' → DissociatedSet (insert γ D') →
          (Real.sqrt (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2) -
              ‖fourierCoeff (densityOfSubset A) γ‖ *
                Real.sqrt (∑ S ∈ D'.powerset,
                  ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2)) ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ),
          ∑ S ∈ D'.powerset,
              ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ) -
                fourierCoeff (densityOfSubset A) γ *
                  fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (A : Finset H), A.Nonempty →
        ∀ (D' : Finset (AddChar H ℂ)), DissociatedSet D' →
        ∀ (γ : AddChar H ℂ),
          (Real.sqrt (∑ S ∈ D'.powerset,
                ‖fourierCoeff (densityOfSubset A) (γ + ∑ ψ ∈ S, ψ)‖ ^ 2) -
              ‖fourierCoeff (densityOfSubset A) γ‖ *
                Real.sqrt (∑ S ∈ D'.powerset,
                  ‖fourierCoeff (densityOfSubset A) (∑ ψ ∈ S, ψ)‖ ^ 2)) ^ 2 ≤
            ((Fintype.card H : ℝ) / (A.card : ℝ)) *
              (1 - ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2)) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 → 0 ≤ relEntropy p q) ∧
      (∀ D' : Finset (AddChar H ℂ), DissociatedSet D' →
        entropy (fun χ => if χ ∈ D'.powerset.image (fun S => ∑ ψ ∈ S, ψ)
            then ((2 ^ D'.card : ℝ))⁻¹ else 0) =
          (D'.card : ℝ) * Real.log 2) ∧
      (∀ x : ℝ, 1 ≤ x → 2 * (x - 1) / (x + 1) ≤ Real.log x) ∧
      (∀ (b a1 a2 : ℝ), 0 < b → b < 1 → 0 < a1 → a1 < a2 → a2 < 1 →
        Real.log (a1 * (1 - b) / (b * (1 - a1))) - 4 * (a1 - b) ≤
          Real.log (a2 * (1 - b) / (b * (1 - a2))) - 4 * (a2 - b)) ∧
      (∀ (a b : ℝ), 0 < b → b < 1 → 0 < a → a < 1 →
        2 * (a - b) ^ 2 ≤
          a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        (∑ i, |p i - q i|) ^ 2 / 2 ≤ relEntropy p q) ∧
      (∀ (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        ∀ z : H → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∑ i, (q i : ℂ) * z i) = 0 →
          ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2 ≤ relEntropy p q) ∧
      (∀ (p : H → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ z : H → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∑ i, z i) = 0 →
          entropy p ≤
            Real.log (Fintype.card H) - ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ),
        ((Finset.univ.image (coordMap γ)).card * (coordKer γ).card =
          Fintype.card H) ∧
        (∀ v ∈ Finset.univ.image (coordMap γ),
          (∑ _x ∈ Finset.univ.filter (fun x => coordMap γ x = v),
              ((Fintype.card H : ℝ))⁻¹) =
            (((Finset.univ.image (coordMap γ)).card : ℝ))⁻¹)) ∧
      (∀ (Φ : H → H) (p q : H → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) →
        (∑ i, p i) = 1 → (∑ i, q i) = 1 →
        relEntropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)
          (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), q i) ≤
          relEntropy p q) ∧
      (∀ (A : Finset H), A.Nonempty →
        relEntropy (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0)
          (fun _ => ((Fintype.card H : ℝ))⁻¹) =
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ Z : H → ℂ,
          ‖∑ i, (p i : ℂ) * Z i‖ ^ 2 ≤
            ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ Z : H → ℂ, (∀ i, ‖Z i‖ ≤ 1) →
        (∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), Z i = 0) →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            entropy (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
              p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j))) ≤
          ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
            (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) ∨ (∀ y ∈ coordKer γ, δ y = 1)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) →
        ∀ v, ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x = 0) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∀ y ∈ coordKer γ, δ y = 1) →
        ∀ x z : H, coordMap γ z = coordMap γ x → δ z = δ x) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (Z : H → τ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        entropy (fun q : κ × τ =>
            ∑ i ∈ Finset.univ.filter (fun i => Φ i = q.1 ∧ Z i = q.2), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) +
            ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              entropy (fun z =>
                (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ Z i = z), p i) /
                  (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x0 : H),
        (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ =
          (coordKer γ).image (fun y => δ x0 * δ y)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x0 : H),
        ((Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ).card =
          ((coordKer γ).image δ).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ x0 : H,
        ∑ z ∈ (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ,
          z = 0) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Φ : H → κ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) →
        entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) ≤
          entropy p) ∧
      (∀ (τ : Type) [Fintype τ] [DecidableEq τ] (p : H → ℝ),
        (∀ i, 0 ≤ p i) → ∀ (B : Finset H) (Z : H → τ),
        0 < ∑ i ∈ B, p i →
        entropy (fun z => (∑ i ∈ B.filter (fun i => Z i = z), p i) /
            (∑ i ∈ B, p i)) ≤
          entropy (fun i : B => p i / (∑ j ∈ B, p j))) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (W : H → τ) (U : H → ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, ‖U i‖ ≤ 1) →
        (∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), U i = 0) →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            entropy (fun z =>
              (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ W i = z), p i) /
                (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ≤
          ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
            (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * U i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ v : (Finset.univ.image (coordMap γ)),
            (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
              Real.log ((Finset.univ.filter
                (fun i => coordMapImage γ i = v)).card)) =
          Real.log ((coordKer γ).card : ℝ)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖∑ i, (p i : ℂ) * (starRingEnd ℂ) (δ i)‖ ^ 2 / 2) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ δ : AddChar H ℂ,
        (∑ x, (((if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
            (starRingEnd ℂ) (δ x)) =
          fourierCoeff (densityOfSubset A) δ) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (κ τ : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
        (Φ : H → κ) (e : κ → τ), Function.Injective e →
        ∀ (p : H → ℝ), (∀ i, 0 ≤ p i) →
        entropy (fun t => ∑ i ∈ Finset.univ.filter
            (fun i => e (Φ i) = t), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => Φ i = v), p i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (x : H),
        coordMap (Fin.snoc γ δ) x = Fin.snoc (coordMap γ x) (δ x)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ) (p : H → ℝ),
        (∀ i, 0 ≤ p i) →
        entropy (fun q : (Finset.univ.image (coordMap γ)) ×
              (Finset.univ.image δ) =>
            ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log ((coordKer γ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (coordKer γ).card =
          ((coordKer γ).image δ).card * (coordKer (Fin.snoc γ δ)).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (Finset.univ.image (coordMap (Fin.snoc γ δ))).card =
          (Finset.univ.image (coordMap γ)).card *
            ((coordKer γ).image δ).card) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        Real.log ((coordKer γ).card : ℝ) =
          Real.log (((coordKer γ).image δ).card : ℝ) +
            Real.log ((coordKer (Fin.snoc γ δ)).card : ℝ)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∀ y ∈ coordKer γ, δ y = 1) → ∀ (p : H → ℝ), (∀ i, 0 ≤ p i) →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i)) ∧
      (∀ (q : H → ℝ) (s : Finset H), (∀ i ∉ s, q i = 0) →
        entropy q = entropy (fun i : s => q i)) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (p : H → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
            entropy (fun z : (Finset.univ.image δ) =>
              (∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v ∧ charImage δ i = z), p i) /
                (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i))) ≤
          Real.log (((coordKer γ).image δ).card : ℝ) -
            (1 / 2) * ∑ v, (∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i) *
              ‖(∑ i ∈ Finset.univ.filter
                  (fun i => coordMapImage γ i = v),
                  (p i : ℂ) * (starRingEnd ℂ) (δ i)) /
                ((∑ i ∈ Finset.univ.filter
                  (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ δ) i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
            Real.log (((coordKer γ).image δ).card : ℝ) -
              ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2) ∧
      (∀ (p : H → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 0 ≤ entropy p) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ) (A : Finset H), A.Nonempty →
        entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v),
            (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
          (∑ i, activeFourierTerm γ A i) ≤
            Real.log (((Finset.univ.image (coordMap γ)).card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [Nonempty κ] (p : κ → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        relEntropy p (fun _ => ((Fintype.card κ : ℝ))⁻¹) =
          Real.log (Fintype.card κ : ℝ) - entropy p) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) -
            entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        (∑ i, activeFourierTerm γ A i) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        ∀ η : ℝ, 0 ≤ η →
        (∀ i, η ≤ ‖fourierCoeff (densityOfSubset A) (γ i)‖) →
        (∑ i, activeIndicator γ i) * (η ^ 2 / 2) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (κ : Type) [Fintype κ] [Nonempty κ] (q : κ → ℝ),
        (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → ∀ (z : κ → ℂ),
        (∀ i, ‖z i‖ = 1) → (∑ i, z i) = 0 → ∀ c : ℂ, ‖c‖ = 1 →
        (1 + ‖∑ i, (q i : ℂ) * (starRingEnd ℂ) (z i)‖ ^ 2) /
            (Fintype.card κ : ℝ) ≤
          ∑ i, (q i) ^ 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        (∃ y ∈ coordKer γ, δ y ≠ 1) → ∀ (A : Finset H), A.Nonempty →
        ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
          chiSq (Fin.snoc γ δ) A - chiSq γ A) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (δ : AddChar H ℂ),
        Function.Injective γ → (∀ i, γ i ≠ 0) → δ ≠ 0 →
        (∀ i, δ ≠ γ i) → (∀ y ∈ coordKer γ, δ y = 1) →
        ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) +
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 ≤
          chiSq γ A / 2) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ), Function.Injective γ →
        (∀ i, γ i ≠ 0) → ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
          chiSq γ A / 2) ∧
      (∀ (k : ℕ) (γ : Fin k → AddChar H ℂ) (A : Finset H), A.Nonempty →
        chiSq γ A + 1 ≤ (Fintype.card H : ℝ) / (A.card : ℝ)) ∧
      (∀ (d : ℕ) (γ : Fin d → AddChar H ℂ), Function.Injective γ →
        (∀ i, γ i ≠ 0) → ∀ (A : Finset H), A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
          Real.log ((Fintype.card H : ℝ) / (A.card : ℝ)) + chiSq γ A / 2) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (σ : Finset (AddChar H ℂ)),
        DissociatedSet σ →
        (∑ γ ∈ σ, ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2) ≤
          2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (σ : Finset (AddChar H ℂ)),
        DissociatedSet σ → ∀ (η : ℝ), 0 ≤ η →
        (∀ γ ∈ σ, η ≤ ‖fourierCoeff (densityOfSubset A) γ‖) →
        (σ.card : ℝ) * η ^ 2 ≤
          2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ (A : Finset H), A.Nonempty → ∀ (η : ℝ), 0 ≤ η →
        ∃ D : Finset (AddChar H ℂ),
          D ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖) ∧
          DissociatedSet D ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖),
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar H ℂ))) ∧
          (D.card : ℝ) * η ^ 2 ≤
            2 * Real.log ((Fintype.card H : ℝ) / (A.card : ℝ))) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω' → ℝ),
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ (Y : Ω' → ℝ),
        (∀ a, 0 ≤ Y a) → (∀ a, Y a ≤ 1) → ∀ {f : ℝ}, (∑ a, w a * Y a = f) →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u τ : ℝ}, 0 ≤ u → u ≤ 1 → 0 < τ →
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω' =>
            τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0),
            productWeight (fun _ => w) x ≤
          2 * Real.exp (-(m : ℝ) * u * τ)) ∧
      (∀ {u fx fxt fa0 eax eax0 : ℝ}, u < 1 →
        |fa0 - fx| ≤ u * fx + eax0 → |fa0 - fxt| ≤ u * fxt + eax →
        fxt ≤ ((1 + u) / (1 - u)) * fx + (eax0 + eax) / (1 - u)) ∧
      (∀ {u ε : ℝ} {F : ℕ → ℝ} {r : ℕ}, 0 ≤ u → u ≤ 1 / 2 → 0 ≤ ε → 1 ≤ r →
        (∀ j, F (j + 1) ≤ ((1 + u) / (1 - u)) * F j +
          (2 * (ε / (1000 * (r : ℝ)))) / (1 - u)) →
        ((1 + u) / (1 - u)) ^ r ≤ 3 / 2 → F 0 ≤ ε / 16 → 0 ≤ F 0 → F r ≤ ε / 8) ∧
      (∀ {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α},
        s.Nonempty → ∀ (φ : α → β),
        ∃ b ∈ s.image φ, (s.card : ℝ) ≤
          ((s.image φ).card : ℝ) * ((s.filter (fun a => φ a = b)).card : ℝ)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
        {Good : Finset (Fin m → G)} {B0 : Finset G},
        B0.Nonempty → Good.Nonempty → ∀ {U V : ℝ}, 0 < U →
        (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) ≤ U →
        V ≤ (Good.card : ℝ) →
        ∃ b ∈ (Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2),
          V / U ≤ ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) /
            (B0.card : ℝ)) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {w : Ω' → ℝ},
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ {E : Ω' → ℝ},
        (∀ a, 0 ≤ E a) → (∀ a, E a ≤ 1) → ∀ {s : ℝ}, 0 < s →
        ∀ {p : ℕ}, 1 ≤ p →
        (∀ τ : ℝ, 0 < τ →
          ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
            2 * Real.exp (-s * τ)) →
        ∑ a, w a * (E a) ^ p ≤ (120 * (p : ℝ) / s) ^ p) ∧
      (∀ {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω' → ℝ),
        (∀ a, 0 ≤ w a) → (∑ a, w a = 1) → ∀ (Y : Ω' → ℝ),
        (∀ a, 0 ≤ Y a) → (∀ a, Y a ≤ 1) → ∀ {f : ℝ}, (∑ a, w a * Y a = f) →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        ∀ {p : ℕ}, 1 ≤ p →
        EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
          (fun x : Fin m → Ω' =>
            max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0)
          p (120 * (p : ℝ) / ((m : ℝ) * u))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 2 →
        ((ρ / 10) ^ Γ.card) * (Fintype.card H : ℝ) ≤
          ((bohrSet Γ ρ).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X.Nonempty → X ⊆ bohrSet Γ ρ → ∀ {γ : AddChar H ℂ}, γ ∈ Γ →
        ‖((X.card : ℂ))⁻¹ * (∑ x ∈ X, (starRingEnd ℂ) (γ x)) - 1‖ ≤ ρ) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (∑ χ, ‖fourierCoeff (densityOfSubset A1) χ‖ *
          ‖fourierCoeff (densityOfSubset A2) χ‖) ≤
          (Fintype.card H : ℝ) /
            Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        ((bohrSet Γ (2 * ρ)).card : ℝ) ≤
          (10 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ →
        ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
          ∀ t : ℝ, ρ / 2 ≤ t → t ≤ ρ →
            ((bohrSet Γ t).card : ℝ) / t ^ Γ.card ≤
              ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' δ : ℝ}, 0 < ρ' → 0 < δ →
        δ ≤ 1 / (100 * (Γ.card : ℝ)) →
        ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) / ((1 + δ) * ρ') ^ Γ.card ≤
          ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card →
        ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) ≤
          (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ').card : ℝ)) ∧
      (∀ {s : Finset (ℝ × ℝ)} {A B : ℝ}, A ≤ B →
        (∀ p ∈ s, p.1 ≤ p.2) → CoversIcc s A B →
        ∃ u ⊆ s, (∀ p ∈ u, ∀ q ∈ u, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧
          (B - A) / 2 ≤ ∑ p ∈ u, (p.2 - p.1)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {κ : ℝ × ℝ → ℝ} (s : Finset (ℝ × ℝ))
        (hs : s.Nonempty),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ p.2) →
        (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) →
        (∀ p ∈ s, 0 ≤ κ p) →
        (∀ p ∈ s, κ p ≤ ((bohrSet Γ p.2).card : ℝ) / ((bohrSet Γ p.1).card : ℝ)) →
        ∏ p ∈ s, κ p ≤
          ((bohrSet Γ ((s.image Prod.snd).max' (hs.image Prod.snd))).card : ℝ) /
            ((bohrSet Γ ((s.image Prod.fst).min' (hs.image Prod.fst))).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ}, 0 < ρ → ρ ≤ 2 →
        ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ') ∧
      (∀ {f : H → ℂ} {t x : H},
        ‖f (x + t) - f x‖ ≤ ∑ γ, ‖fourierCoeff f γ‖ * ‖γ t - 1‖) ∧
      (∀ {μX F : H → ℂ} {r : ℕ} {t x : H},
        ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
          ∑ γ, ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖) ∧
      (∀ {μX F : H → ℂ} {r : ℕ} {t x : H} {Spec : Finset (AddChar H ℂ)} {ν : ℝ},
        0 ≤ ν → (∀ γ, ‖fourierCoeff μX γ‖ ≤ 1) →
        (∀ γ ∈ Spec, ‖γ t - 1‖ ≤ ν) →
        (∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) →
        ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
          (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {σ : Finset (AddChar H ℂ)}, DissociatedSet σ →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ γ ∈ σ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (σ.card : ℝ) * δ ^ 2 ≤
          2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
            (Γ.card : ℝ) * Real.log (10 / ρ))) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {δ : ℝ}, 0 ≤ δ →
        ∃ σ : Finset (AddChar H ℂ),
          σ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          DissociatedSet σ ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            χ ∈ AddSubgroup.closure (↑σ : Set (AddChar H ℂ))) ∧
          (σ.card : ℝ) * δ ^ 2 ≤
            2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
              (Γ.card : ℝ) * Real.log (10 / ρ))) ∧
      (∀ {B0 : Finset H} {K : ℝ} {Λ : Finset (AddChar H ℂ)}
          {c : AddChar H ℂ → ℝ} {ω : AddChar H ℂ → ℂ},
        B0.Nonempty → IsDissociatedWrt B0 K Λ →
        (∀ γ ∈ Λ, 0 ≤ c γ) → (∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) →
        ((B0.card : ℝ))⁻¹ *
            (∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
          Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ)) ∧
      (∀ {B0 X : Finset H}, X ⊆ B0 → X.Nonempty → B0.Nonempty →
        ∀ {Λ : Finset (AddChar H ℂ)}, IsDissociatedWrt B0 1 Λ →
        ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
          2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2) ∧
      (∀ {B0 X : Finset H}, X ⊆ B0 → X.Nonempty → B0.Nonempty →
        ∀ {Λ : Finset (AddChar H ℂ)}, IsDissociatedWrt B0 1 Λ →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (Λ.card : ℝ) * δ ^ 2 ≤
          2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ} {X : Finset H},
        X ⊆ bohrSet Γ ρ → X.Nonempty → 0 < ρ → ρ ≤ 2 →
        ∀ {δ : ℝ}, 0 ≤ δ → ∀ {ν : ℝ}, 0 < ν →
        ∃ σ : Finset (AddChar H ℂ),
          σ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          DissociatedSet σ ∧
          (∀ χ ∈ Finset.univ.filter
              (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
            χ ∈ AddSubgroup.closure (↑σ : Set (AddChar H ℂ))) ∧
          (σ.card : ℝ) * δ ^ 2 ≤
            2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
              (Γ.card : ℝ) * Real.log (10 / ρ)) ∧
          ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
            ((2 * σ.card + 2 : ℕ) : ℝ) * ρ' ≤ ν ∧
            ∀ γ ∈ Finset.univ.filter
                (fun ψ : AddChar H ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
              ∀ t ∈ bohrSet (Γ ∪ σ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ {w : H → ℝ} {K : ℝ} {Λ : Finset (AddChar H ℂ)}
          {c : AddChar H ℂ → ℝ} {ω : AddChar H ℂ → ℂ},
        (∀ x, 0 ≤ w x) → IsDissociatedWrtMeasure w K Λ →
        (∀ γ ∈ Λ, 0 ≤ c γ) → (∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) →
        (∑ x, w x * Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
          Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ)) ∧
      (∀ {w : H → ℝ} {X : Finset H} {c₀ K : ℝ} {Λ : Finset (AddChar H ℂ)},
        (∀ x, 0 ≤ w x) → X.Nonempty → 0 < c₀ → (∀ x ∈ X, c₀ ≤ w x) →
        IsDissociatedWrtMeasure w K Λ →
        ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
          2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K) ∧
      (∀ {w : H → ℝ} {X : Finset H} {c₀ K : ℝ} {Λ : Finset (AddChar H ℂ)} {δ : ℝ},
        (∀ x, 0 ≤ w x) → X.Nonempty → 0 < c₀ → (∀ x ∈ X, c₀ ≤ w x) →
        IsDissociatedWrtMeasure w K Λ → 0 ≤ δ →
        (∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) →
        (Λ.card : ℝ) * δ ^ 2 ≤
          2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K) ∧
      (∀ {w : H → ℝ} {S Δ : Finset (AddChar H ℂ)} {θ : ℝ} {ω : AddChar H ℂ → ℂ},
        (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
        (∀ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
          (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0) →
        0 ≤ θ → (∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ) →
        (∀ γ, ‖ω γ‖ ≤ 1) →
        (∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re))) ≤
          1 + θ * (2 : ℝ) ^ Δ.card) ∧
      (∀ {w : H → ℝ} {S Δ : Finset (AddChar H ℂ)} {θ : ℝ},
        (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
        (∀ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
          (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0) →
        0 ≤ θ → (∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ) →
        θ * (2 : ℝ) ^ Δ.card ≤ 1 →
        IsDissociatedWrtMeasure w (Real.log 2) Δ) ∧
      (∀ {S Spec : Finset (AddChar H ℂ)},
        ∃ Δ : Finset (AddChar H ℂ), Δ ⊆ Spec ∧ IsDissociatedModulo S Δ ∧
          (∀ Δ' : Finset (AddChar H ℂ), Δ' ⊆ Spec →
            IsDissociatedModulo S Δ' → Δ ⊆ Δ' → Δ' = Δ)) ∧
      (∀ {S Δ Spec : Finset (AddChar H ℂ)} {χ : AddChar H ℂ},
        IsDissociatedModulo S Δ →
        (∀ Δ' : Finset (AddChar H ℂ), Δ' ⊆ Spec →
          IsDissociatedModulo S Δ' → Δ ⊆ Δ' → Δ' = Δ) →
        Δ ⊆ Spec → (0 : AddChar H ℂ) ∈ S → (∀ φ ∈ S, -φ ∈ S) →
        χ ∈ Spec →
        ∃ ε : AddChar H ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) ∧
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
          ∃ φ ∈ S, χ = (∑ γ ∈ Δ, ε γ • γ) + φ) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ} {m : ℕ} (x : H),
        0 ≤ bohrWeight Γ ρplus ρ' m x) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ},
        (bohrSet Γ ρplus).Nonempty → (bohrSet Γ ρ').Nonempty →
        ∀ {m : ℕ}, (∑ x, bohrWeight Γ ρplus ρ' m x) = 1) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ},
        (bohrSet Γ ρ').Nonempty → (0 : AddChar H ℂ) ∈ bohrLargeSpec Γ ρ') ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ} {ξ : AddChar H ℂ},
        ξ ∈ bohrLargeSpec Γ ρ' → (-ξ) ∈ bohrLargeSpec Γ ρ') ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ ρ' ρplus : ℝ} {m : ℕ},
        ρ + (m : ℝ) * ρ' ≤ ρplus → (bohrSet Γ ρ').Nonempty →
        ∀ {x : H}, x ∈ bohrSet Γ ρ →
        bohrWeight Γ ρplus ρ' m x = ((bohrSet Γ ρplus).card : ℝ)⁻¹) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρplus ρ' : ℝ} {m : ℕ} {ξ : AddChar H ℂ},
        (bohrSet Γ ρplus).Nonempty → (bohrSet Γ ρ').Nonempty →
        ξ ∉ bohrLargeSpec Γ ρ' →
        ‖weightFourier (bohrWeight Γ ρplus ρ' m) ξ‖ ≤ (1 / 2 : ℝ) ^ m) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' : ℝ},
        0 ≤ ρ' → IsRegularBohr Γ ρ' →
        ∀ {η : ℝ}, 0 < η → η ≤ 1 / (100 * (Γ.card : ℝ)) →
        ∀ {φ : AddChar H ℂ}, φ ∈ bohrLargeSpec Γ ρ' →
        ∀ {t : H}, t ∈ bohrSet Γ (η * ρ') →
        ‖φ t - 1‖ ≤ 400 * (Γ.card : ℝ) * η) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ : ℝ},
        0 < ρ → ρ ≤ 2 → IsRegularBohr Γ ρ → 0 < (Γ.card : ℝ) →
        ∀ {X : Finset H}, X ⊆ bohrSet Γ ρ → X.Nonempty →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 →
        ∃ Δ : Finset (AddChar H ℂ),
          Δ ⊆ Finset.univ.filter
              (fun ψ : AddChar H ℂ =>
                δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
          (Δ.card : ℝ) * δ ^ 2 ≤
            2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2 ∧
          ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
            ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
            ((ρ * ν * δ ^ 2) /
              (1000000 * (Γ.card : ℝ) ^ 2 *
                (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) /
                  (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ'' ∧
            ∀ γ ∈ Finset.univ.filter
                (fun ψ : AddChar H ℂ =>
                  δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
              ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) ∧
      (∀ {s t : Finset H} {E : H → ℝ} {p : ℕ} {ζ : ℝ},
        s ⊆ t → s.Nonempty → t.Nonempty → (∀ x ∈ t, 0 ≤ E x) →
        p ≠ 0 → 0 ≤ ζ →
        ((t.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p ≤ ζ ^ p →
        ((t.card : ℝ) / (s.card : ℝ)) ≤ Real.exp p →
        ((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x ≤ Real.exp 1 * ζ) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : Finset H} {wT : ι → ℝ}
          {E : ι → H → ℝ} {p : ℕ} {K ζ : ℝ},
        X.Nonempty → (∀ a, 0 ≤ wT a) → (∑ a, wT a) = 1 →
        (∀ a x, 0 ≤ E a x) → 0 ≤ K → 0 < ζ →
        (∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p) →
        2 * K ^ p ≤ ζ ^ p →
        (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
          (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p ≤ ζ ^ p), wT a) ∧
      (∀ {D Q B0 Bsharp : Finset H},
        D.Nonempty → B0.Nonempty → Bsharp.Nonempty →
        ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        ∀ {p : ℕ}, 1 ≤ p → ∀ {ζ : ℝ}, 0 < ζ →
        2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p →
        ∃ b : Fin m → H, ∃ T ⊆ B0,
          (1 / 2) * (((D.card : ℝ)) /
            (((D ×ˢ B0).image (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) ∧
          ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
              ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤
            ζ ^ p ∧ (∀ j, b j - s ∈ D)) ∧
      (∀ {m : ℕ} {u : ℝ} {D Q Bsharp A1 : Finset H} {p : ℕ} {r : ℕ}
          {ε ζ : ℝ} {b : Fin m → H} {s0 : H} {T : Finset H} {t : ℕ → H},
        0 ≤ u → u ≤ 1 / 2 → p ≠ 0 → 1 ≤ r → 0 ≤ ε →
        ζ = ε / (1000 * (r : ℝ)) → 0 ≤ ζ →
        ((1 + u) / (1 - u)) ^ r ≤ 3 / 2 → s0 ∈ T →
        A1.Nonempty → Bsharp.Nonempty →
        ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤ Real.exp p →
        (∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤ ζ ^ p) →
        (∀ j < r, t j + s0 ∈ T) →
        (∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16 →
        ((A1.card : ℝ))⁻¹ *
          ∑ x ∈ A1, samplerF D Q (x + ∑ i ∈ Finset.range r, t i) ≤ ε / 8) ∧
      (∀ {D Q X A1 : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) →
        1 - ε / 8 ≤ ∑ tt : Fin r → H,
          productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ *
              ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)))) ∧
      (∀ {X : Finset H} {F : H → ℂ},
        X.Nonempty → ∀ (r : ℕ) (x : H),
        (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) =
          convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x)) ∧
      (∀ {X D Q A1 : Finset H} {r : ℕ},
        X.Nonempty →
        ((∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) : ℝ) : ℂ) =
          ((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
            convExp (iterConv (densityOfSubset X) r)
              (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x)) ∧
      (∀ {ε d c ν a : ℝ} {Γ Δ : Finset (AddChar H ℂ)} {ρ'' : ℝ}
          {X A1 A2 : Finset H} {r : ℕ} {x : H},
        0 ≤ ε → ε ≤ 1 → 0 < a → 1 - ε / 8 ≤ d → 1 + 3 * ε / 4 ≤ c →
        0 ≤ ν → 0 ≤ ρ'' →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        X.Nonempty → A1.Nonempty → A2.Nonempty →
        d * c ≤ (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re →
        ν + 2 * (1 / 2 : ℝ) ^ r ≤ ε * a / 32 →
        (Fintype.card H : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) ≤
          1 / a →
        1 + ε / 2 ≤ ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
            convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              (x + t))).re) ∧
      (∀ {ν : ℝ}, 0 < ν → ∃ r : ℕ, 2 * (1 / 2 : ℝ) ^ r ≤ ν) ∧
      (∀ {ε d c : ℝ} {Bfin X A1 A2 : Finset H} {Γ Δ : Finset (AddChar H ℂ)}
          {ρ'' ν : ℝ} {r : ℕ} {x : H},
        0 ≤ ε → ε ≤ 1 → 1 - ε / 8 ≤ d → 1 + 3 * ε / 4 ≤ c →
        Bfin.Nonempty → A1 ⊆ Bfin → A2 ⊆ Bfin →
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        d * c ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re) ∧
      (∀ {ε c : ℝ} {Bfin X A1 A2 : Finset H} {Γ Δ : Finset (AddChar H ℂ)}
          {ρ'' ν : ℝ} {r : ℕ} {x : H} {D Q : Finset H},
        0 ≤ ε → ε ≤ 1 → 1 + 3 * ε / 4 ≤ c →
        Bfin.Nonempty → A1 ⊆ Bfin → A2 ⊆ Bfin →
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) →
        (1 - ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
            convExp (iterConv (densityOfSubset X) r)
              (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re) * c ≤
          ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
            (convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              x).re →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re) ∧
      (∀ {m : ℕ} {D Q B1 Bsharp A1 : Finset H} {ε : ℝ} {r : ℕ}
          {b : Fin m → H} {s0 : H} {T : Finset H} {tt : Fin r → H},
        B1.Nonempty → A1 ⊆ B1 → (Bsharp.card : ℝ) ≤ 2 * (B1.card : ℝ) →
        0 ≤ ε → 1 ≤ r → s0 ∈ T → A1.Nonempty → Bsharp.Nonempty →
        (∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m (1 / (100 * (r : ℝ))) D Q
            (fun j => b j - s) x) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊) →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ T.image (· - s0)) →
          ∀ j ≤ r, A1.image
            (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
              Bsharp) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16 →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) ∧
      (∀ {A1 A2 Q : Finset H},
        A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF (A2.image Neg.neg) Q x =
          ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0)) ∧
      (∀ {A1 Bsharp : Finset H} {Γ0 : Finset (AddChar H ℂ)} {ρ0 : ℝ} {r : ℕ}
          {t : ℕ → H},
        0 ≤ ρ0 → (∀ j < r, t j ∈ bohrSet Γ0 ρ0) →
        (∀ a ∈ A1, ∀ u ∈ bohrSet Γ0 ((2 * (r : ℝ)) * ρ0), a + u ∈ Bsharp) →
        ∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ2 lam : ℝ} {D : Finset H},
        0 ≤ ρ2 → IsRegularBohr Γ ρ2 → 0 < lam →
        lam ≤ 1 / (100 * (Γ.card : ℝ)) → D ⊆ bohrSet Γ ρ2 →
        (((D ×ˢ bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ2).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2' θ : ℝ} {a u : H},
        a ∈ bohrSet Γ ρ1 → u ∈ bohrSet Γ ρ2' →
        ρ1 + ρ2' ≤ (1 + θ) * ρ1 → a + u ∈ bohrSet Γ ((1 + θ) * ρ1)) ∧
      (∀ {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ},
        0 < ρ1 → 0 ≤ θ → 0 ≤ lam → ρ2 ≤ θ * ρ1 →
        lam ≤ c2 / ((r : ℝ) * d) → 0 < (r : ℝ) → 0 < d → 2 * c2 ≤ d →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1) ∧
      (∀ {Bfin A1 A2 : Finset H} {ε : ℝ} {x : H},
        0 < (Bfin.card : ℝ) / (Fintype.card H : ℝ) →
        x ∈ goodSet Bfin A1 A2 ε →
        1 + 3 * ε / 4 ≤
          (((Bfin.card : ℝ) / (Fintype.card H : ℝ))⁻¹ *
            (convExp (densityOfSubset A1)
              (fun z => densityOfSubset A2 (-z)) x).re)) ∧
      (∀ {f : H → ℂ} {B' : Finset H} {Kbound : ℝ} {w : H → ℝ},
        0 ≤ Kbound →
        (∀ x : H, ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x‖ ≤ Kbound) →
        (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ 1 →
        ‖(∑ x, (w x : ℂ) * (((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t))) -
          (∑ x, (w x : ℂ) * f x)‖ ≤ Kbound) ∧
      (∀ {A1 A2 S : Finset H},
        A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x) =
          ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0)) ∧
      (∀ {F : H → ℂ} {S : Finset H} {μB c0 m : ℝ} {w : H → ℝ},
        0 ≤ μB → 0 ≤ c0 → (∀ y, 0 ≤ (F y).re) →
        (∀ y ∈ S, c0 * μB ≤ (F y).re) → (∀ x, 0 ≤ w x) →
        m ≤ ∑ x, w x * (if x ∈ S then (1 : ℝ) else 0) →
        c0 * μB * m ≤ ∑ x, w x * (F x).re) ∧
      (∀ {X A1 A2 S : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty → A2.Nonempty →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        1 - ε / 8 ≤ ∑ x : H,
          (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
            (∑ y : H, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
            (if x ∈ S then (1 : ℝ) else 0)) ∧
      (∀ {X : Finset H} {F : H → ℂ},
        X.Nonempty → ∀ (r : ℕ) (x : H),
        convExp (iterConv (densityOfSubset X) r) F x =
          ∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x - ∑ j, tt j)) ∧
      (∀ {X : Finset H} {S : Finset H} {μB c0 : ℝ} {F : H → ℂ} {w : H → ℝ}
          {r : ℕ} {m : ℝ},
        X.Nonempty → 0 ≤ μB → 0 ≤ c0 → (∀ y, 0 ≤ (F y).re) →
        (∀ y ∈ S, c0 * μB ≤ (F y).re) → (∀ x, 0 ≤ w x) →
        m ≤ ∑ y, (∑ tt : Fin r → H,
            productWeight (fun _ : Fin r => probDensity X) tt * w (y + ∑ j, tt j)) *
          (if y ∈ S then (1 : ℝ) else 0) →
        c0 * μB * m ≤
          ∑ x, w x * (convExp (iterConv (densityOfSubset X) r) F x).re) ∧
      (∀ {A1 A2 : Finset H} (y : H),
        0 ≤ (convExp (densityOfSubset A1)
          (fun z => densityOfSubset A2 (-z)) y).re) ∧
      (∀ {X A1 A2 S Bfin : Finset H} {r : ℕ} {ε : ℝ},
        X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ε →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) * (1 - ε / 8) ≤
          ∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) *
            (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re)) ∧
      (∀ {X : Finset H} {F : H → ℂ} (hX : X.Nonempty) (r : ℕ) (x : H),
        (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) =
          convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x)) ∧
      (∀ {X : Finset H} {F : H → ℂ} {ν : ℝ} {B' : Finset H}
          {Spec : Finset (AddChar H ℂ)} {r : ℕ} {x : H},
        X.Nonempty → 0 ≤ ν → B'.Nonempty → (∀ t ∈ B', -t ∈ B') →
        (∀ γ, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1) →
        (∀ γ ∈ Spec, ∀ t ∈ B', ‖γ t - 1‖ ≤ ν) →
        (∀ γ ∉ Spec, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1 / 2) →
        (∀ z, F z = (((F z).re : ℝ) : ℂ)) →
        ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B',
            (∑ tt : Fin r → H,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                F (x + t + ∑ j, tt j))) -
          (∑ tt : Fin r → H,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j))‖ ≤
          (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖)) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z =
          (((convExp (densityOfSubset A1)
            (fun w => densityOfSubset A2 (-w)) z).re : ℝ) : ℂ)) ∧
      (∀ {X A1 A2 S : Finset H} {μB : ℝ} {r : ℕ} {ε : ℝ},
        0 ≤ μB → X.Nonempty → A1.Nonempty → A2.Nonempty → 0 ≤ ε →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) * μB ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        (1 + 3 * ε / 4) * μB * (1 - ε / 8) ≤
          ∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) *
            (∑ tt : Fin r → H, productWeight (fun _ : Fin r => probDensity X) tt *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re)) ∧
      (∀ {ε : ℝ} {Bfin X A1 A2 S : Finset H}
          {Γ Δ : Finset (AddChar H ℂ)} {ρ'' ν : ℝ} {r : ℕ},
        0 ≤ ε → ε ≤ 1 → Bfin.Nonempty → X.Nonempty → A1.Nonempty →
        A2.Nonempty → 0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / (Bfin.card : ℝ)) *
            ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        (∀ tt : Fin r → H, (∀ j, tt j ∈ X) →
          ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) →
        (∀ y ∈ S, (1 + 3 * ε / 4) *
            (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹ ≤
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) →
        1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card H : ℝ)) *
          (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                    (x + t + ∑ j, tt j))))).re) ∧
      (∀ {A1 A2 : Finset H} {c : ℝ} {x : H}, x ∈ highSet A1 A2 c →
        c ≤ (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {w : ℝ} {T : Finset H} {s0 y : H},
        T ⊆ bohrSet Γ w → s0 ∈ T → y ∈ T.image (· - s0) →
        y ∈ bohrSet Γ (2 * w)) ∧
      (∀ {A1 A2 Q : Finset H} {ε : ℝ}, A1.Nonempty → A2.Nonempty →
        ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) ≤ ε / 16 →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) Q x ≤ ε / 16) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ : ℝ} {A1 T : Finset H}
          {s0 : H} {r : ℕ} {tt : Fin r → H},
        0 ≤ ρ2 → 0 ≤ lam → A1 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) → s0 ∈ T →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ∀ j ≤ r, A1.image
            (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
          bohrSet Γ ((1 + θ) * ρ1)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T S : Finset H} {s0 : H} {b : Fin m → H} {tt : Fin r → H},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → A1.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 → T ⊆ bohrSet Γ (lam * ρ2) → s0 ∈ T →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        0 ≤ ε → 1 ≤ r →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg) (Finset.univ \ S)
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) →
        (∀ j, tt j ∈ T.image (· - s0)) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 S : Finset H},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → A1.Nonempty → A2.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        0 < ε → 1 ≤ r → 1 ≤ m →
        2 * (120 * (⌈Real.log
            (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
            ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) →
        ∃ (b : Fin m → H) (s0 : H) (T : Finset H), s0 ∈ T ∧
          T ⊆ bohrSet Γ (lam * ρ2) ∧
          (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
            ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
              (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
          ∀ tt : Fin r → H, (∀ j, tt j ∈ T.image (· - s0)) →
            ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
              samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
                ε / 8) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T : Finset H} {s0 : H} {b : Fin m → H}
          {Γ₁ Δ : Finset (AddChar H ℂ)} {ρ'' ν : ℝ},
        0 ≤ ρ1 → 0 ≤ θ → 0 ≤ ρ2 → 0 ≤ lam → 0 ≤ ε → ε ≤ 1 → 1 ≤ r →
        A1.Nonempty → A2.Nonempty → s0 ∈ T → A1 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹))
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        0 ≤ ρ'' →
        ν = ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
              (densityOfSubset (T.image (· - s0))) γ‖),
          ∀ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) →
        2 * (1 / 2 : ℝ) ^ r ≤ ν →
        1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
          (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (Γ₁ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                    (x + t + ∑ j, tt j))))).re) ∧
      (∀ {p : ℕ} {u ζ : ℝ}, 1 ≤ p → 0 < u → 0 < ζ →
        ∃ m : ℕ, 1 ≤ m ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p) ∧
      (∀ {p : ℕ} {ε : ℝ} {r : ℕ}, 1 ≤ p → 0 < ε → (0 : ℝ) < (r : ℝ) →
        ∃ m : ℕ, 1 ≤ m ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
            (ε / (1000 * (r : ℝ))) ^ p) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ},
        0 < ρ1 → IsRegularBohr Γ ρ1 → 0 < θ →
        θ ≤ 1 / (100 * (Γ.card : ℝ)) → 0 ≤ lam → ρ2 ≤ θ * ρ1 →
        lam ≤ c2 / ((r : ℝ) * d) → (0 : ℝ) < (r : ℝ) → 0 < d → 2 * c2 ≤ d →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 ∧
          ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
            2 * ((bohrSet Γ ρ1).card : ℝ)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {w : ℝ} {T : Finset H} {s0 : H},
        T ⊆ bohrSet Γ w → s0 ∈ T →
        T.image (· - s0) ⊆ bohrSet Γ (2 * w)) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ' ν : ℝ} {X : Finset H},
        0 < ρ' → ρ' ≤ 2 → IsRegularBohr Γ ρ' → 0 < (Γ.card : ℝ) →
        X ⊆ bohrSet Γ ρ' → X.Nonempty → 0 < ν → ν ≤ 1 →
        ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ),
          (∀ γ ∈ Finset.univ.filter
              (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
            ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) ∧
          0 < ρ'' ∧ ρ'' ≤ ρ' ∧
          ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
          (Δ.card : ℝ) * (1 / 2 : ℝ) ^ 2 ≤
            2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2 ∧
          ((ρ' * ν * (1 / 2 : ℝ) ^ 2) /
            (1000000 * (Γ.card : ℝ) ^ 2 *
              (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
                2 * Real.log 2)))) ≤ ρ'') ∧
      (∀ {A1 A2 S : Finset H} {ε : ℝ}, A1.Nonempty → A2.Nonempty →
        1 - ε / 16 ≤ ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (∑ x : H, ∑ y : H, probDensity A2 y * probDensity A1 (x + y)) = 1) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        (convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z).re =
          (Fintype.card H : ℝ) *
            ∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ∧
      (∀ {p : H → ℝ} {θ e1 e2 : ℝ},
        (∀ z, 0 ≤ p z) → ∑ z, p z = 1 → 0 ≤ θ → θ ≤ 1 → 0 ≤ e1 →
        ∑ z, p z ^ 2 = e1 → ∑ z, p z ^ 3 ≤ e2 → 0 < e2 →
        (1 - θ) ^ 2 * e1 ^ 2 / e2 ≤
          ∑ z ∈ Finset.univ.filter (fun z => θ * e1 ≤ p z), p z) ∧
      (∀ {A1 A2 S : Finset H},
        ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) =
          ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) *
            (if z ∈ S then (1 : ℝ) else 0)) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε θ e1 e2 : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty →
        0 ≤ θ → θ ≤ 1 → 0 ≤ e1 → 0 < e2 →
        ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2 = e1 →
        ∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3 ≤ e2 →
        θ * e1 = (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2 →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹)) x ≤ ε / 16) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 T : Finset H} {s0 : H} {b : Fin m → H},
        0 ≤ ρ1 → 0 ≤ θ → 0 < ρ2 → 0 < lam → 0 ≤ ε → ε ≤ 1 → 0 < ε →
        1 ≤ r → Γ.Nonempty → 4 * lam * ρ2 ≤ 2 →
        A1.Nonempty → A2.Nonempty → s0 ∈ T →
        A1 ⊆ bohrSet Γ ρ1 → A2 ⊆ bohrSet Γ ρ1 →
        T ⊆ bohrSet Γ (lam * ρ2) →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        (∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
          ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
            (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹))
            (fun j => b j - s) x) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
            (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
          (∀ γ ∈ Finset.univ.filter
              (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
                (densityOfSubset (T.image (· - s0))) γ‖),
            ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
              (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
          1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
            (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
              ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                  ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                    convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                      (x + t + ∑ j, tt j))))).re) ∧
      (∀ {A1 A2 : Finset H}, A2.Nonempty → ∀ z : H,
        (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ≤
          ((A1.card : ℝ))⁻¹) ∧
      (∀ {A1 A2 : Finset H}, A2.Nonempty →
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3) ≤
          (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) /
            ((A1.card : ℝ))) ∧
      (∀ {Bcard e1 ε : ℝ}, 0 < Bcard → 0 < e1 → 0 ≤ ε →
        (1 + 3 * ε / 4) / Bcard ≤ e1 →
        ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * e1 = (1 + 3 * ε / 4) / Bcard) ∧
      (∀ {Γ : Finset (AddChar H ℂ)} {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
          {A1 A2 : Finset H},
        0 ≤ ρ1 → 0 ≤ θ → 0 < ρ2 → 0 < lam → 0 ≤ ε → ε ≤ 1 → 0 < ε →
        1 ≤ r → 1 ≤ m → Γ.Nonempty → 4 * lam * ρ2 ≤ 2 →
        A1.Nonempty → A2.Nonempty →
        A1 ⊆ bohrSet Γ ρ1 → A2 ⊆ bohrSet Γ ρ1 →
        ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 →
        ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
          2 * ((bohrSet Γ ρ1).card : ℝ) →
        2 * (120 * (⌈Real.log
            (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
            ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
          (ε / (1000 * (r : ℝ))) ^
            ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ))⁻¹)) x ≤
            ε / 16) →
        2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 →
        ∃ (b : Fin m → H) (s0 : H) (T : Finset H), s0 ∈ T ∧
          T ⊆ bohrSet Γ (lam * ρ2) ∧
          (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
            ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
              (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
          ∃ (Δ : Finset (AddChar H ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
            (∀ γ ∈ Finset.univ.filter
                (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
                  (densityOfSubset (T.image (· - s0))) γ‖),
              ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
                (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                  ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
            1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card H : ℝ) *
              (∑ x : H, (((∑ y : H, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
                ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                  (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → H,
                    ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                      convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                        (x + t + ∑ j, tt j))))).re) ∧
      (∀ {e1 e2 a ε θ : ℝ}, 0 < e1 → 0 < e2 → 0 < a →
        e2 ≤ e1 / a → 1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * a →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∀ θ : ℝ,
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
            ((A1.card : ℝ))) →
        (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3)) ∨
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∀ θ : ℝ,
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
            ((A1.card : ℝ))) →
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg)
            (Finset.univ \ highSet A1 A2
              ((1 + 3 * ε / 4) *
                (((Bfin.card : ℝ) / (Fintype.card H : ℝ)))⁻¹)) x ≤ ε / 16) ∨
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        (1 : ℝ) ≤ ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ) *
          (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2)) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
          (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
        (Bfin.card : ℝ) / (1 + 3 * ε / 4) <
          ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ)) ∧
      (∀ {Bcard Acard e1 ε θ : ℝ}, 0 < Bcard → 0 < Acard → 0 < e1 → 0 ≤ ε →
        θ * e1 = (1 + 3 * ε / 4) / Bcard →
        1 - ε / 16 ≤ (e1 - (1 + 3 * ε / 4) / Bcard) ^ 2 * Acard / e1 →
        1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * Acard) ∧
      (∀ {A1 A2 B1 : Finset H} {ε : ℝ},
        B1.Nonempty → A1 ⊆ B1 → A2 ⊆ B1 → A1.Nonempty → A2.Nonempty →
        0 < ε → ε ≤ 1 →
        ∃ ν : ℝ, ν = ε * Real.sqrt
            (((A1.card : ℝ) / (B1.card : ℝ)) *
              ((A2.card : ℝ) / (B1.card : ℝ))) / 64 ∧
          0 < ν ∧ ν ≤ 1 ∧ ∃ r : ℕ, 1 ≤ r ∧ 2 * (1 / 2 : ℝ) ^ r ≤ ν) ∧
      (∀ {A1 A2 Bfin : Finset H} {ε : ℝ},
        A1.Nonempty → A2.Nonempty → Bfin.Nonempty → 0 ≤ ε →
        ((∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
            (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∨
        (((1 + 3 * ε / 4) / (Bfin.card : ℝ) ≤
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2)) ∧
          (((∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) -
              (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ^ 2 * (A1.card : ℝ) /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
            1 - ε / 16)) ∨
        (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
          θ * (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
            (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
          1 - ε / 16 ≤ (1 - θ) ^ 2 *
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
            (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 3))) ∧
      (∀ {A1 A2 : Finset H}, A1.Nonempty → A2.Nonempty →
        1 / (∑ z : H, (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ≤
          ((Finset.univ.filter
            (fun z => 0 < ∑ y : H, probDensity A2 y * probDensity A1 (z + y))).card : ℝ)) ∧
      (∀ {A1 A2 : Finset H} (z : H),
        (∑ y : H, probDensity A2 y * probDensity A1 (z + y)) ≤
          Real.sqrt (∑ x : H, (∑ y : H, probDensity A2 y * probDensity A1 (x + y)) ^ 2)) ∧
      (∀ (T : Finset H) (s0 : H), (T.image (· - s0)).card = T.card) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        2 * (B0.card : ℝ) / (T.card : ℝ) ≤ 4 / q ^ m) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q → q ≤ 1 →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤
          (m : ℝ) * Real.log (2 / q) + Real.log 4) ∧
      (∀ {T B0 : Finset H} {m : ℕ} {q : ℝ} {s0 : H},
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) → 0 < q → q ≤ 1 →
        (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ) →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound = (m : ℝ) * Real.log (2 / q) + Real.log 4) ∧
      (∀ {C x : ℝ} (k : ℕ),
        oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) ↔
          C * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ x / 2) ∧
      (∀ {C C' x M : ℝ}, C ≤ C' → HasOneThirteenthTransfer C x M →
        HasOneThirteenthTransfer C' x M) ∧
      (∀ {c x M C : ℝ}, 0 < c → 0 < x → 2 ≤ Real.log x →
        2 ≤ oneThirteenthScale x → 0 ≤ C → C ≤ 1 / 1024 →
        HasOneThirteenthTransferScaled c C x M →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {x M C : ℝ}, 0 < x → 2 ≤ Real.log x → 2 ≤ oneThirteenthScale x →
        0 ≤ C → C ≤ 1 / 1024 →
        HasOneThirteenthTransferAt C x M (Nat.floor (oneThirteenthScale x)) →
        (1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {x M : ℝ}, 0 < x → 0 < Real.log x →
        ¬ HasOneThirteenthTransfer 0 x M) ∧
      (∀ {c x M C : ℝ}, 0 < c → 0 < x → 2 ≤ Real.log x →
        2 ≤ oneThirteenthScale x → 0 ≤ C → C ≤ 1 / 1024 →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x)) ≤ M →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) ∧
      (∀ {D B0 : Finset H}, D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (D.card : ℝ) /
            (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ∧
          (D.card : ℝ) /
            (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤ 1) ∧
      (∀ {D B0 T : Finset H} {m : ℕ} {s0 : H},
        D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) →
        (1 / 2 : ℝ) *
            ((D.card : ℝ) /
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound = (m : ℝ) * Real.log (2 *
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) /
              (D.card : ℝ)) +
            Real.log 4) ∧
      (∀ {α : Type*} [LinearOrder α] {V : Finset α} {R : α → α → Prop}
          [DecidableRel R] {k : ℕ},
        (∀ a b, R a b ↔ R b a) → 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ R a b) →
        (V.card : ℝ) ^ 2 / (3 * k) ≤
          (((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)).card : ℝ)) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        (V.card : ℝ) ^ 2 / (3 * k) ≤
          (((V ×ˢ V).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ)) ∧
      (∀ {p : ℕ} {ε : ℝ} {r : ℕ}, 1 ≤ p → 0 < ε → (0 : ℝ) < (r : ℝ) →
        ∃ m : ℕ, 1 ≤ m ∧
          (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
          2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
            (ε / (1000 * (r : ℝ))) ^ p) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
          {K : ℚ≥0}, A.Nonempty →
        ((A - B).card : ℚ≥0) ≤ K * (A.card : ℚ≥0) →
        (((2 • B - 2 • B).card : ℚ≥0)) ≤ K ^ 4 * (A.card : ℚ≥0)) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ y ∈ intConflictSums V Y,
          (V.card : ℝ) / (6 * (k : ℝ)) ≤ (intRepCount V Y y : ℝ)) ∧
      (∀ {X Y Y0 : Finset ℤ} {d : ℕ}, Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        Y0.card ≤ d + (Y0 ∩ X).card ∧
          ∀ a ∈ Y0 ∩ X, ∀ b ∈ Y0 ∩ X, a + b ∉ Y) ∧
      (∀ {D B0 B2 T : Finset H} {m : ℕ} {s0 : H} {α1 α2 ε : ℝ} {r : ℕ},
        D.Nonempty → B0.Nonempty → (0 : H) ∈ B0 →
        0 < (T.card : ℝ) → 0 < (B0.card : ℝ) →
        (1 / 2 : ℝ) *
            ((D.card : ℝ) /
              (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
            (T.card : ℝ) / (B0.card : ℝ) →
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤
            2 * (B2.card : ℝ) →
        0 < α2 → α2 ≤ 1 → α2 * (B2.card : ℝ) ≤ (D.card : ℝ) →
        0 < α1 → α1 ≤ 1 →
        (m : ℝ) ≤ 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2 →
        0 < ε →
        ∃ bound : ℝ,
          Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
          (T.image (· - s0)).card = T.card ∧
          bound ≤ (24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε + 2) *
              Real.log (4 / α2) + Real.log 4) ∧
      (∀ {V Y : Finset ℤ} {k : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ y ∈ Y, ∃ A' ⊆ V, ∃ B' ⊆ V,
          A' = sub7RepFirst V y ∧ B' = sub7RepSecond V y
          ∧ (V.card : ℝ) / (6 * (k : ℝ)) ≤ (A'.card : ℝ)
          ∧ (V.card : ℝ) / (6 * (k : ℝ)) ≤ (B'.card : ℝ)
          ∧ A'.card = intRepCount V Y y ∧ B'.card = intRepCount V Y y
          ∧ (∀ a ∈ A', a ∈ V ∧ y - a ∈ V ∧ a < y - a ∧ a ≠ y - a
              ∧ (a, y - a) ∈ intConflictPairs V Y)
          ∧ (∀ b ∈ B', b ∈ V ∧ y - b ∈ V ∧ y - b < b ∧ y - b ≠ b
              ∧ (y - b, b) ∈ intConflictPairs V Y)
          ∧ (∀ a ∈ A', ∀ b ∈ B', a + b = y ↔ b = y - a)) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → 0 < Fintype.card α →
        ∃ U' : Finset α,
          (((∑ v : α, (sub7Neigh R v).card : ℝ) / (Fintype.card α : ℝ)) ^ 2
              / (Fintype.card α : ℝ) - (β : ℝ) ^ 2) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        2 * (V.card : ℝ) ^ 3 / (9 * (k : ℝ) ^ 2) ≤
          ∑ y ∈ ordConflictSums V Y, ((ordRepCount V Y y : ℝ)) ^ 2) ∧
      (∀ {X Y Y0 : Finset ℤ} {d k C2 : ℕ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card →
        (((Y0 ∩ X).card : ℝ) ^ 2 / (2 * (3 * (k : ℝ) / 2)))
            ≤ ((intConflictPairs (Y0 ∩ X) Y).card : ℝ)
          ∧ (intConflictSums (Y0 ∩ X) Y).card ≤ C2 * (Y0 ∩ X).card
          ∧ (∀ a ∈ Y0 ∩ X, ∀ b ∈ Y0 ∩ X, a + b ∉ Y)) ∧
      (∀ {V Y : Finset ℤ} {k : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ((sub8Pairs V Y).card : ℝ) / 2
            ≤ ∑ y ∈ sub8Popular V Y, (sub8RepCount V Y y : ℝ)
          ∧ (V.card : ℝ) / (8 * (3 * (k : ℝ) / 2))
            ≤ ((sub8Adeg V Y).card : ℝ)
          ∧ ((sub8Popular V Y).card : ℝ) ≤ 2 * (V.card : ℝ)
          ∧ ∃ b₀ ∈ V, ∃ Acomm ⊆ sub8Adeg V Y,
              ((sub8Adeg V Y).card : ℝ) / (8 * (3 * (k : ℝ) / 2))
                ≤ ((Acomm.card) : ℝ)
              ∧ (V.card : ℝ) / (64 * (3 * (k : ℝ) / 2) ^ 2)
                ≤ ((Acomm.card) : ℝ)
              ∧ (∀ a ∈ Acomm, a + b₀ ∈ sub8Popular V Y)
              ∧ Acomm - Acomm
                ⊆ sub8Popular V Y - sub8Popular V Y
              ∧ (((Acomm - Acomm).card) : ℝ)
                ≤ (2 * (V.card : ℝ)) ^ 2) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] {A : Set α}
          {B : Set β} {f : α → β} {a b c : α},
        IsAddFreimanIso 2 A B f → a ∈ A → b ∈ A → c ∈ A →
        f a + f b = f c + f c → a + b = c + c) ∧
      (∀ {k : ℕ}, 0 < k → ∀ {V Y : Finset ℤ}, 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        2 * (V.card : ℝ) ^ 3 / (9 * (k : ℝ) ^ 2)
          ≤ (Finset.addEnergy V V : ℝ)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 9 * k ^ 2 ≤ 2 * V.card →
        ∃ β : ℕ, ∃ U' : Finset ℤ, ∃ Usub : Finset V,
          U' = Usub.image Subtype.val ∧
          U' ⊆ V ∧
          1 ≤ β ∧
          (β : ℝ) ^ 2 ≤ 2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ∧
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ) ∧
          (∀ a ∈ Usub, ∀ b ∈ Usub, β ≤ sub7Codeg (sub10ConflictR Y) a b) ∧
          (∀ u ∈ U', ∀ w ∈ U', β ≤ sub10IntCodeg V Y u w) ∧
          (U' - U' ⊆ Y - Y) ∧
          ((U' - U').card : ℝ) ≤ 4 * (V.card : ℝ) ^ 2 ∧
          (((U' - U').card : ℝ) / (U'.card : ℝ) ≤ 18 * (V.card : ℝ) * (k : ℝ) ^ 2)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G),
        (X - X).card * X.card ≤ (X + X).card * (X + X).card) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] [DecidableEq β]
          {A : Set α} {B : Set β} {f : α → β} {s : Finset α},
        IsAddFreimanIso 2 A B f → (s : Set α) ⊆ A →
        (s.image f).card = s.card) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] {A : Set α}
          {B : Set β} {f : α → β} {a b c : α},
        IsAddFreimanIso 2 A B f → a ∈ A → b ∈ A → c ∈ A →
        (f a + f b = f c + f c ↔ a + b = c + c)) ∧
      (∀ {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R],
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 0 < Fintype.card α →
        ∃ y : Fin t → α,
          ((∑ v : α, ((sub7Neigh R v).card : ℝ) ^ t) / (Fintype.card α : ℝ) ^ t)
            ≤ ((Finset.univ.filter (fun v => ∀ i, R (y i) v)).card : ℝ)) ∧
      (∀ {V Y U' : Finset ℤ}, U' ⊆ V →
        (∑ u ∈ U', ∑ w ∈ U', sub10IntCodeg V Y u w) ≤ Y.card ^ 2 * V.card) ∧
      (∀ {V Y : Finset ℤ} {k τ : ℕ}, 0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 9 * k ^ 2 ≤ 2 * V.card → 0 < τ →
        (∀ U' ⊆ V,
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ) →
          ∀ u ∈ U', ∀ w ∈ U', ∃ v ∈ V,
            u + v ∈ (sub8Sums V Y).filter (fun y => τ ≤ sub8RepCount V Y y) ∧
            w + v ∈ (sub8Sums V Y).filter (fun y => τ ≤ sub8RepCount V Y y)) →
        ∃ U' ⊆ V,
          2 * (V.card : ℝ) / (9 * (k : ℝ) ^ 2) ≤ (U'.card : ℝ)
          ∧ ((U' - U').card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 < Fintype.card α →
        ∃ U' : Finset α,
          ((∑ v : α, ((sub7Neigh R v).card : ℝ) ^ t)
              / (Fintype.card α : ℝ) ^ t
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 < Fintype.card α →
        ∃ U' : Finset α,
          ((((∑ v : α, ((sub7Neigh R v).card : ℝ)) / (Fintype.card α : ℝ)) ^ t
              / (Fintype.card α : ℝ) ^ (t - 1)
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w)) ∧
      (∀ {V Y U' : Finset ℤ} {τ β : ℕ},
        0 < τ → 0 < β → 0 < U'.card →
        (∀ u ∈ U', ∀ w ∈ U',
          β ≤ (V.filter fun v => u + v ∈ sub17Popular V Y τ
            ∧ w + v ∈ sub17Popular V Y τ).card) →
        U' - U' ⊆ sub17Popular V Y τ - sub17Popular V Y τ
          ∧ (β : ℝ) * (U'.card : ℝ) ^ 2
            ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 * (V.card : ℝ)
          ∧ ((U' - U').card : ℝ) ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2
          ∧ ((U' - U').card : ℝ) / (U'.card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2 / (U'.card : ℝ)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t →
        ∃ U' : Finset ℤ, U' ⊆ V ∧
          ((2 * (V.card : ℝ) / (3 * (k : ℝ))) ^ t / (V.card : ℝ) ^ (t - 1)
              - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub10IntCodeg V Y u w) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t → 1 ≤ β →
        ∃ U' ⊆ V, ∃ τ : ℕ,
          0 < τ
          ∧ τ = ⌈((sub8Pairs V Y).card : ℝ) /
              (2 * ((sub8Sums V Y).card : ℝ))⌉₊
          ∧ ((sub8Pairs V Y).card : ℝ) / (τ : ℝ)
              ≤ 2 * ((sub8Sums V Y).card : ℝ)
          ∧ sub8Popular V Y ⊆ sub17Popular V Y τ
          ∧ ((sub8Pairs V Y).card : ℝ) / 2
              ≤ ∑ y ∈ sub17Popular V Y τ, (sub8RepCount V Y y : ℝ)
          ∧ (sub8Sums V Y).card ≤ 2 * V.card
          ∧ ((V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t
              - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ (∀ u ∈ U', ∀ w ∈ U', β ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)
          ∧ (∀ u ∈ U', ∀ w ∈ U', ∃ v ∈ V,
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ)) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Finset G} {K : ℝ},
        ((X - X).card : ℝ) ≤ K * (X.card : ℝ) →
        ((X + X).card : ℝ) ≤ K ^ 2 * (X.card : ℝ)) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop}
          [DecidableRel R] {β : ℕ} {dbar : ℝ},
        (∀ a b : α, R a b ↔ R b a) → ∀ (t : ℕ), 2 ≤ t →
        0 ≤ dbar → 0 < Fintype.card α →
        dbar * (Fintype.card α : ℝ) ≤
          ∑ v : α, ((sub7Neigh R v).card : ℝ) →
        ∃ U' : Finset α,
          (dbar ^ t / (Fintype.card α : ℝ) ^ (t - 1)
            - (β : ℝ) ^ t / (Fintype.card α : ℝ) ^ (t - 2)) ≤ (U'.card : ℝ)
          ∧ ∀ u ∈ U', ∀ w ∈ U', β ≤ sub7Codeg R u w) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t β : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t → 1 ≤ β →
        0 < (V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t
          - (β : ℝ) ^ t / (V.card : ℝ) ^ (t - 2) →
        ∃ U' : Finset ℤ, ∃ τ : ℕ, U' ⊆ V ∧ 0 < τ ∧ 0 < U'.card ∧
          U' - U' ⊆ sub17Popular V Y τ - sub17Popular V Y τ ∧
          (β : ℝ) * (U'.card : ℝ) ^ 2
            ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 * (V.card : ℝ) ∧
          ((U' - U').card : ℝ) ≤ ((sub17Popular V Y τ).card : ℝ) ^ 2 ∧
          ((U' - U').card : ℝ) / (U'.card : ℝ)
            ≤ (((sub8Pairs V Y).card : ℝ) / (τ : ℝ)) ^ 2 / (U'.card : ℝ)) ∧
      (∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
          {R : α → β → Prop} [DecidableRel R] {b0 : ℕ},
        ∀ (t : ℕ), 2 ≤ t → 0 < Fintype.card β → 0 < Fintype.card α →
        ∃ A' : Finset α,
          (((∑ a : α, ((bipDegL R a : ℝ))) ^ t
                / ((Fintype.card α : ℝ) ^ (t - 1) * (Fintype.card β : ℝ) ^ t)
              - (b0 : ℝ) ^ t * (Fintype.card α : ℝ) ^ 2
                / (Fintype.card β : ℝ) ^ t) ≤ (A'.card : ℝ))
          ∧ ∀ a ∈ A', ∀ a' ∈ A', b0 ≤ bipCodeg R a a') ∧
      (∀ {V Y A' : Finset ℤ} {τ : ℕ} {Rq : ℝ},
        0 < A'.card →
        (∀ a ∈ A', ∀ a' ∈ A', ∃ b ∈ V,
          a + b ∈ sub17Popular V Y τ ∧ a' + b ∈ sub17Popular V Y τ) →
        ((sub17Popular V Y τ).card : ℝ) ^ 2 ≤ Rq * (A'.card : ℝ) →
        ((A' - A').card : ℝ) / (A'.card : ℝ) ≤ Rq) ∧
      (∀ {V Y U' : Finset ℤ} {τ : ℕ},
        (∑ u ∈ U', ∑ w ∈ U',
            (V.filter fun v => u + v ∈ sub17Popular V Y τ
              ∧ w + v ∈ sub17Popular V Y τ).card)
          = ∑ v ∈ V, ((U'.filter fun u => u + v ∈ sub17Popular V Y τ).card) ^ 2) ∧
      (∀ {Y X' : Finset ℤ} {D : ℕ},
        (∀ y0 ∈ X', (X'.filter fun y => y + y0 ∈ Y).card ≤ D) →
        ∃ Y0 ⊆ X', (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) ∧
          (X'.card : ℝ) ≤ ((D : ℝ) + 1) * (Y0.card : ℝ) +
            ((X'.filter fun y => y + y ∈ Y).card : ℝ)) ∧
      (∀ {k C2 d : ℕ} {X Y Y0 : Finset ℤ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ a ∈ Y0, ∀ b ∈ Y0, a + b ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card →
        ∃ X' ⊆ Y0 ∩ X,
          ((Y0 ∩ X).card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
            ∧ ((X' + X').card : ℝ)
              ≤ (2 ^ 30 * (C2 : ℝ) ^ 6 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)
            ∧ ∀ a ∈ X', ∀ b ∈ X', a + b ∉ Y) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ} {t₁ β₁ t b1 : ℕ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card → 2 ≤ t₁ → 1 ≤ β₁ → 2 ≤ t →
        0 < (V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t₁
          - (β₁ : ℝ) ^ t₁ / (V.card : ℝ) ^ (t₁ - 2) →
        ∃ τ : ℕ, ∃ U' : Finset ℤ, ∃ U'' : Finset ℤ,
          0 < τ
          ∧ τ = ⌈((sub8Pairs V Y).card : ℝ)
              / (2 * ((sub8Sums V Y).card : ℝ))⌉₊
          ∧ ((sub8Pairs V Y).card : ℝ) / (τ : ℝ)
              ≤ 2 * ((sub8Sums V Y).card : ℝ)
          ∧ sub8Popular V Y ⊆ sub17Popular V Y τ
          ∧ U' ⊆ V
          ∧ ((V.card : ℝ) / ((6 : ℝ) * (k : ℝ)) ^ t₁
              - (β₁ : ℝ) ^ t₁ / (V.card : ℝ) ^ (t₁ - 2)) ≤ (U'.card : ℝ)
          ∧ (∀ u ∈ U', ∀ w ∈ U', β₁ ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)
          ∧ U'' ⊆ U'
          ∧ U'' ⊆ V
          ∧ (((β₁ : ℝ) ^ t * (U'.card : ℝ)
                - (b1 : ℝ) ^ t * (U'.card : ℝ) ^ 2)
              / (V.card : ℝ) ^ t ≤ (U''.card : ℝ))
          ∧ (∀ u ∈ U'', ∀ w ∈ U'', b1 ≤ (V.filter fun v =>
              u + v ∈ sub17Popular V Y τ ∧ w + v ∈ sub17Popular V Y τ).card)) ∧
      (∀ {k : ℕ} {V Y : Finset ℤ},
        0 < k → 3 * k ≤ V.card →
        (∀ K ⊆ V, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * V.card →
        ∃ X' ⊆ V, (V.card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
          ∧ (((X' + X').card) : ℝ)
            ≤ (2 ^ 36 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)) ∧
      (∀ {U A : Finset ℤ} {k c C₁ : ℝ},
        0 < k → 0 < c → 0 < C₁ → c ≤ k → 1 ≤ C₁ * k ^ 13 →
        0 < U.card → (0 : ℤ) ∉ U → A ⊆ U →
        (c / k) * (U.card : ℝ) ≤ (A.card : ℝ) →
        ((A + A).card : ℝ) ≤ (C₁ * k ^ 13) * (A.card : ℝ) →
        ∃ Y0 ⊆ U, c ^ 2 / (400 * C₁ ^ 2) * (U.card : ℝ) / (k ^ 28)
            ≤ (Y0.card : ℝ)
          ∧ ∀ y ∈ Y0, y + y ∉ U) ∧
      (∀ {X Y Y0 : Finset ℤ} {d : ℕ}, Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ y ∈ Y0, y + y ∉ Y) →
        Y0.card ≤ d + (Y0 ∩ X).card ∧
          ∀ y ∈ Y0 ∩ X, y + y ∉ Y) ∧
      (∀ {k C2 d : ℕ} {X Y Y0 : Finset ℤ},
        0 < k → Y0 ⊆ Y → (Y \ X).card ≤ d →
        (∀ y ∈ Y0, y + y ∉ Y) →
        3 * k ≤ (Y0 ∩ X).card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ C2 * (Y0 ∩ X).card → C2 ≤ k ^ 28 →
        ∃ X' ⊆ Y0 ∩ X,
          ((Y0 ∩ X).card : ℝ) / (4 * (3 * (k : ℝ) / 2)) ≤ (X'.card : ℝ)
            ∧ ((X' + X').card : ℝ)
              ≤ (2 ^ 17 * 3 ^ 13 * (k : ℝ) ^ 181) * (X'.card : ℝ)
            ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {X' : Finset ℤ} {N : ℕ}, X'.Nonempty → Odd N →
        4 * (2 • X' - 2 • X').card < N →
        ∃ X'' ⊆ X', (X'.card : ℝ) / 2 ≤ (X''.card : ℝ)
          ∧ ∃ f : ℤ → ZMod N, IsAddFreimanIso 2 (↑X'' : Set ℤ)
              (↑(X''.image f) : Set (ZMod N)) f) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X' : Finset G} {M : ℚ≥0},
        X'.Nonempty →
        ((X' + X').card : ℚ≥0) ≤ M * (X'.card : ℚ≥0) →
        (((2 • X' - 2 • X').card : ℚ≥0)) ≤ M ^ 4 * (X'.card : ℚ≥0)) ∧
      (∀ {k : ℕ} {X Y : Finset ℤ} {d C2 : ℕ} {c : ℝ},
        0 < k → 0 < c → c ≤ (k : ℝ) → C2 ≤ k ^ 28 →
        X ⊆ Y → 3 * k ≤ X.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * X.card → (0 : ℤ) ∉ Y → (Y \ X).card ≤ d →
        0 < Y.card →
        (c / (k : ℝ)) * (Y.card : ℝ) ≤ (X.card : ℝ) / (6 * (k : ℝ)) →
        (3 * (k : ℝ))
          ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ) →
        (Y.card : ℝ)
          ≤ (C2 : ℝ) * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ)) →
        ∃ Y0 X', Y0 ⊆ Y ∧ (∀ y ∈ Y0, y + y ∉ Y) ∧ X' ⊆ Y0 ∩ X
          ∧ ((Y0 ∩ X).card : ℝ) / (6 * (k : ℝ)) ≤ (X'.card : ℝ)
          ∧ ((X' + X').card : ℝ)
            ≤ (2 ^ 17 * 3 ^ 13 * (k : ℝ) ^ 181) * (X'.card : ℝ)
          ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {X' Y2 Y : Finset ℤ} {N : ℕ},
        X' ⊆ Y2 → (∀ y ∈ Y2, y + y ∉ Y) → X'.Nonempty → Odd N →
        4 * (2 • X' - 2 • X').card < N →
        ∃ X'' ⊆ X', (X'.card : ℝ) / 2 ≤ (X''.card : ℝ)
          ∧ ∀ f : ℤ → ZMod N,
              IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
              (∃ x1 ∈ X'', ∃ x2 ∈ X'', ∃ z ∈ X'',
                f x1 + f x2 = f z + f z ∧ x1 + x2 ∈ Y) → False) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {X' : Finset G} {M : ℝ},
        X'.Nonempty →
        ((X' + X').card : ℝ) ≤ M * (X'.card : ℝ) →
        (((2 • X' - 2 • X').card : ℝ)) ≤ M ^ 4 * (X'.card : ℝ)) ∧
      (∀ {k : ℕ} {X Y : Finset ℤ} {d C2 : ℕ} {c : ℝ},
        0 < k → 0 < c → c ≤ (k : ℝ) →
        X ⊆ Y → 3 * k ≤ X.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        Y.card ≤ 2 * X.card → (0 : ℤ) ∉ Y → (Y \ X).card ≤ d →
        0 < Y.card →
        (c / (k : ℝ)) * (Y.card : ℝ) ≤ (X.card : ℝ) / (6 * (k : ℝ)) →
        (3 * (k : ℝ))
          ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ) →
        (Y.card : ℝ)
          ≤ (C2 : ℝ) * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * (Y.card : ℝ) / (k : ℝ) ^ 28 - (d : ℝ)) →
        ∃ Y0 X', Y0 ⊆ Y ∧ (∀ y ∈ Y0, y + y ∉ Y) ∧ X' ⊆ Y0 ∩ X
          ∧ ((Y0 ∩ X).card : ℝ) / (6 * (k : ℝ)) ≤ (X'.card : ℝ)
          ∧ ((X' + X').card : ℝ)
            ≤ (2 ^ 30 * (C2 : ℝ) ^ 6 * (3 * (k : ℝ) / 2) ^ 13) * (X'.card : ℝ)
          ∧ ∀ a ∈ X', a + a ∉ Y) ∧
      (∀ {N : ℕ} [NeZero N] {X X'' Y2 Y : Finset ℤ} {f : ℤ → ZMod N}
          {k : ℕ} {δ η : ℝ},
        X'' ⊆ X → X'' ⊆ Y2 →
        (∀ y ∈ Y2, y + y ∉ Y) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        0 ≤ δ → 0 ≤ η →
        δ * (N : ℝ) ≤ ((X''.image f).card : ℝ) →
        (∀ r, 0 < r → r < k →
          ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred (X''.image f)) r,
            (η ^ r / 2) * (N : ℝ) ≤
              (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred (X''.image f) r y a)).card : ℝ))) →
        (k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1) <
          (∏ r ∈ Finset.range k, if r = 0 then δ else η ^ r / 2) *
            (N : ℝ) ^ k → False) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {y : Fin 1 → ZMod N},
        (Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S 1 y a)).card
          = (S ∩ ((S.image fun z => z + z) - {y 0})).card) ∧
      (∀ {k d : ℕ} {Xcard Ycard : ℝ},
        0 < k → 0 < Ycard → 0 < Xcard →
        Ycard ≤ (1 + 1 / (k : ℝ) ^ 29) * Xcard →
        Xcard ≤ Ycard → (d : ℝ) ≤ Ycard - Xcard →
        (3 * (k : ℝ)) + (d : ℝ)
          ≤ (1 / 12 : ℝ) ^ 2
              / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
              * Ycard / (k : ℝ) ^ 28 →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (k : ℝ) →
        ∃ (c : ℝ) (C2 : ℕ), 0 < c ∧ c ≤ (k : ℝ)
          ∧ C2 = ⌈(800 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 28) / c ^ 2⌉₊
          ∧ (c / (k : ℝ)) * Ycard ≤ Xcard / (6 * (k : ℝ))
          ∧ (3 * (k : ℝ))
              ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ)
          ∧ Ycard ≤ (C2 : ℝ)
              * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ))) ∧
      (¬ ∃ C : ℝ, ∀ (A : Finset ℤ) (w : ℤ), w ∈ A →
        (A.card : ℝ) ^ 2 ≤ C * (Nw A w : ℝ) * ((A + A).card : ℝ)) ∧
      (∀ {X' : Finset ℤ}, X'.Nonempty →
        ∃ (N : ℕ) (X'' : Finset ℤ) (f : ℤ → ZMod N),
          Odd N ∧ 4 * (2 • X' - 2 • X').card < N ∧
          N ≤ 8 * (2 • X' - 2 • X').card + 1 ∧
          X'' ⊆ X' ∧ (X'.card : ℝ) / 2 ≤ (X''.card : ℝ) ∧
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ σ : ℕ → ℝ} {k : ℕ},
        (∀ r < k, 0 ≤ σ r) →
        (∀ r < k, ∀ y ∈ goodPrefixes S τ r,
          σ r * (N : ℝ) ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) →
        (k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k, σ r) * (N : ℝ) ^ k →
        ∃ x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k, Function.Injective x
          ∧ (∀ i, x i ∈ S)
          ∧ ∀ i j : Fin k, i < j →
            ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {p : ℕ} [NeZero p] [Fact (Nat.Prime p)] {S : Finset (ZMod p)},
        2 ≤ S.card →
        ∃ u : (ZMod p)ˣ,
          (S.card : ℝ) ^ 3 / (4 * (p : ℝ))
            ≤ ∑ z ∈ S, (sub35Rep S ((u : ZMod p) * z) : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)},
        Odd N →
        (∑ y0 ∈ S, (midpointExt1 S y0 : ℝ))
          = ∑ z ∈ S, (sub35Rep S (z + z) : ℝ)) ∧
      (∀ {k d : ℕ} {Xcard Ycard : ℝ},
        0 < k → 0 < Ycard → 0 < Xcard →
        Ycard ≤ (1 + 1 / (k : ℝ) ^ 29) * Xcard →
        Xcard ≤ Ycard → (d : ℝ) ≤ Ycard - Xcard →
        ((3 * (k : ℝ)) + (d : ℝ))
            * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
            * (k : ℝ) ^ 28 * 144 ≤ Xcard →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        ∃ (c : ℝ) (C2 : ℕ), 0 < c ∧ c ≤ (k : ℝ)
          ∧ C2 = ⌈(800 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 28) / c ^ 2⌉₊
          ∧ (c / (k : ℝ)) * Ycard ≤ Xcard / (6 * (k : ℝ))
          ∧ (3 * (k : ℝ))
              ≤ c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ)
          ∧ Ycard ≤ (C2 : ℝ)
              * (c ^ 2 / (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
                  * Ycard / (k : ℝ) ^ 28 - (d : ℝ))) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ} {r : ℕ} {σ : ℝ},
        τ (r + 1) < (S.card : ℝ) →
        (∀ y ∈ goodPrefixes S τ r,
          2 * (σ * (N : ℝ))
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).card : ℝ))) →
        (∀ y ∈ goodPrefixes S τ r,
          (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).card : ℝ)
              * ((S.card : ℝ) + τ (r + 1)) / 2
            ≤ ∑ a ∈ Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a),
                (midpointExtCount S (r + 1) (Fin.snoc y a) : ℝ))) →
        ∀ y ∈ goodPrefixes S τ r,
          σ * (N : ℝ)
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                  ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) ∧
      (∀ {X' : Finset ℤ} {M : ℝ}, X'.Nonempty → 1 ≤ M →
        ((X' + X').card : ℝ) ≤ M * (X'.card : ℝ) →
        ∃ (N : ℕ) (X'' : Finset ℤ) (f : ℤ → ZMod N),
          Odd N ∧ X'' ⊆ X' ∧ (X'.card : ℝ) / 2 ≤ (X''.card : ℝ) ∧
          IsAddFreimanIso 2 (↑X'' : Set ℤ)
            (↑(X''.image f) : Set (ZMod N)) f ∧
          (1 / (17 * M ^ 4)) * (N : ℝ)
            ≤ ((X''.image f).card : ℝ)) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        Sub39FinalAssembly.ThresholdData k X Y d →
        Sub39FinalAssembly.SeqExtInputFor k → False) ∧
      (∀ {c x M : ℝ},
        (M < c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
            (x / Real.log x)) →
          ∃ X Y : Finset ℤ, ∃ d : ℕ,
            Sub39FinalAssembly.ThresholdData
              (Nat.floor (oneThirteenthScale x)) X Y d) →
        Sub39FinalAssembly.SeqExtInputFor
          (Nat.floor (oneThirteenthScale x)) →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
          (x / Real.log x)) ≤ M) ∧
      (∃ (τ : ℕ → ℝ) (r : ℕ) (y : Fin r → ZMod 7),
        y ∈ goodPrefixes Sub38ExtensionEnergy.sub38CounterS7 τ r
          ∧ (((Sub38ExtensionEnergy.sub38CounterS7
                + Sub38ExtensionEnergy.sub38CounterS7).card : ℝ)
              ≤ 2 * (Sub38ExtensionEnergy.sub38CounterS7.card : ℝ))
          ∧ ¬ (((Sub38ExtensionEnergy.extSet38
                  Sub38ExtensionEnergy.sub38CounterS7 r y).card : ℝ)
              * ((Sub38ExtensionEnergy.sub38CounterS7.card : ℝ)
                  + τ (r + 1)) / 2
            ≤ (Sub38ExtensionEnergy.pairEnergy38
                Sub38ExtensionEnergy.sub38CounterS7 r y : ℝ))) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ} {r : ℕ} {σ : ℝ},
        (∀ y ∈ goodPrefixes S τ r,
          0 < (Sub38ExtensionEnergy.extSet38 S r y).card) →
        (∀ y ∈ goodPrefixes S τ r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * (2 * τ (r + 1))
            ≤ (Sub38ExtensionEnergy.pairEnergy38 S r y : ℝ)) →
        (∀ y ∈ goodPrefixes S τ r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * (2 * (σ * (N : ℝ)))
            ≤ (Sub38ExtensionEnergy.pairEnergy38 S r y : ℝ)) →
        ∀ y ∈ goodPrefixes S τ r,
          σ * (N : ℝ)
            ≤ (((Finset.univ.filter
                (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                  ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) ∧
      (∀ {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
          [DecidableEq α] [DecidableEq β]
          {A : Set α} {B : Set β} {f : α → β} {M : ℝ},
        IsAddFreimanIso 2 A B f →
        ∀ {s : Finset α}, (s : Set α) ⊆ A →
          ((s + s).card : ℝ) ≤ M * (s.card : ℝ) →
          (((s.image f) + (s.image f)).card : ℝ)
            ≤ M * ((s.image f).card : ℝ)) ∧
      (∀ {δ η : ℝ} {k : ℕ}, 1 ≤ k →
        (∏ r ∈ Finset.range k, (if r = 0 then δ else η ^ r / 2))
          = δ * η ^ (∑ r ∈ Finset.range k, r) / 2 ^ (k - 1)) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        Sub39FinalAssembly.ThresholdData k X Y d →
        Sub41GoodPrefixBridge.GoodPrefInputFor k → False) ∧
      (∀ {k : ℕ},
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k →
        Sub41GoodPrefixBridge.GoodPrefInputFor k) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k : ℕ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        ∀ t : ℕ,
          (∃ S : Finset ℤ, S.card = k * t ∧
              Sub42PrefixBridge.SumFreeWrt S A ∧ S ⊆ Z t) ∨
          (∃ i S, 0 < i ∧ i ≤ t ∧ S ⊆ Z (i - 1) ∧
              Sub42PrefixBridge.SumFreeWrt S A ∧
              ¬ Sub42PrefixBridge.StageBlockExists Z k i S)) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t M D : ℕ} {T : ℝ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (∀ S : Finset ℤ, S ⊆ A → Sub42PrefixBridge.SumFreeWrt S A →
          S.card ≤ M) →
        T < ((k * t : ℕ) : ℝ) →
        ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) →
        (M : ℝ) < T →
        Sub42PrefixBridge.StageFailureNearAmbientData A Z k D) ∧
      (∀ {k d : ℕ} {X Y : Finset ℤ},
        0 < k → X ⊆ Y → (0 : ℤ) ∉ Y → 3 * k ≤ X.card → 0 < Y.card →
        (∀ K ⊆ X, K.card = k →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) →
        (Y.card : ℝ) ≤ (1 + 1 / (k : ℝ) ^ 29) * (X.card : ℝ) →
        (Y \ X).card ≤ d →
        (d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (X.card : ℝ) →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {c x M : ℝ},
        (M < c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
            (x / Real.log x)) →
          ∃ X Y : Finset ℤ, ∃ d : ℕ,
            Sub39FinalAssembly.ThresholdData
              (Nat.floor (oneThirteenthScale x)) X Y d) →
        Sub41GoodPrefixBridge.GoodPrefInputFor
          (Nat.floor (oneThirteenthScale x)) →
        c * ((Nat.floor (oneThirteenthScale x) : ℝ) *
          (x / Real.log x)) ≤ M) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k D : ℕ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (D : ℝ) →
        Sub42PrefixBridge.StageFailureNearAmbientData A Z k D →
        ∃ i S X Y d, X = Sub42PrefixBridge.stageCandidate Z i S ∧
          Y = Z i ∧ Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {k : ℕ} {C M : ℝ} {a : ℕ},
        0 < C * M ^ a →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          Odd N ∧ 0 < (X''.image f).card ∧
          ∃ A τ₁ : ℝ, 0 < τ₁
            ∧ A ≤ ∑ y₀ ∈ X''.image f, (midpointExt1 (X''.image f) y₀ : ℝ)
            ∧ τ₁ = A / (2 * ((X''.image f).card : ℝ))
            ∧ Sub44Propagation.MidAvg44 (X''.image f) τ₁ C M a
            ∧ ((k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
              < (∏ r ∈ Finset.range k,
                  Sub44Propagation.sigma44 τ₁ (C * M ^ a) N r) * (N : ℝ) ^ k)) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {k : ℕ} {N M δ : ℝ} {sig : ℕ → ℝ},
        2 ≤ k → 1 ≤ M → M ≤ (k : ℝ) ^ 181 →
        1 / (17 * M ^ 4) ≤ δ →
        (∀ r : ℕ, r < k → δ / (2 * (2 * M ^ 2) ^ r) ≤ sig r) →
        oneThirteenthThreshold (1 / 1024) k ≤ N →
        (k : ℝ) ^ 2 * N ^ (k - 1)
          < (∏ r ∈ Finset.range k, sig r) * N ^ k) ∧
      (∀ (A : Finset ℤ) (D Q : ℕ), 1 ≤ Q →
        ∃ Z : ℕ → Finset ℤ,
          Sub42PrefixBridge.PrefixFamily A Z ∧
          (∀ i, (Z i).card = min A.card (2 * D * Q ^ i)) ∧
          ∀ i, 2 * D * Q ^ i ≤ A.card → (Z i).card = 2 * D * Q ^ i) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t D : ℕ} {T Mr : ℝ},
        (∀ a ∈ A, 0 < a) → Sub42PrefixBridge.PrefixFamily A Z →
        (∀ S : Finset ℤ, S ⊆ A → Sub42PrefixBridge.SumFreeWrt S A →
          (S.card : ℝ) ≤ Mr) →
        T < ((k * t : ℕ) : ℝ) →
        ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) →
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ (k : ℝ) →
        oneThirteenthThreshold (1 / 1024) k ≤ (D : ℝ) →
        Mr < T →
        ∃ X Y : Finset ℤ, ∃ d : ℕ,
          Sub39FinalAssembly.ThresholdData k X Y d) ∧
      (∀ {k : ℕ} {Nnat : ℕ} {M δ τ₁ : ℝ},
        2 ≤ k → 1 ≤ M → M ≤ (k : ℝ) ^ 181 →
        1 / (17 * M ^ 4) ≤ δ →
        δ * (Nnat : ℝ) / (2 * M ^ 2) ≤ τ₁ →
        oneThirteenthThreshold (1 / 1024) k ≤ (Nnat : ℝ) →
        (k : ℝ) ^ 2 * (Nnat : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k,
              Sub44Propagation.sigma44 τ₁ (M ^ 2) Nnat r)
            * (Nnat : ℝ) ^ k) ∧
      (∀ {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t D : ℕ},
        1 ≤ k →
        (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i) →
        (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card
            ≤ 2 * (Z (i - 1)).card) →
        (∀ i, 0 < i → i ≤ t →
          4 * ((Z (i - 1)).card : ℝ) * (k : ℝ) ^ 29 ≤ ((Z i).card : ℝ)) →
        (∀ i, 0 < i → i ≤ t → 2 * D ≤ (Z i).card) →
        (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((Z i).card : ℝ) ≤
              (1 + 1 / (k : ℝ) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) ∧
      (∀ {Xp : Finset ℤ}, Xp.Nonempty → ∀ {D : ℝ}, 1 ≤ D →
        ((Xp + Xp).card : ℝ) ≤ D * (Xp.card : ℝ) →
        ∀ {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N},
          Odd N → N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
          X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          Odd N ∧ 0 < (X''.image f).card ∧ (X''.image f).Nonempty
            ∧ (X''.image f).card = X''.card ∧ 0 < X''.card
            ∧ (((X''.image f) + (X''.image f)).card : ℝ)
                ≤ (2 * D) * ((X''.image f).card : ℝ)
            ∧ (1 / (17 * D ^ 4)) * (N : ℝ)
                ≤ ((X''.image f).card : ℝ)
            ∧ ∃ A τ₁ : ℝ,
                A = Sub51EmbeddingPackage.midRepSum51 (X''.image f)
                ∧ τ₁ = A / (2 * (((X''.image f).card : ℝ)))
                ∧ 0 < τ₁
                ∧ (((X''.image f).card : ℝ) ≤ A)
                ∧ A ≤ ∑ y₀ ∈ X''.image f,
                    (midpointExt1 (X''.image f) y₀ : ℝ)
                ∧ A = ∑ y₀ ∈ X''.image f,
                    (midpointExt1 (X''.image f) y₀ : ℝ)) ∧
      (∀ {D Q n : ℕ}, 1 ≤ D → 2 ≤ Q → 2 * D ≤ n →
        ∃ t : ℕ, 2 * D * Q ^ t ≤ n ∧ n < 2 * D * Q ^ (t + 1)
          ∧ Real.log ((n : ℝ) / (2 * (D : ℝ))) / Real.log (Q : ℝ) - 1
              < (t : ℝ)
          ∧ (Real.log (n : ℝ) - Real.log (2 * (D : ℝ)))
                / Real.log (Q : ℝ) - 1 ≤ (t : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N], Odd N → ∀ (S : Finset (ZMod N)) (U : ℝ),
        0 ≤ U →
        (∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
          ‖fourierCoeff (Sub40Midpoint.ind40 S) ψ‖ ≤ U) →
        (S.card : ℝ) ^ 3 / (N : ℝ) - U * (N : ℝ) * (S.card : ℝ)
          ≤ (Sub40Midpoint.P40 S : ℝ)) ∧
      (∀ {B t : ℕ}, 0 < B →
        ∃ S : Finset (ZMod (2 * (2 * B) ^ t + 1)),
          B ^ t ≤ (t * (B - 1) ^ 2 + 1) * S.card
            ∧ (S + S).card ≤ (2 * B - 1) ^ t
            ∧ Sub40Midpoint.P40 S = S.card) ∧
      (∀ (A : Finset ℤ), ∃ A' : Finset ℤ, (∀ a ∈ A', 0 < a)
        ∧ (((A.card : ℝ) - 1) / 2 ≤ (A'.card : ℝ))
        ∧ (∀ S : Finset ℤ, S ⊆ A' → Sub42PrefixBridge.SumFreeWrt S A' →
            ∃ S' : Finset ℤ, S' ⊆ A ∧ S'.card = S.card
              ∧ Sub42PrefixBridge.SumFreeWrt S' A)) ∧
      (∃ X0 : ℝ, ∀ x ≥ X0,
        (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ (Nat.floor (oneThirteenthScale x) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      (∀ {C : ℝ}, 0 < C → ∀ a : ℕ, ∃ m : ℕ,
        ((Sub58MidAvgCounterexample.Tset m).card : ℝ) ^ 2
            / (C * (3 : ℝ) ^ a)
          > (Sub58MidAvgCounterexample.midpointCount
              (Sub58MidAvgCounterexample.Tset m) : ℝ)) ∧
      (∀ {D Q n t k : ℕ} {x c : ℝ},
        1 ≤ D → 2 ≤ Q → 0 < n → n < 2 * D * Q ^ (t + 1) →
        Real.log (n : ℝ) = x → 1 ≤ k →
        2 ≤ Real.log x → Real.log (Q : ℝ) ≤ 100 * Real.log x →
        Real.log (2 * (D : ℝ)) ≤ x / 2 + 2 →
        400 * Real.log x + 8 < x →
        0 < c → c ≤ 1 / 400 →
        c * ((k : ℝ) * (x / Real.log x)) < ((k * t : ℕ) : ℝ)) ∧
      (∀ {k : ℕ} {x : ℝ}, 1 ≤ k → 2 ≤ Real.log x → (k : ℝ) ≤ x →
        oneThirteenthThreshold (1 / 1024) k ≤ Real.sqrt (Real.exp x) →
        oneThirteenthThreshold (1 / 1024) k ≤ (Sub63QDChoice.D63 k : ℝ)
          ∧ 1 ≤ Sub63QDChoice.D63 k
          ∧ Real.log (2 * (Sub63QDChoice.D63 k : ℝ)) ≤ x / 2 + 2
          ∧ 4 * (k : ℝ) ^ 29 ≤ (Sub63QDChoice.Q63 k x : ℝ)
          ∧ 2 ≤ Sub63QDChoice.Q63 k x
          ∧ Real.log (Sub63QDChoice.Q63 k x : ℝ)
              ≤ 100 * Real.log x) ∧
      (∀ {k : ℕ} {C M : ℝ} {a : ℕ},
        0 < C * M ^ a →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          Odd N ∧ 0 < (X''.image f).card ∧
          ∃ A τ₁ : ℝ, 0 < τ₁
            ∧ A ≤ ∑ y₀ ∈ X''.image f, (midpointExt1 (X''.image f) y₀ : ℝ)
            ∧ τ₁ = A / (2 * ((X''.image f).card : ℝ))
            ∧ Sub59MidAvgExt.MidAvgExtRep44 (X''.image f) τ₁ C M a
            ∧ ((k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
              < (∏ r ∈ Finset.range k,
                  Sub44Propagation.sigma44 τ₁ (C * M ^ a) N r)
                * (N : ℝ) ^ k)) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {x c Mr Mdbl : ℝ} {A : Finset ℤ} {Z : ℕ → Finset ℤ} {t Dst : ℕ},
        0 < c → 0 < x → 2 ≤ Real.log x → 2 ≤ oneThirteenthScale x →
        ((∀ a ∈ A, 0 < a) ∧
          Sub42PrefixBridge.PrefixFamily A Z ∧
          (∀ S : Finset ℤ, S ⊆ A →
            Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr) ∧
          (c * (((Nat.floor (oneThirteenthScale x) : ℝ)) * (x / Real.log x))
            < (((Nat.floor (oneThirteenthScale x) * t : ℕ)) : ℝ)) ∧
          ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
              Sub42PrefixBridge.SumFreeWrt S A →
              ((Z i).card : ℝ) ≤
                (1 + 1 / ((Nat.floor (oneThirteenthScale x) : ℝ)) ^ 29) *
                  ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
            (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
              Sub42PrefixBridge.SumFreeWrt S A →
              Dst ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)) ∧
          ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℝ))) ∧
          (oneThirteenthThreshold (1 / 1024)
              (Nat.floor (oneThirteenthScale x)) ≤ (Dst : ℝ)) ∧
          (2 ≤ Nat.floor (oneThirteenthScale x))) →
        ((1 ≤ Mdbl) ∧
          (Mdbl ≤ ((Nat.floor (oneThirteenthScale x) : ℝ)) ^ 181) ∧
          (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
            X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
            IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
            ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) →
            Odd N ∧ Xp.Nonempty ∧
            (oneThirteenthThreshold (1 / 1024)
                (Nat.floor (oneThirteenthScale x)) ≤ (N : ℝ)) ∧
            ((1 / (17 * Mdbl ^ 4)) * (N : ℝ)
              ≤ ((X''.image f).card : ℝ)) ∧
            Sub44Propagation.MidAvg44 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f)) 1 Mdbl 2)) →
        c * (((Nat.floor (oneThirteenthScale x) : ℝ)) * (x / Real.log x))
            ≤ Mr ∧
          (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
            ≤ Mr) ∧
      (∀ {D Q n t k : ℕ} {L x c : ℝ},
        1 ≤ D → 2 ≤ Q → 0 < n → n < 2 * D * Q ^ (t + 1) →
        1 ≤ L → Real.log (Q : ℝ) ≤ L → Real.log (2 * (D : ℝ)) ≤ L →
        Real.log (n : ℝ) = x → 1 ≤ k →
        2 ≤ Real.log x → L ≤ 100 * Real.log x →
        400 * Real.log x < x → 0 < c → c ≤ 1 / 400 →
        c * ((k : ℝ) * (x / Real.log x)) < ((k * t : ℕ) : ℝ)) ∧
      (∀ {n D Q k : ℕ},
        1 ≤ D → 2 ≤ Q → 1 ≤ k → 4 * (k : ℝ) ^ 29 ≤ (Q : ℝ) →
        2 * D ≤ n →
        ∃ t : ℕ, 2 * D * Q ^ t ≤ n ∧ n < 2 * D * Q ^ (t + 1) ∧
          ∃ Z : ℕ → Finset ℤ,
            Sub42PrefixBridge.PrefixFamily (Finset.Icc (1 : ℤ) (n : ℤ)) Z ∧
            (∀ i, 0 < i → i ≤ t → (Z i).card = 2 * D * Q ^ i) ∧
            (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i) ∧
            ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S (Finset.Icc (1 : ℤ) (n : ℤ)) →
                ((Z i).card : ℝ) ≤
                  (1 + 1 / (k : ℝ) ^ 29) *
                    ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
              (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S (Finset.Icc (1 : ℤ) (n : ℤ)) →
                D ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))) ∧
      (∀ (C : ℝ), 0 < C → ∀ a : ℕ,
        ∃ m p : ℕ, ∃ _hp : p.Prime,
          ∃ S T : Finset (ZMod p),
            S = (Sub64MidAvgZModCounterexample.Sset m).image
                (fun n : ℕ => (n : ZMod p))
              ∧ T = (Sub64MidAvgZModCounterexample.Tset m).image
                (fun n : ℕ => (n : ZMod p))
              ∧ 2 * 3 ^ m < p ∧ T ⊆ S
              ∧ (((S + S).card) : ℝ) ≤ 3 * ((S.card) : ℝ)
              ∧ ((S.card) : ℝ) = (3 : ℝ) ^ m
              ∧ ((T.card) : ℝ) = (2 : ℝ) ^ m
              ∧ Sub44Propagation.tau44 1 (C * (3 : ℝ) ^ a) m
                  ≤ ((T.card) : ℝ)
              ∧ ((T.card) : ℝ) ^ 2 / (C * (3 : ℝ) ^ a)
                  > Sub44Propagation.midRepSum44 T
              ∧ ¬ Sub44Propagation.MidAvg44 S 1 C 3 a) ∧
      (∀ {a b : ℤ} {E : Finset ℤ}, E ⊆ Finset.Icc a b →
        (((E.card : ℝ) - 1) / 2) * (E.card : ℝ)
          ≤ (Sub66IntervalPairEnergy.pairEnergyInt E (Finset.Icc a b) : ℝ)) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (k : ℝ) →
        Real.log (Sub69MdblBound.Mdbl k) ≤ 181 * (k : ℝ)) ∧
      (∀ {k : ℕ} {N M δ C0 B : ℝ} {sig : ℕ → ℝ},
        2 ≤ k → 0 < N → 1 ≤ M → Real.log M ≤ 181 * (k : ℝ) →
        1 / (17 * M ^ 4) ≤ δ → (k : ℝ) ^ 13 ≤ Real.log N →
        0 < C0 → 0 < B → 1 ≤ B →
        Real.log C0 ≤ 363 * (k : ℝ) → Real.log B ≤ 1 + 363 * (k : ℝ) →
        (∀ r : ℕ, r < k → δ / (C0 * B ^ r) ≤ sig r) →
        (k : ℝ) ^ 2 * N ^ (k - 1)
          < (∏ r ∈ Finset.range k, sig r) * N ^ k) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
          {S : Finset G}, S.Nonempty →
        bohrSet (Sub67Bogolyubov.densitySpectrum S
            (Real.sqrt ((S.card : ℝ) / (Fintype.card G : ℝ)) / 2)) (1 / 2)
          ⊆ 2 • S - 2 • S) ∧
      (∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ},
        0 ≤ ρ → 2 ≤ N → 1 ≤ Γ.card →
        ∃ K : ℕ, 1 ≤ K ∧ K ^ Γ.card < N ∧ N ≤ (K + 1) ^ Γ.card ∧
          ∃ x : ZMod N, x ≠ 0 ∧
            ∀ j : ℕ, j ≤ ⌊ρ * (K : ℝ) / (2 * Real.pi)⌋₊ →
              j • x ∈ bohrSet Γ ρ) ∧
      (∀ {L : ℕ} {E T : Finset ℤ},
        E ⊆ T → T ⊆ Finset.Icc (0 : ℤ) ((L : ℤ) - 1) →
        4 ≤ E.card →
        (L : ℝ) - (T.card : ℝ) ≤ (E.card : ℝ) ^ 2 / (16 * (L : ℝ)) →
        ∀ {τ F : ℝ}, 0 ≤ τ → τ ≤ (E.card : ℝ) → 1 ≤ F →
          (L : ℝ) ≤ F * (T.card : ℝ) →
          (E.card : ℝ) * τ ^ 3 / (128 * F ^ 2 * (T.card : ℝ) ^ 2)
            ≤ (Sub73IntervalGoodMid.pairEnergyInt E T : ℝ)) ∧
      (∀ {ιt : Type*} [DecidableEq ιt] {ι : Finset ιt}
          {J : ιt → Finset ℤ} {a' b' : ιt → ℤ} {E S : Finset ℤ} {L : ℕ},
        E ⊆ S →
        (∀ i ∈ ι, ∀ j ∈ ι, i ≠ j → Disjoint (J i) (J j)) →
        (∀ i ∈ ι, J i ⊆ Finset.Icc (a' i) (b' i)) →
        (∀ i ∈ ι, (Finset.Icc (a' i) (b' i)).card ≤ L) →
        (∀ i ∈ ι, Finset.Icc (a' i) (b' i) ⊆ S ∩ J i) →
        ((E.card : ℝ) / 2 ≤ ∑ i ∈ ι.filter
            (fun i => 16 * L ^ 2 ≤ (E ∩ J i).card ^ 3),
            ((E ∩ J i).card : ℝ)) →
        (E.card : ℝ) ^ 2 ≤ 16 * (ι.card : ℝ) ^ 2
          * (Sub74ChunkCover.pairEnergyInt E S : ℝ)) ∧
      (∀ {Xp : Finset ℤ}, Xp.Nonempty → ∀ {kf : ℕ}, 2 ≤ kf →
        (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) →
        ((Xp + Xp).card : ℝ)
          ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
        ∀ {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N},
          X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 →
          Odd N →
          oneThirteenthThreshold (1 / 1024) kf ≤ (N : ℝ) →
          (((X''.image f).card : ℝ) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
            ≤ Sub44Propagation.midRepSum44 (X''.image f)) →
          Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
            (Sub69MdblBound.Mdbl kf) 2 →
          Odd N ∧ Xp.Nonempty
            ∧ (oneThirteenthThreshold (1 / 1024) kf ≤ (N : ℝ))
            ∧ ((1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
              ≤ ((X''.image f).card : ℝ))
            ∧ (((X''.image f).card : ℝ)^2 / (Sub69MdblBound.Mdbl kf)^2
              ≤ Sub44Propagation.midRepSum44 (X''.image f))
            ∧ Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
              (Sub69MdblBound.Mdbl kf) 2
            ∧ ((1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
                / (2 * (Sub69MdblBound.Mdbl kf)^2)
              ≤ Sub57FinalAssembly.tau1Canon (X''.image f))
            ∧ ((kf : ℝ)^2 * (N : ℝ)^(kf - 1)
              < (∏ r ∈ Finset.range kf,
                  Sub44Propagation.sigma44
                    (Sub57FinalAssembly.tau1Canon (X''.image f))
                    ((Sub69MdblBound.Mdbl kf)^2) N r) * (N : ℝ)^kf)
            ∧ ((1 : ℝ) ≤ Sub69MdblBound.Mdbl kf)
            ∧ (Real.log (Sub69MdblBound.Mdbl kf)
                ≤ 181 * (kf : ℝ))) ∧
      (∀ {k : ℕ} {Xp X'' : Finset ℤ} {N : ℕ} [NeZero N] {f : ℤ → ZMod N},
        2 ≤ k → X'' ⊆ Xp → (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        oneThirteenthThreshold (1 / 1024) k
          ≤ ((691200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              * (k : ℝ) ^ 29) * (Xp.card : ℝ) →
        (k : ℝ) ^ 13 ≤ Real.log (N : ℝ)) ∧
      (∀ {x c Mr : ℝ}, 640000 ≤ x →
        ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) →
        0 < c → c ≤ 1 / 800 →
        (∀ S : Finset ℤ,
          S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          (S.card : ℝ) ≤ Mr) →
        ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
          (∀ a ∈ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ), 0 < a)
          ∧ Sub42PrefixBridge.PrefixFamily
              (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
          ∧ (∀ S : Finset ℤ,
              S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
              Sub42PrefixBridge.SumFreeWrt S
                (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
              (S.card : ℝ) ≤ Mr)
          ∧ (c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
                * (x / Real.log x))
              < (((Nat.floor (oneThirteenthScale x) * t : ℕ)) : ℝ))
          ∧ ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S
                  (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
                ((Z i).card : ℝ) ≤
                  (1 + 1 / (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)) ^ 29) *
                    ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
              (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
                Sub42PrefixBridge.SumFreeWrt S
                  (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
                Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                  ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))
          ∧ ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
              ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
          ∧ (oneThirteenthThreshold (1 / 1024)
                (Nat.floor (oneThirteenthScale x))
              ≤ ((Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x)) : ℕ)
                  : ℝ))
          ∧ (2 ≤ Nat.floor (oneThirteenthScale x))
          ∧ (2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ t
              ≤ Nat.floor (Real.exp x))
          ∧ (Nat.floor (Real.exp x)
              < 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x
                  ^ (t + 1))
          ∧ (∀ i, 0 < i → i ≤ t →
              (Z i).card = 2 * Sub63QDChoice.D63
                  (Nat.floor (oneThirteenthScale x))
                * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
          ∧ (∀ i, 0 < i → i ≤ t → Z (i - 1) ⊆ Z i)) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ C M : ℝ} {a : ℕ},
        Odd N → 0 < S.card → 0 < C * M ^ a →
        (((∀ s : ℕ, ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ (C * M ^ a))
              (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
                * (2 * Sub44Propagation.tau44 τ₁ (C * M ^ a) (s + 1 + 1))
              ≤ (Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℝ))
          ∧ ((S.card : ℝ) * (2 * τ₁)
              ≤ (Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N)
                  : ℝ)))
        ∨
        ((∀ s : ℕ, ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ (C * M ^ a))
              (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) ^ 2
                / (C * M ^ a)
              ≤ Sub44Propagation.midRepSum44
                  (Sub38ExtensionEnergy.extSet38 S (s + 1) y))
          ∧ (∃ A : ℝ, A ≤ ∑ y₀ ∈ S, (midpointExt1 S y₀ : ℝ)
              ∧ τ₁ = A / (2 * (S.card : ℝ))))) →
        Sub59MidAvgExt.MidAvgExt44 S τ₁ C M a) ∧
      (∀ {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {K0 : ℝ} {L : ℕ}
          {lift : Finset (ZMod N) → Finset ℤ},
        0 < K0 →
        (∀ T : Finset (ZMod N), T ⊆ S →
          (lift T).card = T.card ∧
          lift T ⊆ Finset.Icc 0 ((L : ℤ) - 1) ∧
          Sub44Propagation.midRepSum44 T
            = Sub85MidAvgExtAssemble2.PInt85 (lift T)) →
        (∀ (s : ℕ) (T' : Finset ℤ),
          T' ⊆ Finset.Icc 0 ((L : ℤ) - 1) →
          Sub44Propagation.tau44 ((S.card : ℝ) / (2 * K0)) K0 (s + 1)
            ≤ (T'.card : ℝ) →
          (T'.card : ℝ) ^ 2 / K0 ≤ Sub85MidAvgExtAssemble2.PInt85 T') →
        Sub59MidAvgExt.MidAvgExtRep44 S ((S.card : ℝ) / (2 * K0)) K0 1 0) ∧
      (∀ {x c Mr : ℝ}, 640000 ≤ x →
        ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
            ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
          ∧ 2 ≤ oneThirteenthScale x
          ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) →
        0 < c → c ≤ 1 / 800 →
        (∀ S : Finset ℤ,
          S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          (S.card : ℝ) ≤ Mr) →
        (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
          Xp.Nonempty →
          ((Xp + Xp).card : ℝ)
            ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
              * (Xp.card : ℝ) →
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
          (((X''.image f).card : ℝ) ^ 2
            / (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
            ≤ Sub44Propagation.midRepSum44 (X''.image f))) →
        (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
            (f : ℤ → ZMod N),
          Xp.Nonempty →
          ((Xp + Xp).card : ℝ)
            ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
              * (Xp.card : ℝ) →
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
          Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
            (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2) →
        (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {N k : ℕ} [NeZero N], Odd N →
        ∀ {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
          {β : Fin k → Fin k → ℝ} {m : ℕ},
          (∀ i j, 0 ≤ β i j) →
          (∀ i, X i ⊆ S) → (∀ j, Atilde j ⊆ S) →
          0 < m → (∀ i, m ≤ (X i).card) →
          ((∏ p : CollisionPair k, β p.i p.j) *
              (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (k - 1)
            ≤ ((Sub91SamplerGlue.prodGoodTuples X Atilde).card : ℝ)) →
          ((k : ℝ) * (k : ℝ) / (m : ℝ) <
            (∏ p : CollisionPair k, β p.i p.j) / (4 : ℝ) ^ (k - 1)) →
          ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
            ∀ i j : Fin k, i < j →
              ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {N k : ℕ} [NeZero N], Odd N →
        ∀ {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
          {β : Fin k → Fin k → ℝ} {m : ℕ},
          (∀ i j, 0 ≤ β i j) →
          (∀ i, X i ⊆ S) → (∀ j, Atilde j ⊆ S) →
          0 < m → (∀ i, m ≤ (X i).card) →
          Sub99SamplerProduct.GramProductBound X Atilde β →
          ((k : ℝ) * (k : ℝ) / (m : ℝ) <
            (∏ p : CollisionPair k, β p.i p.j) / (4 : ℝ) ^ (k - 1)) →
          ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
            ∀ i j : Fin k, i < j →
              ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {k : ℕ} {L C₂ : ℝ}, 0 < L →
        (∀ (Xp : Finset ℤ) (D : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
          (f : ℤ → ZMod N),
          X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
          IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
          ((N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1) →
          0 < (X''.image f).card ∧
          (∀ (r : ℕ) (y : Fin r → ZMod N),
            y ∈ goodPrefixes (X''.image f)
                (Sub103FinalTauSeq.tau103
                  (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂) r →
            ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
                * (2 * Sub103FinalTauSeq.tau103
                    (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂ (r + 1))
              ≤ (Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℝ)) ∧
          ((k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1) <
            ∏ r ∈ Finset.range k, Sub103FinalTauSeq.tau103
              (Sub57FinalAssembly.tau1Canon (X''.image f)) L C₂ (r + 1))) →
        Sub41GoodPrefixBridge.GoodPrefEnergyInputFor k) ∧
      (∀ {N : ℕ} [NeZero N], 2 ≤ N →
        ∀ {S : Finset (ZMod N)}, S.Nonempty →
        ∀ {M : ℝ}, 1 ≤ M →
        ((S + S).card : ℝ) ≤ M * (S.card : ℝ) →
        ∀ {delta : ℝ}, delta = (S.card : ℝ) / (N : ℝ) →
        1 / (17 * M ^ 4) ≤ delta →
        ∃ (x0 : ZMod N) (ell : ℕ) (T : Finset (ZMod N)),
          x0 ≠ 0 ∧ S ⊆ T + Sub76Freiman.progdiff x0 ell ∧
          (∀ s ∈ S, ∃ t ∈ T, ∃ j : ℤ, |j| ≤ (ell : ℤ) ∧ s = t + j • x0) ∧
          (T.card : ℝ) * (ell : ℝ) ≤ M ^ 5 * (S.card : ℝ) ∧
          (T.card : ℝ) * (ell : ℝ) ≤ M ^ 6 * (S.card : ℝ) ∧
          (T.card : ℝ) * ((ell : ℝ) + 1) ≤ M ^ 5 * (S.card : ℝ) ∧
          ell ≤ N ∧ (2 * (ell : ℝ)) ≤ 34 * M ^ 4 * (S.card : ℝ) ∧
          ∃ D : Finset (AddChar (ZMod N) ℂ),
            (D.card : ℝ) ≤ 8 * Real.log (1 / delta) / delta ∧
            bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S ∧
            ∃ ell0 : ℕ, ell ≤ ell0 ∧
              (∀ j : ℕ, j ≤ ell0 →
                j • x0 ∈ bohrSet D (1 / (2 * ((D.card : ℝ) + 1)))) ∧
              (1 / (2 * ((D.card : ℝ) + 1)))
                  * (N : ℝ) ^ ((1 : ℝ) / (D.card : ℝ)) / (4 * Real.pi) - 1
                ≤ (ell0 : ℝ)) ∧
      (∀ {τ₁ L C₂ : ℝ} {N k : ℕ},
        0 < τ₁ → 0 < L → 1 ≤ N → 1 ≤ k → 0 < C₂ →
        1 ≤ Real.log (2 * L / τ₁) →
        (k : ℝ) * Real.log (2 * L)
          < C₂ ^ (2 ^ k - 1) * (Real.log (2 * L / τ₁)) ^ (2 ^ k) →
        ¬ ((k : ℝ) ^ 2 * (N : ℝ) ^ (k - 1)
          < (∏ r ∈ Finset.range k,
              Sub100TauSequence.tau100 τ₁ L C₂ (r + 1) / (N : ℝ))
            * (N : ℝ) ^ k)) ∧
      (Sub113HalfSpectrumPerturb.T567p.card = 48
        ∧ Sub113HalfSpectrumPerturb.P40 Sub113HalfSpectrumPerturb.T567p = 48
        ∧ ¬ (((48 : ℝ) / 567) * (48 : ℝ) ^ 2 / 4
            ≤ (Sub113HalfSpectrumPerturb.P40
                Sub113HalfSpectrumPerturb.T567p : ℝ))
        ∧ ∀ ψ : AddChar (ZMod 567) ℂ, ψ ≠ 0 →
            ‖Sub113HalfSpectrumPerturb.muHat567p ψ‖ < Real.sqrt 2 / 3) ∧
      (∀ {c α0 L0 P0 Tcard : ℝ}, 0 < c → c ≤ 1 / 2 →
        Sub116RothMultIteration.IncrementHypothesisMult c L0 →
        Sub116RothMultIteration.DenseCubeHypothesis L0 →
        0 < α0 → α0 ≤ 1 / 2 → 1 ≤ L0 → Tcard = α0 * L0 →
        Tcard ^ 2 * Real.exp (-((5761 / c ^ 6) * (Real.log (2 / α0)) ^ 3)) / 64
          ≤ P0) ∧
      (∀ (k : ℕ), 2 ≤ k →
        Real.log (Sub69MdblBound.Mdbl k) ≤ 250 * Real.log (k : ℝ) + 700) ∧
      (∀ {k α Mdbl C : ℝ},
        (2 : ℝ) ^ 88 ≤ k → 2 ≤ k → 1 ≤ Mdbl →
        Real.log Mdbl ≤ 250 * Real.log k + 700 →
        0 < α → α ≥ 1 / (34 * Mdbl ^ 4) →
        0 ≤ C → C ≤ 10 ^ 8 →
        C * (Real.log (2 / α)) ^ 3 ≤ 363 * k) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (hBdef : B = bohrSet Γ ρ) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (_hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B.card : ℝ))
    (hMsat133 : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
      (∃ (ψ : AddChar (ZMod p) ℂ) (ψ₁ : AddChar (ZMod p) ℂ)
          (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ₁ = ψ + ψ ∧ ψ₁ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ₁ ≠ 0 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 <
          ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) ψ₁‖ ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
          ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ∧
        B'' = B.filter (fun y => z - y ∈ bohrSet {ψ₁} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ₁} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
        (p : ℝ) / 20 ≤ ((bohrSet {ψ₁} (1 / 2 : ℝ)).card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) *
            (1 + ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ^ 2 / 4)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) *
            (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) ^ 2 / 64)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) / 20 ≤ (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) / 20 ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hoddp : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ)
    {T B : Finset (ZMod p)}
    (hBdef : B = bohrSet Γ (1 / (21 * (((Γ.card : ℝ)) + 1))))
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B.card : ℝ))
    (hM2 : 2 ≤ (Sub108LocalizedGamma.signedSpan108 Γ).card) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
      (∃ (χ : AddChar (ZMod p) ℂ) (T'' B' : Finset (ZMod p)) (z : ZMod p),
        χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
        B' = B.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B' ⊆ B ∧ T'' ⊆ B' ∧
        (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
        ((T.card : ℝ) / (p : ℝ)) * (1 + (((T.card : ℝ) / (p : ℝ)) ^ 2) / 32)
          ≤ (T''.card : ℝ) / (B'.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4 <
          ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) χ‖) ∨
      (∃ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
        ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
          (((B'' = B.filter (fun x => 0 ≤ (ψ x).re)) ∧
              (T'' = T.filter (fun x => 0 ≤ (ψ x).re)) ∧
              (∀ x ∈ B'', ‖ψ x - 1‖ ≤ 1 / 4) ∧
              (∀ x ∈ B'', 31 / 32 ≤ (ψ x).re)) ∨
            ((B'' = B.filter (fun x => (ψ x).re < 0)) ∧
              (T'' = T.filter (fun x => (ψ x).re < 0)) ∧
              (∀ x ∈ B'', ‖ψ x + 1‖ ≤ 1 / 4) ∧
              (∀ x ∈ B'', (ψ x).re ≤ -31 / 32))) ∧
          ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) / 2 ≤ (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) * ((T''.card : ℝ) / (T.card : ℝ)) ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              (31 / 32 + |(∑ x ∈ T, (ψ x).re) / (T.card : ℝ)|) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
          (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T : Finset (ZMod p)} (hT : T.Nonempty) ,
    ((T.card : ℝ) ^ 3 / (2 * (p : ℝ)) ≤ (Sub40Midpoint.P40 T : ℝ)) ∨
      (∃ ψ : AddChar (ZMod p) ℂ, ψ ≠ 0 ∧
        ((T.card : ℝ) / (p : ℝ)) ^ 2 / 2 <
          ‖fourierCoeff (Sub40Midpoint.ind40 T) ψ‖)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (_hpodd : Odd p)
    {T : Finset (ZMod p)} (hT : T.Nonempty)
    (_hαle : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    {ψ0 : AddChar (ZMod p) ℂ} (hψ0ne : ψ0 ≠ 0)
    (hψ0 : ((T.card : ℝ) / (p : ℝ)) / 2 <
      ‖fourierCoeff (densityOfSubset T) ψ0‖ ^ 2) ,
    ∃ (z : ZMod p) (T' B' : Finset (ZMod p)),
      B' = Finset.univ.filter
          (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      B' = (bohrSet {ψ0} (1 / 2 : ℝ)).image (fun b => z - b) ∧
      T' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T' = T ∩ B' ∧
      T' ⊆ T ∧ T' ⊆ B' ∧
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + ((T.card : ℝ) / (p : ℝ)) / 8) ≤
        Sub71Midpoint.densityBohr71 T (bohrSet {ψ0} (1 / 2 : ℝ)) z ∧
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + ((T.card : ℝ) / (p : ℝ)) / 8) ≤
        (T'.card : ℝ) / (B'.card : ℝ) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {ψ0} (1 / 2 : ℝ)).card : ℝ) ∧
      (p : ℝ) / 20 ≤ (B'.card : ℝ) ∧
      Sub40Midpoint.P40 T' ≤ Sub40Midpoint.P40 T ∧
      ((Sub40Midpoint.P40 T' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hH : Sub134RothAssembly.Hlocβ12) (hTne : T.Nonempty)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2) ,
    ((T.card : ℝ) ^ 2 * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {T B : Finset (ZMod p)} (hT : T.Nonempty) (hB : B.Nonempty)
    {ψ0 : AddChar (ZMod p) ℂ} (hψ0 : ψ0 ≠ 0) ,
    ∃ x : ZMod p,
      ((T.card : ℝ) / (p : ℝ)) *
        (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B) ψ0‖ ^ 2) ≤
        Sub127L2kEnergy.dens127 T B x) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    (Tseq Bseq : ℕ → Finset (ZMod p))
    (Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)) (g h : ℕ → ℕ) (N : ℕ)
    (hTne : ∀ i, i ≤ N → (Tseq i).Nonempty)
    (hTsubB : ∀ i, i ≤ N → Tseq i ⊆ Bseq i)
    (hTsub : ∀ i, i < N → Tseq (i + 1) ⊆ Tseq i)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hstep : ∀ i, i < N →
      (g (i + 1) = g i + 1 ∧ h (i + 1) = h i ∧
        Sub128IterationFinal.amb128 (Tseq i) * (1 + (Sub128IterationFinal.amb128 (Tseq i)) ^ 2 / 32) ≤
          Sub128IterationFinal.rel128 (Tseq (i + 1)) (Bseq (i + 1)) ∧
        Sub128IterationFinal.rel128 (Tseq i) (Bseq i) * (Bseq i).card / 20 ≤
          (Bseq (i + 1)).card ∧
        (Γseq (i + 1)).card = (Γseq i).card + 1) ∨
      (g (i + 1) = g i ∧ h (i + 1) = h i + 1 ∧
        ((Tseq i).card : ℝ) / 2 ≤ ((Tseq (i + 1)).card : ℝ) ∧
        Sub128IterationFinal.rel128 (Tseq i) (Bseq i) * (Bseq i).card / 2 ≤
          (Bseq (i + 1)).card ∧
        (Γseq (i + 1)).card = (Γseq i).card + 1))
    (hterm : (Tseq N).card ^ 2 * Sub128IterationFinal.rel128 (Tseq N) (Bseq N) /
        (4 * (8 : ℝ) ^ (Γseq N).card) ≤ ((Sub40Midpoint.P40 (Tseq N) : ℕ) : ℝ))
    (hp16 : 16 ≤ p)
    (hα0le : Sub128IterationFinal.amb128 (Tseq 0) ≤ 1 / 2)
    (hgpow : (2 : ℝ) ^ g N ≤ 2 * Real.log (p : ℝ))
    (hhN : (h N : ℝ) ≤ Real.log (p : ℝ))
    (hΓ0le : ((Γseq 0).card : ℝ) ≤ Real.log (p : ℝ)) ,
    ((Tseq 0).card : ℝ) ^ 2 *
        Real.exp (-(100 * Real.log (p : ℝ) *
          (Real.log (p : ℝ) + Real.log (2 / Sub128IterationFinal.amb128 (Tseq 0))))) / 64 ≤
      ((Sub40Midpoint.P40 (Tseq 0) : ℕ) : ℝ) ∧
    g N + h N = N ∧ N ≤ p ∧ (Γseq N).card = (Γseq 0).card + N ∧
    Real.log (1 / Sub128IterationFinal.amb128 (Tseq N)) + Real.log 20 ≤
      (2 : ℝ) ^ g N * (Real.log (1 / Sub128IterationFinal.amb128 (Tseq 0)) + Real.log 20 +
        (h N : ℝ) * Real.log 2) ∧
    (g N : ℝ) ≤ 2 * Real.log (p : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B C : Finset (ZMod p)}
    {ψ₁ : AddChar (ZMod p) ℂ}
    (hBdef : B = bohrSet Γ ρ) (hCdef : C = bohrSet {ψ₁} (1 / 2 : ℝ))
    (_hsub : T ⊆ B) (hTne : T.Nonempty) (hρ0 : 0 ≤ ρ)
    (hψ₁ne : ψ₁ ≠ 0) (hψ₁diff : ψ₁ ≠ -ψ₁)
    (hsmallM138 : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ ≠ ψ₁ → ψ ≠ -ψ₁ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        ((T.card : ℝ) / (B.card : ℝ)) / 2) ,
    (((T.card : ℝ) / (p : ℝ)) ^ 2) *
        (1 + 2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ₁‖ ^ 2 *
            ‖Erdos787Analytic.fourierCoeff (densityOfSubset C) ψ₁‖ ^ 2 -
          Sub138LocalizedIncrement.errBound138 Γ ψ₁ ((T.card : ℝ) / (B.card : ℝ)) C B) ≤
      ((B.card : ℝ))⁻¹ * ∑ x ∈ B, (Sub71Midpoint.densityBohr71 T C x) ^ 2) ∧
      (∀ {N k : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {X Atilde : Fin k → Finset (ZMod N)}
    {β : Fin k → Fin k → ℝ} {mn : ℕ} {α Mdbl : ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hXS : ∀ i, X i ⊆ S) (hAtildeS : ∀ j, Atilde j ⊆ S)
    (hmpos : 0 < mn) (hm : ∀ i, mn ≤ (X i).card)
    (hGram : Sub99SamplerProduct.GramProductBound X Atilde β)
    (hk88 : (2 : ℝ) ^ 88 ≤ (k : ℝ)) (hk2 : 2 ≤ (k : ℝ)) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log (k : ℝ) + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) (hαle : α ≤ 4)
    (hβge : ∀ i j : Fin k, i < j → α / 4 ≤ β i j)
    (hmlog : 2000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) < Real.log (mn : ℝ)) ,
    ∃ x : Fin k → ZMod N, Function.Injective x ∧ (∀ i, x i ∈ S) ∧
      ∀ i j : Fin k, i < j →
        ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} {Γ0 : Finset (AddChar (ZMod p) ℂ)}
    {ρ0 α0 : ℝ}
    (hH : Sub134RothAssembly128.Hlocβ128)
    (hMcard8_all134 : ∀ (s : ℕ) (Γ' : Finset (AddChar (ZMod p) ℂ))
        (ρ' : ℝ) (B' : Finset (ZMod p)),
      Γ0 ⊆ Γ' → Γ'.card ≤ Γ0.card + s → ρ' = ρ0 / (2 : ℝ) ^ s →
      B' = bohrSet Γ' ρ' → B'.Nonempty →
      (p : ℝ) ≤ (8 : ℝ) ^ Γ'.card * ((Sub108LocalizedGamma.signedSpan108 Γ').card : ℝ)
        * (B'.card : ℝ))
    (hρ0def : ρ0 = 1 / (16 * ((Γ0.card : ℝ) + 1)))
    (hTne : T.Nonempty)
    (hTsub0 : T ⊆ bohrSet Γ0 ρ0)
    (hα0eq : α0 = (T.card : ℝ) / (p : ℝ))
    (hα0le : α0 ≤ 1 / 2)
    (hΓ0 : (Γ0.card : ℝ) ≤ 8 * Real.log (2 / α0) + 1) ,
    ((T.card : ℝ) ^ 2 * Real.exp (-(10000 * (Real.log (2 / α0)) ^ 2)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp (-(10000 * (Real.log (2 / α0)) ^ 2))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    {ψ0 : AddChar (ZMod p) ℂ}
    (_hBdef : B = bohrSet Γ ρ) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (_hψ0M : ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ)
    (hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hlarge : ((T.card : ℝ) / (B.card : ℝ)) / 2 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖)
    (hBsmall131 : ‖Erdos787Analytic.fourierCoeff (densityOfSubset B) ψ0‖ ≤
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖ / 4) ,
    ∃ (T'' B'' : Finset (ZMod p)) (z : ZMod p),
      B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
      ((T.card : ℝ) / (B.card : ℝ)) *
          (1 + ((T.card : ℝ) / (B.card : ℝ)) / 32)
        ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
      ((T.card : ℝ) / (B.card : ℝ)) *
          (1 + ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖ / 16)
        ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (B.card : ℝ)) ^ 2) * (B.card : ℝ) / 512
        ≤ (B''.card : ℝ) ∧
      (B.card : ℝ) * Real.exp
          (-(1920 * (Real.log (2 / ((T.card : ℝ) / (B.card : ℝ)))) ^ 2))
        ≤ (B''.card : ℝ) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {ψ0} (1 / 2 : ℝ)).card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hH : Sub140TracedIteration.Hstep140') (hMcard8_all140 : Sub140TracedIteration.HMcard8All140 T)
    (hTne : T.Nonempty)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2) ,
    ((T.card : ℝ) ^ 2 * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3)) / 64
      ≤ (Sub40Midpoint.P40 T : ℝ))
    ∨ ((T.card : ℝ) * Real.exp
        (-((3000 / ((233 / 500 : ℝ) ^ 6))
          * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 3))
      ≤ (Sub40Midpoint.P40 T : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T Bp : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBsub : Bp ⊆ bohrSet Γ ρ)
    (hsub : T ⊆ Bp) (hTne : T.Nonempty)
    (hβle : (T.card : ℝ) / (Bp.card : ℝ) ≤ 1 / 2)
    (_hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hχne : χ ≠ 0)
    (htrig : ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖)
    (hReg141 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hsmallM141 : ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ →
      ψ ≠ χ → ψ ≠ -χ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        (((T.card : ℝ) / (Bp.card : ℝ)) / 2))
    (hErr141 : Sub138LocalizedIncrement.errBound138 Γ χ ((T.card : ℝ) / (Bp.card : ℝ))
        (bohrSet {χ} (1 / 2 : ℝ)) Bp ≤
      (2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ^ 2 *
        ‖Erdos787Analytic.fourierCoeff
          (densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)
    (hEq141 : ∑ t ∈ T,
        ((Bp.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
      (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (Bp.card : ℝ) *
        ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2b141 : ∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
        Sub141IncrementStep.tracedCount141 Bp (bohrSet {χ} (1 / 2 : ℝ)) x ≤
      (65 / 64) * (∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
        ((Bp.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) / (p : ℝ))) ,
    ∃ x ∈ Bp, ∃ (T'' B'' : Finset (ZMod p)),
      B'' = Bp.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ Bp ∧ T'' ⊆ B'' ∧ B'' ⊆ bohrSet Γ ρ ∧
      (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
      ((T.card : ℝ) / (Bp.card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) / 800 ≤ (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) ,
    DissociatedSet {γ} ∧
    ∃ η : AddChar (ZMod p) ℂ, η ∉ Sub108LocalizedGamma.signedSpan108 {γ} ∧
      (3 : ℝ) / 4 <
        ‖Erdos787Analytic.fourierCoeff
          (densityOfSubset (bohrSet {γ} (1 / 42 : ℝ))) η‖) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (χ : AddChar (ZMod p) ℂ)
    (C T Bp : Finset (ZMod p)) (hBp : Bp.Nonempty) (hC : C.Nonempty) ,
    Sub142Equidistribution.Hstep142' Γ χ C T Bp) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) {ρ' : ℝ}
    (hρ'0 : 0 ≤ ρ') (hρ'le : ρ' ≤ 1 / 8)
    (hB2 : 2 ≤ (bohrSet {γ} ρ').card) ,
    ∃ (B' T : Finset (ZMod p)) (χ : AddChar (ZMod p) ℂ),
      B' = bohrSet {γ} ρ' ∧ T = {0} ∧ χ = γ + γ ∧
      T ⊆ B' ∧ B' ⊆ bohrSet {γ} ρ' ∧
      (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2 ∧
      χ ∉ Sub108LocalizedGamma.signedSpan108 {γ} ∧ χ ≠ 0 ∧ DissociatedSet {γ} ∧
      ((Sub108LocalizedGamma.signedSpan108 {γ}).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ∧
      ¬ (∑ t ∈ T,
          ((B'.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
        (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (B'.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ))) ∧
      ¬ (∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 B' (bohrSet {χ} (1 / 2 : ℝ)) x ≤
        (65 / 64) * (∑ x ∈ B',
          (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          (((B'.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) / (p : ℝ))) ∧
      ¬ (Sub138LocalizedIncrement.errBound138 {γ} χ ((T.card : ℝ) / (B'.card : ℝ))
          (bohrSet {χ} (1 / 2 : ℝ)) B' ≤
        (2 * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖ ^ 2 *
          ‖Erdos787Analytic.fourierCoeff
            (densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B'.card : ℝ))
    (hβle : (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2)
    (hsmallM143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ ≠ χ → ψ ≠ -χ →
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ‖ ≤
          (((T.card : ℝ) / (B'.card : ℝ)) / 2))
    (hErr143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      Sub138LocalizedIncrement.errBound138 Γ χ ((T.card : ℝ) / (B'.card : ℝ))
          (bohrSet {χ} (1 / 2 : ℝ)) B' ≤
        (2 * ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ^ 2 *
          ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset (bohrSet {χ} (1 / 2 : ℝ))) χ‖ ^ 2) / 4)
    (hEq143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∑ t ∈ T,
          ((B'.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
        (65 / 64) * (((T.card : ℝ) / (p : ℝ)) * (B'.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2b143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      ∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 B' (bohrSet {χ} (1 / 2 : ℝ)) x ≤
        (65 / 64) * (∑ x ∈ B', (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          ((B'.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) / (p : ℝ)))
    (hBsmall143 : ∀ χ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B') χ‖ ≤
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ / 4) ,
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B'.card : ℝ)) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
          (2 : ℝ) ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) ∧
          z ∈ B' ∧
          B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧ B'' ⊆ bohrSet Γ ρ ∧
          (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
                (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) * (1 + 1 / 32)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 800 ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
          B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
          T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff
                (Erdos787Analytic.densityOfSubset T) χ‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B'.card : ℝ)) *
              (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff
                (Erdos787Analytic.densityOfSubset T) χ‖ / 256
            ≤ (B''.card : ℝ) ∧
          (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 1024 ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ, ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
            B'' ⊆ B' ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
            (((B'' = B'.filter (fun x => 0 ≤ (ψ x).re)) ∧
                (T'' = T.filter (fun x => 0 ≤ (ψ x).re)) ∧
                (∀ x ∈ B'', ‖ψ x - 1‖ ≤ 1 / 4) ∧
                (∀ x ∈ B'', 31 / 32 ≤ (ψ x).re)) ∨
              ((B'' = B'.filter (fun x => (ψ x).re < 0)) ∧
                (T'' = T.filter (fun x => (ψ x).re < 0)) ∧
                (∀ x ∈ B'', ‖ψ x + 1‖ ≤ 1 / 4) ∧
                (∀ x ∈ B'', (ψ x).re ≤ -31 / 32))) ∧
            ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 2 ≤ (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) / 2 ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) * ((T''.card : ℝ) / (T.card : ℝ)) ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B'.card : ℝ)) *
                (31 / 32 + |(∑ x ∈ T, (ψ x).re) / (T.card : ℝ)|) / 2 ≤
              (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (B'' ⊆ B'.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
            (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T Bp : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBsub : Bp ⊆ bohrSet Γ (1 / (21 * ((Γ.card : ℝ) + 1))))
    (hsub : T ⊆ Bp) (hTne : T.Nonempty) (hBpne : Bp.Nonempty)
    (hβle : (T.card : ℝ) / (Bp.card : ℝ) ≤ 1 / 2)
    (hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hχne : χ ≠ 0)
    (hΓdis : DissociatedSet Γ)
    (hReg144 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hVar144 : (Bp.card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) *
        (((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ^ 2) *
        (1 + 3 * (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
      ∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2)
    (hEqK144 : ∑ t ∈ T,
        ((Bp.filter fun x => x - t ∈ bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ≤
      ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
        (((T.card : ℝ) / (p : ℝ)) * (Bp.card : ℝ) *
          ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)))
    (hSa2bK144 : ∑ x ∈ Bp,
        (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2 *
          Sub141IncrementStep.tracedCount141 Bp (bohrSet {χ} (1 / 2 : ℝ)) x ≤
      ((p : ℝ) / (Bp.card : ℝ)) *
        ((∑ x ∈ Bp, (Sub141IncrementStep.tracedCount141 T (bohrSet {χ} (1 / 2 : ℝ)) x) ^ 2) *
          (((Bp.card : ℝ) * ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) /
            (p : ℝ))))
    (hhK144 : ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
        ((p : ℝ) / (Bp.card : ℝ)) *
        (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
      (1 + 3 * (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
          (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) / 2) ,
    ∃ x ∈ Bp, ∃ (T'' B'' : Finset (ZMod p)),
      B'' = Bp.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => x - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ Bp ∧ T'' ⊆ B'' ∧
      B'' ⊆ bohrSet Γ (1 / (21 * ((Γ.card : ℝ) + 1))) ∧
      (p : ℝ) / 20 ≤ ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ) ∧
      ((T.card : ℝ) / (Bp.card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 128) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) /
        (2 * ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ))) ≤
        (B''.card : ℝ) ∧
      (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (Bp.card : ℝ)) *
        (Bp.card : ℝ)) /
        (800 * ((p : ℝ) / ((bohrSet {χ} (1 / 2 : ℝ)).card : ℝ)) *
          ((p : ℝ) / (Bp.card : ℝ))) ≤
        (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T Bp C : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hBpSub : Bp ⊆ bohrSet Γ ρ) (hBpne : Bp.Nonempty) (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hCdef : C = bohrSet {χ} (1 / 2 : ℝ))
    (hTne : T.Nonempty) (hχM : χ ∉ Sub108LocalizedGamma.signedSpan108 Γ)
    (hχne : χ ≠ 0) (hχdiff : χ ≠ -χ)
    (HsmallM145 : ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ →
      ψ ≠ χ → ψ ≠ -χ →
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ‖ ≤
        (((T.card : ℝ) / (Bp.card : ℝ)) / 2))
    (hMM145 : Sub145L2Error.s2_145 T C ((Sub145L2Error.Mf145 Γ).erase 0) ≤ 1 / 16)
    (htrig : ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
      ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) χ‖)
    (hReg145 : 2 ≤ ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)))
    (hNum145 : Sub145L2Error.errL2Explicit145 Γ T C χ ((T.card : ℝ) / (Bp.card : ℝ)) <
      (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 * (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 64) ,
    ∃ x ∈ Bp,
      ((T.card : ℝ) / (p : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ^ 2 *
            (((T.card : ℝ) / (p : ℝ)) ^ 2)) / 256) ≤
        Sub71Midpoint.densityBohr71 T C x) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      (B'.card : ℝ)) ,
    ((∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
        ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ≤
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4) ∧
      (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B'.card : ℝ)) /
          (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
    ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ0 ≠ 0 ∧
        (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        ‖fourierCoeff (densityOfSubset B') ψ0‖ ≤
          ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4 ∧
        B'' = B'.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 16)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) * (1 + 1 / 32)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) ψ0‖ / 256
          ≤ (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 1024
          ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
    ∨ (∃ ψ0 : AddChar (ZMod p) ℂ,
        ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ0 ≠ 0 ∧
        (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        (1 / 8 : ℝ) < ‖fourierCoeff (densityOfSubset B') ψ0‖ ∧
        ψ0 ∈ Sub146SectorSpec.specB146 B' ∧ DissociatedSet (insert ψ0 Γ))
    ∨ ((∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
          ‖fourierCoeff (densityOfSubset T) χ‖ ∧
        ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 ∧
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
        ‖fourierCoeff (densityOfSubset B') χ‖ ≤
          ‖fourierCoeff (densityOfSubset T) χ‖ / 4 ∧
        B'' = B'.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
        T'' ⊆ T ∧ B'' ⊆ B' ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) χ‖ / 16)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B'.card : ℝ)) *
            (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 64)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) χ‖ / 256
          ≤ (B''.card : ℝ) ∧
        (((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ)) *
            (B'.card : ℝ)) / 1024 ≤ (B''.card : ℝ) ∧
        ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ χ : AddChar (ZMod p) ℂ,
          χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) / 4 <
            ‖fourierCoeff (densityOfSubset T) χ‖ ∧
          ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 2 ∧
          (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 16 <
            ‖fourierCoeff (densityOfSubset B') χ‖ ∧
          χ ∈ Sub146SectorSpec.spec146 B'
            ((((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ))) / 16) ∧
          DissociatedSet (insert χ Γ))
      ∨ (∃ ψ : AddChar (ZMod p) ℂ, ∃ B'' T'' : Finset (ZMod p), ∃ z : ZMod p,
          ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          B'' ⊆ B' ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧ T''.Nonempty ∧ B''.Nonempty ∧
          ((T.card : ℝ) / 2 ≤ (T''.card : ℝ)) ∧
          (((T.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) / 2
            ≤ (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B'.card : ℝ)) / 2 ≤
            (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (B'' ⊆ B'.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ))) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)))) ∧
      (∀ {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀le : β₀ ≤ 1 / 2) ,
    ¬ ∃ C : ℝ, ∀ (β t b m q : ℕ → ℝ) (g : ℕ → ℕ) (r : ℕ → ℝ) (K : ℕ) (pR : ℝ),
      β 0 = β₀ →
      (∀ i ≤ K, β i = t i / b i) →
      (∀ i ≤ K, q i = m i * (t i / pR)) →
      (∀ i ≤ K, 1 ≤ t i ∧ β i ≤ 1 / 2) →
      (∀ i < K, Sub147StepCount.HalfStep147 β t b m q g r i) →
      (K : ℝ) ≤ C * (Real.log (2 / β₀) + 1)) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hHstep : Sub149SectorIteration.Hstep149)
    (hSpecCmp149 : ∀ B' : Finset (ZMod p), Sub149SectorIteration.SpecCmp149 Finset.univ B')
    (b0 a0 : ℕ)
    (hb0 : (b0 : ℝ) ≤ 1024 * Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))
        * Real.log (2 + Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) + 1024)
    (ha0reach : (1 / 2 : ℝ)
      < ((T0.card : ℝ) / (p : ℝ)) * (33 / 32 : ℝ) ^ a0 * (1 / 2 : ℝ) ^ b0)
    (ha0bound : (a0 : ℝ)
      ≤ 33 * (Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ)) + 2)
    (hLoss149 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B' T : Finset (ZMod p)),
      Sub149SectorIteration.Inv149 Γ B' → T ⊆ B' → T.Nonempty →
      Real.exp (-(Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ)))
        ≤ (T.card : ℝ) / (B'.card : ℝ) ∧
      Real.exp (-(2 * (Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) + (b0 : ℝ))))
        ≤ ((T.card : ℝ) / (p : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ))) ,
    ((T0.card : ℝ) ^ 2
        * Real.exp (-(Sub149SectorIteration.lossL149 (Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) a0 b0)) / 64
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ)
        * Real.exp (-(Sub149SectorIteration.lossL149 (Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))) a0 b0))
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ (K : ℕ) ,
    ∃ p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @Sub148DyadicChain.ChainProps148 p hF hNZ K) ∧
      (∀ (C : ℝ) ,
    ∃ K p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @Sub148DyadicChain.ChainProps148 p hF hNZ K ∧
      C * (Real.log (2 / (((Sub148DyadicChain.T148 (p := p) K 0).card : ℝ) / (p : ℝ))) + 1) < (K : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T : Finset (ZMod p)}
    {ψ0 : AddChar (ZMod p) ℂ}
    (hTsub : T ⊆ bohrSet Γ ρ) (hTne : T.Nonempty)
    (_hψ0M : ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ) (hψ0ne : ψ0 ≠ 0) (hψ0diff : ψ0 ≠ -ψ0)
    (hm : (1 / 2 : ℝ) < ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) ψ0‖)
    (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 1 / 2)
    (_hβle : (T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ) ≤ 1 / 2)
    (_hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hOverlap : Sub150UntracedSector.hOverlap150 T (Sub150UntracedSector.W150 Γ ψ0 ρ) (bohrSet Γ ρ) (Sub150UntracedSector.C150 ψ0 ρ))
    (hErr150 : Sub150UntracedSector.errRaw150 T (Sub150UntracedSector.C150 ψ0 ρ) (Sub150UntracedSector.W150 Γ ψ0 ρ) ψ0 ≤ 1 / 64) ,
    ∃ z ∈ Sub150UntracedSector.W150 Γ ψ0 ρ, ∃ (T'' B'' : Finset (ZMod p)),
      T'' = T.filter (fun y => z - y ∈ Sub150UntracedSector.C150 ψ0 ρ) ∧
      B'' = (bohrSet Γ ρ).filter (fun y => z - y ∈ Sub150UntracedSector.C150 ψ0 ρ) ∧
      T'' ⊆ T ∧ B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ B'' ∧
      B'' ⊆ bohrSet (insert ψ0 Γ) ρ ∧
      ((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) * (1 + 1 / 64) ≤
        (T''.card : ℝ) / (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {N k : ℕ} [NeZero N]
    {X Atilde : Fin k → Finset (ZMod N)} {δ' : ℝ}
    (_hClose151 : ∀ i j : Fin k, i < j → δ' / 4 ≤ Sub99SamplerProduct.pairDensity X Atilde i j)
    (hXne : ∀ l, (X l).Nonempty)
    (hProdCompare151 : Sub139GramBound.ProdCompare139 X Atilde)
    (hSpecSplit151 : Sub151GramSpectrum.tail151 X Atilde ≤ 1 / 2) ,
    Sub99SamplerProduct.GramProductBound X Atilde (Sub99SamplerProduct.pairDensity X Atilde)) ∧
      (∀ {x c Mr : ℝ}
    {N0 k0 : ℕ} [NeZero N0] {S0 : Finset (ZMod N0)}
    {Xb Ab : Fin k0 → Finset (ZMod N0)} {βb : Fin k0 → Fin k0 → ℝ}
    {mn : ℕ} {αb Mdblb : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hk88kf : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hRep : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
        (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2)
    (hNprime152 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N]
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N → N.Prime)
    (hIterData152 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N]
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ [Fact N.Prime],
      ∃ a0 b0 : ℕ,
        Sub149SectorIteration.Hstep149 ∧
        (∀ B' : Finset (ZMod N),
          Sub149SectorIteration.SpecCmp149 Finset.univ B') ∧
        ((b0 : ℝ) ≤ 1024
            * Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
            * Real.log (2 + Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ))))
            + 1024) ∧
        ((1 / 2 : ℝ) < (((X''.image f).card : ℝ) / (N : ℝ))
            * (33 / 32 : ℝ) ^ a0 * (1 / 2 : ℝ) ^ b0) ∧
        ((a0 : ℝ) ≤ 33
            * (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ))) + (b0 : ℝ)) + 2) ∧
        (∀ (Γ : Finset (AddChar (ZMod N) ℂ)) (B' T : Finset (ZMod N)),
          Sub149SectorIteration.Inv149 Γ B' → T ⊆ B' → T.Nonempty →
          Real.exp (-(Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
              + (b0 : ℝ))) ≤ (T.card : ℝ) / (B'.card : ℝ) ∧
          Real.exp (-(2 * (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))
              + (b0 : ℝ))))
            ≤ ((T.card : ℝ) / (N : ℝ)) * ((T.card : ℝ) / (B'.card : ℝ))) ∧
        (((X''.image f).card : ℝ) / (N : ℝ) ≤ 1 / 2) ∧
        (1 / (34 * (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 4)
          ≤ ((X''.image f).card : ℝ) / (N : ℝ)) ∧
        ((((X''.image f).card : ℝ) ≤ 64) ∨
          ((((X''.image f).card : ℝ) ^ 2
              * Real.exp (-(Sub149SectorIteration.lossL149
                  (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))) a0 b0)) / 64
            ≤ ((Sub40Midpoint.P40 (X''.image f) : ℕ) : ℝ)))) ∧
        (64 * Real.exp (Sub149SectorIteration.lossL149
            (Real.log (2 / (((X''.image f).card : ℝ) / (N : ℝ)))) a0 b0)
          ≤ (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2))
    (hN0odd : Odd N0)
    (hβb0 : ∀ i j, 0 ≤ βb i j)
    (hXbS : ∀ i, Xb i ⊆ S0) (hAbS : ∀ j, Ab j ⊆ S0)
    (hmnpos : 0 < mn) (hm : ∀ i, mn ≤ (Xb i).card)
    (hGram : Sub99SamplerProduct.GramProductBound Xb Ab βb)
    (hk88b : (2 : ℝ) ^ 88 ≤ (k0 : ℝ)) (hk2b : 2 ≤ (k0 : ℝ))
    (hMdblb1 : 1 ≤ Mdblb)
    (hlogMdblb : Real.log Mdblb ≤ 250 * Real.log (k0 : ℝ) + 700)
    (hαbpos : 0 < αb) (hαb : 1 / (34 * Mdblb ^ 4) ≤ αb) (hαble : αb ≤ 4)
    (hβbge : ∀ i j : Fin k0, i < j → αb / 4 ≤ βb i j)
    (hmlog : 2000 * (k0 : ℝ) ^ 2 * Real.log (k0 : ℝ) < Real.log (mn : ℝ)) ,
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
    {k Mdbl : ℝ}
    (hT0ne : T0.Nonempty) (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαlb : 1 / (34 * Mdbl ^ 4) ≤ (T0.card : ℝ) / (p : ℝ))
    (hlogp153 : Real.log (p : ℝ) ≤ 1050 * Real.log k)
    (hHstep : Erdos787Analytic.Sub149SectorIteration.Hstep149)
    (hSpecCmp149 : ∀ B' : Finset (ZMod p),
      Erdos787Analytic.Sub149SectorIteration.SpecCmp149 Finset.univ B')
    (hRank153 : Sub153Termination.Rank153 (p := p)) ,
    ((T0.card : ℝ) ^ 2 * Real.exp (-(363 * k)) / 64 ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(363 * k)) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T : Finset (ZMod p)}
    (hTsub : T ⊆ bohrSet Γ ρ) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * (((Γ.card : ℝ)) * ρ) ≤ 1 / 8)
    (hMcard8' : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hMax154 : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ →
      χ ∈ Sub108LocalizedGamma.signedSpan108 Γ) ,
    ((T.card : ℝ) ^ 2 * (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ))) /
        (4 * (8 : ℝ) ^ Γ.card) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
    (∃ (χ : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
      χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      B'' = (bohrSet Γ ρ).filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' = T.filter (fun y => z - y ∈ bohrSet {χ} (1 / 2 : ℝ)) ∧
      T'' ⊆ T ∧ B'' ⊆ bohrSet Γ ρ ∧ T'' ⊆ B'' ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + ‖Erdos787Analytic.fourierCoeff
            (Erdos787Analytic.densityOfSubset T) χ‖ / 16)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (((T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ)) *
          (1 + (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 64)
        ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
      (T.card : ℝ) *
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ / 256
        ≤ (B''.card : ℝ) ∧
      ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∨
    (∃ χ : AddChar (ZMod p) ℂ,
      χ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ χ ≠ 0 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) / 4 <
        ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ∧
      ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ ≤ 1 / 2 ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 2 ∧
      (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)))) / 16 <
        ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset (bohrSet Γ ρ)) χ‖) ∨
    (∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ))) < 4 ∧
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
        (((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
        ((3 / 4 : ℝ) ≤ ‖Erdos787Analytic.fourierCoeff
          (Erdos787Analytic.densityOfSubset T'') ψ‖))) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B' : Finset (ZMod p)}
    (hBsub : B' ⊆ bohrSet Γ ρ) (hsub : T ⊆ B') (hTne : T.Nonempty)
    (_hΓdis : DissociatedSet Γ)
    (hρ0 : 0 ≤ ρ)
    (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (_hβle : (T.card : ℝ) / (B'.card : ℝ) ≤ 1 / 2)
    (hUnif : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (Sub40Midpoint.ind40 T) (ψ + ψ)‖ ≤
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4) ,
    (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) *
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {k ℓ Lp : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) (hℓ : 0 ≤ ℓ) ,
    363 * k < Sub153Termination.Loss153 ℓ Lp) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev r α0 : ℝ} {T B : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hAlign : Sub159AlignedTrichotomy.AlignInv159 dev Γ B) (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hα0pos : 0 < α0) (_hα0le12 : α0 ≤ 1 / 2)
    (hαle : (T.card : ℝ) / (p : ℝ) ≤ α0)
    (_hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2) ,
    (((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
      ((Sub40Midpoint.P40 T : ℕ) : ℝ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ≤
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4 ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 16)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              (1 + (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ)) / 64)
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0 * r / 1024
            ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
          ψ0 ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ ∧
          (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ)) / 16 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∧
          ((1 / 8 : ℝ) <
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖ ∨
            α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) < 2) ∧
          ψ0 ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
            (α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 16) ∧
          B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} r) ∧
          T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
          ((T.card : ℝ) / (B.card : ℝ)) *
              ((1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ / 4) /
                (1 + ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset B) ψ0‖))
            ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (T.card : ℝ) *
              ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) ψ0‖ * r / 256
            ≤ (B''.card : ℝ) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ0 Γ) B'' ∧
          DissociatedSet (insert ψ0 Γ))
      ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
          ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) / 4 <
            ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) (ψ + ψ)‖ ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
          α0 * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) < 4 ∧
          ‖w‖ = 1 ∧
          B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
          (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} r)) ∧
          (((∀ y ∈ B'', ‖ψ y - w‖ ≤ dev) ∧
              (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
            ((∀ y ∈ B'', ‖ψ y + w‖ ≤ dev) ∧
              (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
          (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          (((T.card : ℝ) / (B.card : ℝ)) *
              ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
            ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
          ((T.card : ℝ) * r / 1024 ≤ (B''.card : ℝ)) ∧
          ((Sub40Midpoint.P40 T'' : ℕ) : ℝ) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ) ∧
          Sub159AlignedTrichotomy.AlignInv159 (dev + r) (insert ψ Γ) B'' ∧
          DissociatedSet (insert ψ Γ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    (hAlignInit : Sub160AlignedIteration.AlignInv159 (1 / 4) Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (hHstep : Sub160AlignedIteration.Hstep160)
    (hN160 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Sub160AlignedIteration.Inv160 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2) ,
    ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub160AlignedIteration.E160 (Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(Sub160AlignedIteration.E160 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    {dev0 : ℝ} (hdev00 : 0 ≤ dev0) (hdev0le : dev0 ≤ 1 / 42)
    (hAlignInit : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      dev0 Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (hN161 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Sub161HstepDischarge.Inv161 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2),
  ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub161HstepDischarge.E161 (Sub160AlignedIteration.ℓ160 T0))) / 8
    ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
  ∨ ((T0.card : ℝ) * Real.exp (-(Sub161HstepDischarge.E161 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {α0 ℓ : ℝ} {ρseq : ℕ → ℝ}
    {β α κ m M ssum tsum : ℕ → ℝ} {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstop : ∀ i, i < N → α0 * M i < 4)
    (hstep : ∀ i, i < N →
      Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i),
  (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Sub160AlignedIteration.Inv160 Γ0 Γ B)
    (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty),
  4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) ∨
    (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2) ∧
      (∀ {N k : ℕ} [NeZero N] {X Atilde : Fin k → Finset (ZMod N)}
    {δ' : ℝ}
    (_hClose163 : ∀ i j : Fin k, i < j → δ' / 4 ≤ Sub99SamplerProduct.pairDensity X Atilde i j)
    (_hProd163 : Sub139GramBound.ProdCompare139 X Atilde)
    (hGraph163 : Sub163GramDichotomy.GraphAvgOfSmall163 X Atilde)
    (hCarrier163 : Sub163GramDichotomy.CarrierOfLarge163 X Atilde),
  Sub99SamplerProduct.GramProductBound X Atilde (Sub99SamplerProduct.pairDensity X Atilde) ∨ Sub163GramDichotomy.CarrierInc163 X Atilde) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.floor (Real.exp x) < p),
  ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
    Sub42PrefixBridge.PrefixFamily
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
      ∧ (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)
      ∧ (∀ i, 0 < i → i ≤ t →
          (Z i).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
      ∧ (∀ i, 0 < i → i ≤ t →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card)) ∧
      (∀ {kf t Nb p : ℕ} [Fact p.Prime]
    (hp : 2 * Nb < p) (hNb : 0 < Nb)
    {A : Finset ℤ} {Z : ℕ → Finset ℤ} {S : Finset ℤ}
    (hZbound : ∀ i, ∀ z ∈ Z i, |z| ≤ (Nb : ℤ))
    (hA2 : ∀ i, 0 < i → i ≤ t → ∀ S' : Finset ℤ, S' ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S' A →
        Sub63QDChoice.D63 kf ≤ (Sub42PrefixBridge.stageCandidate Z i S').card)
    (hSsub : ∀ i, 0 < i → i ≤ t → S ⊆ Z (i - 1))
    (hSfree : Sub42PrefixBridge.SumFreeWrt S A)
    (ht : kf ≤ t)
    {Smod : Finset (ZMod p)} {Atilde : Fin kf → Finset (ZMod p)}
    {β : Fin kf → Fin kf → ℝ} {α Mdbl xbig : ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hXS : ∀ i : Fin kf, Sub165BlocksBridge.bridgeBlocks165 Z S p (i.val + 1) ⊆ Smod)
    (hAtildeS : ∀ j, Atilde j ⊆ Smod)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ (kf : ℝ))
    (hxbig : (kf : ℝ) ^ 13 ≤ xbig)
    (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log (kf : ℝ) + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) (hαle : α ≤ 4)
    (hβge : ∀ i j : Fin kf, i < j → α / 4 ≤ β i j)
    (hGram : Sub99SamplerProduct.GramProductBound
      (fun i : Fin kf => Sub165BlocksBridge.bridgeBlocks165 Z S p (i.val + 1)) Atilde β),
  ∃ y : Fin kf → ZMod p, Function.Injective y ∧ (∀ i, y i ∈ Smod) ∧
    ∀ i j : Fin kf, i < j →
      ∃ z ∈ Smod, y i + y j = z + z ∧ y i ≠ z ∧ y j ≠ z) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1exp166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0),
  (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0)
    {dev0 : ℝ} (hdev00 : 0 ≤ dev0) (hdev0le : dev0 ≤ 1 / 42)
    (hAlignInit : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      dev0 Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ)),
  ((T0.card : ℝ) ^ 2 * Real.exp (-(Sub168Iteration162.E162 (Sub160AlignedIteration.ℓ160 T0))) / 8
    ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
  ∨ ((T0.card : ℝ) * Real.exp (-(Sub168Iteration162.E162 (Sub160AlignedIteration.ℓ160 T0))) ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))) ∧
      (∀ {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensityDd : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ)),
  ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hk2_169 : 2 ≤ Nat.floor (oneThirteenthScale x))
    (hBnd169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensity169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (1 / (17 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4))
        * (N : ℝ) ≤ ((X''.image f).card : ℝ))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0),
  (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2),
  (((X''.image f).card : ℝ)) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (∀ {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ)),
  (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
    ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
      (¬ Sub139GramBound.ProdCompare139 Sub172ProdCompare.X172 Sub172ProdCompare.A172) ∧
      (∀ {N k : ℕ} {X Ã : Fin k → Finset (ZMod N)}
    {β : Fin k → Fin k → ℝ} (hk : 1 ≤ k)
    (hGraph172' :
      (4 : ℝ) ^ (-((k : ℤ) - 1)) * (∏ i, ((X i).card : ℝ)) *
          (∏ p : CollisionPair k, β p.i p.j) ≤
        ((Sub91SamplerGlue.prodGoodTuples X Ã).card : ℝ)),
  Sub99SamplerProduct.GramProductBound X Ã β) ∧
      (∀ {p L : ℕ} [NeZero p] [Fact p.Prime]
    (hp : 2 * (L + 1) < p) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 0 (L : ℤ))
    (hC10 : ((Finset.Icc 0 (L : ℤ)) \ A).card * 10 ≤ L + 1),
  ((A.card : ℝ)) ^ 2 / 5 ≤
    ((Sub40Midpoint.P40 (Sub71Midpoint.embedInt (p := p) A) : ℕ) : ℝ)) ∧
      (∀ {N : ℕ} (hK176 : Sub176Bonferroni.KHyp176 N)
    (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)) (past : Fin k → ZMod N),
  past ∈ Sub91SamplerGlue.prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) →
  (1 / 4 : ℝ) * (∏ j : Fin k,
      Sub99SamplerProduct.pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
      ((X (Fin.last k)).card : ℝ) ≤
    (((X (Fin.last k)).filter
      (fun x => ∀ j : Fin k,
        past j + x ∈ Sub91SamplerGlue.twoMulFinset (Ã (Fin.last k)))).card : ℝ)) ∧
      (∀ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : Finset α) (E : α → Finset β) (U : Finset β) (t : ℕ),
  ∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
      (∑ S ∈ ι.powersetCard s,
        (((U.filter fun x => ∀ j ∈ S, x ∉ E j).card : ℕ) : ℝ))
    ≤ (((U.filter fun x => ∀ i ∈ ι, x ∈ E i).card : ℕ) : ℝ)) ∧
      (¬ Erdos787Analytic.Sub169Hp1Midpoint.Mid167Hyp) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (_hTB : T ⊆ B) (hTne : T.Nonempty)
    (hsmall : ((T.card : ℝ) / (B.card : ℝ)) * (T.card : ℝ)
      ≤ 8 * (10 : ℝ) ^ (2 * Γ.card)), ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (z0 : ZMod p)
    (hBdef : B = (bohrSet Γ ρ).image (fun b => z0 + b))
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hUnifT : ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ,
      ‖fourierCoeff (Sub40Midpoint.ind40 (T.image (fun y => y - z0))) (ψ + ψ)‖ ≤
        ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
          ((((T.image (fun y => y - z0)).card : ℝ) / (p : ℝ)) ^ 2) / 4), ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((Sub40Midpoint.P40 T : ℕ) : ℝ)) ∧
      (∀ {N : ℕ} (hN : 2 ≤ N), ¬ Sub176Bonferroni.KHyp176 N) ∧
      (∀ {N : ℕ} [NeZero N] (hAvg : Sub180KHyp.AvgPerIndex180 N), ∀ (k : ℕ), 1 ≤ k → ∀ (X Ã : Fin k → Finset (ZMod N)),
      (∏ p : CollisionPair k, Sub99SamplerProduct.pairDensity X Ã p.i p.j) *
          (∏ i, ((X i).card : ℝ)) / (4 : ℝ) ^ (k - 1) ≤
        ((Sub91SamplerGlue.prodGoodTuples X Ã).card : ℝ)) ∧
      (∀ {N : ℕ} [NeZero N] (hAvg : Sub180KHyp.AvgPerIndex180 N)
    {k : ℕ} (hk : 1 ≤ k) (X Ã : Fin k → Finset (ZMod N))
    (_hÃ2 : ∀ j, 2 ≤ (Ã j).card), Sub99SamplerProduct.GramProductBound X Ã (Sub99SamplerProduct.pairDensity X Ã)) ∧
      ((1 / 4 : ℝ) * (∏ j : Fin 1,
        Sub99SamplerProduct.pairDensity Sub180KHyp.X180z3 Sub180KHyp.A180z3 (Fin.castSucc j) (Fin.last 1)) *
        ((Sub180KHyp.X180z3 (Fin.last 1)).card : ℝ) *
        ((Sub91SamplerGlue.prodGoodTuples (Sub180KHyp.X180z3 ∘ Fin.castSucc)
          (Sub180KHyp.A180z3 ∘ Fin.castSucc)).card : ℝ) ≤
      ∑ past ∈ Sub91SamplerGlue.prodGoodTuples (Sub180KHyp.X180z3 ∘ Fin.castSucc) (Sub180KHyp.A180z3 ∘ Fin.castSucc),
        (((Sub180KHyp.X180z3 (Fin.last 1)).filter
          (fun x => ∀ j : Fin 1,
            past j + x ∈ Sub91SamplerGlue.twoMulFinset (Sub180KHyp.A180z3 (Fin.last 1)))).card : ℝ)) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.floor (Real.exp x) < p), ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
      Sub42PrefixBridge.PrefixFamily
          (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
      ∧ (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)
      ∧ (∀ i, 0 < i → i ≤ t →
          (Z i).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
      ∧ (∀ i, 0 < i → i ≤ t →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card)
      ∧ Nat.floor (oneThirteenthScale x) ≤ t
      ∧ 2 ≤ t
      ∧ (t : ℝ) ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 300
      ∧ 5 * (t : ℝ)
          ≤ (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
      ∧ 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ t
          ≤ Nat.floor (Real.exp x)
      ∧ Nat.floor (Real.exp x)
          < 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ (t + 1)
      ∧ 30 ≤ Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x
      ∧ 1 ≤ Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))) ∧
      (∀ {N kf : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ))
    (hExt : Sub181HtHrep.ExtStageOrSmall181 kf X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))), Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0) ∧
      (∀ {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hProd : Sub181HtHrep.StageProdExp181 (x := x)), (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr) ∧
      (∀ {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ), (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * (((105 : ℝ) / 4) * ((Γ.card : ℝ) + 1)) ^ Γ.card *
      ((Sub108LocalizedGamma.signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card : ℝ)) ∧
      (¬ ((1009 : ℝ) ≤ (8 : ℝ) ^ (({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ)).card) *
      (((Sub108LocalizedGamma.signedSpan108 ({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))).card : ℝ)) *
      ((bohrSet ({Sub148DyadicChain.gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))
        (Erdos787Analytic.Sub160AlignedIteration.rho0160
          ({Sub148DyadicChain.gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ)))).card : ℝ)) ∧
    DissociatedSet ({Sub148DyadicChain.gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ))) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hp : 3 ^ 10 < p), ¬ ∀ ψ ∉ Sub108LocalizedGamma.signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)),
      ‖fourierCoeff (Sub40Midpoint.ind40 (Sub183HMcardHunif.tern183Z (p := p))) (ψ + ψ)‖ ≤
        (((Sub108LocalizedGamma.signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ))).card : ℝ)) *
          ((((Sub183HMcardHunif.tern183Z (p := p)).card : ℝ) / (p : ℝ)) ^ 2) / 4) ∧
      (∀ {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2), ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      DissociatedSet Γ0 ∧
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ Sub108LocalizedGamma.signedSpan108 Γ0) ∧
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 ∧
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ∧
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b))
        ⊆ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ⊆ T0 ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).Nonempty ∧
      (p : ℝ) ≤ (210 * ((Γ0.card : ℝ) + 1)) ^ Γ0.card *
        ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).card : ℝ) ∧
      ((∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ0 ∧ ψ + ψ ∈ Sub108LocalizedGamma.signedSpan108 Γ0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
            ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) / (p : ℝ))) < 82 / 21) →
        ∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ Sub108LocalizedGamma.signedSpan108 Γ0 ∧
          ((Sub108LocalizedGamma.signedSpan108 Γ0).card : ℝ) *
              ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ^ 2) / 4 <
            ‖fourierCoeff (Sub40Midpoint.ind40
              ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).image (fun y => y - z0))) (ψ + ψ)‖)) ∧
      (∀ {n : ℕ} (hn : Erdos787Analytic.Sub201FinalG.N0201 ≤ n),
          (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
              * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
            ≤ ((Erdos787Analytic.Sub200Close.hostMaxOfHost200
                (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ)) ∧
      (∀ (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
          (hFibre : Erdos787Analytic.Sub233Assembly.WeightedFibreBound233),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ (hU : ∃ K0 : ℕ, ∀ kf : ℕ, K0 ≤ kf →
          ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
            Erdos787Analytic.Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
            Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
              (8 * Real.exp (363 * (kf : ℝ)))),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ {C : ℝ} (hc : 0 < C)
          (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
          (hw : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf),
          ∃ N0 : ℕ, ∀ n ≥ N0,
            (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
                * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
              ≤ ((_root_.Sub205Gdef.g787 n : ℕ) : ℝ)) ∧
      (∀ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
          (h : Erdos787Analytic.Sub361Capstone6.KmInputs277 K63 Cprog Csize C10 Cd2 Cr Css),
          Erdos787Analytic.Sub302KmAssembly.KMInput230le265
              (Erdos787Analytic.Sub361Capstone6.Cexpl277 h)
            ∧ 0 < Erdos787Analytic.Sub361Capstone6.Cexpl277 h) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
          (p epsp K Dexp : ℝ) (kk : ℕ),
          Erdos787Analytic.Sub311SsP.LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
            p epsp K Erdos787Analytic.Sub317Sampling.C0268 Dexp kk) ∧
      (∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)}
          (hΓne : Γ.Nonempty) (hprim : ∃ γ ∈ Γ, addOrderOf γ = N),
          Nonempty (Erdos787Analytic.Sub308Mink2.SuccMinData264C266 Γ.card Γ)) ∧
      (∀ (r : ℕ),
          Real.log (Erdos787Analytic.Sub338PrimeStrong.T271Strong273 r)
            ≤ 40 * Real.log ((r : ℝ) + 2)) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
          (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
          (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
          (hregB : Erdos787Analytic.IsRegularBohr (Finset.univ.image γ) ρ)
          {X : Finset G} (hX : X.Nonempty)
          (hXB : X ⊆ Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ)
          {χ : AddChar G ℂ} (hχact : ∃ y ∈ Erdos787Analytic.coordKer γ, χ y ≠ 1)
          {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
          (hτ0coeff : τ0 ≤ ‖Erdos787Analytic.Sub296SandersRel.relCoeff264 X χ‖),
          ∀ ρ' : ℝ,
            Erdos787Analytic.Sub300RelTransfer.floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
              ρ' ≤ 2 * Erdos787Analytic.Sub300RelTransfer.floor265
                (Finset.univ.image γ) ρ τ0 X →
                Erdos787Analytic.IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
                  (0 < τ0 ^ 2 / 2 ∧
                    ((Fintype.card G : ℝ) /
                        ((Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
                      (1 + τ0 ^ 2 / 2) ≤
                      Erdos787Analytic.Sub325Iiiv2.weightedSum270 X
                        (Erdos787Analytic.bohrSet (insert χ (Finset.univ.image γ)) ρ') ∧
                    (X.card : ℝ) /
                        ((Erdos787Analytic.bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
                      1 / (1 + τ0 ^ 2 / 2))) ∧
      (∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ} {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ}
          {K63n : ℕ}
          (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : Erdos787Analytic.IsRegularBohr Γ₀ ρ)
          (hdpos : 0 < (Γ₀.card : ℝ))
          (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
          (hEta : (Y.card : ℝ)
            ≤ ((Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16)).card : ℝ))
          (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
            ≤ (Y.card : ℝ)
              / ((Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16)).card : ℝ))
          (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
          (hdbl : ((Erdos787Analytic.Sub299Ss51.sumset265 X
              (Erdos787Analytic.bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
          (hd0 : 0 ≤ d0) (hDparle : (Dpar : ℝ) ≤ d0)
          (hK63ge : 512 * Erdos787Analytic.Sub330M1aResid.Css271 + 16 ≤ (K63n : ℝ))
          (htrig : Erdos787Analytic.Sub270Km44.innerExp259
              (Erdos787Analytic.Sub276Km5.convR260
                (Erdos787Analytic.Sub270Km44.densR259 X)
                (Erdos787Analytic.Sub270Km44.densR259 Y))
              (Erdos787Analytic.Sub288Km8.subInd262 A2 (1 / 16)) ≤ 1 / 128)
          (hPof : ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ →
              Erdos787Analytic.IsRegularBohr (Γ₀ ∪ Δ) ρ' →
                ∃ P : Finset G, P.Nonempty ∧ P ⊆ Erdos787Analytic.bohrSet (Γ₀ ∪ Δ) ρ'),
          ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' P P' : Finset G)
            (z : G) (t : G),
            T ⊆ Erdos787Analytic.bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
            0 < ρ' ∧ ρ' ≤ ρ ∧ Erdos787Analytic.IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
            ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
              + 4 * (2 * Erdos787Analytic.Sub330M1aResid.Css271
                  * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
            (((ρ * ν * (1 / 2 : ℝ) ^ 2)
                / (1000000 * (Γ₀.card : ℝ) ^ 2
                  * (1 + (2 * Erdos787Analytic.Sub330M1aResid.Css271
                      * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
            (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
                / (8000000 * (Γ₀.card : ℝ) ^ 2
                  * (1 + (2 * Erdos787Analytic.Sub330M1aResid.Css271
                      * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
            (∀ t ∈ Erdos787Analytic.bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
              ‖Erdos787Analytic.convExp
                  (Erdos787Analytic.convExp
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 X)
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 Y))
                  (Erdos787Analytic.Sub292Km85Dyadic.indFun263
                    (Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16))) (x + t)
                - Erdos787Analytic.convExp
                  (Erdos787Analytic.convExp
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 X)
                    (Erdos787Analytic.Sub292Km85Dyadic.indFun263 Y))
                  (Erdos787Analytic.Sub292Km85Dyadic.indFun263
                    (Erdos787Analytic.Sub320M1a.negSublevel269 A2 (1 / 16))) x‖ ≤
                4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
                  * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
            ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 ∧
            0 < ν ∧ ν ≤ 1
              ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
            P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            Erdos787Analytic.Sub270Km44.innerExp259
              (Erdos787Analytic.Sub270Km44.densR259 P')
              (Erdos787Analytic.Sub288Km8.subInd262 A2 (1 / 16)) ≤ 1 / 64) ∧
      (∀ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
          (h : Erdos787Analytic.Sub302KmAssembly.KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css),
          Erdos787Analytic.Sub302KmAssembly.KMInput230le265
              (Erdos787Analytic.Sub302KmAssembly.Cexpl265 h)
            ∧ 0 < Erdos787Analytic.Sub302KmAssembly.Cexpl265 h) :=
  by
    have hA := one_thirteenth_cumulative_A174 hx hy hxbig hC0 hC htransfer P β hβ0 k hP S hS w hw0 hw1 E hE hp hK0 hζ hmoment hKζ Z hσ hmgf p ht' v hlam hZ hmean hv hvupper S' ha5 ht h2v ht2 heps0 heps1 haa hkk0 hd hc hpair hvar hsum hkk fH heta gH aH rH
    have hB := one_thirteenth_cumulative_B174 hx hy hxbig hC0 hC htransfer P β hβ0 k hP S hS w hw0 hw1 E hE hp hK0 hζ hmoment hKζ Z hσ hmgf p ht' v hlam hZ hmean hv hvupper S' ha5 ht h2v ht2 heps0 heps1 haa hkk0 hd hc hpair hvar hsum hkk fH heta gH aH rH
    exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hB⟩
end Erdos787Analytic
