import Erdos787Analytic.Sub273Retention
import Erdos787Analytic.Sub251SummedEquid
import Erdos787Analytic.Sub183HmcardHunif
import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub161HstepDischarge

/-!
# Sub260 (scratch): init-maximality vs uniform per-refined-class densities

Scratch only: `C:\Temp\opencode\sub260_initmax_equid.lean`
(+ `sub260_initmax_numeric.py`).  Built against in-tree oleans
(Sub273Retention, Sub251SummedEquid, Sub249ReachDense, Sub260CarryLP,
Sub196InitCases, Sub160AlignedIteration); no in-tree file edited.
Verify with `lake env lean C:\Temp\opencode\sub260_initmax_equid.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict: init-maximality alone does NOT give the uniform densities

1. **Init maximality verbatim** (`Sub160AlignedIteration.init160`,
   `Sub160AlignedIteration.lean:1488-1489`; restated in
   `Sub190InitMid.InitMid167` components (2)-(3) at
   `Sub190InitMid.lean:120-123` and `Sub196InitCases.InitPkg196` at
   `Sub196InitCases.lean:688-690`): with `Γ₀` maximal dissociated in
   `Spec_{1/2}(T₀)` (via `exists_maximal_dissociated_spec_span154`,
   `Sub160:1505-1506`),
   `∀ χ, (1/2:ℝ) < ‖fourierCoeff (densityOfSubset T₀) χ‖ → χ ∈ signedSpan108 Γ₀`,
   i.e. contrapositively `‖μ̂_{T₀} χ‖ ≤ 1/2` for `χ ∉ signedSpan108 Γ₀`
   (`norm_le_half_of_not_mem_signedSpan260` below; `signedSpan108`
   = signed sums `MidpointCount.lean:2414-2416`, for `Γ₀={γ}` the set
   `{0,γ,-γ}`).  Spec (component (2)): `∀ γ ∈ Γ₀, 1/2 < ‖μ̂_{T₀} γ‖`.
   `Γ₀.card ≤ 8·ℓ160 T₀` with `ℓ160 T₀ = log(2/α₀)` (`Sub160:129-130`),
   `rho0160 Γ₀ = 1/(42(|Γ₀|+1))` (`Sub160:119-121`),
   `Binit = (bohrSet Γ₀ (rho0160 Γ₀)).image (fun b => z₀ + b)` for the
   maximising translate `z₀` of `init160`'s proof (`Sub160:1491-1495`);
   `Tinit = T₀ ∩ Binit`.  `Reach249` (`Sub249ReachDense.lean:659-721`)
   keeps only `DissociatedSet Γ₀`, `Inv161 Γ₀ Γ₀ Binit`, `α₀ ≤ 1/2`,
   `Tinit.Nonempty` at the base and evolves by `stepFilter`/`stepHalf`
   (insert `ψ`, centre `zc ψ = z`, radius `rc ψ = radius160 Γ₀ Γ/2`
   with `radius160 Γ₀ Γ = rho0160 Γ₀ / 2^{|Γ|-|Γ₀|}`, `Sub160:124-126`;
   half also filters by the side condition, `H` inserted).  Components
   (2),(3) (spec/maximality) and the maximising property of `z₀` are
   discarded: `iteration162` (`Sub168Iteration162.lean:345-359`) does
   not even list them as hypotheses.  Classes: `classKey249`
   (`Sub249:1008-1012`, `(q249 mod 2, val mod 2)` per `γ∈Γ`),
   `refKey256` (`Sub260CarryLP.lean:68-72`, mod 4).  By
   `tr_eq_inter259` (`Sub273Retention.lean:122-129`, `Tr = T₀ ∩ B`).

2. **Two independent obstructions to closing via
   `summedIntMid_of_uniform259`** (`Sub273Retention.lean:969-986`,
   hypotheses `hD`/`hC` uniform `β'` per refined/coarse class and
   `hcoeffβ : β³·2^d/256 ≤ β'² − 4^d(1−β')`, `β=|Tr|/|B|`, `d=|Γ|`):

   (a) *`β' ≤ β` always* (`beta'_le_beta260`): summing `hD` over all
   refined classes gives `β'|B| ≤ |Tr|`.  Hence (coefficient
   `f_d(x)=x²−4^d(1−x)` is strictly increasing on `x≥0`,
   `coeff_mono260`) if `f_d(β) < β³2^d/256` then **no** `β'` can
   satisfy `hD`+`hcoeffβ`, for any `T₀` whatsoever
   (`no_uniform260`).  At `d=1` this kills every `β ≤ 4/5`
   (`no_uniform_d1_of_beta_le_four_fifths260`), in particular
   `β=3/4, 51/100` (`β'_need(0.75,1)=0.82901 > β`); the exact
   thresholds `β*_d` with `f_d(β*_d)=β*_d³2^d/256` are
   `β*_1≈0.829214`, `β*_2≈0.945009`, `β*_3≈0.985298` (numerics).
   For `β > β*_d` one needs `β' ∈ [β'_need(β,d), β]`, a window of
   width `β − β'_need` (`≈0.071` at `d=1,β=0.9`).

   (b) *Maximality allows an empty refined class*
   (`maximality_empty_class260`): deleting one refined class
   `B_{D₀}` (`|B_{D₀}|/|T₀| ~ 10⁻³`) from a base set `T₀ ⊇ B` whose
   spectrum has margin `δ` off `signedSpan108 Γ₀`
   (`‖μ̂_{T₀}χ‖ ≤ 1/2−δ`) and at `γ` preserves maximality verbatim
   and spec provided `(3/2)|B_{D₀}| ≤ δ|T₀|` (perturbation lemmas
   `norm_muHat_sdiff_le260`/`_ge260`, via
   `μ̂_U χ = |U|⁻¹Σ_{x∈U}conj(χx)`,
   `fourierCoeff_densityOfSubset_eq260`), while the resulting
   trace has `(T₀∩B)_{D₀} = ∅`, `β > 1/2` (if `2|B_{D₀}|<|B|`), so
   every uniform `β'` (with `0≤β'`) equals `0` and `hcoeffβ` is
   impossible (`f_d(0) = −4^d < 0 ≤ β³2^d/256`).  The state is a
   genuine `Reach249` base state (`reach249_s0_modified260`,
   `γ`-singleton `s=0` as in Sub251 `reach249_s0_of_subset251`).
   Numerically at `p=10000019`, `d=1`, `Γ₀={γ_k}`,
   `k∈{1,7,1429,3336}`: centred dilated interval `α≈0.45` has
   `|μ̂(γ)|=0.698647`, `max_{m≥2}|μ̂|=0.210086` (Dirichlet formula,
   all `m`), so `δ≈0.29` against `(3/2)|B_{D₀}|/|T₀|≈0.0008`;
   deleting the largest refined class gives `β∈[0.875,0.937]`,
   `β'_min=0`, and perturbed bounds `off-span ≤0.2114`,
   `at γ ≥0.6983`.  Direct FFT of the modified set at
   `p=10007` (`k=1,7`) and `p=100003` confirms
   (`max_off=0.211, μ̂(γ)=0.698`).  `d=2` spot
   (`Γ₀={ζ,ζ²}`, `α≈0.29` interval: `μ̂₁=0.867, μ̂₂=0.532`,
   off-span `{m≥4}` max `0.217`) likewise gives `β'_min=0` at
   `β≈0.875` vs need `0.9449`.

3. **Equidistribution remark.** `refKey256` is *not* a group
   homomorphism `ZMod p → (ZMod 4)^{2d}`: `val_γ(x)=(x−zcγ).val` is
   the lift to `[0,p)`, and `val(x+y) ∈ {val x+val y, val x+val y−p}`
   (carry; `p` odd flips parity), while `q_γ` is the complementary
   quotient in `p·q+sval = k·val`.  So `B_D` are (unions of)
   Bohr-fibre-like level sets, not cosets; there is no annihilator
   argument.  One-character maximality controls
   `⟨1_{T₀}, χ⟩` for single `χ`, whereas `|T₀∩B_D| = ⟨1_{T₀},1_{B_D}⟩`
   needs the whole Fourier expansion of `1_{B_D}` (Parseval mass
   `p/|B_D|` spread over all frequencies) — the perturbation bound
   above is sharp in the sense that `(3/2)|B_{D₀}| ≤ δ|T₀|` is
   satisfied with three orders of magnitude to spare.  Even
   unmodified shifted intervals (maximality held with equality of
   magnitudes) have `β'_min` far below `β'_need` for `β<β*_d`
   (table in the `.md` report); for `k=1` the refined classes are
   `θ`-sign halves (`q mod 2` determines `sign θ`), so a shifted
   interval at `β=0.51` has `β'_min(refined)=0.0198`.

**Exact remaining gap.** Via `summedIntMid_of_uniform259` one would
need, from maximality (plus whatever else), a uniform
`β' ≥ β'_need(β,d) = (−4^d+√(4^{2d}+4(4^d+β³2^d/256)))/2`.
Maximality+spec+`α₀≤1/2`+`β>1/2` deliver only `β'=0` in the
counterexample, and for `β<β*_d` even `β'=β` (perfect
equidistribution) is below `β'_need`.  So the uniform-density route
is closed only possibly for `β>β*_d` *and* with an additional input
strictly stronger than init-maximality (e.g. the maximising-translate
property of `init160`'s `z₀`, which is not a component of the
`init160` conclusion package nor of `Reach249`, or a direct
per-class retention argument).  The wrapper
`summedIntMid_of_initMaximality_uniform260` records the exact
conditional form: maximality is *unused* in
`summedIntMid_of_uniform259`; everything rides on `hD`/`hC`/`hcoeffβ`.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub249ReachDense
open Erdos787Analytic.Sub251SummEquid
open Erdos787Analytic.Sub260CarryLP
open Erdos787Analytic.Sub273Retention
open Erdos787Analytic.Sub160AlignedIteration
open Erdos787Analytic.Sub161HstepDischarge

namespace Erdos787Analytic.Sub275InitMaxEquid

set_option maxHeartbeats 1600000

/-! ## §1. Init maximality verbatim, contrapositive form -/

/-- **Maximality, contrapositive form**
(`norm_le_half_of_not_mem_signedSpan260`): component (3) of
`init160` (`Sub160AlignedIteration.lean:1488-1489`) says
`∀ χ, 1/2 < ‖μ̂_{T₀} χ‖ → χ ∈ signedSpan108 Γ₀`; hence
`χ ∉ signedSpan108 Γ₀ → ‖μ̂_{T₀} χ‖ ≤ 1/2`. -/
theorem norm_le_half_of_not_mem_signedSpan260 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (hmax : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0)
    {χ : AddChar (ZMod p) ℂ} (hχ : χ ∉ signedSpan108 Γ0) :
    ‖fourierCoeff (densityOfSubset T0) χ‖ ≤ 1 / 2 := by
  by_contra h
  push_neg at h
  exact hχ (hmax χ h)

/-- The maximality component extracted from `InitPkg196`
(`Sub196InitCases.lean:688-690`, verbatim the `init160` component (3)). -/
theorem initPkg_maximality260 {p : ℕ} [Fact p.Prime]
    {T0 : Finset (ZMod p)} {Γ0 : Finset (AddChar (ZMod p) ℂ)} {z0 : ZMod p}
    (hpkg : InitPkg196 T0 Γ0 z0) :
    ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0 :=
  hpkg.2.2.1

/-! ## §2. Fourier coefficient of a subset density, perturbation bounds -/

/-- `μ̂_U χ = |U|⁻¹ Σ_{x∈U} conj(χ x)` for `U` nonempty. -/
theorem fourierCoeff_densityOfSubset_eq260 {p : ℕ} [Fact p.Prime]
    {U : Finset (ZMod p)} (hU : U.Nonempty) (χ : AddChar (ZMod p) ℂ) :
    fourierCoeff (densityOfSubset U) χ =
      ((U.card : ℂ))⁻¹ * ∑ x ∈ U, (starRingEnd ℂ) (χ x) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hpC : ((p : ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hUC : ((U.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hU).ne'
  have hterm : ∀ x : ZMod p,
      (if x ∈ U then (Fintype.card (ZMod p) : ℂ) / (U.card : ℂ) else 0) *
        (starRingEnd ℂ) (χ x) =
      if x ∈ U then ((p : ℂ) / (U.card : ℂ)) * (starRingEnd ℂ) (χ x) else 0 := by
    intro x
    rw [ZMod.card p]
    split_ifs <;> simp
  unfold fourierCoeff densityOfSubset
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.mul_sum]
  rw [ZMod.card p]
  field_simp

/-- `|U|·‖μ̂_U χ‖ = ‖Σ_{x∈U} conj(χ x)‖`. -/
theorem card_mul_norm_muHat260 {p : ℕ} [Fact p.Prime]
    {U : Finset (ZMod p)} (hU : U.Nonempty) (χ : AddChar (ZMod p) ℂ) :
    (U.card : ℝ) * ‖fourierCoeff (densityOfSubset U) χ‖ =
      ‖∑ x ∈ U, (starRingEnd ℂ) (χ x)‖ := by
  have hcard : (0 : ℝ) < (U.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hU
  rw [fourierCoeff_densityOfSubset_eq260 hU χ, norm_mul]
  have hinv : ‖((U.card : ℂ))⁻¹‖ = ((U.card : ℝ))⁻¹ := by simp
  rw [hinv, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]

/-- `‖Σ_{x∈S} conj(χ x)‖ ≤ |S|`. -/
theorem norm_sum_conj_le260 {p : ℕ} [Fact p.Prime]
    (χ : AddChar (ZMod p) ℂ) (S : Finset (ZMod p)) :
    ‖∑ x ∈ S, (starRingEnd ℂ) (χ x)‖ ≤ (S.card : ℝ) := by
  refine le_trans (norm_sum_le S (fun x => (starRingEnd ℂ) (χ x))) ?_
  have h1 : ∀ x ∈ S, ‖(starRingEnd ℂ) (χ x)‖ = (1 : ℝ) := by
    intro x _
    exact (Complex.norm_conj (χ x)).trans (AddChar.norm_apply χ x)
  rw [Finset.sum_congr rfl h1]
  simp

/-- **Perturbation upper bound**: deleting `S ⊆ T` changes `μ̂` by at
most `(|T|‖μ̂_T χ‖ + |S|)/|T∖S|`. -/
theorem norm_muHat_sdiff_le260 {p : ℕ} [Fact p.Prime]
    {T S : Finset (ZMod p)} (hST : S ⊆ T) (hT' : (T \ S).Nonempty)
    (χ : AddChar (ZMod p) ℂ) :
    ‖fourierCoeff (densityOfSubset (T \ S)) χ‖ ≤
      ((T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) χ‖ + (S.card : ℝ)) /
        ((T \ S).card : ℝ) := by
  have hT : T.Nonempty := hT'.mono Finset.sdiff_subset
  have hpos : (0 : ℝ) < ((T \ S).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT'
  have hsum : (∑ x ∈ T \ S, (starRingEnd ℂ) (χ x)) =
      (∑ x ∈ T, (starRingEnd ℂ) (χ x)) - (∑ x ∈ S, (starRingEnd ℂ) (χ x)) := by
    have h := Finset.sum_sdiff (f := fun x => (starRingEnd ℂ) (χ x)) hST
    exact eq_sub_of_add_eq h
  have hnorm : ‖fourierCoeff (densityOfSubset (T \ S)) χ‖ =
      ‖∑ x ∈ T \ S, (starRingEnd ℂ) (χ x)‖ / ((T \ S).card : ℝ) := by
    have h := card_mul_norm_muHat260 hT' χ
    rw [← h]
    field_simp
  rw [hnorm, div_le_iff₀ hpos, div_mul_cancel₀ _ hpos.ne']
  refine le_trans (b := ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖ +
    ‖∑ x ∈ S, (starRingEnd ℂ) (χ x)‖) ?_ ?_
  · rw [hsum]; exact norm_sub_le _ _
  · have hTnorm := card_mul_norm_muHat260 hT χ
    have hSnorm := norm_sum_conj_le260 χ S
    linarith [hTnorm, hSnorm]

/-- **Perturbation lower bound**: `‖μ̂_{T∖S} χ‖ ≥ (|T|‖μ̂_T χ‖ − |S|)/|T∖S|`. -/
theorem norm_muHat_sdiff_ge260 {p : ℕ} [Fact p.Prime]
    {T S : Finset (ZMod p)} (hST : S ⊆ T) (hT' : (T \ S).Nonempty)
    (χ : AddChar (ZMod p) ℂ) :
    ((T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) χ‖ - (S.card : ℝ)) /
        ((T \ S).card : ℝ) ≤
      ‖fourierCoeff (densityOfSubset (T \ S)) χ‖ := by
  have hT : T.Nonempty := hT'.mono Finset.sdiff_subset
  have hpos : (0 : ℝ) < ((T \ S).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT'
  have hsum : (∑ x ∈ T, (starRingEnd ℂ) (χ x)) =
      (∑ x ∈ T \ S, (starRingEnd ℂ) (χ x)) + (∑ x ∈ S, (starRingEnd ℂ) (χ x)) :=
    (Finset.sum_sdiff (f := fun x => (starRingEnd ℂ) (χ x)) hST).symm
  have hnorm : ‖fourierCoeff (densityOfSubset (T \ S)) χ‖ =
      ‖∑ x ∈ T \ S, (starRingEnd ℂ) (χ x)‖ / ((T \ S).card : ℝ) := by
    have h := card_mul_norm_muHat260 hT' χ
    rw [← h]
    field_simp
  rw [hnorm, div_le_iff₀ hpos, div_mul_cancel₀ _ hpos.ne']
  have htri : ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖ ≤
      ‖∑ x ∈ T \ S, (starRingEnd ℂ) (χ x)‖ +
        ‖∑ x ∈ S, (starRingEnd ℂ) (χ x)‖ := by
    rw [hsum]; exact norm_add_le _ _
  have hTnorm := card_mul_norm_muHat260 hT χ
  have hSnorm := norm_sum_conj_le260 χ S
  linarith [hTnorm.le, hSnorm]

/-- Real card of a difference: `(|T∖S| : ℝ) = |T| − |S|` for `S ⊆ T`. -/
theorem card_sdiff_real260 {T S : Finset (ZMod p)} (hST : S ⊆ T) :
    (((T \ S).card : ℕ) : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST,
    Nat.cast_sub (Finset.card_le_card hST)]

/-- **Maximality survives deletion under the margin condition**
`(3/2)|S| ≤ δ|T|`: if `‖μ̂_T χ‖ ≤ 1/2 − δ` then
`‖μ̂_{T∖S} χ‖ ≤ 1/2`. -/
theorem norm_muHat_sdiff_le_half260 {p : ℕ} [Fact p.Prime]
    {T S : Finset (ZMod p)} (hST : S ⊆ T) (hT' : (T \ S).Nonempty)
    {δ : ℝ} (hsmall : (3 / 2 : ℝ) * (S.card : ℝ) ≤ δ * (T.card : ℝ))
    (χ : AddChar (ZMod p) ℂ)
    (hχbound : ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 - δ) :
    ‖fourierCoeff (densityOfSubset (T \ S)) χ‖ ≤ 1 / 2 := by
  have hpos : (0 : ℝ) < ((T \ S).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT'
  refine le_trans (norm_muHat_sdiff_le260 hST hT' χ) ?_
  rw [div_le_iff₀ hpos, card_sdiff_real260 hST]
  have hTnn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hχbound hTnn
  nlinarith [hmul, hsmall]

/-- **Spec at `γ` survives deletion** under the quantitative margin
`(1/2)|T∖S| < |T|·‖μ̂_T γ‖ − |S|`. -/
theorem norm_muHat_sdiff_gt_half260 {p : ℕ} [Fact p.Prime]
    {T S : Finset (ZMod p)} (hST : S ⊆ T) (hT' : (T \ S).Nonempty)
    {γ : AddChar (ZMod p) ℂ}
    (hspec : (1 / 2 : ℝ) * ((T \ S).card : ℝ) <
      (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) γ‖ - (S.card : ℝ)) :
    (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset (T \ S)) γ‖ := by
  have hpos : (0 : ℝ) < ((T \ S).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT'
  refine lt_of_lt_of_le ?_ (norm_muHat_sdiff_ge260 hST hT' γ)
  exact (lt_div_iff₀ hpos).mpr hspec

/-! ## §3. `β' ≤ β`, coefficient monotonicity, impossibility below threshold -/

/-- The refined classes partition any finset: `Σ_D |B_D| = |B|`. -/
theorem sum_card_filter_refKey260 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    (B : Finset (ZMod p)) :
    (∑ D : Γ → ZMod 4 × ZMod 4,
      ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)) = (B.card : ℝ) := by
  have hterm : ∀ D : Γ → ZMod 4 × ZMod 4,
      ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) =
        ∑ a ∈ B, (if refKey256 Γ zc a = D then (1 : ℝ) else 0) := by
    intro D
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun D _ => hterm D), Finset.sum_comm]
  have hinner : ∀ a : ZMod p,
      (∑ D : Γ → ZMod 4 × ZMod 4,
        (if refKey256 Γ zc a = D then (1 : ℝ) else 0)) = 1 := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  simp

/-- **Any uniform refined density satisfies `β' ≤ β = |Tr|/|B|`**
(summing `hD` over the partition). -/
theorem beta'_le_beta260 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B Tr : Finset (ZMod p)} (hB : B.Nonempty) {β' : ℝ}
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ≤
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)) :
    β' ≤ (Tr.card : ℝ) / (B.card : ℝ) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  rw [le_div_iff₀ hBpos]
  have hsumB := sum_card_filter_refKey260 (Γ := Γ) (zc := zc) B
  have hsumTr := sum_card_filter_refKey260 (Γ := Γ) (zc := zc) Tr
  have hle : β' * (∑ D : Γ → ZMod 4 × ZMod 4,
        ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ)) ≤
      ∑ D : Γ → ZMod 4 × ZMod 4,
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun D _ => hD D
  rw [hsumB, hsumTr] at hle
  exact hle

/-- The fiber coefficient `f_d(x) = x² − 4^d(1−x)` is monotone on `x ≥ 0`. -/
theorem coeff_mono260 {d : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 - (4 : ℝ) ^ d * (1 - x) ≤ y ^ 2 - (4 : ℝ) ^ d * (1 - y) := by
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ d := pow_nonneg (by norm_num) _
  have hprod : (0 : ℝ) ≤ (y - x) * (y + x + (4 : ℝ) ^ d) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  nlinarith [hprod]

/-- **Impossibility of the uniform route below threshold**
(`no_uniform260`): if `f_d(β) < β³2^d/256` for `β=|Tr|/|B|`,
`d=|Γ|`, then `hD` (for any `β' ≥ 0`) and `hcoeffβ` are jointly
unsatisfiable — regardless of maximality, Reach249, or `T₀`. -/
theorem no_uniform260 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {zc : AddChar (ZMod p) ℂ → ZMod p}
    {B Tr : Finset (ZMod p)} (hB : B.Nonempty) {β' : ℝ} (hβ'0 : 0 ≤ β')
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ≤
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256) ≤
      β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
    (hlt : ((Tr.card : ℝ) / (B.card : ℝ)) ^ 2 -
        (4 : ℝ) ^ Γ.card * (1 - (Tr.card : ℝ) / (B.card : ℝ)) <
      ((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256) :
    False := by
  have hβ'le := beta'_le_beta260 hB hD
  have hmono := coeff_mono260 (d := Γ.card) hβ'0 hβ'le
  linarith [hmono, hcoeffβ, hlt]

/-- At `d=1`, every `β ≤ 4/5` is below threshold: the uniform route
(`summedIntMid_of_uniform259` hypotheses) is unsatisfiable. -/
theorem no_uniform_d1_of_beta_le_four_fifths260 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hΓ : Γ.card = 1)
    {zc : AddChar (ZMod p) ℂ → ZMod p} {B Tr : Finset (ZMod p)}
    (hB : B.Nonempty) {β' : ℝ} (hβ'0 : 0 ≤ β')
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ≤
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256) ≤
      β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
    (hβ0 : (0 : ℝ) ≤ (Tr.card : ℝ) / (B.card : ℝ))
    (hβle : (Tr.card : ℝ) / (B.card : ℝ) ≤ 4 / 5) :
    False := by
  refine no_uniform260 hB hβ'0 hD hcoeffβ ?_
  rw [hΓ]
  set β : ℝ := (Tr.card : ℝ) / (B.card : ℝ) with hβdef
  have hsq : β ^ 2 ≤ (4 / 5) * β := by
    have h := mul_le_mul_of_nonneg_left hβle hβ0
    nlinarith [h]
  have hcube : (0 : ℝ) ≤ β ^ 3 := pow_nonneg hβ0 3
  norm_num only [pow_one]
  nlinarith [hsq, hcube, hβle]

/-- The assignment's example `d=1`, `β=3/4`: no uniform `β'` exists
(needed `β' ≳ 0.829 > β = 3/4 ≥ β'`). -/
theorem no_uniform_d1_beta_three_quarters260 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hΓ : Γ.card = 1)
    {zc : AddChar (ZMod p) ℂ → ZMod p} {B Tr : Finset (ZMod p)}
    (hB : B.Nonempty) {β' : ℝ} (hβ'0 : 0 ≤ β')
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ≤
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256) ≤
      β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β'))
    (hβ : (Tr.card : ℝ) / (B.card : ℝ) = 3 / 4) :
    False :=
  no_uniform_d1_of_beta_le_four_fifths260 hΓ hB hβ'0 hD hcoeffβ
    (by rw [hβ]; norm_num) (by rw [hβ]; norm_num)

/-! ## §4. Reach249 `s=0` state for a modified set, and the counterexample -/

/-- `s=0` Reach249 base state with `Γ₀={γ}`, arbitrary centre `z0`
and initial set `T'` (the `Inv161` argument is Sub251's
`reach249_s0_of_subset251` pattern). -/
theorem reach249_s0_modified260 {p : ℕ} [Fact p.Prime]
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) (z0 : ZMod p)
    {T' : Finset (ZMod p)}
    (hα : ((T'.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hne : (T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
      (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image
        (fun b => z0 + b)).Nonempty) :
    Reach249 ({γ} : Finset (AddChar (ZMod p) ℂ)) T'
      ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
      (T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
      (fun _ => z0) (fun _ => rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))
      (fun _ => 1) (fun _ => 0) (fun _ => true) ∅
      ({γ} : Finset (AddChar (ZMod p) ℂ))
      ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
      (T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)) := by
  refine Reach249.base z0 rfl rfl
    (Erdos787Analytic.Sub183HMcardHunif.dissociatedSet_singleton183 hγ) ?_ hα hne
  refine ⟨Erdos787Analytic.Sub183HMcardHunif.dissociatedSet_singleton183 hγ,
    Finset.Subset.refl _, 1 / 42, by norm_num, ?_, ?_⟩
  · rw [Erdos787Analytic.Sub161HstepDischarge.devBound161_self]
  · exact Erdos787Analytic.Sub169Hp1Midpoint.align159_init169

/-- **Counterexample: init-maximality + spec + `α₀≤1/2` + dense `β>1/2`
+ genuine Reach249 `s=0` state, but an empty refined class.**
Starting from any base `T₀ ⊇ Binit` (the init Bohr translate at
`Γ₀={γ}`, centre `z0`) whose spectrum has margin `δ` off
`signedSpan108 {γ}` and quantitative margin at `γ`, deleting the
refined class `B_{D₀}` (with `(3/2)|B_{D₀}| ≤ δ|T₀|` and
`2|B_{D₀}| < |Binit|`) yields `T' = T₀ ∖ B_{D₀}` satisfying
init160 components (2) spec, (3) maximality verbatim, density
`|T'|/p ≤ 1/2`, dense trace `β > 1/2`, a `Reach249` base state,
yet `(T'∩Binit)_{D₀} = ∅`; consequently the only uniform `β'`
(`0≤β'`, `hD` form) is `0` and `hcoeffβ` fails.  The numeric
instance (`p=10000019`, dilated interval) is in the `.md` report. -/
theorem maximality_empty_class260 {p : ℕ} [Fact p.Prime]
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) (z0 : ZMod p)
    {T : Finset (ZMod p)} (hαT : ((T.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    {δ : ℝ}
    (hoff : ∀ χ : AddChar (ZMod p) ℂ, χ ∉ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ)) →
      ‖fourierCoeff (densityOfSubset T) χ‖ ≤ 1 / 2 - δ)
    {D0 : ({γ} : Finset (AddChar (ZMod p) ℂ)) → ZMod 4 × ZMod 4}
    (hTB : (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b) ⊆ T)
    (hDne : (((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
        (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
      (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)).Nonempty)
    (hDsmall : (3 / 2 : ℝ) *
        ((((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
        (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)).card : ℝ)
      ≤ δ * (T.card : ℝ))
    (hDhalf : 2 * (((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
        (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)).card
      < ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).card)
    (hspec : (1 / 2 : ℝ) *
        (((T \ ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
        (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0))).card : ℝ)
      < (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) γ‖ -
        ((((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
        (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)).card : ℝ)) :
    ∃ T' : Finset (ZMod p),
      Reach249 ({γ} : Finset (AddChar (ZMod p) ℂ)) T'
        ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
        (T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
        (fun _ => z0) (fun _ => rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))
        (fun _ => 1) (fun _ => 0) (fun _ => true) ∅
        ({γ} : Finset (AddChar (ZMod p) ℂ))
        ((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b))
        (T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T') χ‖ →
        χ ∈ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ))) ∧
      (∀ γ' ∈ ({γ} : Finset (AddChar (ZMod p) ℂ)), (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T') γ'‖) ∧
      (((T'.card : ℝ) / (p : ℝ)) ≤ 1 / 2) ∧
      ((1 / 2 : ℝ) < (((T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).card : ℝ) /
        (((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).card : ℝ))) ∧
      (((T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
          (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
        (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)) = ∅) ∧
      (∀ β' : ℝ, 0 ≤ β' →
        (∀ D : ({γ} : Finset (AddChar (ZMod p) ℂ)) → ZMod 4 × ZMod 4,
          β' * ((((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
            (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ) ≤
          ((((T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
            (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ))) →
        β' = 0) ∧
      ¬ ∃ β' : ℝ, 0 ≤ β' ∧ β' ≤ 1 ∧
        (∀ D : ({γ} : Finset (AddChar (ZMod p) ℂ)) → ZMod 4 × ZMod 4,
          β' * ((((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
            (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ) ≤
          ((((T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).filter
            (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ))) ∧
        ((((T' ∩ (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).card : ℝ) /
          (((bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
            (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b)).card : ℝ)) ^ 3 *
          (2 : ℝ) ^ (({γ} : Finset (AddChar (ZMod p) ℂ))).card / 256 ≤
        β' ^ 2 - (4 : ℝ) ^ (({γ} : Finset (AddChar (ZMod p) ℂ))).card * (1 - β')) := by
  classical
  set Binit : Finset (ZMod p) := (bohrSet ({γ} : Finset (AddChar (ZMod p) ℂ))
      (rho0160 ({γ} : Finset (AddChar (ZMod p) ℂ)))).image (fun b => z0 + b) with hBdef
  set S : Finset (ZMod p) := Binit.filter
    (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0) with hSdef
  set T' : Finset (ZMod p) := T \ S with hT'def
  have hSB : S ⊆ Binit := Finset.filter_subset _ _
  have hST : S ⊆ T := hSB.trans hTB
  have hBne : Binit.Nonempty := hDne.mono hSB
  have hSposR : (0 : ℝ) < (S.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hDne
  have hBposR : (0 : ℝ) < (Binit.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hBSne : (Binit \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard : (Binit \ S).card = Binit.card - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSB]
    rw [hempty] at hcard
    simp only [Finset.card_empty] at hcard
    omega
  have hT'ne : T'.Nonempty := by
    refine hBSne.mono ?_
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hTB hx.1, hx.2⟩
  -- maximality and spec for T'
  have hoff' : ∀ χ : AddChar (ZMod p) ℂ,
      χ ∉ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ)) →
      ‖fourierCoeff (densityOfSubset T') χ‖ ≤ 1 / 2 := by
    intro χ hχ
    exact norm_muHat_sdiff_le_half260 hST hT'ne hDsmall χ (hoff χ hχ)
  have hmax' : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T') χ‖ →
      χ ∈ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ)) := by
    intro χ hχlt
    by_contra hnot
    exact absurd hχlt (not_lt.mpr (hoff' χ hnot))
  have hspec' : (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T') γ‖ :=
    norm_muHat_sdiff_gt_half260 hST hT'ne hspec
  -- density of T'
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα' : ((T'.card : ℝ) / (p : ℝ)) ≤ 1 / 2 := by
    refine le_trans ?_ hαT
    rw [div_le_iff₀ hpposR, div_mul_cancel₀ _ hpposR.ne']
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  -- Tr' = T' ∩ Binit = Binit \ S
  have hTr'eq : T' ∩ Binit = Binit \ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, hT'def]
    constructor
    · rintro ⟨⟨-, hxS⟩, hxB⟩
      exact ⟨hxB, hxS⟩
    · rintro ⟨hxB, hxS⟩
      exact ⟨⟨hTB hxB, hxS⟩, hxB⟩
  have hTr'ne : (T' ∩ Binit).Nonempty := hTr'eq ▸ hBSne
  have hβdense : (1 / 2 : ℝ) <
      ((T' ∩ Binit).card : ℝ) / (Binit.card : ℝ) := by
    rw [hTr'eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hSB]
    have hcast : (((Binit.card - S.card : ℕ)) : ℝ) =
        (Binit.card : ℝ) - (S.card : ℝ) :=
      Nat.cast_sub (Finset.card_le_card hSB)
    rw [hcast, lt_div_iff₀ hBposR]
    have hDhalfR : (2 : ℝ) * (S.card : ℝ) < (Binit.card : ℝ) := by
      exact_mod_cast hDhalf
    linarith
  have hTrD0 : ((T' ∩ Binit).filter
      (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D0)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hxT', hxB⟩, hxD⟩
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxB, hxD⟩
    exact (Finset.mem_sdiff.mp hxT').2 hxS
  have hβ'zero : ∀ β' : ℝ, 0 ≤ β' →
      (∀ D : ({γ} : Finset (AddChar (ZMod p) ℂ)) → ZMod 4 × ZMod 4,
        β' * ((Binit.filter
          (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ) ≤
        (((T' ∩ Binit).filter
          (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ)) →
      β' = 0 := by
    intro β' hβ'0 hD'
    have h := hD' D0
    rw [hTrD0] at h
    simp only [Finset.card_empty, Nat.cast_zero] at h
    have hβ'le : β' ≤ 0 := by
      by_contra hc
      push_neg at hc
      have hpos' : (0 : ℝ) < β' * (S.card : ℝ) := mul_pos hc hSposR
      linarith
    exact le_antisymm hβ'le hβ'0
  have hnotexists : ¬ ∃ β' : ℝ, 0 ≤ β' ∧ β' ≤ 1 ∧
      (∀ D : ({γ} : Finset (AddChar (ZMod p) ℂ)) → ZMod 4 × ZMod 4,
        β' * ((Binit.filter
          (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ) ≤
        (((T' ∩ Binit).filter
          (fun a => refKey256 ({γ} : Finset (AddChar (ZMod p) ℂ)) (fun _ => z0) a = D)).card : ℝ)) ∧
      ((((T' ∩ Binit).card : ℝ) / (Binit.card : ℝ)) ^ 3 *
        (2 : ℝ) ^ (({γ} : Finset (AddChar (ZMod p) ℂ))).card / 256 ≤
      β' ^ 2 - (4 : ℝ) ^ (({γ} : Finset (AddChar (ZMod p) ℂ))).card * (1 - β')) := by
    rintro ⟨β', hβ'0, -, hD', hcoeff⟩
    have hβ'0eq : β' = 0 := hβ'zero β' hβ'0 hD'
    rw [hβ'0eq] at hcoeff
    simp only [Finset.card_singleton, pow_one] at hcoeff
    have hnn : (0 : ℝ) ≤ (((T' ∩ Binit).card : ℝ) / (Binit.card : ℝ)) ^ 3 *
        (2 : ℝ) ^ 1 / 256 := by positivity
    norm_num at hcoeff
    linarith
  refine ⟨T', reach249_s0_modified260 hγ z0 hα' hTr'ne, hmax', ?_, hα', hβdense,
    hTrD0, hβ'zero, hnotexists⟩
  intro γ' hγ'
  rw [Finset.mem_singleton] at hγ'
  rw [hγ']
  exact hspec'

/-! ## §5. The conditional instantiation (exact form of what is missing) -/

/-- **Conditional instantiation**: `SummedIntMid251` follows from
Reach249 + uniform densities `hD`/`hC` + `hcoeffβ` — this is
`summedIntMid_of_uniform259` verbatim.  Init-maximality `hmax` is
listed to display the intended input, but it is *not used*: the
proof obligation is entirely the uniform per-class densities,
which §3-§4 show maximality alone cannot supply (only `β'=0` in
the counterexample; no `β'` at all for `β ≤ 4/5` at `d=1`). -/
theorem summedIntMid_of_initMaximality_uniform260 {p : ℕ} [Fact p.Prime]
    (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (_hmax : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0)
    {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hD : ∀ D : Γ → ZMod 4 × ZMod 4,
      β' * ((B.filter (fun a => refKey256 Γ zc a = D)).card : ℝ) ≤
        ((Tr.filter (fun a => refKey256 Γ zc a = D)).card : ℝ))
    (hC : ∀ C : Γ → ZMod 2 × ZMod 2,
      β' * ((B.filter (fun a => classKey249 Γ zc a = C)).card : ℝ) ≤
        ((Tr.filter (fun a => classKey249 Γ zc a = C)).card : ℝ))
    (hcoeffβ : (((Tr.card : ℝ) / (B.card : ℝ)) ^ 3 * (2 : ℝ) ^ Γ.card / 256) ≤
      β' ^ 2 - (4 : ℝ) ^ Γ.card * (1 - β')) :
    SummedIntMid251 Γ zc γ₁ B Tr :=
  summedIntMid_of_uniform259 hpodd hR hγ₁ hβ'0 hβ'1 hD hC hcoeffβ

end Erdos787Analytic.Sub275InitMaxEquid

#print axioms Erdos787Analytic.Sub275InitMaxEquid.norm_le_half_of_not_mem_signedSpan260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.initPkg_maximality260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.fourierCoeff_densityOfSubset_eq260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.norm_muHat_sdiff_le260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.norm_muHat_sdiff_ge260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.norm_muHat_sdiff_le_half260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.norm_muHat_sdiff_gt_half260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.beta'_le_beta260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.no_uniform260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.no_uniform_d1_of_beta_le_four_fifths260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.no_uniform_d1_beta_three_quarters260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.reach249_s0_modified260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.maximality_empty_class260
#print axioms Erdos787Analytic.Sub275InitMaxEquid.summedIntMid_of_initMaximality_uniform260
