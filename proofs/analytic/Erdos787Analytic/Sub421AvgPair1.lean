import Erdos787Analytic.Sub418TripleTau
import Erdos787Analytic.Sub415WeightedFourier
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub216L2Pair
import Erdos787Analytic.Sub217TailGain
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub419: averaged Fourier at `r = 1` — exact split, unconditional
# `err_out` bound, and an audit reversing the assignment's estimates

Scratch only: `C:\Temp\opencode\sub419_avgpair1.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub419_avgpair1.lean` from
`proofs\analytic` (retry once). No `lake build`, no `sorry`.

Normalization (verbatim Sub215/FiniteFourier):
`fourierCoeff f ψ = (card G)⁻¹ ∑ x, f x * conj (ψ x)`, indicators
normalized, `α = |S|/N`,
`pairRel215_fourier` (Sub215:175)
`(pair_S(T):ℂ) = N² ∑_ψ Ŝ(ψ+ψ)·conj(T̂(ψ))²`,
`pairRel215_real` (:295) `pair = α|T|² + Re(err215 S T)`,
Parseval `sum_norm_sq_coeff_ind215` (:305) `∑_ψ|T̂(ψ)|² = |T|/N`,
averaged identity `sum_pair_div_eq_main_add_err215` (:393), split
`errSum215_eq_main_add_tail215` (:660), tail bound
`norm_errSumPart_tail_le` (:692). At `r = 1` (proved §1 below):
`E_y = extSet38 S 1 y = {a ∈ S : y 0 + a ∈ 2S}`
(`extSet38_one419`), and
`y ∈ G₁ ↔ y 0 ∈ S ∧ τ₁ ≤ |E_y|` (`mem_goodPrefixes_one419`).

## Verdict (this reverses the assignment's step (2) and (3) estimates)

* **The pointwise claim `|Ê_y(χ)| ≤ |Ŝ(2χ)|` is false**, hence so is
  `Σ_{y∈S}|Ê_y(χ)|² ≤ |S||Ŝ(2χ)|²`. Truncating
  `Σ_{s∈S}χ(2s)` to `2s−y∈S` can increase the modulus (cancellation in
  the excluded terms). Counterexample (brute force,
  `C:\Temp\opencode\sub419_test.py`): `N=7, S={0,4}`, `y=0`, `χ=4`:
  `E_0={0}`, `|Ê_0|_un = 1 > |Ŝ_un(2χ)| = |1+e^{8πi/7}| ≈ 0.445`;
  `y=0∈G₁` there (`τ₁=1/2`). For intervals the averaged ratio
  `Σ_{S}|Ê_y|²/(|S||Ŝ(2χ)|²)` reaches `≈10³` (`N=101`, `|S|=10`).
  §3 therefore proves the claimed bound only *conditionally* on the
  explicit hypothesis `Pointwise419` (which the counterexample refutes
  in general).
* **Even if `Pointwise419` held, the claimed `err_out ≤ main/4` has an
  arithmetic error** (a dropped factor `|S|`). The claimed bound is
  `E_claim = |S|³/(2τ₁)`; the true ratio to the main-term upper bound
  `α|S||G₁|` is `≥ 1/2` always: proved
  `claimedBound419_ge_half419` (`mainUpper/2 ≤ E_claim`, using only
  `τ₁≤|S|`, `|G₁|≤N`). The prompt's ratio `N|S|/(2τ₁³)` should be
  `N|S|²/(2τ₁²|G₁|)`; substituting `τ₁≳|S|/poly(Dd)` gives
  `≈ poly(Dd)`, not `poly(Dd)^16/|S|`, so `|S|≥exp(kf^13/2048)` cannot
  rescue it. The unconditional in-tree tail bound (§2,
  `norm_errOut419_le`: `‖err_out‖≤|S||G₁|/2`, from Sub215) likewise
  satisfies `mainUpper/2 ≤ |S||G₁|/2` (`errOutBound419_ge_half419`).
* **The claimed `τ₁ ≥ |S|/(1088(Dd kf)^4)` chain is not in-tree.**
  `tau1Canon_ge_card_div` (TuranConflict:17126) is
  `τ₁ ≥ |S|/(2·Mdbl²)` *given* `MidAvg44 S τ₁ 1 Mdbl 2`; no produced-tuple
  lemma supplies that `MidAvg44` with `Mdbl = 2·Dd kf` in the
  Sub209/Sub215 framework. The exact in-tree produced bound (§5) is
  `τ₁ ≥ |S|/(16·exp(363kf))` modulo `InitFirstOrWeak196`
  (`Sub227ProducedScale.tau1Canon_ge_FW227`; Sub215
  `tau1Canon_ge_of_produced215` same form). Density at produced tuples
  is `α ≥ 1/(17(Dd kf)^4)` (`density_of_produced215`, Sub215:987).
* **`err_in`: Chang gives no `|Spec| ≤ C·log(1/α)` bound.**
  `exists_chang215` (Sub215:893, from
  `BernsteinChang.exists_dissociated_span_largeSpectrum_card_le`:
  `(D.card)·η² ≤ 2log(|G|/|A|)`) bounds a *dissociated generating set*
  `D` of the `1/2`-spectrum, not the spectrum itself: `spec419 S ⊆
  mainSet215 D` (§4, proved), and `closure(D)` can be huge. Parseval
  gives the valid bound `|spec419 S| ≤ 4/α + 1` (§4,
  `card_spec419_le419`), which is sharp: for a subgroup `S` every
  annihilator character has `|Ŝ|=|S|>|S|/2`, so `|Spec|=1/α ≫ log(1/α)`.
  `SpecCard419` below is the prompt's verbatim card hypothesis; it is
  *false in general* and, moreover, useless for the crude route: the
  proved crude bound `errInBound419 = α|S|³|Spec|/τ₁` satisfies
  `mainUpper/2 ≤ errInBound419` whenever `|Spec|≥1`
  (`errInBound419_ge_half419`), so no upper bound on `|Spec|` makes it
  `≤ main/4`. Combined (`crude_num419_impossible`): the absolute-value
  numeric inequality `target + E_in + E_out ≤ ατ₁|G₁|` is false.
* **Deliverable (§5).** `avgPair_r1_419`: at `r=1`,
  `τ₁|G₁|/K ≤ Σ_{G₁} pair(E_y)/|E_y|` modulo exactly the signed input
  `MainSigned419` (`−Cmain ≤ Re(errIn+errOut)`) plus the explicit
  numeric hypothesis `τ₁|G₁|/K + Cmain ≤ ατ₁|G₁|`; main term,
  identity split, `err_out` absolute bound, crude `err_in` bound and
  the Parseval spectrum bound are unconditional. `SpecCard419` is
  isolated verbatim and shown redundant/insufficient above
  (`avgPair_r1_419_of_specCard419` records it, unused). This is the
  Sub215 `avgPair_level_of_changMain215` form specialized to the
  doubled `1/2`-spectrum at `r=1`, with the tail signed part included
  in `Cmain` because the absolute tail bound cannot be absorbed.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub421AvgPair1

set_option maxRecDepth 8192

/-! ## §0. The doubled large spectrum at threshold `α/2` and the split -/

/-- Doubled `1/2`-large spectrum (`spec419`): characters `ψ` with
`‖Ŝ(ψ+ψ)‖ > α/2`, normalized (`α = |S|/N`). Unnormalized this is
`|Ŝ_un(2χ)| > |S|/2`. Note `0 ∈ spec419 S` when `S` is nonempty. -/
noncomputable def spec419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Finset (AddChar (ZMod N) ℂ) :=
  Finset.univ.filter (fun ψ =>
    ((S.card : ℝ) / (N : ℝ)) / 2 < ‖fourierCoeff (ind215 S) (ψ + ψ)‖)

theorem mem_spec419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {ψ : AddChar (ZMod N) ℂ} :
    ψ ∈ spec419 S
      ↔ ((S.card : ℝ) / (N : ℝ)) / 2 < ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := by
  simp [spec419]

theorem zero_mem_spec419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) : (0 : AddChar (ZMod N) ℂ) ∈ spec419 S := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) :=
    div_pos (by exact_mod_cast hS) hNpos
  rw [mem_spec419]
  have h0 : fourierCoeff (ind215 S) ((0 : AddChar (ZMod N) ℂ) + 0)
      = (S.card : ℂ) / (N : ℂ) := by
    rw [add_zero]
    exact fourierCoeff_ind215_zero S
  rw [h0]
  have hnorm : ‖(S.card : ℂ) / (N : ℂ)‖ = (S.card : ℝ) / (N : ℝ) := by
    rw [norm_div]
    simp
  rw [hnorm]
  linarith [hαpos]

/-- Averaged Fourier error inside the spectrum at `r = 1`. -/
noncomputable def errIn419 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) : ℂ :=
  errSumPart215 S τ₁ K 1
    ((spec419 S).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))

/-- Averaged Fourier error outside the spectrum at `r = 1`. -/
noncomputable def errOut419 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) : ℂ :=
  errSumPart215 S τ₁ K 1
    (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spec419 S))

/-! ## §1. `r = 1` fibre and good-prefix characterizations; exact split -/

/-- `E_y` at `r = 1`: `{a ∈ S : y 0 + a ∈ 2S}`, i.e. `(y 0 + a)/2 ∈ S`
for odd `N`. -/
theorem extSet38_one419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {y : Fin 1 → ZMod N} {a : ZMod N} :
    a ∈ Sub38ExtensionEnergy.extSet38 S 1 y
      ↔ a ∈ S ∧ y 0 + a ∈ Sub38ExtensionEnergy.twoS38 S := by
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨ha, hall⟩
    exact ⟨ha, hall 0⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
    exact h

/-- `G₁` at `r = 1`: `y 0 ∈ S ∧ τ₁ ≤ |E_y|` (via `tau44_one`). -/
theorem mem_goodPrefixes_one419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} {y : Fin 1 → ZMod N} :
    y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      ↔ y 0 ∈ S
        ∧ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  have h1 : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      ↔ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1
        ∧ Sub44Propagation.tau44 τ₁ K 1 ≤ (midpointExtCount S 1 y : ℝ) :=
    mem_goodPrefixes_succ
  rw [h1, mem_goodTuples_one_iff, Sub44Propagation.tau44_one,
    Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38]

/-- **Exact `r = 1` Fourier split** (`sum_pair_r1_eq419`):
`Σ_{G₁} pair/|E| = Σ_{G₁} α|E_y| + Re(errIn) + Re(errOut)`,
from Sub215 `sum_pair_div_eq_main_add_err215` +
`errSum215_eq_main_add_tail215` at `M = spec419 S`. -/
theorem sum_pair_r1_eq419 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) (τ₁ K : ℝ) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
        + (errIn419 S τ₁ K).re + (errOut419 S τ₁ K).re := by
  classical
  unfold errIn419 errOut419
  rw [sum_pair_div_eq_main_add_err215 hNodd S τ₁ K 1,
    errSum215_eq_main_add_tail215 S τ₁ K 1 (spec419 S) (zero_mem_spec419 hS),
    Complex.add_re]
  ring

/-- Main-term lower bound at `r = 1`: `α·τ₁·|G₁| ≤ Σ α|E_y|`. -/
theorem mainSum_ge419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (_hτ₁ : 0 < τ₁) (_hK : 0 < K) :
    ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((S.card : ℝ) / (N : ℝ)) * τ₁)
      = ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hconst]
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (mem_goodPrefixes_one419.mp hy).2 hαnn

/-- Main-term upper bound at `r = 1`: `Σ α|E_y| ≤ α·|S|·|G₁|`
(each `|E_y| ≤ |S|` by `extSet38_subset`). -/
theorem mainSum_le419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ))
      = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hconst]
  apply Finset.sum_le_sum
  intro y _
  have hle : ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 y)
  exact mul_le_mul_of_nonneg_left hle hαnn

/-- `|G₁| ≤ |S|` at `r = 1` (injection `y ↦ y 0` into `S`). -/
theorem card_goodPrefixes_one_le419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} :
    ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) ≤ (S.card : ℝ) := by
  classical
  have hnat : (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun y : Fin 1 → ZMod N => y 0)
    · intro y hy
      exact (mem_goodPrefixes_one419.mp hy).1
    · intro y _ y' _ h
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi]
      exact h
  exact_mod_cast hnat

/-- `|G₁| ≤ N` at `r = 1` (all `1`-tuples). -/
theorem card_goodPrefixes_one_le_N419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} :
    ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) ≤ (N : ℝ) := by
  classical
  have hcard : Fintype.card (Fin 1 → ZMod N) = N := by simp
  have h := Finset.card_le_univ (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1)
  rw [hcard] at h
  exact_mod_cast h

/-! ## §2. Generic partial-error bound and the unconditional `err_out` bound -/

/-- **Partial averaged error bound** (Sub215 `norm_errSum215_le` with the
nonzero filter replaced by an arbitrary `Φ`):
`‖errSumPart Φ‖ ≤ N² ∑_{ψ∈Φ} ‖Ŝ(ψ+ψ)‖·B_ψ`, `B_ψ = specB215 … 1 ψ`. -/
theorem norm_errSumPart419_le {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errSumPart215 S τ₁ K 1 Φ‖ ≤ (N : ℝ) ^ 2
      * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ := by
  classical
  have hstep1 : ‖errSumPart215 S τ₁ K 1 Φ‖
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          (((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2
              * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                  * ‖fourierCoeff
                      (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2) := by
    unfold errSumPart215
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun y _ => ?_))
    have heinv_nn : (0 : ℝ)
        ≤ (((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heinv_nn]
    exact mul_le_mul_of_nonneg_left (norm_errPart215_le S _ Φ)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine le_trans hstep1 (le_of_eq ?_)
  unfold specB215
  rw [Finset.mul_sum]
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          (((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))⁻¹
            * ((N : ℝ) ^ 2
              * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
                  * ‖fourierCoeff
                      (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2))
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ∑ ψ ∈ Φ,
            (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
              * (‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
                / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))) := by
        apply Finset.sum_congr rfl
        intro y _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        ring
    _ = ∑ ψ ∈ Φ, ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
            (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
              * (‖fourierCoeff
                  (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
                / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))) :=
        Finset.sum_comm
    _ = ∑ ψ ∈ Φ, (N : ℝ) ^ 2 * (‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
                ‖fourierCoeff
                    (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
                  / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro ψ _
        simp_rw [Finset.mul_sum]

/-- Outside-spectrum coefficient bound: `ψ ∉ spec419 S → ‖Ŝ(ψ+ψ)‖ ≤ α/2`. -/
theorem norm_le_half_of_not_mem_spec419 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {ψ : AddChar (ZMod N) ℂ} (hψ : ψ ∉ spec419 S) :
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2 := by
  by_contra hc
  exact hψ (mem_spec419.mpr (not_le.mp hc))

/-- **Unconditional `err_out` bound at `r = 1`**: `‖errOut‖ ≤ |S|·|G₁|/2`
(Sub215 `norm_errSumPart_tail_le` with `U = α/2`; `N·(α/2) = |S|/2`). -/
theorem norm_errOut419_le {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (_hK : 0 < K) :
    ‖errOut419 S τ₁ K‖
      ≤ (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hUbound : ∀ ψ ∉ spec419 S,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2 :=
    fun ψ hψ => norm_le_half_of_not_mem_spec419 hψ
  have hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
      ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ≠ 0 := by
    intro y hy
    exact ne_of_gt (lt_of_lt_of_le hτ₁ (mem_goodPrefixes_one419.mp hy).2)
  have hbound := norm_errSumPart_tail_le S τ₁ K 1 (spec419 S)
    (U := ((S.card : ℝ) / (N : ℝ)) / 2)
    (div_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le) (by norm_num))
    hUbound hEpos
  have heq : (N : ℝ) * (((S.card : ℝ) / (N : ℝ)) / 2)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      = (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2 := by
    field_simp
  rw [heq] at hbound
  exact hbound

/-- Trivial spectrum-weight bound at `r = 1` (no pointwise claim needed):
`B_ψ ≤ |S|·α²/τ₁`, from `‖Ê_y(ψ)‖ ≤ |E_y|/N ≤ α` and `|E_y| ≥ τ₁`. -/
theorem specB215_one_le419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (_hK : 0 < K) (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K 1 ψ
      ≤ (S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  unfold specB215
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
      ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
          / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
        ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁ := by
    intro y hy
    obtain ⟨-, hτle⟩ := mem_goodPrefixes_one419.mp hy
    have hEposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
      lt_of_lt_of_le hτ₁ hτle
    have hEleS : ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
        ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 y)
    have hnormle : ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖
        ≤ (S.card : ℝ) / (N : ℝ) :=
      le_trans (norm_fourierCoeff_ind215_le217 _ ψ)
        ((div_le_div_iff_of_pos_right hNpos).mpr hEleS)
    have hsq : ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
        ≤ ((S.card : ℝ) / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnormle 2
    calc ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
        ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
          (div_le_div_iff_of_pos_right hEposR).mpr hsq
      _ ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁ :=
          div_le_div_of_nonneg_left (sq_nonneg _) hτ₁ hτle
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      ≤ ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁ :=
        Finset.sum_le_sum hterm
    _ = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
          * ((((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * ((((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁) :=
        mul_le_mul_of_nonneg_right card_goodPrefixes_one_le419
          (div_nonneg (sq_nonneg _) hτ₁.le)
    _ = (S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁ := by ring

/-! ## §3. The assignment's pointwise claim: conditional bound + arithmetic audit -/

/-- **The assignment's pointwise hypothesis** (`Pointwise419`):
`‖Ê_y(ψ)‖ ≤ ‖Ŝ(ψ+ψ)‖` for all `y, ψ`. **False in general** — see the
header counterexample (`N=7, S={0,4}, y=0`: `1 > 0.445` unnormalized;
script `sub419_test.py`). Proved below only conditionally. -/
def Pointwise419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ (y : Fin 1 → ZMod N) (ψ : AddChar (ZMod N) ℂ),
    ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖
      ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖

/-- Conditional form of the assignment's `B_ψ` bound: under
`Pointwise419`, `B_ψ ≤ |S|·‖Ŝ(ψ+ψ)‖²/τ₁`. -/
theorem specB215_one_le_of_pointwise419 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hP : Pointwise419 S)
    (hτ₁ : 0 < τ₁) (_hK : 0 < K) (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K 1 ψ
      ≤ (S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁ := by
  classical
  unfold specB215
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
      ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
          / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
        ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁ := by
    intro y hy
    obtain ⟨-, hτle⟩ := mem_goodPrefixes_one419.mp hy
    have hEposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
      lt_of_lt_of_le hτ₁ hτle
    calc ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
        ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
          (div_le_div_iff_of_pos_right hEposR).mpr
            (pow_le_pow_left₀ (norm_nonneg _) (hP y ψ) 2)
      _ ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁ :=
          div_le_div_of_nonneg_left (sq_nonneg _) hτ₁ hτle
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S 1 y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      ≤ ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁ :=
        Finset.sum_le_sum hterm
    _ = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
          * (‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * (‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁) :=
        mul_le_mul_of_nonneg_right card_goodPrefixes_one_le419
          (div_nonneg (sq_nonneg _) hτ₁.le)
    _ = (S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁ := by ring

/-- Conditional claimed `err_out` bound: under `Pointwise419`,
`‖errOut‖ ≤ |S|³/(2τ₁)` (Parseval `Σ_{ψ≠0}‖Ŝ(ψ+ψ)‖² ≤ α`,
Sub215 `sum_norm_sq_coeff_add_self_le`). This is **not** unconditional:
`Pointwise419` is false in general (header). -/
theorem norm_errOut419_le_of_pointwise419 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) {τ₁ K : ℝ}
    (hP : Pointwise419 S) (hτ₁ : 0 < τ₁) (hK : 0 < K) :
    ‖errOut419 S τ₁ K‖ ≤ (S.card : ℝ) ^ 3 / (2 * τ₁) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hτne : τ₁ ≠ 0 := hτ₁.ne'
  set Φ : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spec419 S) with hΦdef
  have hΦsub : Φ ⊆ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) := by
    intro ψ hψ
    have hnot : ψ ∉ spec419 S := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, fun h0 => hnot ?_⟩
    rw [h0]
    exact zero_mem_spec419 hS
  have hsumle : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      ≤ (S.card : ℝ) / (N : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hΦsub
      (fun ψ _ _ => sq_nonneg _)) (sum_norm_sq_coeff_add_self_le hNodd S)
  have hpart := norm_errSumPart419_le (S := S) (τ₁ := τ₁) (K := K) Φ
  refine le_trans hpart ?_
  have hterm : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
      ≤ (((S.card : ℝ) / (N : ℝ)) / 2)
        * ((S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁) := by
    intro ψ hψ
    have hnot : ψ ∉ spec419 S := (Finset.mem_filter.mp hψ).2
    exact mul_le_mul (norm_le_half_of_not_mem_spec419 hnot)
      (specB215_one_le_of_pointwise419 hP hτ₁ hK ψ)
      (specB215_nonneg S τ₁ K 1 ψ)
      (div_nonneg hαnn (by norm_num))
  calc (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, (((S.card : ℝ) / (N : ℝ)) / 2)
          * ((S.card : ℝ) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 / τ₁) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ((((S.card : ℝ) / (N : ℝ)) / 2)
          * ((S.card : ℝ) / τ₁)) * ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro ψ _
        ring
    _ = (N : ℝ) ^ 2 * ((((S.card : ℝ) / (N : ℝ)) / 2) * ((S.card : ℝ) / τ₁)
          * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ 2 * ((((S.card : ℝ) / (N : ℝ)) / 2) * ((S.card : ℝ) / τ₁)
          * ((S.card : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsumle
            (mul_nonneg (div_nonneg hαnn (by norm_num))
              (div_nonneg (Nat.cast_nonneg _) hτ₁.le))) (by positivity)
    _ = (S.card : ℝ) ^ 3 / (2 * τ₁) := by
        field_simp

/-- **Audit (arithmetic correction)**: the claimed bound `|S|³/(2τ₁)`
is always `≥ mainUpper/2` (`mainUpper = α|S||G₁| ≥` actual main sum),
given `τ₁ ≤ |S|` (at produced tuples `tau1Canon_le_card`). So it is
never `≤ main/4` when the main term is positive — the assignment's
ratio dropped a factor `|S|`. -/
theorem claimedBound419_ge_half419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hτleS : τ₁ ≤ (S.card : ℝ)) :
    ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2
      ≤ (S.card : ℝ) ^ 3 / (2 * τ₁) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hτne : τ₁ ≠ 0 := hτ₁.ne'
  have hkey : τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ (S.card : ℝ) * (N : ℝ) :=
    mul_le_mul hτleS card_goodPrefixes_one_le_N419 (Nat.cast_nonneg _)
      (le_trans hτ₁.le hτleS)
  have heq : (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2)
        * (2 * τ₁)
      = ((S.card : ℝ) ^ 2
          * (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)))
        / (N : ℝ) := by
    field_simp
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ₁), heq, div_le_iff₀ hNpos]
  have hmul : (S.card : ℝ) ^ 2
        * (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))
      ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hkey (pow_nonneg (Nat.cast_nonneg _) 2)
  exact hmul.trans_eq (by ring)

/-- **Audit**: the unconditional tail bound `|S||G₁|/2` is also always
`≥ mainUpper/2` (since `α ≤ 1`). -/
theorem errOutBound419_ge_half419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} :
    ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2
      ≤ (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαle1 : (S.card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hnn : (0 : ℝ) ≤ (S.card : ℝ)
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hαle1 hnn
  nlinarith [hmul]

/-! ## §4. `err_in`: crude bound, Parseval spectrum bound, Chang audit -/

/-- Crude `err_in` bound expression: `N²·|Spec|·α³·|S|/τ₁`. -/
noncomputable def errInBound419 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * ((spec419 S).card : ℝ)
    * (((S.card : ℝ) / (N : ℝ)) ^ 3) * (S.card : ℝ) / τ₁

theorem errInBound419_eq {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ : ℝ}
    (hτ : τ₁ ≠ 0) :
    errInBound419 S τ₁
      = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 3
        * ((spec419 S).card : ℝ) / τ₁ := by
  classical
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold errInBound419
  field_simp

/-- **Crude `err_in` bound** (unconditional, triangle inequality):
`‖errIn‖ ≤ errInBound419`, via `‖Ŝ‖≤α`, `B_ψ≤|S|α²/τ₁` (§2). -/
theorem norm_errIn419_le {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hK : 0 < K) :
    ‖errIn419 S τ₁ K‖ ≤ errInBound419 S τ₁ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  set Φ : Finset (AddChar (ZMod N) ℂ) :=
    (spec419 S).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) with hΦdef
  have hpart := norm_errSumPart419_le (S := S) (τ₁ := τ₁) (K := K) Φ
  refine le_trans hpart ?_
  have hterm : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
      ≤ ((S.card : ℝ) / (N : ℝ))
        * ((S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁) := by
    intro ψ _
    exact mul_le_mul (norm_fourierCoeff_ind215_le217 S (ψ + ψ))
      (specB215_one_le419 hτ₁ hK ψ) (specB215_nonneg S τ₁ K 1 ψ) hαnn
  have hcard_le : (Φ.card : ℝ) ≤ ((spec419 S).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hcoeffnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ))
      * ((S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁) :=
    mul_nonneg hαnn (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hτ₁.le)
  calc (N : ℝ) ^ 2 * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K 1 ψ
      ≤ (N : ℝ) ^ 2 * ∑ _ψ ∈ Φ, ((S.card : ℝ) / (N : ℝ))
          * ((S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (N : ℝ) ^ 2 * ((Φ.card : ℝ) * (((S.card : ℝ) / (N : ℝ))
          * ((S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (((spec419 S).card : ℝ) * (((S.card : ℝ) / (N : ℝ))
          * ((S.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2) / τ₁))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_le hcoeffnn) (by positivity)
    _ = errInBound419 S τ₁ := by
        unfold errInBound419
        ring

/-- **Audit**: the crude `err_in` bound is always `≥ mainUpper/2`
whenever the spectrum is nonempty (`0 ∈ spec419`), `τ₁≤|S|`,
`|G₁|≤|S|` — independently of any upper bound on `|Spec|`. -/
theorem errInBound419_ge_half419 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hτleS : τ₁ ≤ (S.card : ℝ)) :
    ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2
      ≤ errInBound419 S τ₁ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hspec1 : (1 : ℝ) ≤ ((spec419 S).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨0, zero_mem_spec419 hS⟩
  have hkey : τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ (S.card : ℝ) * (S.card : ℝ) :=
    mul_le_mul hτleS card_goodPrefixes_one_le419 (Nat.cast_nonneg _)
      (le_trans hτ₁.le hτleS)
  have h1 : ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 3 * ((spec419 S).card : ℝ) := by
    calc ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
          * (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))
        ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) * ((S.card : ℝ) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hkey
            (mul_nonneg hαnn (Nat.cast_nonneg _))
      _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 3 := by ring
      _ ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 3 * ((spec419 S).card : ℝ) :=
          le_mul_of_one_le_right
            (mul_nonneg hαnn (pow_nonneg (Nat.cast_nonneg _) 3)) hspec1
  rw [errInBound419_eq hτ₁.ne', le_div_iff₀ hτ₁]
  have heq : (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2) * τ₁
      = (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
          * (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))) / 2 := by
    ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 3
      * ((spec419 S).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn (pow_nonneg (Nat.cast_nonneg _) 3)) (Nat.cast_nonneg _)
  linarith [h1, hnn]

/-- **Audit**: the absolute-value numeric inequality needed by the
crude route, `target + E_in + E_out ≤ ατ₁|G₁|`, is false (each crude
bound alone is `≥ mainUpper/2 ≥ mainLower/2`, and `target > 0`). -/
theorem crude_num419_impossible {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hK : 0 < K)
    (hτleS : τ₁ ≤ (S.card : ℝ))
    (hG1pos : (0 : ℝ) < ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)) :
    ¬ (τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K
        + errInBound419 S τ₁
        + (S.card : ℝ)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / 2
      ≤ ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)) := by
  classical
  intro hnum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have h1 := errInBound419_ge_half419 hS hτ₁ hτleS (τ₁ := τ₁) (K := K)
  have h2 := errOutBound419_ge_half419 (S := S) (τ₁ := τ₁) (K := K)
  have h3 : ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτleS hαnn)
      (Nat.cast_nonneg _)
  have htpos : (0 : ℝ) < τ₁
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K :=
    div_pos (mul_pos hτ₁ hG1pos) hK
  nlinarith [hnum, h1, h2, h3, htpos]

/-- **Parseval spectrum bound** (valid replacement for the claimed
log bound):
`|spec419 S| ≤ 4/α + 1 = 4N/|S| + 1`, for odd `N`, `S` nonempty.
Proof: `Σ_{ψ∈Spec,ψ≠0}‖Ŝ(ψ+ψ)‖² ≤ α` (doubling + Parseval, Sub215
`sum_norm_sq_coeff_add_self_le`), each term `> (α/2)²`. Sharp for
subgroups (`|Spec| = 1/α`), so no `C·log(1/α)` bound holds in general. -/
theorem card_spec419_le419 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) :
    ((spec419 S).card : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) + 1 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) :=
    div_pos (by exact_mod_cast hS) hNpos
  set Φ : Finset (AddChar (ZMod N) ℂ) :=
    (spec419 S).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) with hΦdef
  have hterm : ∀ ψ ∈ Φ, (((S.card : ℝ) / (N : ℝ)) / 2) ^ 2
      ≤ ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 := by
    intro ψ hψ
    have hlt : ((S.card : ℝ) / (N : ℝ)) / 2
        < ‖fourierCoeff (ind215 S) (ψ + ψ)‖ :=
      mem_spec419.mp (Finset.mem_filter.mp hψ).1
    exact pow_le_pow_left₀ (div_nonneg hαpos.le (by norm_num)) hlt.le 2
  have hsumΦ : ((Φ.card : ℝ)) * ((((S.card : ℝ) / (N : ℝ)) / 2) ^ 2)
      ≤ (S.card : ℝ) / (N : ℝ) := by
    have h1 : (∑ _ψ ∈ Φ, (((S.card : ℝ) / (N : ℝ)) / 2) ^ 2)
        ≤ ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 :=
      Finset.sum_le_sum hterm
    have h2 : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ψ _ _ => sq_nonneg _)
      intro ψ hψ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, (Finset.mem_filter.mp hψ).2⟩
    have h3 : (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        ≤ (S.card : ℝ) / (N : ℝ) := sum_norm_sq_coeff_add_self_le hNodd S
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith [h1, h2, h3]
  have hΦle : (Φ.card : ℝ) ≤ 4 / ((S.card : ℝ) / (N : ℝ)) := by
    rw [le_div_iff₀ hαpos]
    have heq2 : ((((S.card : ℝ) / (N : ℝ)) / 2) ^ 2)
        = (((S.card : ℝ) / (N : ℝ)) ^ 2) / 4 := by ring
    rw [heq2] at hsumΦ
    have h4 : (Φ.card : ℝ) * (((S.card : ℝ) / (N : ℝ)) ^ 2)
        ≤ 4 * ((S.card : ℝ) / (N : ℝ)) := by linarith [hsumΦ]
    have h5 : ((Φ.card : ℝ) * ((S.card : ℝ) / (N : ℝ)))
          * ((S.card : ℝ) / (N : ℝ))
        ≤ 4 * ((S.card : ℝ) / (N : ℝ)) := by linarith [h4]
    exact le_of_mul_le_mul_right h5 hαpos
  have hspec_le : (spec419 S).card ≤ Φ.card + 1 := by
    have hsub : spec419 S ⊆ insert (0 : AddChar (ZMod N) ℂ) Φ := by
      intro ψ hψ
      by_cases h0 : ψ = 0
      · rw [h0]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hψ, h0⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hcast : ((spec419 S).card : ℝ) ≤ (Φ.card : ℝ) + 1 := by
    exact_mod_cast hspec_le
  have heqα : (4 : ℝ) / ((S.card : ℝ) / (N : ℝ)) = 4 * (N : ℝ) / (S.card : ℝ) := by
    field_simp
  linarith [hcast, hΦle, heqα.le]

/-- **Chang audit**: in-tree Chang (Sub215 `exists_chang215`, from
`BernsteinChang.exists_dissociated_span_largeSpectrum_card_le`) gives
a dissociated `D` with `|D| ≤ 8log(N/|S|)` whose *span* contains the
spectrum — not a cardinality bound on the spectrum. Restated:
`spec419 S ⊆ mainSet215 D`. -/
theorem exists_mainSet_superset_spec419 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    ∃ D : Finset (AddChar (ZMod N) ℂ), DissociatedSet D
      ∧ (D.card : ℝ) ≤ 8 * Real.log ((N : ℝ) / (S.card : ℝ))
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2)
      ∧ spec419 S ⊆ mainSet215 D := by
  classical
  obtain ⟨D, hDdis, hDcard, hDtail⟩ := exists_chang215 hSne
  refine ⟨D, hDdis, hDcard, hDtail, ?_⟩
  intro ψ hψ
  have hlt : ((S.card : ℝ) / (N : ℝ)) / 2
      < ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := mem_spec419.mp hψ
  have hmem : ψ + ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
    by_contra hc
    have := hDtail (ψ + ψ) hc
    linarith [hlt, this]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hmem⟩

/-- **The assignment's spectrum-card hypothesis, verbatim in form**
(`SpecCard419`): `|{χ : |Ŝ_un(2χ)| > |S|/2}| ≤ C·log(1/α)`, i.e. in
normalized form `|spec419 S| ≤ C·log(N/|S|)`. Audit: false in general
(subgroup `S`: `|spec419| = N/|S| = 1/α`); in-tree Chang controls only
a dissociated generating set (§4 above), Parseval gives `≤ 4/α+1`
(`card_spec419_le419`). Moreover `errInBound419_ge_half419` shows no
such card bound makes the crude `err_in` bound `≤ main/4`. -/
def SpecCard419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (C : ℝ) : Prop :=
  ((spec419 S).card : ℝ) ≤ C * Real.log ((N : ℝ) / (S.card : ℝ))

/-! ## §5. Deliverable: `avgPair` at `r = 1` modulo the signed input -/

/-- **Signed spectrum input** (`MainSigned419`): the combined signed
error at `r = 1` over `spec419` and its complement is at most `Cmain`
in the negative real direction. This is the exact remaining input
(Sub215's `hMain215` form, here including the outside part because
the absolute tail bound of §2 cannot be absorbed — see
`crude_num419_impossible`). -/
def MainSigned419 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K Cmain : ℝ) :
    Prop :=
  -Cmain ≤ (errIn419 S τ₁ K + errOut419 S τ₁ K).re

/-- **`avgPair_r1_419`**: at `r = 1`,
`τ₁·|G₁|/K ≤ Σ_{y∈G₁} pair(E_y)/|E_y|`, modulo exactly
`MainSigned419` plus the explicit numeric hypothesis
`τ₁|G₁|/K + Cmain ≤ α·τ₁·|G₁|`. Main term and split are unconditional
(§1); at produced tuples `αK ≥ 8` (`eight_le_alpha_mul_K216`) gives
`τ₁|G₁|/K ≤ ατ₁|G₁|/8`, i.e. the numeric hypothesis with
`Cmain ≤ (7/8)ατ₁|G₁|`. -/
theorem avgPair_r1_419 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) {τ₁ K Cmain : ℝ}
    (hτ₁ : 0 < τ₁) (_hK : 0 < K)
    (hNum : τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K
        + Cmain
      ≤ ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))
    (hSigned : MainSigned419 S τ₁ K Cmain) :
    τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hmain := mainSum_ge419 (S := S) (τ₁ := τ₁) (K := K) hτ₁ _hK
  have hid := sum_pair_r1_eq419 hNodd hS τ₁ K
  have hre : (errIn419 S τ₁ K).re + (errOut419 S τ₁ K).re
      = (errIn419 S τ₁ K + errOut419 S τ₁ K).re := by
    rw [Complex.add_re]
  have hSigned' : -Cmain ≤ (errIn419 S τ₁ K + errOut419 S τ₁ K).re := hSigned
  rw [hid]
  linarith [hmain, hNum, hSigned', hre]

/-- `avgPair_r1_419` with `SpecCard419` recorded: the card hypothesis
is **not consumed** by the proof (audit §4: it is false in general and
insufficient for the crude route); the signed input `MainSigned419`
remains essential. -/
theorem avgPair_r1_419_of_specCard419 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) {τ₁ K Cmain C : ℝ}
    (_hSpec : SpecCard419 S C) (hτ₁ : 0 < τ₁) (hK : 0 < K)
    (hNum : τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K
        + Cmain
      ≤ ((S.card : ℝ) / (N : ℝ)) * τ₁
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ))
    (hSigned : MainSigned419 S τ₁ K Cmain) :
    τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) / K
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
  avgPair_r1_419 hNodd hS hτ₁ hK hNum hSigned

/-- Produced margin at `r = 1` scale: `8 ≤ α·F`, `F = 8exp(363kf)`
(Sub216 `eight_le_alpha_mul_K216` + Sub215 density). -/
theorem eight_le_alpha_mul_produced419 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (8 : ℝ) ≤ (((X''.image f).card : ℝ) / (N : ℝ))
      * (8 * Real.exp (363 * (kf : ℝ))) := by
  have hprod2 := hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod2.1
  exact eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)

/-- **Exact in-tree `τ₁` lower bound at produced tuples** (restated):
`τ₁ ≥ |S|/(16·exp(363kf))` modulo `InitFirstOrWeak196`
(`Sub227ProducedScale.tau1Canon_ge_FW227`). The stronger
`|S|/(1088(Dd kf)^4)` form is not in-tree (header). -/
theorem tau1Canon_ge_produced419 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) / (16 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
  Sub227ProducedScale.tau1Canon_ge_FW227 hFW hprod

/-- Produced scale lower bound (restated):
`log|S| ≥ kf^13/2048` (`Sub227ProducedScale.log_card_ge_produced227`).
Audit note: this does not rescue the assignment's `err_out` ratio,
which after correction is `≥ 1/(2α) ≥ 1/2` at every scale
(`claimedBound419_ge_half419`). -/
theorem log_card_ge_produced419 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) :=
  Sub227ProducedScale.log_card_ge_produced227 hprod

/-- **`avgPair_r1_419` at produced tuples**: with
`S = X''.image f`, `τ₁ = tau1Canon S`, `F = 8exp(363kf)`,
`τ₁|G₁|/F ≤ Σ_{G₁} pair(E_y)/|E_y|` modulo exactly `MainSigned419`
at the produced tuple plus the numeric hypothesis. -/
theorem avgPair_r1_produced419 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {Cmain : ℝ}
    (hSigned : MainSigned419 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) Cmain)
    (hNum : Sub57FinalAssembly.tau1Canon (X''.image f)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
          / (8 * Real.exp (363 * (kf : ℝ))) + Cmain
        ≤ (((X''.image f).card : ℝ) / (N : ℝ))
          * Sub57FinalAssembly.tau1Canon (X''.image f)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)) :
    Sub57FinalAssembly.tau1Canon (X''.image f)
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
        / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 (X''.image f) 1 y).card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod2
  have hdens := density_of_produced215 hprod
  have hkpos : 0 < kf := hdata.1
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  exact avgPair_r1_419 hNodd hSpos
    (Sub57FinalAssembly.tau1Canon_pos hSpos) (by positivity) hNum hSigned

end Erdos787Analytic.Sub421AvgPair1

#print axioms Erdos787Analytic.Sub421AvgPair1.extSet38_one419
#print axioms Erdos787Analytic.Sub421AvgPair1.mem_goodPrefixes_one419
#print axioms Erdos787Analytic.Sub421AvgPair1.sum_pair_r1_eq419
#print axioms Erdos787Analytic.Sub421AvgPair1.mainSum_ge419
#print axioms Erdos787Analytic.Sub421AvgPair1.mainSum_le419
#print axioms Erdos787Analytic.Sub421AvgPair1.card_goodPrefixes_one_le419
#print axioms Erdos787Analytic.Sub421AvgPair1.card_goodPrefixes_one_le_N419
#print axioms Erdos787Analytic.Sub421AvgPair1.norm_errSumPart419_le
#print axioms Erdos787Analytic.Sub421AvgPair1.norm_errOut419_le
#print axioms Erdos787Analytic.Sub421AvgPair1.specB215_one_le419
#print axioms Erdos787Analytic.Sub421AvgPair1.specB215_one_le_of_pointwise419
#print axioms Erdos787Analytic.Sub421AvgPair1.norm_errOut419_le_of_pointwise419
#print axioms Erdos787Analytic.Sub421AvgPair1.claimedBound419_ge_half419
#print axioms Erdos787Analytic.Sub421AvgPair1.errOutBound419_ge_half419
#print axioms Erdos787Analytic.Sub421AvgPair1.norm_errIn419_le
#print axioms Erdos787Analytic.Sub421AvgPair1.errInBound419_ge_half419
#print axioms Erdos787Analytic.Sub421AvgPair1.crude_num419_impossible
#print axioms Erdos787Analytic.Sub421AvgPair1.card_spec419_le419
#print axioms Erdos787Analytic.Sub421AvgPair1.exists_mainSet_superset_spec419
#print axioms Erdos787Analytic.Sub421AvgPair1.avgPair_r1_419
#print axioms Erdos787Analytic.Sub421AvgPair1.avgPair_r1_419_of_specCard419
#print axioms Erdos787Analytic.Sub421AvgPair1.eight_le_alpha_mul_produced419
#print axioms Erdos787Analytic.Sub421AvgPair1.tau1Canon_ge_produced419
#print axioms Erdos787Analytic.Sub421AvgPair1.log_card_ge_produced419
#print axioms Erdos787Analytic.Sub421AvgPair1.avgPair_r1_produced419
