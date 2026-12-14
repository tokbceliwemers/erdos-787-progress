import Erdos787Analytic.Sub419CoreS
import Erdos787Analytic.Sub422InsideHunt
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub216L2Pair
import Erdos787Analytic.Sub218SignedMain

/-!
# Sub424 (scratch): kernel identity for the inside term, closure audit,
# conditional allowance, outside-Spec bound, obstructions

Scratch only: `C:\Temp\opencode\sub424_kernel.lean`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub424_kernel.lean` from
`proofs\analytic` (retry once). No `lake build`, no `sorry`.

Imports: `Erdos787Analytic.Sub419CoreS` / `Sub422InsideHunt` /
`Sub219ModelSq` / `Sub215FourierPair` / `Sub216L2Pair` /
`Sub218SignedMain`. `BernsteinChang.lean` is in-tree at
`proofs/analytic/Erdos787Analytic/BernsteinChang.lean`, module
`Erdos787Analytic.BernsteinChang`, namespace `Erdos787Analytic` (root;
imported transitively by Sub215). It contains **no** Bohr near-constancy
lemma (no `Bohr`/`bohr` at all): its Bernstein content is the exponential
majorant `bernFactor`/`sum_exp_bern_le` and Chang's bound
`card_mul_sq_le_two_mul_log_of_dissociated` (BernsteinChang:528-537) /
`exists_dissociated_span_largeSpectrum_card_le` (:542-557). There is no
`Sub08Chang208` file in-tree; the Chang inputs are `ChangDissociated`
(`DissociatedSet`, `largeSpectrum_subset_span_maximal_dissociated`) and
`BernsteinChang` above. `Sub317Sampling.lean` exists but is unused here.

## §0. Verdicts (verbatim in-tree resolutions)

* **Sub215 pair form is `Ŝ(ψ+ψ)·conj(Ê_T ψ)²`, not `|Ê|²Ŝ` and not
  `Ê²·conj(Ŝ(2ψ))` in Mathlib dress.** `pairRel215_fourier`
  (Sub215FourierPair:173-179):
  `((pairRel215 S T : ℕ) : ℂ) = (N : ℂ)^2 * ∑ ψ : AddChar (ZMod N) ℂ,
    fourierCoeff (ind215 S) (ψ + ψ)
      * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2`,
  with `fourierCoeff f ψ = (card G)⁻¹ ∑ x, f x * conj (ψ x)`
  (Sub215 header §1). Hence `errPart215` (Sub215:613-617) is
  `(N:ℂ)^2 * ∑ ψ∈Φ, fourierCoeff (ind215 S) (ψ+ψ)
    * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ))^2`,
  `specB215` (Sub215:372-376, the `B_{r,ψ}`) is the *real* sum
  `∑_{y∈good_r} ‖fourierCoeff (ind215 E_y) ψ‖^2 / |E_y|`, and the signed
  fibre weight is `wSpec216` (Sub216:122-127):
  `W_ψ = ∑_{y∈good_r} |E_y|⁻¹ * conj(Ê_y ψ)^2` (complex;
  `‖W_ψ‖ ≤ B_{r,ψ}`). `InsideAbs419` (Sub419CoreS:308-312) is
  `N²·∑_{ψ∈(mainSet215 D).filter (≠0)} ‖Ŝ(ψ+ψ)‖·B_{r,ψ}` and the signed
  inside is `errSumPart215 … ((mainSet215 D).filter (≠0))`
  (`CoreS419`, Sub419CoreS:123-147 = Sub417 `CoreS416`).
  Coset test (`sub424_numeric.py`): `N=9`, `S=T={1,4,7}=1+{0,3,6}`:
  brute pair count `9`; correct form `9`; both `|Ê|²`-forms `≈0`
  (details in the report). So the assignment's initial
  `Ŝ(-2ψ)B_ψ` / `a-b-2s` kernel is **wrong in-tree**; the correct kernel
  argument is `a+b-t`, `t∈2S`, i.e. `a+b-2s`, `s∈S` (§2 below).
* **`closure(D)` is the subgroup generated, not the dissociated span.**
  Every occurrence is `AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))`
  (e.g. Sub215:896,925; Sub219:808-812; Sub419CoreS:128).
  `DissociatedSet` (ChangDissociated:20-22) says subset sums are distinct;
  it does **not** say the subgroup generated equals the {-1,0,1}-span
  (multiples `k·ψ`, `|k|≥2`, are in the subgroup; e.g. a singleton
  `{generator}` of `Ẑ₉` generates all `9` characters, `9 > 3^1`, so
  `|closure| ≤ 3^{|D|}` is false; cf. Sub419CoreS:75-80 on `2^{|D|}`).
  Therefore the **subgroup branch** applies:
  `M_D = mainSet215 D = {ψ | ψ+ψ ∈ closure(D)}` (Sub215:922-925) is the
  doubling-preimage of a subgroup, hence a subgroup of the dual, and
  `K_D(t) = ∑_{ψ∈M_D} ψ(t) = |M_D|` if `t ∈ annihilator216 D`, else `0`
  (Sub216 `sum_mainSet216`). **No** product formula
  `∏(1+χ_i+χ_i⁻¹)` is available/proved for this `K_D`.
* **Kernel identity (proved here, §2):**
  `errPart215 S T (mainSet215 D)
     = (N:ℂ)⁻¹ * ∑_{s∈S} ∑_{a∈T} ∑_{b∈T} K_D(a+b-(s+s))`
  with `K_D` as above (and the `t∈2S` form). Averaged over `good_r`
  this is `errSumPart_mainSet_eq_kernel424_s424`. Substituting the
  indicator form gives the annihilator count
  `(|M_D|/N)·#{t∈2S,a,b∈E_y : a+b-t∈ann(M_D)}` per fibre
  (`errPart_mainSet_eq_triple424`, = Sub218
  `errPart215_mainSet215_eq_triple218`; averaged:
  `part216_eq_kernelCount424`, = Sub218 `part216_eq_weightedTriple218`).
* **Positivity stops at `-main0`, not at `-allowance`.**
  `K_D ≥ 0` gives `Part216 ≥ 0`, i.e.
  `Re(inside) ≥ -main0` (`re_inside_ge_neg_main0_424`, Sub216
  `part216_nonneg216`/`neg_main0_le_re_errSumPart216`). The allowance
  form is *equivalent* to the annihilator-count strengthening
  `main0 - (1/4)ατ(r)#good_r ≤ Part216` (`Inside424`, §3;
  `signedReLevel424_of_part_ge424`). Kernel positivity alone does not
  prove it: scalar obstruction `kernelPos_not_implies_allowance424`
  (§4; coset numerology in report: `Part=9`, `main0=3`, `Re=+6`,
  `InsideAbs=6` vs allowance `1/4` at `τ₁=1` — absolute `Inside419`
  fails at abstract D219-package scale, signed holds).

## What is proved here

§1 `kernel424` + indicator/nonnegativity (subgroup branch).
§2 per-fibre `t∈2S` and `s∈S` kernel identities + averaged form +
count corollaries.
§3 `Inside424` (kernel-count strengthening at produced/`D219` data)
→ `SignedRe422`/`CoreS419`; unconditional `-main0` bound restated.
§4 outside-Spec absolute bound (`≤ |S|η#good`, `≤ allowance/2` under
`η ≤ τ/(8N)`), the `η²≤term219` arithmetic (`r≥3` sufficient;
`r=1,2` scalar counterexamples to deriving `η ≤ τ/(8N)` from
`η²≤term219`, `τ≤|S|`, `#good≤|S|^r` alone), spec-part crude failure
(scalar), absolute-vs-signed scalar obstruction.
`Inside419`/`CoreS419` themselves are **not** proved unconditionally.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub419CoreS
open Erdos787Analytic.Sub422InsideHunt
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub424Kernel

set_option maxRecDepth 8192

/-! ## §1. The kernel `K_D` and the subgroup (annihilator) branch -/

/-- **Kernel424**: `K_D(t) = ∑_{ψ∈M_D} ψ(t)`, where
`M_D = mainSet215 D = {ψ | ψ+ψ ∈ AddSubgroup.closure ↑D}`
(Sub215:922-925; subgroup generated — see header). This is the correct
in-tree kernel: the signed summand is `Ŝ(ψ+ψ)·conj(Ê_y ψ)²`, whose
primal expansion (§2) has kernel argument `a+b-t`, `t∈2S`. -/
noncomputable def kernel424 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) (t : ZMod N) : ℂ :=
  ∑ ψ ∈ mainSet215 D, ψ t

/-- **Kernel = annihilator indicator times `|M_D|`** (subgroup branch;
Sub216 `sum_mainSet216`, `annihilator216` Sub216:840-850). In particular
`K_D(t) ∈ {0, |M_D|}`; there is no `∏(1+χ_i+χ_i⁻¹)` factorisation for
the subgroup-generated closure. -/
theorem kernel424_eq_indicator424 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) (t : ZMod N) :
    kernel424 D t
      = if t ∈ annihilator216 D then ((mainSet215 D).card : ℂ) else 0 :=
  sum_mainSet216 D t

/-- `K_D(t)` is a nonnegative real (subgroup branch): `∃ c ≥ 0, K_D(t) = c`. -/
theorem kernel424_nonneg424 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) (t : ZMod N) :
    ∃ c : ℝ, 0 ≤ c ∧ kernel424 D t = (c : ℂ) := by
  rw [kernel424_eq_indicator424]
  by_cases ht : t ∈ annihilator216 D
  · exact ⟨((mainSet215 D).card : ℝ), Nat.cast_nonneg _, by simp [ht]⟩
  · exact ⟨0, le_refl 0, by simp [ht]⟩

/-- Real/imaginary form of kernel nonnegativity. -/
theorem kernel424_re424 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) (t : ZMod N) :
    0 ≤ (kernel424 D t).re ∧ (kernel424 D t).im = 0 := by
  obtain ⟨c, hc0, hc⟩ := kernel424_nonneg424 D t
  rw [hc]
  simp [hc0]

/-! ## §2. Kernel identities (per fibre, averaged, count form) -/

/-- **Per-fibre kernel identity (`t∈2S` form)**:
`errPart_{M_D}(T) = (N:ℂ)⁻¹ * ∑_{t∈2S}∑_{a∈T}∑_{b∈T} K_D(a+b-t)`.
Proof adapted from Sub216 `exists_errPart_mainSet216` / Sub218
`errPart215_mainSet215_eq_triple218` (expansion of
`Ŝ(ψ+ψ)·conj(Ê_T ψ)²` via `fourierCoeff_twoS38`,
`conj_fourierCoeff_ind215216`, `sum_mul_sum216`, then character-sum
swap), stopping at `kernel424` before the annihilator substitution. -/
theorem errPart_mainSet_eq_kernel424_twoS424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    errPart215 S T (mainSet215 D)
      = ((N : ℂ))⁻¹ * ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
          kernel424 D (a + b - t) := by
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
          kernel424 D (a + b - t) := rfl

/-- **Per-fibre kernel identity (`s∈S` form)**:
`errPart_{M_D}(T) = (N:ℂ)⁻¹ * ∑_{s∈S}∑_{a∈T}∑_{b∈T} K_D(a+b-(s+s))`.
This is the assignment's `Σ_{a,b}Σ_{s}K_D(a+b-2s)` with the in-tree
sign/indexing corrected (`a+b-2s`, not `a-b-2s`; `Ŝ(ψ+ψ)conj(Ê)²`, not
`Ŝ(-2ψ)B`). Uses `twoS38 S = S.image (·+·)` and injectivity of doubling
for odd `N`. -/
theorem errPart_mainSet_eq_kernel424_s424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    errPart215 S T (mainSet215 D)
      = ((N : ℂ))⁻¹ * ∑ s ∈ S, ∑ a ∈ T, ∑ b ∈ T,
          kernel424 D (a + b - (s + s)) := by
  classical
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (fun z : ZMod N => z + z) x
      = (fun z : ZMod N => z + z) y → x = y :=
    fun x _ y _ hxy => injective_add_self_of_odd hNodd hxy
  have htwo : (∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
        kernel424 D (a + b - t))
      = ∑ s ∈ S, ∑ a ∈ T, ∑ b ∈ T, kernel424 D (a + b - (s + s)) := by
    unfold Sub38ExtensionEnergy.twoS38
    rw [Finset.sum_image hinj]
  rw [errPart_mainSet_eq_kernel424_twoS424 hNodd S T D, htwo]

/-- **Averaged kernel identity (`s∈S` form)**:
`errSumPart_{M_D} = ∑_{y∈good_r} |E_y|⁻¹ · (N:ℂ)⁻¹ ·
  ∑_{s∈S}∑_{a,b∈E_y} K_D(a+b-2s)`.
`InsideAbs419` is the `N²`-scaled absolute version over `M_D∖{0}`
(`insideAbsPart424` below); the signed inside sum in `CoreS419` is this
quantity minus its `ψ=0` term (`errPart_zero216`, Sub216). -/
theorem errSumPart_mainSet_eq_kernel424_s424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    errSumPart215 S τ₁ K r (mainSet215 D)
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
            * (((N : ℂ))⁻¹ * ∑ s ∈ S,
                ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
                  ∑ b ∈ Sub38ExtensionEnergy.extSet38 S r y,
                    kernel424 D (a + b - (s + s))) := by
  classical
  unfold errSumPart215
  apply Finset.sum_congr rfl
  intro y _
  rw [errPart_mainSet_eq_kernel424_s424 hNodd S
    (Sub38ExtensionEnergy.extSet38 S r y) D]

/-- **Count form** (annihilator density): per fibre,
`errPart_{M_D}(T) = ((|M_D|/N)·Triple(T) : ℂ)` with
`Triple(T) = #{t∈2S,a,b∈T : a+b-t∈ann(M_D)}` (Sub218
`errPart215_mainSet215_eq_triple218`, Sub218:149-152; via §1 indicator). -/
theorem errPart_mainSet_eq_triple424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    errPart215 S T (mainSet215 D)
      = ((((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D : ℝ) : ℂ) :=
  errPart215_mainSet215_eq_triple218 hNodd S T D

/-- Per-fibre nonnegativity (Sub216 `exists_errPart_mainSet216`):
`errPart_{M_D}(T)` is a nonnegative real. This is kernel positivity
`K_D ≥ 0` after the indicator substitution; it gives `Part216 ≥ 0`
only (§3). -/
theorem errPart_mainSet_nonneg424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    ∃ c : ℝ, 0 ≤ c ∧ errPart215 S T (mainSet215 D) = (c : ℂ) :=
  exists_errPart_mainSet216 hNodd S T D

/-- Averaged count form: `Part216 = (|M_D|/N)·weightedTriple218`
(Sub218 `part216_eq_weightedTriple218`, Sub218:243-247). The signed
allowance bound is exactly a lower bound on this count (§3). -/
theorem part216_eq_kernelCount424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    part216 S τ₁ K r D
      = ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D :=
  part216_eq_weightedTriple218 hNodd S τ₁ K r D

/-! ## §3. Positivity: unconditional `-main0`, conditional allowance -/

/-- **Unconditional signed bound from kernel positivity**:
`-main0 ≤ Re(inside_{M_D∖{0}})` for every `D` (odd `N`), where
`main0 = ∑_{good}α|E_y|` (`main0_422`, Sub422:187-191). This is
`Part216 ≥ 0` (Sub216 `part216_nonneg216`) via
`Part216 = main0 + Re(inside)`. It is weaker than the allowance by the
factor `main0/((1/4)ατ#good) ≥ 4` (Sub422:78-80). -/
theorem re_inside_ge_neg_main0_424 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    -(main0_422 S τ₁ K r)
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re :=
  neg_main0_le_re_errSumPart216 hNodd S τ₁ K r D

/-- Level conditional: a Part lower bound at allowance scale gives the
signed bound (`SignedReLevel422`, Sub422:107-112). The hypothesis is
exactly the annihilator-count strengthening below. -/
theorem signedReLevel424_of_part_ge424 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hPart : main0_422 S τ₁ K r
        - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D) :
    SignedReLevel422 S τ₁ K r D := by
  unfold SignedReLevel422
  rw [part216_eq_main0_add_re422] at hPart
  linarith [hPart]

/-- **`Inside424`: the kernel-count strengthening** (produced/`D219`
data as in `Inside419`, Sub419CoreS:485-508, but with the *signed*
annihilator-density conclusion `main0 - allowance ≤ Part216` instead of
the absolute `InsideAbs419 ≤ allowance`). By §2 this is
`(|M_D|/N)·weightedTriple218 ≥ main0 - (1/4)ατ(r)#good_r`; by
`part216_eq_kernelCount424` + `signedReLevel_iff_part422`
(Sub422:242-251) it is equivalent, level by level, to `CoreS419`.
It is **not** proved here: kernel positivity gives only `Part216 ≥ 0`. -/
def Inside424 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
      0 ≤ η → η ≤ 1 / 2 → DissociatedSet D →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η) →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        main0_422 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
          - (1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ part216 (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r D

/-- `Inside424 ⇒ SignedRe422` (hence `CoreS419` by Sub422
`coreS419_of_signedRe422`). This is the conditional positivity theorem:
the missing input is exactly the annihilator-density lower bound on
`weightedTriple218`, not termwise positivity of `K_D`. -/
theorem signedRe422_of_inside424 {kf : ℕ} (hI : Inside424 kf) :
    SignedRe422 kf := by
  intro N instN X Y Y0 Xp X'' d f hprod η D hηnn hηle hdis hηout hαhalf hTail
    r hr1 hrkf
  haveI := instN
  exact signedReLevel424_of_part_ge424 (X''.image f) _ _ r D
    (hI hprod η D hηnn hηle hdis hηout hαhalf hTail r hr1 hrkf)

/-! ## §4. Absolute parts: outside-Spec bound, `η` arithmetic, obstructions -/

/-- Absolute part over a character finset `Φ`:
`N²·∑_{ψ∈Φ}‖Ŝ(ψ+ψ)‖·B_{r,ψ}`. `InsideAbs419` is this at
`Φ = (mainSet215 D).filter (≠0)` (next lemma, `rfl`). -/
noncomputable def insideAbsPart424 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  (N : ℝ) ^ 2 * ∑ ψ ∈ Φ,
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ

theorem insideAbs419_eq_part424 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    InsideAbs419 S τ₁ K r D
      = insideAbsPart424 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) :=
  rfl

/-- Splitting an absolute part over a disjoint union (e.g.
`Φ_outSpec ⊎ Φ_spec` inside `M_D∖{0}`). -/
theorem insideAbsPart424_union424 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) {Φ Φ₁ Φ₂ : Finset (AddChar (ZMod N) ℂ)}
    (hdisj : Disjoint Φ₁ Φ₂) (hΦ : Φ = Φ₁ ∪ Φ₂) :
    insideAbsPart424 S τ₁ K r Φ
      = insideAbsPart424 S τ₁ K r Φ₁ + insideAbsPart424 S τ₁ K r Φ₂ := by
  unfold insideAbsPart424
  rw [hΦ, Finset.sum_union hdisj, mul_add]

/-- **Outside-Spec absolute bound**: if `‖Ŝ(ψ+ψ)‖ ≤ αη` on `Φ`
(e.g. `Φ = {ψ∈M_D∖{0} : 2ψ∉Spec_η}`, where `‖Ŝ‖<αη` by definition of
the density spectrum), then
`N²·∑_Φ‖Ŝ‖B ≤ |S|·η·#good_r`
(via `‖Ŝ‖≤αη` termwise and Parseval `∑_Φ B ≤ #good_r/N`,
Sub216 `sum_specB216_eq`). No `η²≤term219` is used yet. -/
theorem insideAbsPart424_le_of_norm_le424 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) (η : ℝ) (hη : 0 ≤ η)
    (hΦ : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ ((S.card : ℝ) / (N : ℝ)) * η) :
    insideAbsPart424 S τ₁ K r Φ
      ≤ (S.card : ℝ) * η
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαηnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * η :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le) hη
  have hsumB : (∑ ψ ∈ Φ, specB215 S τ₁ K r ψ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ) := by
    refine le_trans ?_ (le_of_eq (sum_specB216_eq hSpos hτ₁pos hKpos r))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => specB215_nonneg S τ₁ K r ψ)
  have hterm : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ)
      ≤ ((S.card : ℝ) / (N : ℝ)) * η * ∑ ψ ∈ Φ, specB215 S τ₁ K r ψ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun ψ hψ =>
      mul_le_mul_of_nonneg_right (hΦ ψ hψ) (specB215_nonneg S τ₁ K r ψ))
  calc insideAbsPart424 S τ₁ K r Φ
      = (N : ℝ) ^ 2 * ∑ ψ ∈ Φ,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * specB215 S τ₁ K r ψ := rfl
    _ ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) * η
          * ∑ ψ ∈ Φ, specB215 S τ₁ K r ψ) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ)) * η
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsumB hαηnn) (by positivity)
    _ = (S.card : ℝ) * η
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
        field_simp

/-- Outside-Spec part `≤ allowance/2` **under** `η ≤ τ(r)/(8N)`
(the needed comparison `|S|η#good ≤ (1/8)ατ#good`). Whether
`η²≤term219(r)` gives `η ≤ τ/(8N)` is the arithmetic question of the
next two lemmas (yes for `r≥3` from `τ≤|S|`, `#good≤|S|^r`; no for
`r=1,2` from those inputs alone). -/
theorem insideAbsPart424_le_half_allow424 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) (η : ℝ) (hη : 0 ≤ η)
    (hΦ : ∀ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ ((S.card : ℝ) / (N : ℝ)) * η)
    (hητ : η ≤ Sub44Propagation.tau44 τ₁ K r / (8 * (N : ℝ))) :
    insideAbsPart424 S τ₁ K r Φ
      ≤ (1 / 2) * ((1 / 4) * ((S.card : ℝ) / (N : ℝ))
          * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  refine le_trans (insideAbsPart424_le_of_norm_le424 hSpos hτ₁pos hKpos r Φ η hη hΦ) ?_
  have hfactor : (0 : ℝ) ≤ (S.card : ℝ)
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : (S.card : ℝ) * η
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) * (Sub44Propagation.tau44 τ₁ K r / (8 * (N : ℝ)))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    calc (S.card : ℝ) * η
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = ((S.card : ℝ) * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) * η := by ring
      _ ≤ ((S.card : ℝ) * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
            * (Sub44Propagation.tau44 τ₁ K r / (8 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hητ hfactor
      _ = (S.card : ℝ) * (Sub44Propagation.tau44 τ₁ K r / (8 * (N : ℝ)))
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring
  refine le_trans hle (le_of_eq ?_)
  field_simp
  ring

/-- **`η ≤ τ/(8N)` from `η²≤term219` for `r≥3`** (pure arithmetic;
`term219` is `τ³#good/(16(r+1)N²|S|^{r+1})`, Sub219:740-744 — here
`Nn,s,g` are the reals `N,|S|,#good`). Proof: `η²≤term219≤τ²/(64N²)`
using `τ≤s`, `g≤s^r`, `4≤r+1`; then take square roots. -/
theorem eta_le_tau_div424 {η τ Nn s g : ℝ} {r : ℕ}
    (hN : 0 < Nn) (hs : 0 < s) (hτnn : 0 ≤ τ) (hηnn : 0 ≤ η) (hg0 : 0 ≤ g)
    (hr : 3 ≤ r) (hτs : τ ≤ s) (hg : g ≤ s ^ r)
    (hη2 : η ^ 2 ≤ τ ^ 3 * g / (16 * ((r : ℝ) + 1) * Nn ^ 2 * s ^ (r + 1))) :
    η ≤ τ / (8 * Nn) := by
  have hr1 : (4 : ℝ) ≤ (r : ℝ) + 1 := by
    have hr' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hsq : η ^ 2 ≤ (τ / (8 * Nn)) ^ 2 := by
    by_cases hτ0 : τ = 0
    · rw [hτ0] at hη2 ⊢
      simpa using hη2
    · have hτpos : 0 < τ := hτnn.lt_of_ne' hτ0
      have hNne : Nn ≠ 0 := hN.ne'
      have hden : (0 : ℝ) < 16 * ((r : ℝ) + 1) * Nn ^ 2 * s ^ (r + 1) := by
        have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        positivity
      have htg : τ * g ≤ s ^ (r + 1) := by
        calc τ * g ≤ s * s ^ r :=
              mul_le_mul hτs hg hg0 hs.le
          _ = s ^ (r + 1) := by rw [pow_succ]; ring
      have hkey : 4 * τ * g ≤ ((r : ℝ) + 1) * s ^ (r + 1) := by
        calc 4 * τ * g = 4 * (τ * g) := by ring
          _ ≤ 4 * s ^ (r + 1) :=
              mul_le_mul_of_nonneg_left htg (by norm_num)
          _ ≤ ((r : ℝ) + 1) * s ^ (r + 1) :=
              mul_le_mul_of_nonneg_right hr1 (pow_nonneg hs.le _)
      have hterm : τ ^ 3 * g / (16 * ((r : ℝ) + 1) * Nn ^ 2 * s ^ (r + 1))
          ≤ (τ / (8 * Nn)) ^ 2 := by
        rw [div_le_iff₀ hden]
        have heq : (τ / (8 * Nn)) ^ 2
            * (16 * ((r : ℝ) + 1) * Nn ^ 2 * s ^ (r + 1))
            = τ ^ 2 * (((r : ℝ) + 1) * s ^ (r + 1)) / 4 := by
          field_simp
          ring
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left hkey (sq_nonneg τ)
        nlinarith [hmul]
      exact le_trans hη2 hterm
  have h1 : Real.sqrt (η ^ 2) ≤ Real.sqrt ((τ / (8 * Nn)) ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hηnn,
    Real.sqrt_sq (div_nonneg hτnn (mul_nonneg (by norm_num) hN.le))] at h1

/-- **`r=1` obstruction to the same arithmetic**: `η²≤term219(1)`,
`τ≤s`, `g≤s` do **not** imply `η ≤ τ/(8N)` (counterexample
`η=17/100`, `τ=Nn=s=g=1`: `η²=0.0289 ≤ 1/32=term219(1)` but
`η=0.17 > 1/8=0.125`). So the outside-Spec `allowance/2` bound via
`η≤τ/(8N)` is unavailable at `r=1` from `η²≤term219` + the crude
`τ≤|S|`, `#good≤|S|^r` inputs alone (any extra in-tree input would
have to exclude these values, e.g. a better `#good` bound). -/
theorem eta_le_tau_div_false_r1_424 :
    ¬ ∀ (η τ Nn s g : ℝ), 0 < Nn → 0 < s → 0 ≤ τ → 0 ≤ η → 0 ≤ g →
      τ ≤ s → g ≤ s ^ (1 : ℕ) →
      η ^ 2 ≤ τ ^ 3 * g / (16 * (((1 : ℕ) : ℝ) + 1) * Nn ^ 2 * s ^ ((1 : ℕ) + 1)) →
      η ≤ τ / (8 * Nn) := by
  intro h
  have h1 := h (17 / 100) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **`r=2` obstruction** (same values with `η=7/50`:
`η²=0.0196 ≤ 1/48=term219(2)` at `τ=Nn=s=g=1`, but `η>1/8`). -/
theorem eta_le_tau_div_false_r2_424 :
    ¬ ∀ (η τ Nn s g : ℝ), 0 < Nn → 0 < s → 0 ≤ τ → 0 ≤ η → 0 ≤ g →
      τ ≤ s → g ≤ s ^ (2 : ℕ) →
      η ^ 2 ≤ τ ^ 3 * g / (16 * (((2 : ℕ) : ℝ) + 1) * Nn ^ 2 * s ^ ((2 : ℕ) + 1)) →
      η ≤ τ / (8 * Nn) := by
  intro h
  have h1 := h (7 / 50) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Kernel positivity does not imply the absolute bound**
(scalar coset numerology: `main0=3`, allowance `1/4`, `Re(inside)=6`,
`InsideAbs=6` — the `N=9` coset example of the header/report, at
abstract scale `τ₁=1`): `-main0 ≤ Re` (kernel consequence) and
`-Re ≤ InsideAbs` (`inside419_re_ge` relation) hold, but
`InsideAbs ≤ allowance` fails. Hence no proof of `Inside419` from
kernel positivity + `D219`-package numerology alone can work; the
signed form (`Inside424`) is the correct target, and it is strictly
weaker (Sub422 `signed_not_implies_absolute422`). -/
theorem kernelPos_not_implies_absolute424 :
    ¬ ∀ main0 allow Re I : ℝ, 0 ≤ main0 → -main0 ≤ Re → -Re ≤ I
      → I ≤ allow := by
  intro h
  have h1 := h 3 (1 / 4) 6 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- **Closure-size scalar obstruction**: `|closure(D)| ≤ 3^{|D|}` is
false already for a singleton generating set in a group of order `9`
(`|closure|=9 > 3^1`); the subgroup-generated closure
(`AddSubgroup.closure ↑D`, §0) contains all multiples `kψ`, unlike the
{-1,0,1}-span. (Concrete group: `D={ψ₁}` in `Ẑ₉`; see report.) Hence
the crude spec-part estimate via `|closure|≤3^{|D|}` (assignment §3)
has no in-tree basis; cf. Sub419CoreS:75-80 for `2^{|D|}`. -/
theorem closure_card_le_three_pow_false424 :
    ¬ ∀ m d : ℕ, m ≤ 3 ^ d := by
  intro h
  have h1 := h 9 1
  norm_num at h1

end Erdos787Analytic.Sub424Kernel

#print axioms Erdos787Analytic.Sub424Kernel.kernel424_eq_indicator424
#print axioms Erdos787Analytic.Sub424Kernel.kernel424_nonneg424
#print axioms Erdos787Analytic.Sub424Kernel.errPart_mainSet_eq_kernel424_twoS424
#print axioms Erdos787Analytic.Sub424Kernel.errPart_mainSet_eq_kernel424_s424
#print axioms Erdos787Analytic.Sub424Kernel.errSumPart_mainSet_eq_kernel424_s424
#print axioms Erdos787Analytic.Sub424Kernel.errPart_mainSet_eq_triple424
#print axioms Erdos787Analytic.Sub424Kernel.part216_eq_kernelCount424
#print axioms Erdos787Analytic.Sub424Kernel.re_inside_ge_neg_main0_424
#print axioms Erdos787Analytic.Sub424Kernel.signedReLevel424_of_part_ge424
#print axioms Erdos787Analytic.Sub424Kernel.signedRe422_of_inside424
#print axioms Erdos787Analytic.Sub424Kernel.insideAbsPart424_le_of_norm_le424
#print axioms Erdos787Analytic.Sub424Kernel.insideAbsPart424_le_half_allow424
#print axioms Erdos787Analytic.Sub424Kernel.eta_le_tau_div424
#print axioms Erdos787Analytic.Sub424Kernel.eta_le_tau_div_false_r1_424
#print axioms Erdos787Analytic.Sub424Kernel.eta_le_tau_div_false_r2_424
#print axioms Erdos787Analytic.Sub424Kernel.kernelPos_not_implies_absolute424
#print axioms Erdos787Analytic.Sub424Kernel.closure_card_le_three_pow_false424
