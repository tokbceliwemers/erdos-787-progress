import Erdos787Analytic.Sub424Kernel
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub226CosetClique

/-!
# Sub485 (scratch): attack on `Inside424` via Sub412 KM — conditional theorem,
# spectral-density impossibility at produced scale, generator-`D` case

Scratch only: `C:\Temp\opencode\sub485_inside.lean` (+ `.md`). No edits to
`proofs/`. Verify with `lake env lean C:\Temp\opencode\sub485_inside.lean`
from `proofs\analytic` (retry once). No `lake build`, no `sorry`.

Imports: `Sub424Kernel` (kernel/`Inside424`), `Sub412KMFinal` (unconditional
KM), `Sub370WeightedAt` (`km_level0_only279`), `Sub226CosetClique`
(level-0 coset bound).

## §0. Verbatim definitions (quoted in-tree)

* `Inside424` (Sub424Kernel:347-373):
```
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
        main0_422 (X''.image f) (tau1Canon) (8 * Real.exp (363 * kf)) r
          - (1 / 4) * α * tau44 … r * (#good_r : ℝ)
          ≤ part216 (X''.image f) (tau1Canon) (8 * Real.exp (363 * kf)) r D
```
  with `α = |S|/N`, `S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8exp(363kf)`.
* `M_D = mainSet215 D` (Sub215FourierPair:922-925):
```
noncomputable def mainSet215 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    Finset (AddChar (ZMod N) ℂ) :=
  Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ =>
    ψ + ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
```
  i.e. `M_D = {ψ | 2ψ ∈ closure(D)}`, `closure(D)` the subgroup generated
  (`AddSubgroup.closure`), **not** the dissociated span. `D219` is not a
  `def`; it is the witness of Sub219 `tailGain217_at_produced219`
  (Sub219ModelSq:962-985): a dissociated `D` with `‖Ŝ‖≤αη` (`η:=η219≤1/2`)
  outside `closure(D)` and `TailGain217` at levels `1≤r<kf`.
* `annihilator216 D` (Sub216L2Pair:840-842):
```
noncomputable def annihilator216 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    Finset (ZMod N) :=
  Finset.univ.filter (fun x => ∀ ψ ∈ mainSet215 D, ψ x = 1)
```
  and `|ann(M_D)|·|M_D| = N` (Sub226CosetClique:369-371
  `card_ann_mul_card_mainSet225`).
* `tripleCount218` (Sub218SignedMain:126-129):
```
noncomputable def tripleCount218 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
    (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0)
```
* `weightedTriple218` (Sub218SignedMain:234-238):
```
noncomputable def weightedTriple218 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : ℝ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    tripleCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D
      * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
```
  with `E_y = extSet38 S r y = {a ∈ S | ∀ j, y j + a ∈ 2S}`
  (`2S = twoS38 S = S.image (·+·)`), `goodPrefixes S τ r` the pairwise-good
  `r`-tuples with `τ(r) ≤ |E_y|` (`τ(r) = τ₁/(2K)^(r-1)`, `tau44`).
* `part216 = (|M_D|/N)·weightedTriple218` (`part216_eq_weightedTriple218`,
  Sub218:243-247; `part216_eq_kernelCount424`, Sub424:301-306) and
  `main0_422 = Σ_{good_r} α|E_y|` (Sub422:187-191). So `Inside424` at a level
  is exactly `(|M_D|/N)·weightedTriple218 ≥ main0 − (1/4)ατ(r)#good_r`
  (`InsideLevel485` below).

## §1. What is proved here

* (KM is level-0 only in-tree, restated) `exists_km485` (Sub412
  unconditional `∃C>0, KMInput230le265 C`) and `km_level0_only485`
  (Sub370 `km_level0_only279` verbatim): KM + budget ⇒ hp1
  `|S|²/(8exp(363kf)) ≤ midRepSum44 S` and `−α|S|² ≤ Re(err215 S S)` —
  one fibre `T=S`, all characters, `r=0`. No `1≤r` weighted bound.
* (Conditional theorem) `insideLevel_of_km485`: **per-fibre KM density**
  (`KMDensity485`: `|E_y|²·exp(−C(log(2N/|E_y|))¹²) ≤ pair(E_y)` on good
  fibres — the form KM *would* give on integer lifts of `E_y`, since
  `midRep(E_y) ≤ pair(E_y)` as `E_y⊆S`) **+ log bound** `log(2N/|E_y|)≤L`
  **+ spectral-density hypothesis** `SpectralDensity485`:
  `α·exp(C·L¹²) ≤ |M_D|/N` ⟹ `InsideLevel485` (the level form of
  `Inside424`). Hence `inside424_of_km_spectral485`: the bundle at every
  produced tuple/`D219`-package/`1≤r<kf` ⟹ `Inside424 kf`, hence
  `SignedRe422 kf` (Sub424 `signedRe422_of_inside424`).
  Proof: `pair(E_y) ≤ Triple_y` (Sub218 `pairEnergy_le_tripleCount218`,
  via `part216_ge_pairEnergy218`), KM density summed gives
  `Part ≥ ρ·exp(−CL¹²)·Σ|E_y|` with `ρ=|M_D|/N`, and the spectral
  hypothesis is exactly `ρ·exp(−CL¹²) ≥ α`, i.e. `Part ≥ main0 ≥
  main0 − allowance`.
* (The spectral hypothesis is the whole content, and it is false at
  produced scale for `C·ℓ_S¹¹>1`) `rho_mainSet_le_one485` (`ρ≤1`),
  `spectral_necessary485` (spectral ⟹ `C·L¹² ≤ log(1/α)`), and
  `spectral_impossible485`: if `ℓ:=log(2/α)`, `ℓ≤L` (automatic when a good
  fibre exists, since `E_y⊆S` gives `ℓ_S≤ℓ_{E_y}≤L`;
  `log_twoN_div_le_of_subset485`) and `1 < C·ℓ¹¹`, then
  `¬ SpectralDensity485`. I.e. the KM-pair route needs
  `C·ℓ_S¹¹ < 1` — `C < ℓ_S⁻¹¹` — and even then only with `ρ≈1`; for
  `|M_D|` small the pair route loses the `Triple/pair` factor entirely
  (needed density `α/ρ = |S|/|M_D|`, numerics §2). Scalar form:
  `km_density_alone_false485`.
* (`D` generating everything) `mainSet_eq_univ485`, `rho_eq_one485`,
  `outSet_eq_empty485`: if `closure(D)` is the whole dual (e.g. a singleton
  `{ψ₁}`, `ψ₁` a generator — dissociated, vacuous outside-closure bounds,
  `TailGain217` vacuous since `outSet216 D = ∅`), then `M_D` = all
  characters, `ρ=1`, `ann(M_D)={0}` (by `|ann|·|M|=N`), `Triple_y = pair(E_y)`
  and `Inside424` at that `D` is exactly the AvgPair-strength statement
  `Σ pair(E_y)/|E_y| ≥ main0 − (1/4)ατ#good`. KM per-fibre density
  `exp(−Cℓ_E¹²)` vs needed `α`: insufficient unless `Cℓ_E¹¹≲1`.
* (Level-0 coset bound, for contrast) `triple_S_ge485` restates Sub226
  `triple_ge_coset225`: `|S|³/|M_D|² ≤ tripleCount218 S S D` unconditionally
  at `T=S`; the fibre version (`T=E_y`, `r≥1`) is exactly the missing input
  (Sub418 chain `TripleTau219 ⇒ … ⇒ WeightedAt` modulo
  `TripleTauAtProduced416`; Sub263 `SignedMainInput257 ⇒ WeightedAt`).

## §2. Numerics (`sub485_inside.md`; exact brute force in `ZMod N`)

`N∈{27,45,63,99,101,105}`, `S` = subgroup / coset / interval / AP /
two-intervals / random / random-in-interval, `τ₁=midRep(S)/(2|S|)`,
`K=20` (and `10⁶` spot check), `r=1,2`, `D∈{∅, {1}, Spec_{1/2}}`:
**no failures** of the level inequality (min ratio over `genall` `2.12`;
`D=∅` gives `Part = main0` exactly; `Spec` min `1.0045` in a case with
`M={0}`). So `Inside424`'s level form is numerically robust — but the KM
threshold is `C ≤ Ccrit ≈ 10⁻⁵–5·10⁻³` in all tested cases (`ℓ_S≈2`), and
`Ccrit ~ ℓ_S⁻¹¹` in general: KM per-fibre density is below the needed
`α/ρ` by `exp(Cℓ¹²−ℓ_S+log ρ)`. Verdict: **Inside424 is not provable from
Sub412 KM via the pair/triple route; the spectral-density hypothesis is
exactly the missing non-KM input** (equivalently `TripleTauAtProduced416` /
`SignedMainInput257` strength at `D219`). KM's in-tree content remains
level-0 hp1 with budget `exp(363kf)` absorbing `(log kf)¹²`; at `r≥1` the
budget is the `α` scale, which `exp(−Cℓ¹²)` cannot meet.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub370WeightedAt
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub422InsideHunt
open Erdos787Analytic.Sub424Kernel
open Erdos787Analytic.Sub226CosetClique
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub500Inside

set_option maxRecDepth 8192

/-! ## §1. KM in-tree: unconditional, but level-0 only -/

/-- Sub412 unconditional KM (restated): `∃ C, 0 < C ∧ KMInput230le265 C`. -/
theorem exists_km485 : ∃ C : ℝ, 0 < C ∧ KMInput230le265 C :=
  Erdos787Analytic.Sub412KMFinal.exists_KMInput412

/-- Sub370 `km_level0_only279` verbatim: KM + budget at a produced tuple
gives hp1 and the level-0 signed bound only (one fibre `T=S`, all
characters, `r=0`, main term essentially cancelled). It gives no `1≤r`
weighted bound over `good_r` and nothing restricted to `M_{D219}`. -/
theorem km_level0_only485 {C : ℝ} (hC : 0 < C) (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hk2 : 2 ≤ kf)
    (hbudget : C * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)
      ∧ -((((X''.image f).card : ℝ) / (N : ℝ))
          * (((X''.image f).card : ℝ)) ^ 2)
        ≤ (err215 (X''.image f) (X''.image f)).re :=
  km_level0_only279 hC hKM hk2 hbudget hprod

/-- Level-0 coset bound (Sub226 `triple_ge_coset225`, restated):
`|S|³/|M_D|² ≤ tripleCount218 S S D` unconditionally at `T=S`. The fibre
version at `T=E_y`, `r≥1`, is the missing input. -/
theorem triple_S_ge485 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    (S.card : ℝ) ^ 3 / ((mainSet215 D).card : ℝ) ^ 2
      ≤ tripleCount218 S S D :=
  triple_ge_coset225 hNodd S D

/-! ## §2. The conditional theorem: KM density + spectral density ⟹ Inside -/

/-- Level form of `Inside424`'s conclusion (Sub424:362-373 at one `r`):
`main0 − (1/4)ατ(r)#good_r ≤ part216`, i.e. by
`part216_eq_weightedTriple218`, `(|M_D|/N)·weightedTriple218 ≥ main0 −
(1/4)ατ(r)#good_r`. -/
def InsideLevel485 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  main0_422 S τ₁ K r
      - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
    ≤ part216 S τ₁ K r D

/-- **Per-fibre KM density** (`KMDensity485`): the bound KMInput230le265
would give on an integer lift of each good fibre `E_y` (with `M=N`),
using `midRep(E_y) ≤ pair(E_y)` (midpoints in `E_y⊆S` are midpoints in
`S`). Stated as the named hypothesis: the lift/`midRepInt ≤ pairEnergy38`
bridge at fibres is not in-tree, and §3 shows the bound is in any case
far below the needed scale. -/
def KMDensity485 {N : ℕ} [NeZero N] (C : ℝ) (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) : Prop :=
  ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log
            (2 * (N : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)

/-- **Spectral-density hypothesis** (`SpectralDensity485`):
`α·exp(C·L¹²) ≤ ρ := |M_D|/N`, where `L` bounds every fibre log
`log(2N/|E_y|)`. By §2's proof this is exactly what the KM-pair route
needs (`Part ≥ ρ·exp(−CL¹²)·Σ|E_y| ≥ main0`); §3 shows it fails at
produced scale whenever `C·ℓ_S¹¹ > 1`. -/
def SpectralDensity485 {N : ℕ} [NeZero N] (C L : ℝ) (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ((S.card : ℝ) / (N : ℝ)) * Real.exp (C * L ^ 12)
    ≤ ((mainSet215 D).card : ℝ) / (N : ℝ)

/-- **Conditional level theorem**: per-fibre KM density + fibre-log bound
`L` + spectral density ⟹ the `Inside424` level bound. The proof is the
scale computation of the header: `Part = ρ·weightedTriple ≥ ρ·Σ pair/|E|`
(Sub218 `pairEnergy_le_tripleCount218`) `≥ ρ·exp(−CL¹²)·Σ|E| ≥ α·Σ|E| =
main0 ≥ main0 − allowance`. -/
theorem insideLevel_of_km485 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K C L : ℝ} {r : ℕ} {D : Finset (AddChar (ZMod N) ℂ)}
    (hNodd : Odd N) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hr : 1 ≤ r)
    (hCnn : 0 ≤ C)
    (hdense : KMDensity485 C S τ₁ K r)
    (hlogb : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      Real.log (2 * (N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) ≤ L)
    (hspec : SpectralDensity485 C L S D) :
    InsideLevel485 S τ₁ K r D := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hρnn : (0 : ℝ) ≤ ((mainSet215 D).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  -- fibre cardinalities: `0 < |E_y| ≤ N` on good fibres
  have hEpos : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    fun y hy => lt_of_lt_of_le (Sub44Propagation.tau44_pos hτ₁pos hKpos r)
      (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  have hEleN : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ (N : ℝ) := by
    intro y
    have h := Finset.card_le_card
      (Finset.subset_univ (Sub38ExtensionEnergy.extSet38 S r y))
    rw [Finset.card_univ, ZMod.card N] at h
    exact_mod_cast h
  -- per-fibre: `|E_y|·exp(−CL¹²) ≤ pair_y/|E_y|`
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      Real.exp (-(C * L ^ 12))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
    intro y hy
    have hepos := hEpos y hy
    have hene : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 :=
      hepos.ne'
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hepos]
      have := hEleN y
      nlinarith [hNpos]
    have hpowle : (Real.log (2 * (N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12
        ≤ L ^ 12 :=
      pow_le_pow_left₀ hlognn (hlogb y hy) 12
    have hCle : C * (Real.log (2 * (N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12
        ≤ C * L ^ 12 :=
      mul_le_mul_of_nonneg_left hpowle hCnn
    have hexpmono : Real.exp (-(C * L ^ 12))
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12)) :=
      Real.exp_le_exp.mpr (neg_le_neg hCle)
    have h1 : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
          * Real.exp (-(C * L ^ 12))
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hexpmono
        (pow_nonneg hepos.le 2)) (hdense y hy)
    have h3 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hepos.le)
    have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
          * Real.exp (-(C * L ^ 12))
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
        = Real.exp (-(C * L ^ 12))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [pow_two]
      calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * Real.exp (-(C * L ^ 12))
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          = Real.exp (-(C * L ^ 12))
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹) := by
            ring
        _ = Real.exp (-(C * L ^ 12))
              * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
            rw [mul_inv_cancel_right₀ hene]
    rw [← heq]
    exact h3
  -- summed KM density: `exp(−CL¹²)·Σ|E_y| ≤ Σ pair_y/|E_y|`
  have hsum : Real.exp (-(C * L ^ 12))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  -- `Part ≥ ρ·exp(−CL¹²)·Σ|E_y|` (Sub218 pair≤triple route)
  have hPart : ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (Real.exp (-(C * L ^ 12))
          * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)))
      ≤ part216 S τ₁ K r D :=
    le_trans (mul_le_mul_of_nonneg_left hsum hρnn)
      (part216_ge_pairEnergy218 hNodd S τ₁ K r D)
  -- spectral density upgrades `ρ·exp(−CL¹²)` to `≥ α`
  have hSumnn : (0 : ℝ) ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    Finset.sum_nonneg (fun y _ => Nat.cast_nonneg _)
  have hexp1 : Real.exp (C * L ^ 12) * Real.exp (-(C * L ^ 12)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hαSum : ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (Real.exp (-(C * L ^ 12))
          * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) := by
    have h : (((S.card : ℝ) / (N : ℝ)) * Real.exp (C * L ^ 12))
          * (Real.exp (-(C * L ^ 12))
            * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)))
        ≤ (((mainSet215 D).card : ℝ) / (N : ℝ))
          * (Real.exp (-(C * L ^ 12))
            * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) :=
      mul_le_mul_of_nonneg_right hspec
        (mul_nonneg (Real.exp_pos (-(C * L ^ 12))).le hSumnn)
    have heq : (((S.card : ℝ) / (N : ℝ)) * Real.exp (C * L ^ 12))
          * (Real.exp (-(C * L ^ 12))
            * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)))
        = ((S.card : ℝ) / (N : ℝ))
          * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
      calc (((S.card : ℝ) / (N : ℝ)) * Real.exp (C * L ^ 12))
              * (Real.exp (-(C * L ^ 12))
                * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)))
          = ((S.card : ℝ) / (N : ℝ))
              * (Real.exp (C * L ^ 12) * Real.exp (-(C * L ^ 12)))
              * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                  ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by ring
        _ = ((S.card : ℝ) / (N : ℝ))
              * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                  ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
            rw [hexp1]; ring
    rwa [heq] at h
  -- `main0 = α·Σ|E_y|` and allowance `≥ 0`
  have hmain0 : main0_422 S τ₁ K r
      = ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
    unfold main0_422
    rw [Finset.mul_sum]
  have hallow : (0 : ℝ) ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ))
      * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαnn)
      (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le) (Nat.cast_nonneg _)
  unfold InsideLevel485
  rw [hmain0]
  linarith [hαSum, hPart, hallow]

/-- **Produced form**: if at every produced tuple, every `D` satisfying
the `Inside424` package (dissociated, `‖Ŝ‖≤αη` and `≤α/2` outside
`closure(D)`, `TailGain217`), and every `1≤r<kf`, the bundle
`KMDensity485 ∧ (fibre logs ≤ L) ∧ SpectralDensity485` holds, then
`Inside424 kf` (hence `SignedRe422 kf` by Sub424
`signedRe422_of_inside424`). -/
theorem inside424_of_km_spectral485 {kf : ℕ} {C L : ℝ} (hCnn : 0 ≤ C)
    (hHyp : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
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
          KMDensity485 C (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
            ∧ (∀ y ∈ goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r,
                Real.log (2 * (N : ℝ)
                  / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
                  ≤ L)
            ∧ SpectralDensity485 C L (X''.image f) D) :
    Inside424 kf := by
  intro N instN X Y Y0 Xp X'' d f hprod η D hηnn hηle hdis hηout hαhalf
    hTail r hr1 hrkf
  haveI := instN
  obtain ⟨hdensKM, hlogb, hspec⟩ := hHyp hprod η D hηnn hηle hdis hηout
    hαhalf hTail r hr1 hrkf
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hkpos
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
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact insideLevel_of_km485 hNodd hτpos hKpos hr1 hCnn hdensKM hlogb hspec

/-! ## §3. Scale: the spectral hypothesis cannot hold at produced scale -/

/-- `ρ = |M_D|/N ≤ 1` (since `M_D ⊆` all characters, of which there are `N`). -/
theorem rho_mainSet_le_one485 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcard : (mainSet215 D).card ≤ N := by
    have h := Finset.card_le_card (Finset.subset_univ (mainSet215 D))
    rwa [Finset.card_univ, AddChar.card_eq, ZMod.card N] at h
  rw [div_le_iff₀ hNpos]
  simpa using (show ((mainSet215 D).card : ℝ) ≤ (N : ℝ) by exact_mod_cast hcard)

/-- **Necessary condition for the spectral hypothesis**: `ρ ≤ 1` forces
`α·exp(CL¹²) ≤ 1`, i.e. `C·L¹² ≤ log(1/α)`. With `L ≥ ℓ_S = log(2/α)`
(fibres `E_y ⊆ S` are no denser than `S`), this needs `C·ℓ_S¹¹ ≲ 1`. -/
theorem spectral_necessary485 {α ρ C L : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1)
    (hρ1 : ρ ≤ 1) (hCnn : 0 ≤ C) (hLnn : 0 ≤ L)
    (hspec : α * Real.exp (C * L ^ 12) ≤ ρ) :
    C * L ^ 12 ≤ Real.log (1 / α) := by
  have h1 : α * Real.exp (C * L ^ 12) ≤ 1 := le_trans hspec hρ1
  have hexp_le : Real.exp (C * L ^ 12) ≤ 1 / α := by
    rw [le_div_iff₀ hαpos, mul_comm]
    exact h1
  have h2 := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at h2

/-- **Impossibility at produced scale**: if `ℓ = log(2/α) > 0`, `ℓ ≤ L`
and `1 < C·ℓ¹¹`, then `α·exp(CL¹²) > 2 > ρ`, so `SpectralDensity485`
fails for every `D`. At produced tuples `ℓ_S = log(2N/|S|) ≥ log 8`
(`N > 4|S|` from `4·#(2Xp−2Xp) < N ≤ 8·#(2Xp−2Xp)+1` and
`|2Xp−2Xp| ≥ |Xp| ≥ |S|`) and `ℓ_S ≤ 1000·log kf + 3000` (Sub263 §5);
the KM route therefore needs `C < ℓ_S⁻¹¹ ≤ (log 8)⁻¹¹ ≈ 3×10⁻⁴`, and
smaller `C` the larger `ℓ_S` — incompatible with any fixed `C≥1`
(the usual normalisation), and not supplied by Sub412's existential. -/
theorem spectral_impossible485 {α ρ C L ℓ : ℝ} (hαpos : 0 < α)
    (hℓpos : 0 < ℓ) (hℓ : ℓ = Real.log (2 / α)) (hbig : 1 < C * ℓ ^ 11)
    (hL : ℓ ≤ L) (hρ1 : ρ ≤ 1) (hCnn : 0 ≤ C) :
    ¬ α * Real.exp (C * L ^ 12) ≤ ρ := by
  intro hspec
  have hαne : α ≠ 0 := hαpos.ne'
  have hpow : C * ℓ ^ 12 ≤ C * L ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓpos.le hL 12) hCnn
  have hgt : ℓ < C * ℓ ^ 12 := by
    have heq : C * ℓ ^ 12 = ℓ * (C * ℓ ^ 11) := by ring
    rw [heq]
    calc ℓ = ℓ * 1 := by ring
      _ < ℓ * (C * ℓ ^ 11) := mul_lt_mul_of_pos_left hbig hℓpos
  have hexpℓ : Real.exp ℓ = 2 / α := by
    rw [hℓ, Real.exp_log (by positivity)]
  have h2 : (2 : ℝ) / α ≤ Real.exp (C * L ^ 12) := by
    rw [← hexpℓ]
    exact Real.exp_le_exp.mpr (le_trans hgt.le hpow)
  have h3 : (2 : ℝ) ≤ α * Real.exp (C * L ^ 12) := by
    have h := mul_le_mul_of_nonneg_left h2 hαpos.le
    have heq : α * (2 / α) = 2 := by field_simp
    rwa [heq] at h
  linarith [hspec, hρ1, h3]

/-- Fibre logs dominate the `S` log: `E ⊆ S` ⟹ `log(2N/|S|) ≤ log(2N/|E|)`.
Hence any bound `L` on fibre logs satisfies `ℓ_S ≤ L` whenever a good
fibre exists (used in `spectral_impossible485`). -/
theorem log_twoN_div_le_of_subset485 {N : ℕ} [NeZero N]
    {S T : Finset (ZMod N)} (hTS : T ⊆ S) (hTpos : 0 < T.card) :
    Real.log (2 * (N : ℝ) / ((S.card : ℝ)))
      ≤ Real.log (2 * (N : ℝ) / ((T.card : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSpos : 0 < S.card := lt_of_lt_of_le hTpos (Finset.card_le_card hTS)
  have hcardle : ((T.card : ℝ)) ≤ ((S.card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hTS
  have hdiv : 2 * (N : ℝ) / ((S.card : ℝ)) ≤ 2 * (N : ℝ) / ((T.card : ℝ)) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hSpos) (by exact_mod_cast hTpos)]
    exact mul_le_mul_of_nonneg_left hcardle (by positivity)
  exact Real.log_le_log
    (div_pos (mul_pos (by norm_num) hNpos) (by exact_mod_cast hSpos)) hdiv

/-- Scalar obstruction: a density bound `Part ≥ ρ·d·W` with `ρ≤1`,
`d ≤ α/2`, `main0 = αW` does **not** imply `main0 − allowance ≤ Part`
(counterexample `α=2, ρ=1, d=1, W=4, main0=8, allowance=2`: `6 ≰ 4`).
KM per-fibre density `d = exp(−Cℓ¹²)` vs needed `α/ρ`: at produced
scale `d ≤ α/2` whenever `Cℓ¹² ≥ log(2/α) = ℓ_S`, i.e. `Cℓ_S¹¹ ≥ 1`. -/
theorem km_density_alone_false485 :
    ¬ ∀ (α ρ d main0 allow W : ℝ), 0 < α → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ d
      → d ≤ α / 2 → 0 ≤ W → main0 = α * W → 0 ≤ allow
      → main0 - allow ≤ ρ * (d * W) := by
  intro h
  have h1 := h 2 1 1 8 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-! ## §4. The generating-`D` case (`M_D` = all characters) -/

/-- If `closure(D)` is the whole dual, `M_D` is everything:
`mainSet215 D = univ`. -/
theorem mainSet_eq_univ485 {N : ℕ} [NeZero N]
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hgen : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    mainSet215 D = Finset.univ := by
  ext ψ
  simp only [mainSet215, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => hgen (ψ + ψ)⟩

/-- At a generating `D`, `ρ = |M_D|/N = 1`. -/
theorem rho_eq_one485 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    (hgen : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    ((mainSet215 D).card : ℝ) / (N : ℝ) = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  rw [mainSet_eq_univ485 hgen, Finset.card_univ, AddChar.card_eq, ZMod.card N]
  exact div_self hNpos.ne'

/-- At a generating `D` the outside set is empty, so `TailGain217` is
vacuous (`tailCS216 = 0`). Together with a singleton generator
(dissociated, vacuous outside-closure bounds), `Inside424` at this `D`
is exactly AvgPair-strength `Σ pair/|E| ≥ main0 − (1/4)ατ#good`, since
`|ann(M_D)| = 1` (`card_ann_mul_card_mainSet225`) gives
`tripleCount218 S T D = pair_S(T)`. -/
theorem outSet_eq_empty485 {N : ℕ} [NeZero N]
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hgen : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    outSet216 D = ∅ := by
  rw [outSet216_eq, mainSet_eq_univ485 hgen]
  simp

end Erdos787Analytic.Sub500Inside

#print axioms Erdos787Analytic.Sub500Inside.exists_km485
#print axioms Erdos787Analytic.Sub500Inside.km_level0_only485
#print axioms Erdos787Analytic.Sub500Inside.triple_S_ge485
#print axioms Erdos787Analytic.Sub500Inside.insideLevel_of_km485
#print axioms Erdos787Analytic.Sub500Inside.inside424_of_km_spectral485
#print axioms Erdos787Analytic.Sub500Inside.rho_mainSet_le_one485
#print axioms Erdos787Analytic.Sub500Inside.spectral_necessary485
#print axioms Erdos787Analytic.Sub500Inside.spectral_impossible485
#print axioms Erdos787Analytic.Sub500Inside.log_twoN_div_le_of_subset485
#print axioms Erdos787Analytic.Sub500Inside.km_density_alone_false485
#print axioms Erdos787Analytic.Sub500Inside.mainSet_eq_univ485
#print axioms Erdos787Analytic.Sub500Inside.rho_eq_one485
#print axioms Erdos787Analytic.Sub500Inside.outSet_eq_empty485
