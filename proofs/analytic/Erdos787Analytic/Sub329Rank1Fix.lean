import Erdos787Analytic.Sub327Rank1
import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub314Iiiv
import Erdos787Analytic.Sub254SummedIntMid

/-!
# Sub271: repaired rank-1 field `hRank1Needed271` (μ ≤ 1/2, κ = 1/4)

Scratch only: `C:\Temp\opencode\sub271_rank1fix.lean` (+ report
`C:\Temp\opencode\sub270_rank1fix.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub271_rank1fix.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verbatim old field (`Sub322KmRecord2.lean:264-269`), FALSE by Sub327

```lean
  hRank1Needed269 : ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      ManyPropsWeak (1 / 2) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

Sub327 (`hRank1Needed269_false`): false for every record parameter
set, at `d0 = 1`, `N = 2049`, `A = [1,2049]` minus its centre
(`μ = 2048/2049 > 1024/1025`, so the step disjunct is impossible by
density alone, and `midCount/(μ|A|²) → 1/2⁻` kills `κ = 1/2`).

## Amended field (`Rank1Needed271` below, verbatim)

```lean
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

Two weakenings, each forced by §5 of `sub270_rank1.md`:
(1) the density-regime restriction `μ ≤ 1/2` excludes the whole
Sub327 centre-hole family (`μ = 4k/(4k+1) > 1/2` for `k ≥ 1`, proved
below as `density270_gt_half271`); (2) `κ = 1/2 ↦ κ = 1/4`
(R1 of sub270 §5). The `κ = 1/4` many bound is absorbed in the
`final_arith269` exponent at no cost to `C0total269`: in
`final_arith269` the factor `1/2` enters only through the exponent
term `D + 1 ≤ 2·D^12` (`hterm2`) and the factorisation
`(2:ℝ)^(-(1:ℝ)) = 1/2` (`hhalf`); at `κ = 1/4` these become
`D + 2 ≤ 2·D^12` (proved below, `D_add_two_le271`) and
`1/4 = (1/2)·(1/2)` (`quarter_eq_half_mul_half271`), i.e. one extra
unit of exponent against the same `+2` coefficient in
`C0total269 = … + 2 + …`. The amended terminal predicate is
`ManyProps271` (κ = 1/4 version of `ManyProps269`), with
`manyProps271_rank1_iff` matching Sub322's
`manyProps269_rank1_iff`, and `step269_rank1_271` is the exact
rank-1 branch of `step269` (Sub322:748) at the amended constants.

## Proof status by regime

* **Diagonal** (`μ|A| ≤ 2`): **proved unconditionally**
  (`many14_of_small271`, from Sub327 `many_of_small270` at κ = 1/2
  weakened by `manyPropsWeak_mono271`).
* **Roth-increment** (`μ|A| > 2`, `μ ≤ 1/2`): proved **modulo the
  named input `RothInput271`** (the non-diagonal dichotomy in
  consumption form): theorem `hRank1Needed271_of_roth271`.
  The upstream source of `RothInput271` is the (iii-W270) weighted
  span bound: `W270Span271` below is that input in snoc-span form
  (Sub314 `spanChars268 (Fin.snoc γ χ)`, excess `1 + 1/64`), and
  `hVrel_of_W270271` / `dens_gain_of_W270271` prove, via Sub314
  `weighted_ge_of_subset268` and `exists_dens_of_weighted_ge268`,
  that (iii-W270) gives Sub310's (iii-V) at `c₀ = 1/64` and the
  `β(1+1/64)` density gain — the input of Sub322
  `RelPerStep269`/`rel_dichotomy267_of_transfer267`. What is NOT
  proved here: iterating that per-step gain to a
  `StepProps269` successor (fixed factor `1 + 1/1024` with the
  polynomial `loss269` retention) and packaging a ZMod-p Bohr
  translate as a `Fin 1 → ℤ` box successor. The prefix-anchored
  packaging is proved (`exists_step_of_prefix_gain271`, Sub327
  `exists_step_of_prefix_gain270`); the general Bohr packaging is
  part of the remaining input. In the rank-1 regime `β = μ ≤ 1/2
  ≤ 64/65`, so the necessary (iii-β) guard of sub270_iiiv2 §B is
  automatic.
* **Terminal / consumption**: `ManyProps271` at rank 1 is exactly
  `ManyPropsWeak (1/4)` (`manyProps271_rank1_iff`); κ = 1/4 costs
  one exponent unit (`manyProps271_imp271`, `D_add_two_le271`).
  Configs with `μ > 1/2` are **outside** this field: `step269`
  still needs a companion high-density rank-1 branch there
  (Sub254 gives `κ = 1/18` many at `μ ≥ 3/4` via
  `interval_midpoint_density_ge_3q254`, wrong regime for this
  field and coefficient `< 1/4`; the range `1/2 < μ < 3/4` is
  open). This is stated plainly: `Rank1Needed271` is the weakest
  form sufficient for the `μ ≤ 1/2` step269 branch, not a complete
  replacement field.

## Why the in-tree routes do not close μ ≤ 1/2 at κ = 1/4 outright

* **Sub254** (`interval_midpoint_density_ge_3q254`): needs density
  `≥ 3/4` in its interval; `μ ≤ 1/2` is disjoint from that regime
  (`sub254_regime_mismatch271`), and its constant `1/18 < 1/4`.
* **Sub92** (`roth_zmod_of_localized_step`, conditional on
  `LocalizedStep p`): at embedding density `α ∈ [1/4,1/2]` its
  constant `exp(−2432α⁻²log²(2/α))/64 ≤ exp(−18000)/64` is `< μ/4`
  whenever `α ≤ μ` (`sub92_kappa_insufficient271`, using Sub254
  `sub92_exponent_ge254`); for `α² < 1/32` its one-step increment
  factor `1 + α²/32` is `< 1 + 1/1024`
  (`sub92_factor_small271`). Iterating either way loses
  `exp(−O(α⁻²log²(1/α)))`, exponential in `d0`, not absorbable by
  the polynomial `D^12` exponent of `final_arith269`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub314Iiiv

namespace Erdos787Analytic.Sub329Rank1Fix

/-! ## §1. The amended terminal predicate and κ-monotonicity -/

/-- Terminal many-progressions bound with the amended `κ = 1/4`
(the `ManyProps269` shape at `1/4` in place of `1/2`). -/
def ManyProps271 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 4 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- At rank 1, `ManyProps271` is exactly `ManyPropsWeak (1/4)`
(the factor `(1:ℝ)^(-(Cprog·1)) = 1`), matching Sub322's
`manyProps269_rank1_iff` at the amended constant. -/
theorem manyProps271_rank1_iff {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps271 (Cprog := Cprog) ⟨1, Ns, A⟩ ↔ ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [ManyProps271, ManyPropsWeak, density265] using hh
  · intro hh
    simpa [ManyProps271, ManyPropsWeak, density265] using hh

/-- Weakening the coefficient in `ManyPropsWeak` preserves the
bound (the density and `|A|²` factors are nonnegative). -/
theorem manyPropsWeak_mono271 {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (c : Cfg265)
    (h : ManyPropsWeak κ₂ c) : ManyPropsWeak κ₁ c := by
  have hμ : 0 ≤ density265 c := by
    unfold density265
    exact density261_nonneg _ _
  have hcard : (0 : ℝ) ≤ (c.2.2.card : ℝ) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (κ₂ - κ₁) * density265 c * (c.2.2.card : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hμ) hcard
  unfold ManyPropsWeak at h ⊢
  linarith [h, hprod]

/-! ## §2. Diagonal regime (unconditional) -/

/-- Diagonal regime at the amended constant: if `μ·|A| ≤ 2` then
`ManyPropsWeak (1/4)` (Sub327 `many_of_small270` at `κ = 1/2`,
weakened). -/
theorem many14_of_small271 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ :=
  manyPropsWeak_mono271 (by norm_num) _
    (Erdos787Analytic.Sub327Rank1.many_of_small270 hsmall)

/-- Prefix-step packaging (Sub327 `exists_step_of_prefix_gain270`,
restated): an anchored prefix box `[1,t]` with density gain
`(1+1/1024)μ` and retention `≥ 2^{-loss269}·|A|` yields a genuine
`StepProps269` successor. This is the proved increment-packaging
route; producing the gain/retention on a prefix (or a general
Bohr translate) is the remaining Roth input. -/
theorem exists_step_of_prefix_gain271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (t : ℕ)
    (hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (A ∩ box261 (fun _ => t)) (box261 (fun _ => t)))
    (hsize : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ ((A ∩ box261 (fun _ => t)).card : ℝ)) :
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub327Rank1.exists_step_of_prefix_gain270 hd0 t hgain hsize

/-! ## §3. Amended field, named Roth input, and the reduction -/

/-- **Amended rank-1 field `hRank1Needed271`.** The `μ ≤ 1/2`
regime at `κ = 1/4`: many-progressions bound with `κ = 1/4`, or a
genuine `StepProps269` successor (fixed increment `1 + 1/1024`,
polynomial `loss269` retention). -/
def Rank1Needed271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **Named Roth input (remaining, non-diagonal regime).** The
content of `Rank1Needed271` outside the diagonal regime
`μ|A| ≤ 2`: for `μ ≤ 1/2` and `μ|A| > 2`, either the `κ = 1/4`
many bound or a `StepProps269` successor. Upstream source: the
(iii-W270) weighted span bound `W270Span271` below, via
`hVrel_of_W270271` (Sub310 (iii-V) at `c₀ = 1/64`, feeding
Sub322 `RelPerStep269`) plus iteration/packaging of the resulting
`β(1+1/64)` Bohr-translate density gain to a `StepProps269`
successor — that iteration/packaging step is **not** formalised
here and is part of this named input. -/
def RothInput271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **`hRank1Needed271` modulo `RothInput271`.** Case split on the
diagonal regime: `μ|A| ≤ 2` is `many14_of_small271`
(unconditional); otherwise `RothInput271` applies. -/
theorem hRank1Needed271_of_roth271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hroth : RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμle
  by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
  · exact Or.inl (many14_of_small271 hsmall)
  · exact hroth hd0 hsub hdens hμle (not_le.mp hsmall)

/-- Exact rank-1 branch of `step269` (Sub322:748) at the amended
constants: `Rank1Needed271` gives `ManyProps271 ∨ ∃ c', StepProps269`
for a rank-1 configuration with `μ ≤ 1/2`. -/
theorem step269_rank1_271 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hfield : Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2) :
    ManyProps271 (Cprog := Cprog) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  rcases hfield hd0 hsub hdens hμle with hm | hstep
  · exact Or.inl (manyProps271_rank1_iff.mpr hm)
  · exact Or.inr hstep

/-! ## §4. Terminal consumption: κ = 1/4 costs one exponent unit -/

/-- `1/4 = (1/2)·(1/2)`: the amended many factor is the old
`ManyProps269` factor times one extra `2^{-1}`. -/
theorem quarter_eq_half_mul_half271 (X : ℝ) :
    (1 / 4 : ℝ) * X = (1 / 2) * ((1 / 2) * X) := by ring

/-- The κ-sensitive exponent term of `final_arith269` at
`κ = 1/4`: `D + 2 ≤ 2·D^12` for `D ≥ 2`, against the same `+2`
coefficient in `C0total269` that absorbed `D + 1` at `κ = 1/2`. -/
theorem D_add_two_le271 {D : ℝ} (hD : 2 ≤ D) : D + 2 ≤ 2 * D ^ 12 := by
  have h1 : D ≤ D ^ 12 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ D ^ 12 := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ D ^ 12 := pow_le_pow_left₀ (by norm_num) hD 12
  linarith

/-- `ManyProps271` is `2^{-1}` times the `ManyProps269` left-hand
side: the amended terminal bound differs from the old one by
exactly one unit of exponent, absorbed via `D_add_two_le271`. -/
theorem manyProps271_imp271 {Cprog : ℝ} {c : Cfg265}
    (h : ManyProps271 (Cprog := Cprog) c) :
    (2 : ℝ) ^ (-(1 : ℝ)) * ((1 / 2 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ)))
      * density265 c * (c.2.2.card : ℝ) ^ 2)
      ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg_one]; norm_num
  rw [h2]
  unfold ManyProps271 at h
  linarith [h]

/-! ## §5. The Sub327 counterexample lies outside the amended regime -/

/-- The centre-hole family has density `> 1/2` for every `k ≥ 1`,
so the `μ ≤ 1/2` hypothesis of `Rank1Needed271` excludes it. -/
theorem density270_gt_half271 {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) < density261 (Erdos787Analytic.Sub327Rank1.A270 k)
      (box261 (Erdos787Analytic.Sub327Rank1.Ns270 k)) := by
  rw [Erdos787Analytic.Sub327Rank1.density270]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith [hkR]

theorem hole_family_outside_amended_regime271 {k : ℕ} (hk : 1 ≤ k) :
    ¬ density261 (Erdos787Analytic.Sub327Rank1.A270 k)
      (box261 (Erdos787Analytic.Sub327Rank1.Ns270 k)) ≤ 1 / 2 := by
  have h := density270_gt_half271 hk
  linarith

/-! ## §6. In-tree routes do not close μ ≤ 1/2 at κ = 1/4 -/

/-- Sub254's `interval_midpoint_density_ge_3q254` needs density
`≥ 3/4`; the amended regime `μ ≤ 1/2` is disjoint from it. -/
theorem sub254_regime_mismatch271 {μ : ℝ} (hμ : μ ≤ 1 / 2) :
    ¬ (3 / 4 : ℝ) ≤ μ := by linarith

/-- Sub254's high-density bound, restated with its exact
signature (constant `1/18`, density `≥ 3/4`): available only in
the companion high-density branch, not in the `μ ≤ 1/2` field. -/
theorem sub254_bound271 {l r : ℤ} {S : Finset ℤ}
    (hA : S ⊆ Finset.Icc l r)
    (hN : 0 < (Finset.Icc l r).card)
    (hdense : (3 / 4 : ℝ) ≤ (S.card : ℝ) / ((Finset.Icc l r).card : ℝ)) :
    ((S.card : ℝ)) ^ 2 / 18
      ≤ (Erdos787Analytic.Sub170Midpoint.PInt170 S : ℝ) :=
  Erdos787Analytic.Sub254SummedIntMid.interval_midpoint_density_ge_3q254
    hA hN hdense

/-- Sub92's one-step increment factor `1 + α²/32` is below the
required `1 + 1/1024` whenever `α² < 1/32`. -/
theorem sub92_factor_small271 {α : ℝ} (hα : α ^ 2 < 1 / 32) :
    1 + α ^ 2 / 32 < 1 + 1 / 1024 := by linarith [hα]

/-- Sub92's Roth constant at `α ∈ [1/4,1/2]` is at most
`exp(−18000)` (Sub254 `sub92_exponent_ge254`). -/
theorem sub92_constant_tiny271 {α : ℝ} (h1 : (1 / 4 : ℝ) ≤ α) (h2 : α ≤ 1 / 2) :
    Real.exp (-(((2432 : ℝ) / α ^ 2) * (Real.log (2 / α)) ^ 2))
      ≤ Real.exp (-18000) :=
  Real.exp_le_exp.mpr (by
    linarith [Erdos787Analytic.Sub254SummedIntMid.sub92_exponent_ge254 h1 h2])

/-- Hence Sub92's coefficient `exp(−2432α⁻²log²(2/α))/64` cannot
meet the amended many requirement `(1/4)·μ` in the range
`α ∈ [1/4,1/2]`, `α ≤ μ`: the Sub92 route cannot close
`μ ≤ 1/2` at `κ = 1/4`. -/
theorem sub92_kappa_insufficient271 {α μ : ℝ}
    (h1 : (1 / 4 : ℝ) ≤ α) (h2 : α ≤ 1 / 2) (hαμ : α ≤ μ) :
    Real.exp (-(((2432 : ℝ) / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 64
      < (1 / 4 : ℝ) * μ := by
  have hexp := sub92_constant_tiny271 h1 h2
  have hlt1 : Real.exp (-18000 : ℝ) < 1 := by
    have h : Real.exp (-18000 : ℝ) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by norm_num)
    simpa using h
  calc Real.exp (-(((2432 : ℝ) / α ^ 2) * (Real.log (2 / α)) ^ 2)) / 64
      ≤ Real.exp (-18000) / 64 := by linarith [hexp]
    _ < 1 / 64 := by linarith [hlt1]
    _ ≤ (1 / 4 : ℝ) * μ := by linarith [hαμ, h1]

/-! ## §7. (iii-W270) upstream input and its proved consequences -/

/-- **(iii-W270), snoc-span form (named upstream input).** At
every regular radius `ρ' ∈ [floor265 Γ ρ τ₀ X, 2·floor265]`, the
`1 + 1/64`-weighted bound holds already summed over
`spanChars268 (Fin.snoc γ χ)` (the character span of
`Γ ∪ {χ}`). This is the exact modelling hypothesis isolated by
Sub314 (`weighted_ge_of_subset268`, `hVrel_of_spanWeighted268`)
and sub270_iiiv2 §D; in the rank-1 regime `β = μ ≤ 1/2 ≤ 64/65`,
so sub270_iiiv2's necessary (iii-β) guard is automatic. -/
def W270Span271 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0)),
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2

/-- **(iii-W270) ⇒ (iii-V) at `c₀ = 1/64`.** Sub310's `hVrel`
hypothesis (the per-step input of Sub322 `RelPerStep269`) from the
snoc-span weighted bound, by Sub314 `weighted_ge_of_subset268`
(off-span terms are nonnegative). Proved. -/
theorem hVrel_of_W270271 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hW : W270Span271 (G := G))
    {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0)) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
  intro ρ' hge hle hreg'
  exact Erdos787Analytic.Sub314Iiiv.weighted_ge_of_subset268
    (hW γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink
      ρ' hge hle hreg')

/-- Density consequence of (iii-W270) at one regular radius: a
translate centre `x'` with `β(1+1/64) ≤ dens127 S B' x'`
(Sub314 `exists_dens_of_weighted_ge268`). This is the density
clause of the Sub310/Sub322 transfer step; turning it into a
`StepProps269` successor at rank 1 is the remaining packaging
inside `RothInput271`. Proved from `W270Span271`. -/
theorem dens_gain_of_W270271 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G]
    (hW : W270Span271 (G := G))
    {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hge : floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X)
    (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ') :
    ∃ x' : G,
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 64 : ℝ)) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' :=
  Erdos787Analytic.Sub314Iiiv.exists_dens_of_weighted_ge268 hX hρ0 hlink hρ'pos
    (hVrel_of_W270271 hW γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact hτ0pos hτ014
      hτ0coeff hlink ρ' hge hle hreg')

end Erdos787Analytic.Sub329Rank1Fix

#print axioms Erdos787Analytic.Sub329Rank1Fix.many14_of_small271
#print axioms Erdos787Analytic.Sub329Rank1Fix.hRank1Needed271_of_roth271
#print axioms Erdos787Analytic.Sub329Rank1Fix.step269_rank1_271
#print axioms Erdos787Analytic.Sub329Rank1Fix.density270_gt_half271
#print axioms Erdos787Analytic.Sub329Rank1Fix.sub92_kappa_insufficient271
#print axioms Erdos787Analytic.Sub329Rank1Fix.hVrel_of_W270271
#print axioms Erdos787Analytic.Sub329Rank1Fix.dens_gain_of_W270271
