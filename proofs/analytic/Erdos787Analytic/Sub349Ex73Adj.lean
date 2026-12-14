import Erdos787Analytic.Sub346Width
import Erdos787Analytic.Sub342Capstone2
import Erdos787Analytic.Sub301Ex73
import Erdos787Analytic.Sub320M1a
import Erdos787Analytic.Sub321M45

/-!
# Sub275: amended `hEx73_273` field (adjusted cube) discharged, downstream
# consumption chain at the adjusted cube, and the prescribed-cube `hRepair'`

Scratch only: `C:\Temp\opencode\sub275_ex73adj.lean` (+ report
`C:\Temp\opencode\sub275_ex73adj.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub275_ex73adj.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

Verbatim inputs read (see report for the full reconciliation):
* `Sub346Width.exists_regular_bohr_eq_shrunkAdjusted274` (lines 364-376):
  for `0 < r`, prime `Nᵢ ≠ 2`, `0 < δ ≤ 1/2` (no scale hypothesis), there
  are `m' ≤ shrunkM265 δ N` componentwise, `m'ᵢ ≥ 1` whenever
  `δNᵢ ≥ 96`, and `ρ'` with `doubledCube263 N m' = bohrSet (gamma265 N) ρ'`,
  `IsRegularBohr (gamma265 N) ρ'`, `ρ'` in every slice interval of `m'`,
  `(gamma265 N).card = r`, `0 < ρ' ≤ 1`, and
  `∏ᵢ (m'ᵢ+1)/(shrunkMᵢ+1) ≥ (1/9)^r`. The cube is
  `m'ᵢ = ⌊(Nᵢ/π)·arcsin(ρ'/2)⌋₊` for a regular dilate `ρ' ∈ [H/4, H/2]`,
  `H = minⱼ sliceHiⱼ(shrunkM265 δ N)` (Sub346 §2).
* `Sub346Width.adjusted_downstream274` (lines 857-882): safety margin,
  `IsSafe262` at the Bohr set, and `hinj`/`hvmid` monotonicity transfer
  from the shrunk cube to any `m' ≤ shrunkM265 δ N`.
* `Sub342Capstone2.KmInputs272` fields `hEx73_270` (lines 367-371),
  `hWidth270` (lines 377-381, false by Sub346 `not_hWidth270_shape274`),
  `hRepair` (lines 383-401), and the `step270` consumption site
  (lines 1769-1840, 1970-1976): `hRepair` outputs `(v, m, Mmid, δ')` with
  `hinjCube`/`hvmid`/`hR`/`hcardIm`/`h3rep` at its own `m`; then
  `hEx73_270`+`hWidth270` give `(Γ, ρ)` with
  `doubledCube263 Ns' m = bohrSet Γ ρ`, regularity at the *same* `ρ`;
  `prop89_bohr_of_niceness34_264` (Sub295) consumes `h3rep` at `m` plus
  the equality/regularity; `stage1_strong269` (Sub321) consumes only
  `IsRegularBohr Γ ρ` + the norm bound; safety
  (`bohr_isSafe_of_doubledCube_eq264`) consumes the margin at `m`
  w.r.t. `δ'` and `A₀ ⊆ upperBox262 δ' Ns'`.
* `Sub301Ex73.havg_of_niceness34_shrunk265` (lines 267-297): Sub295 `havg`
  at the shrunk cube, `hvmid` discharged by `hvmid_shrunk265`; niceness
  (3) is *re-stated at the shrunk cube* (hypothesis `h3` there).
* `Sub295Km89Avg.havg_of_niceness34_264` / `prop89_bohr_of_niceness34_264`
  are general in the cube `m` (lines 418-529).

Deliverables below:
1. `hEx73_273` (§1): the amended field, with `Γ = gamma265 N` concrete.
   `hEx73_273_discharge` proves it from Sub346; `_full275` retains every
   Sub346 conclusion (slice membership, card, `ρ'` bounds);
   `_safety275` adds the Sub291 safety conclusion at `m'` (and at the
   Bohr set) under `3 ≤ δNᵢ` and `A₀ ⊆ upperBox262 δ N`.
2. Downstream chain at the adjusted cube (§2): `hinj`/`hvmid`
   monotonicity (`_at_adjusted275`), safety (`adjusted_downstream275`
   wrapping Sub346), `havg_at_adjusted275` (Sub295 `havg` at
   `doubledCube263 N m'` with niceness (3) *at `m'`* as hypothesis),
   `prop89_stage1_at_adjusted275` (norm bound at `bohrSet (gamma265 N) ρ'`
   plus the `stage1_strong269` existential at the same `ρ'`), and
   `stage3_translate_at_adjusted275` (Sub320 `stage3_translate_of_h85_16`
   with `B' = bohrSet (gamma265 N) ρ' = doubledCube263 N m'`).
3. `hRepairAdjusted275` (§3): the amended repair field for the patch —
   old `hRepair` with the existential cube replaced by the prescribed
   adjusted cube `m'`, niceness (3) required *at `m'`*. This is a
   remaining field (not proved here); §2 proves everything downstream
   of it. The exact patch list is in the report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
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
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub318Ss51Forall
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub315SmoothAlign
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub319SuccMinC
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub304Ex73Exact
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub334IiivFix
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub337PrimeEff
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub346Width

namespace Erdos787Analytic.Sub349Ex73Adj

/-! ## §1. The amended field `hEx73_273` and its discharge -/

/-- **Amended Ex73 field** (replaces Sub342 `hEx73_270` + `hWidth270`):
for prime sides `Nᵢ ≠ 2`, `0 < r`, `0 < δ ≤ 1/2` (no scale hypothesis,
no width hypothesis, no injectivity of `N`), there is an adjusted cube
`m' ≤ shrunkM265 δ N` componentwise, `m'ᵢ ≥ 1` whenever `δNᵢ ≥ 96`, and
a radius `ρ'` with
`doubledCube263 N m' = bohrSet (gamma265 N) ρ'` (concrete
`Γ = gamma265 N`, as in Sub346's deliverable) and
`IsRegularBohr (gamma265 N) ρ'` at the *same* `ρ'`, and the explicit
size loss `∏ᵢ (m'ᵢ+1)/(shrunkMᵢ+1) ≥ (1/9)^r`. -/
def hEx73_273 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)], 0 < r →
    (∀ i, Nat.Prime (N i) ∧ N i ≠ 2) →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    ∃ (m' : Fin r → ℕ) (ρ' : ℝ),
      doubledCube263 N m' = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧
      (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i) ∧
      ((1 : ℝ) / 9) ^ r ≤
        ∏ i, ((m' i : ℝ) + 1) / ((shrunkM265 δ N i : ℝ) + 1)

/-- **`hEx73_273` is discharged** by Sub346
`exists_regular_bohr_eq_shrunkAdjusted274` (conclusion trimmed to the
field shape: equality ordered `doubledCube = bohrSet`, as there). -/
theorem hEx73_273_discharge : hEx73_273 := by
  intro r N _ hr hprime δ hδ0 hδle
  obtain ⟨m', ρ', hm'le, hm'ge1, hEq, hreg, -, -, -, -, hprod⟩ :=
    exists_regular_bohr_eq_shrunkAdjusted274 hr hprime hδ0 hδle
  exact ⟨m', ρ', hEq, hreg, hm'le, hm'ge1, hprod⟩

/-- Full-strength form of the discharge: every Sub346 conclusion
retained (slice-interval membership, `(gamma265 N).card = r`,
`0 < ρ' ≤ 1`). -/
theorem hEx73_273_discharge_full275 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)] (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ (m' : Fin r → ℕ) (ρ' : ℝ),
      (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i) ∧
      doubledCube263 N m' = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧ inSliceInterval266 N m' ρ' ∧
      (gamma265 N).card = r ∧ 0 < ρ' ∧ ρ' ≤ 1 ∧
      ((1 : ℝ) / 9) ^ r ≤
        ∏ i, ((m' i : ℝ) + 1) / ((shrunkM265 δ N i : ℝ) + 1) :=
  exists_regular_bohr_eq_shrunkAdjusted274 hr hprime hδ0 hδle

/-- Discharge **with safety at the adjusted cube**: under additionally
`3 ≤ δNᵢ` for all `i` and `A₀ ⊆ upperBox262 δ N`, the safety margin
`4m'ᵢ+1 ≤ δNᵢ` holds at `m'` (Sub346 `adjusted_safe_margin274`,
monotone from the shrunk cube), hence Sub291
`doubledCube_isSafe288263` at `m'` and, transported along the cube
equality, `IsSafe262 A₀ (modMap262 N) (bohrSet (gamma265 N) ρ')` — the
two forms consumed at the `step270` site. -/
theorem hEx73_273_safety275 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)] (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    {A₀ : Finset (Fin r → ℤ)} (hA₀U : A₀ ⊆ upperBox262 δ N) :
    ∃ (m' : Fin r → ℕ) (ρ' : ℝ),
      doubledCube263 N m' = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧
      (∀ i, m' i ≤ shrunkM265 δ N i) ∧
      (∀ i, 96 ≤ δ * (N i : ℝ) → 1 ≤ m' i) ∧
      ((1 : ℝ) / 9) ^ r ≤
        ∏ i, ((m' i : ℝ) + 1) / ((shrunkM265 δ N i : ℝ) + 1) ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ)) ∧
      IsSafe262 A₀ (modMap262 N) (doubledCube263 N m') ∧
      IsSafe262 A₀ (modMap262 N) (bohrSet (gamma265 N) ρ') := by
  obtain ⟨m', ρ', hm'le, hm'ge1, hEq, hreg, -, -, -, -, hprod⟩ :=
    exists_regular_bohr_eq_shrunkAdjusted274 hr hprime hδ0 hδle
  have hNpos : ∀ i, 0 < N i := fun i => (hprime i).1.pos
  have hmarg : ∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ) :=
    adjusted_safe_margin274 hm'le hδ0.le hlarge3
  have hsafeCube : IsSafe262 A₀ (modMap262 N) (doubledCube263 N m') :=
    doubledCube_isSafe288263 hNpos hδ0 hδle hmarg hA₀U
  have hsafeBohr : IsSafe262 A₀ (modMap262 N) (bohrSet (gamma265 N) ρ') :=
    bohr_isSafe_of_doubledCube_eq264 hNpos hδ0 hδle hmarg hA₀U hEq
  exact ⟨m', ρ', hEq, hreg, hm'le, hm'ge1, hprod, hmarg, hsafeCube,
    hsafeBohr⟩

/-! ## §2. Downstream consumption at the adjusted cube -/

/-- `hinj` (doubled-point injectivity on the cube) transfers from the
shrunk cube to any smaller cube, by `cubeBox263` monotonicity
(Sub346 `cubeBox_mono274`). -/
theorem hinj_at_adjusted275 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N))) :
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') := by
  intro x hx y hy hxy
  exact hinj_shrunk (cubeBox_mono274 hm'le hx) (cubeBox_mono274 hm'le hy) hxy

/-- `hvmid` at the adjusted cube for the paper centre
`v = paperV265 δ N` and middle slice `midBox265 δ N`: monotone from
Sub301 `hvmid_shrunk265` (which needs `3 ≤ δNᵢ`). -/
theorem hvmid_at_adjusted275 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 δ N + b - b' ∈ midBox265 δ N := by
  intro b hb b' hb'
  exact hvmid_shrunk265 hδ0 hlarge3 b (cubeBox_mono274 hm'le hb) b'
    (cubeBox_mono274 hm'le hb')

/-- Sub346 `adjusted_downstream274` at `Γ = gamma265 N`, `v = paperV265`,
with `hvmid` at the shrunk cube discharged by Sub301: safety at the
Bohr set, `hinj` and `hvmid` at `m'`, and the safety margin at `m'`,
in one package. -/
theorem adjusted_downstream275 {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)]
    {m' : Fin r → ℕ} {δ : ℝ}
    (hN : ∀ i, 0 < N i) (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    {A₀ : Finset (Fin r → ℤ)} (hA₀U : A₀ ⊆ upperBox262 δ N)
    {ρ' : ℝ} (hEq : doubledCube263 N m' = bohrSet (gamma265 N) ρ')
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N))) :
    IsSafe262 A₀ (modMap262 N) (bohrSet (gamma265 N) ρ') ∧
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
    (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 δ N + b - b' ∈ midBox265 δ N) ∧
    (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ * (N i : ℝ)) :=
  adjusted_downstream274 hN hδ0 hδle hlarge3 hm'le hA₀U hEq hinj_shrunk
    (hvmid_shrunk265 hδ0.le hlarge3)

/-- **Sub295 `havg` at the adjusted cube.** All inputs are Sub295's
verbatim at `m := m'`, `v := paperV265 δ N`, `M := midBox265 δ N`,
with `hinj`/`hvmid` transferred from the shrunk cube above, and
niceness (3) `h3` *at the adjusted cube `cubeBox263 m'`* as the
explicit hypothesis (the `hprob` form in Sub295's proof is derived
from `h3` + `hμd` internally, `prob_goodCube_eq264`). Conclusion:
the `havg` bound at `doubledCube263 N m'`, constants
`2^{-(d+1)}·(3/4)^k` unchanged. -/
theorem havg_at_adjusted275 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    [∀ i, NeZero (N i)]
    {m' : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N)))
    (hR : ∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d k : ℕ}
    (h3 : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261
          (translate261 (starDens259 (doubledCube263 N m'))
            (modMap262 N (paperV265 δ N) + modMap262 N (paperV265 δ N)))
          (fun x => convR260 (densR259 (A₀.image (modMap262 N)))
            (densR259 (A₀.image (modMap262 N))) x - 1) k :=
  havg_of_niceness34_264 hA₀ hBoxpos
    (hinj_at_adjusted275 hm'le hinj_shrunk)
    (hvmid_at_adjusted275 hm'le hδ0 hlarge3)
    hR hcardIm hcardK h4 h3 hμd

/-- **Prop 8.9 norm bound + stage 1 at the adjusted cube.** From the
same inputs as `havg_at_adjusted275` plus the paper choice
`2^{d+1} ≤ (3/2)^k`, the cube equality at `m'`, and regularity at the
*same* `ρ'` (the extra clause Sub346 supplies and Sub304-`hWidth270`
could not): Sub295 `prop89_bohr_of_niceness34_264` gives
`‖φ(A₀)⋆φ(A₀)‖_{k',Bohr⋆Bohr} ≥ 1+1/4`, `k' ≤ 22k`; then Sub321
`stage1_strong269` (the wrapper consumed at `step270` line 1970)
gives the stage-1 pair `(Bδ, C)` with `1+(1/4)/2` and `|Bδ| ≤ |C|`,
using `(gamma265 N).card = r ≥ 1`. -/
theorem prop89_stage1_at_adjusted275 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    [∀ i, NeZero (N i)]
    (hr : 0 < r) (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {m' : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N)))
    (hR : ∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    (h3 : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N))
    {ρ' : ℝ} (hρpos : 0 < ρ')
    (hEq : doubledCube263 N m' = bohrSet (gamma265 N) ρ')
    (hreg : IsRegularBohr (gamma265 N) ρ') :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 (bohrSet (gamma265 N) ρ'))
          (starDens259 (A₀.image (modMap262 N))) k'
      ∧ ∃ Bδ C : Finset (∀ i, ZMod (N i)), Bδ.Nonempty ∧ C.Nonempty
          ∧ 1 + (1 / 4 : ℝ) / 2 ≤ knormLoc261
              (convR260 (densR259 Bδ) (densR259 C))
              (starDens259 (A₀.image (modMap262 N))) k'
          ∧ (Bδ.card : ℝ) ≤ (C.card : ℝ) := by
  obtain ⟨k', hk'pos, hk'le, hnorm⟩ :=
    prop89_bohr_of_niceness34_264 hA₀ hBoxpos
      (hinj_at_adjusted275 hm'le hinj_shrunk)
      (hvmid_at_adjusted275 hm'le hδ0 hlarge3)
      hR hcardIm hcardK h4 hkE hk2 hchoice h3 hμd hρpos.le hEq hreg
  have hΓ : 1 ≤ (gamma265 N).card := by
    rw [gamma265_card265 hprime]
    exact hr
  obtain ⟨Bδ, C, hBδ, hC, hstage1, hcardle⟩ :=
    stage1_strong269 (hA₀.image _) hρpos.le hΓ (by norm_num) (by norm_num)
      hk'pos hreg hnorm
  exact ⟨k', hk'pos, hk'le, hnorm, Bδ, C, hBδ, hC, hstage1, hcardle⟩

/-- **Sub320 stage-3 translate at the adjusted cube.** Sub320's bridge
`stage3_translate_of_h85_16` needs only a finset `B'` containing `P`
and the h85 pairing-invariance clause on `B'`; taking
`B' = bohrSet (gamma265 N) ρ'`, the hypothesis `P ⊆ doubledCube263 N m'`
(the adjusted-cube form) is transported along the cube equality. This
is the stage-3 translate consumed downstream of stage 1 in `step270`
(via `hM1a_270`/`m1a_closed271` there); the group, sets `X Y`, trigger
bound and invariance clause are Sub320's verbatim. -/
theorem stage3_translate_at_adjusted275 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    {m' : Fin r → ℕ} {ρ' : ℝ}
    (hEq : doubledCube263 N m' = bohrSet (gamma265 N) ρ')
    {P X Y A2 : Finset (∀ i, ZMod (N i))} {ε85 : ℝ}
    (hP : P.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hPsub : P ⊆ doubledCube263 N m')
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A2 (1 / 16)) ≤ 1 / 128)
    (hinv : ∀ t ∈ bohrSet (gamma265 N) ρ', ∀ x : ∀ i, ZMod (N i),
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A2 (1 / 16))) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card (∀ i, ZMod (N i))))
            * ((Y.card : ℝ) / (Fintype.card (∀ i, ZMod (N i))))))
    (hε85 : ε85 ≤ 1 / 512) :
    ∃ P' : Finset (∀ i, ZMod (N i)), ∃ t : ∀ i, ZMod (N i),
      P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64 := by
  have hPsub' : P ⊆ bohrSet (gamma265 N) ρ' := by
    rw [← hEq]
    exact hPsub
  exact stage3_translate_of_h85_16 hP hX hY hPsub' htrig hinv hε85

/-! ## §3. The amended repair field (prescribed cube) -/

/-- **Amended repair field for the patch** (replaces Sub342 `hRepair`):
old `hRepair` verbatim except the existential cube `m` is replaced by
the *prescribed* adjusted cube `m'`, and every cube-indexed conclusion
(`hinjCube`, `hvmid`, `h3rep`) is required at `m'`. The inputs are
exactly those available at the amended `step270` site *after* the
`hEx73_273` discharge has chosen `(m', ρ')`: `IsNice810 δ N A₀` (the
nice output of Prop 8.10 at the output sides `N`) and
`m' ≤ shrunkM265 δ N`. Niceness (3) at `cubeBox263 m'` (last
conjunct) is the remaining analytic content: it does *not* follow
from `IsNice810` clause (3) (which is at the paper cube
`⌊δNᵢ/3⌋₊`) by monotonicity — an average over a smaller cube can be
smaller; it must be produced by the Prop 8.10 μ₂-averaging at cube
`m'` (general-`mm` counting: Sub347 `sum_mu2_general_268`). NOT proved
here; everything downstream of it is §2. -/
def hRepairAdjusted275 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    {m' : Fin r → ℕ},
    IsNice810 δ N A₀ → (∀ i, m' i ≤ shrunkM265 δ N i) →
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2

/-- **Downstream of the amended repair field, general-`v` form**: the
component package of `hRepairAdjusted275` at `m'` (with general centre
`v` and middle set `M`, as the old `hRepair` outputs) feeds Sub295
`prop89_bohr_of_niceness34_264` directly at `m := m'` — no further
monotonicity needed, since `hinj`/`hvmid`/`h3` are outputs at `m'`.
This is the exact consumption the patched `step270` needs after
applying `hRepairAdjusted275` and before `stage1_strong269` (§2 with
general `v, M` in place of `paperV265, midBox265`). -/
theorem prop89_of_hRepairAdjusted275 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    {m' : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {v : Fin r → ℤ}
    {M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m'))
    (hvmid : ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M)
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k)
    (hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ k)
    (h3 : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d)⁻¹ ≤ density261 A₀ (box261 N))
    {Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)} {ρ' : ℝ} (hρ : 0 ≤ ρ')
    (hEq : doubledCube263 N m' = bohrSet Γ ρ')
    (hreg : IsRegularBohr Γ ρ') :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ'))
          (starDens259 (A₀.image (modMap262 N))) k' :=
  prop89_bohr_of_niceness34_264 hA₀ hBoxpos hinj hvmid hR hcardIm hcardK
    h4 hkE hk2 hchoice h3 hμd hρ hEq hreg

end Erdos787Analytic.Sub349Ex73Adj

#print axioms Erdos787Analytic.Sub349Ex73Adj.hEx73_273_discharge
#print axioms Erdos787Analytic.Sub349Ex73Adj.hEx73_273_discharge_full275
#print axioms Erdos787Analytic.Sub349Ex73Adj.hEx73_273_safety275
#print axioms Erdos787Analytic.Sub349Ex73Adj.havg_at_adjusted275
#print axioms Erdos787Analytic.Sub349Ex73Adj.prop89_stage1_at_adjusted275
#print axioms Erdos787Analytic.Sub349Ex73Adj.stage3_translate_at_adjusted275
#print axioms Erdos787Analytic.Sub349Ex73Adj.prop89_of_hRepairAdjusted275
