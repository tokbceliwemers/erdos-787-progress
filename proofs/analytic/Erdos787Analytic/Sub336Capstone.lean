import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub326DblEta
import Erdos787Analytic.Sub318Ss51Forall
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub331Prop810V3
import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub321M45
import Erdos787Analytic.Sub316B3
import Erdos787Analytic.Sub324PrimeSmall
import Erdos787Analytic.Sub315SmoothAlign
import Erdos787Analytic.Sub310FibreLemma2
import Erdos787Analytic.Sub332Iiiw
import Erdos787Analytic.Sub319SuccMinC
import Erdos787Analytic.Sub323H77Weak
import Erdos787Analytic.Sub304Ex73Exact
import Erdos787Analytic.Sub301Ex73
import Erdos787Analytic.Sub313B2
import Erdos787Analytic.Sub320M1a
import Erdos787Analytic.Sub299Ss51

/-!
# Sub272: amended capstone record `KmInputs270`, `step270`, and assembly

Scratch only: `C:\Temp\opencode\sub272_capstone.lean`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub272_capstone.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

Patch-ready replacement draft for `Sub322KmRecord2.KmInputs269` / `step269` /
`kmInput230_of_inputs269`. Amendments (see report `sub272_capstone.md`):
* B1 `hB1ss51_270`: Sub326 `hB1ss51_discharge269` form verbatim ((Dbl)+(Eta),
  `Dpar := ⌈d0⌉₊+1` at call sites via `Dbl269`), at record `Css ≥ Css271 ≥ Css269`.
* B2: Sub331 `hProp810_v3` (modulo `Reduced810Form270`/`Rank1Form270`/
  δ-decoupled smoothing/alignment fields) at enlarged `Cp271`/`Cs271`,
  dominated at the instance rank by `hCpDom270`/`hCsDom270` (∀d0, `r ≤ Rbound270`).
* Rank 1: Sub329 `RothInput271` verbatim (`μ ≤ 1/2`, `κ = 1/4`) + diagonal
  (`many14_of_small271`) + high-density companion field `hRank1High270`.
  Terminal predicate `ManyProps270` at `κ = 1/4`; `final_arith270` absorbs the
  extra unit (`D + 2 ≤ 2·D^12`, Sub329 `D_add_two_le271`).
* N3: `RelTransfer267 (1/64) (1/32)` verbatim (Sub310, proved); `RelPerStep270`
  dichotomy form proved from it. Upstream (iii-W270): Sub332 `iiiW270_proved`.
* N1: `Prop77Field4π810` (Sub323, proved) + C-form successive minima (Sub308).
* B3: specific-pairs form (`Stage3InputSpecific269`, Sub321
  `lemma84_of_stage2_specific269`); `hB3stage3_270` takes the Sub316 h85 ∀-form,
  the Sub326-shape hSS51 ∀-form, the 4π Prop 7.7 field, a Sub330
  `m1a_closed271`-shaped M1a argument (at `(X, Y, -F)`, `ε85 = 1/512`, `Css271`),
  and the call-site (Dbl)/(Eta)/η-fit/`hPof` conjunction `hDblEta270`.
* Ex73: exact-Bohr field under the Sub304 width hypothesis `Width270`
  (width supplied by field `hWidth270`; shrunk-cube width case and the
  unconditional Sub301 sandwich are proved wrappers below).
* Prime supply: Sub324 `hPrimeSupply270_of_309` amended form (proved).
* Smoothing/alignment: Sub315 bounded-`p` forms proved below
  (`hSmooth270_bounded_proved` via `smoothing810_268` with the `ε' = 2r'δ`
  monotonicity trick; `hAlign270_bounded_proved` = `alignment810_268`).
  The Sub331 ∀-`p` interface forms are kept as record fields (see report:
  the ∀-`p` alignment form is false as stated and must be bounded-`p` amended
  together with `Reduced810Form270` before integration).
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
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5

namespace Erdos787Analytic.Sub336Capstone

/-- Terminal rank bound (Sub322 `Rbound269` formula, `K63`-explicit):
`r ≤ Rbound270 K63 D` for `D = d0 + 2`. -/
noncomputable def Rbound270 (K63 : ℕ) (D : ℝ) : ℝ :=
  (1 + Cstep265 * (K63 : ℝ)) * D ^ 9

/-- Sub304 width hypothesis (pairwise slice-interval width), general `m`:
`((100r+1)/(100r-1)) · sliceLo i < sliceHi j` for all `i, j`. -/
def Width270 {r' : ℕ} (Ns' : Fin r' → ℕ) (m : Fin r' → ℕ) : Prop :=
  ∀ i j, ((100 * (r' : ℝ) + 1) / (100 * (r' : ℝ) - 1))
      * sliceLo266 Ns' m i < sliceHi266 Ns' m j


/-- Per-step `log₂`-size loss (Lemma 6.6 three-term form), constants-explicit
version of Sub302 `loss265` (which took the whole record). -/
noncomputable def loss270 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) : ℝ :=
  Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
    + (C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1)
      + Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) + 1



/-- Terminal many-progressions bound with the uniform `κ = 1/2` weakening
(Sub302 `ManyProps265` at coefficient `1`; the `1/2` is what the rank-1
branch of Sub313 `Rank1Needed` supplies, and it is absorbed in
`C0total270` by the `+2` density coefficient). -/
def ManyProps270 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 4 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)



/-- One Lemma 6.6 step, constants-explicit version of Sub302 `StepProps265`:
subset, density increment `(1+1/1024)`, rank step `≤ K63·(d0+2)^8`,
multiplicative size loss `2^{-loss270}`, midpoint monotonicity. -/
def StepProps270 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)



/-- At rank 1, `ManyProps270` is exactly Sub313 `ManyPropsWeak (1/2)`
(the factor `(1:ℝ)^(-(Cprog·1)) = 1`). -/
theorem manyProps270_rank1_iff {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps270 (Cprog := Cprog) ⟨1, Ns, A⟩ ↔ ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [ManyProps270, ManyPropsWeak, density265] using hh
  · intro hh
    simpa [ManyProps270, ManyPropsWeak, density265] using hh



/-- **Per-step RelTransfer (269)**: the setup of Sub310
`rel_dichotomy267_of_transfer267` (lines 695-727) verbatim — base data
`(γ, ρ, S, X)`, active `χ` with `τ₀`, the fibre link, `(iii-Q)` at
`c₁ = 1/32` and `(iii-V)` at `c₀ = 1/64` — with conclusion
`domination ∨ RelTransfer267-conclusion` (the domination disjunct is the
terminal branch of the Sanders iteration). No `c₀ c₁` existentials: the
constants are Sub310's `relTransfer267_one_div_64` constants. -/
def RelPerStep270 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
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
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    (hVrel : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2),
    compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ) ∨
    ∃ (χ : AddChar G ℂ) (ρ' : ℝ) (x' : G) (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      ((ρ * (1 / 2) * τ ^ 2) /
        (1000000 * ((Finset.univ.image γ).card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ' ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 64 : ℝ)) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      (1 / 32 : ℝ) ≤ condMeanSq264 γ
        (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2



/-- `RelPerStep270` is **proved** (not an extra assumption): Sub310
`rel_dichotomy267_of_transfer267` at `relTransfer267_one_div_64`. -/
theorem relPerStep270_proved {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] : RelPerStep270 (G := G) := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  exact rel_dichotomy267_of_transfer267 relTransfer267_one_div_64 γ hρ0 hρ2
    hreg hdpos hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink hc1le hVrel



/-- B4 corrected packaging is exactly Sub312 `nextPack267` (with the
missing `A' ⊆ A`): the amended `hNextPack269` field shape. -/
theorem nextPack269_of_267 {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
    {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
    {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ}
    (hA'sub : A' ⊆ A)
    (hA2eq : A2 = ((A'.image φ810).image (modMap262 Ns')))
    (hprog : IsProperProg262 P R)
    (hfreeG : Freiman2HomG262 ((A'.image φ810).filter
      (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns'))
    (hfreeφ : Freiman2Hom261 A' φ810)
    (hinjMod : Set.InjOn (modMap262 Ns') ↑(A'.image φ810)) :
    ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
      Anext ⊆ box261 Nsnext ∧
      (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
        = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
      ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ) :=
  nextPack267 (Ns := Ns) hA'sub hA2eq hprog hfreeG hfreeφ hinjMod



/-- N1 in C-form is **proved** by Sub308 `exists_succMinData264C266`
(`SuccMinData264C266`: Sub297 `SuccMinData264` with `hprod` weakened by
`2^(d-1)`). -/
theorem hSuccMinC269_of_308 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} (hΓne : Γ.Nonempty)
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinData264C266 Γ.card Γ) :=
  exists_succMinData264C266 hΓne hprim





/-! ## §1. The amended record `KmInputs270` -/

structure KmInputs270 (K63 : ℕ) (Cprog Csize C10 Cd2 Cr Css : ℝ) where
  hCprog : 0 ≤ Cprog
  hCsize : 0 ≤ Csize
  hC10 : 0 ≤ C10
  hCd2 : 0 ≤ Cd2
  hCr : 0 ≤ Cr
  hCss : 0 ≤ Css
  hK63ge : 512 * Css + 16 ≤ (K63 : ℝ)
  /-- Record `Css` dominates Sub330's enlarged `Css271`
  (`= 78643200·C0268 + 1`, `C0268 = 4096001`); hence also Sub318's
  `Css269 = 12·C0268 + 1` (`Css269_le_Css271` below). -/
  hCss271ge : Css271 ≤ Css
  /-- `Csize ≤ Cprog` (used in the rank-`r' = 0` nice-branch case of
  `step270`). Discharged by enlarging `Cprog` at record choice. -/
  hCsize_le_Cprog : Csize ≤ Cprog
  /-- Enlarged stage-3 size constants (Sub323
  `exponent_domination4π270`/`exists_kmInputs268_strong270` shape). -/
  hC10ge : 2 * (K63 : ℝ) ≤ C10
  hCd2ge : 2 ≤ Cd2
  /-- Record `Cprog` dominates Sub307's explicit `Cp810 (1/512) = 28`
  (kept from 269; implied at large ranks by `hCpDom270`). -/
  hCprog_ge : Cp810 (1 / 512) ≤ Cprog
  /-- Record `Csize` dominates Sub307's explicit `Cs810 (1/512)`. -/
  hCsize_ge : Cs810 (1 / 512) ≤ Csize
  /-- **Cp271 domination (∀d0 form)**: at every `(d0, r)` with
  `r ≤ Rbound270 K63 (d0+2)`, the enlarged progression constant
  `Cp271 r (T271 r)` of Sub331 is dominated by the record constant.
  ⚠ r-dependent issue (see report §3): as `d0 → ∞` the right side is
  fixed while `Cp271 ≥ 29 + 2·log₂(1024·r·128)` grows, so this field is
  satisfiable only with an effective Sub309 threshold `T271` bound
  (`hTbound`, sibling exponent accounting); stated here in the exact
  ∀d0 form consumed by `step270` at the instance rank. -/
  hCpDom270 : ∀ {d0 : ℝ} {r : ℕ}, 0 ≤ d0 →
    (r : ℝ) ≤ Rbound270 K63 (d0 + 2) → Cp271 r (T271 r) ≤ Cprog
  /-- **Cs271 domination (∀d0 form)**: as `hCpDom270` for `Cs271`. -/
  hCsDom270 : ∀ {d0 : ℝ} {r : ℕ}, 0 ≤ d0 →
    (r : ℝ) ≤ Rbound270 K63 (d0 + 2) → Cs271 r (T271 r) ≤ Csize
  /-- N3′: per-step relative transfer, Sub310 `RelTransfer267` verbatim
  at `c₀ = 1/64`, `c₁ = 1/32`. Proved by `relTransfer270_proved`
  (Sub310 `relTransfer267_one_div_64`); the dichotomy form
  `RelPerStep270` is proved from it (`relPerStep270_of_relTransfer270`).
  Upstream (iii-W270) density gain: Sub332 `dens_gain_of_iiiW271`. -/
  hRel270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
    RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ)
  /-- N1′: successive-minima data in C-form (Sub308). Proved. -/
  hSuccMinC270 : ∀ {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)},
    Γ.Nonempty → (∃ γ ∈ Γ, addOrderOf γ = N) →
    Nonempty (SuccMinData264C266 Γ.card Γ)
  /-- N1″: Prop 7.7 in 4π-form (Sub323 `Prop77Field4π810`: size
  `(ρ0/(4πR))^R · (2·Nmon) ≤ #P`). Proved by
  `Sub323H77Weak.prop77Field4π810_proved` (via Sub319 C-form). -/
  hProp77_270 : Prop77Field4π810
  /-- B1/N2′: Ss51 ∀-form in **Sub326 discharge269 shape verbatim**
  ((Dbl) ∃K with `|A+Bohr| ≤ K|A|`, (Eta) `|M| ≤ |L|`), at record
  `Css`. Discharged by `hB1ss51_270_of_326` (Sub326
  `hB1ss51_discharge269` at `Css269`, weakened to `Css ≥ Css269`);
  at call sites (Dbl) is `Sub326DblEta.Dbl269` at `Dpar := ⌈d0⌉₊+1`
  (`stage3_call_discharge269`), (Eta) is explicit. Sub318's
  `hB1ss51_of_ss51_unconditional` cannot be used verbatim (its
  `RelTransfer264` argument is false, Sub326 header flag);
  `budget_threshold269` (`d0 ≥ 142` allowance at `ε = 1/2` scale) is
  the alternative budget route (see report). -/
  hB1ss51_270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
        ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      (M.card : ℝ) ≤ (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp
  /-- B2′ interface 1: Sub331 `Reduced810Form270` verbatim
  (δ-decoupled Prop 8.10 at reduced rank). REMAINING (see report:
  its ∀-`p` smoothing/alignment clauses must be bounded-`p` amended
  together with the two fields below before integration). -/
  hRed270 : Reduced810Form270
  /-- B2′ interface 2: Sub331 δ-decoupled smoothing ∀-form verbatim.
  Bounded-`p` form proved below (`hSmooth270_bounded_proved`, Sub315). -/
  hSmooth270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
      {δ : ℝ}, ∀ p : Fin r' → ℕ,
      (∀ i, δ * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns' i : ℝ)) →
      SmoothingInput810 δ (1 / 512) Ns' A' p
  /-- B2′ interface 3: Sub331 δ-decoupled alignment ∀-form verbatim.
  ⚠ FALSE as stated (∀ `p`, incl. `p ≡ 0`: Sub315
  `not_forall_alignment810_268`); bounded-`p` form proved below
  (`hAlign270_bounded_proved`). Must be amended with `hRed270`. -/
  hAlign270 : ∀ {r' : ℕ} {δ : ℝ}, ∀ p : Fin r' → ℕ,
    AlignmentInput810 δ p
  /-- B2′ interface 4: Sub331 `Rank1Form270` at the enlarged constants
  (only invoked when `#{large} = 1`). REMAINING. -/
  hRank1Form270 : Rank1Form270 (fun r => Cp271 r (T271 r))
    (fun r => Cs271 r (T271 r))
  /-- Prime supply, Sub324 amended form verbatim
  (`hPrimeSupply270_of_309`): threshold `X₀(r) ≥ 128`, large-coordinate
  odd prime / small-coordinate slice-fixing dichotomy, full
  `PrimeSupply810` when all coordinates large. Proved. (Not consumed
  by the `step270` B2 branch, which goes through `hRed270`; kept for
  the `Reduced810Form270` discharge path.) -/
  hPrime270 : ∀ (r : ℕ), ∃ X₀ : ℝ, 128 ≤ X₀ ∧
    ∀ (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
      A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
      (∀ i, X₀ ≤ δ * (Ns i : ℝ) → OddPrimeInInterval δ (Ns i)) ∧
      (∀ i, δ * (Ns i : ℝ) < X₀ → SliceFixedAt Ns A i) ∧
      ((∀ i, X₀ ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns)
  /-- Rank-1 field: Sub329 `RothInput271` statement itself
  (non-diagonal regime `μ|A| > 2`, `μ ≤ 1/2`, `κ = 1/4`).
  `hRank1Needed271` (diagonal + this) is
  `Sub329Rank1Fix.hRank1Needed271_of_roth271`. REMAINING in the
  non-diagonal regime (upstream: Sub332 (iii-W270) + Sub329 §6). -/
  hRank1Needed270 : RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10)
    (Cd2 := Cd2) (Cr := Cr)
  /-- Rank-1 high-density companion (`μ > 1/2`): the regime RothInput271
  excludes (Sub329 §5 flag; centre-hole family lives here).
  REMAINING hypothesis (no in-tree discharger; Sub254 gives
  `κ = 1/18` only for `μ ≥ 3/4`). -/
  hRank1High270 : ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      1 / 2 < density261 A (box261 Ns) →
      ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
  /-- Ex73 exact form under width: `doubledCube263 Ns' m = bohrSet Γ ρ`
  with `Γ, ρ` regular, `1 ≤ #Γ ≤ r'`, `0 < ρ ≤ 1`, under
  `Width270 Ns' m` (Sub304 hypothesis) and `0 < r'`. Shrunk-cube case
  proved below (`hEx73_shrunk_of_width270`, Sub304); general-`m`
  case REMAINING (width may fail; Sub301 sandwich unconditional,
  inclusions only — see report). -/
  hEx73_270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {m : Fin r' → ℕ}, 0 < r' → (∀ i, 0 < Ns' i) → Width270 Ns' m →
      ∃ (Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ : ℝ),
        doubledCube263 Ns' m = bohrSet Γ ρ ∧ IsRegularBohr Γ ρ ∧
        1 ≤ Γ.card ∧ (Γ.card : ℝ) ≤ (r' : ℝ) ∧ 0 < ρ ∧ ρ ≤ 1
  /-- Width at the `hRepair` call site: every `m` with
  `(4mᵢ+1) ≤ δ·Ns'ᵢ` (`δ ≤ 1/2`) over prime sides satisfies
  `Width270`. REMAINING / likely false in general (Diophantine
  slice gaps, Sub304 header §4); the unconditional replacement is
  the Sub301 sandwich refactor (report §5). -/
  hWidth270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {m : Fin r' → ℕ} {δ : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      0 < δ → δ ≤ 1 / 2 → (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (Ns' i : ℝ)) →
      Width270 Ns' m

  hRepair : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A₀ : Finset (Fin r' → ℤ)}
      {δ : ℝ}, IsNice810 δ Ns' A₀ →
      ∃ (v : Fin r' → ℤ) (m : Fin r' → ℕ) (M : Finset (Fin r' → ℤ))
        (δ' : ℝ),
        0 < δ' ∧ δ' ≤ 1 / 2 ∧
        (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ' * (Ns' i : ℝ)) ∧
        A₀ ⊆ upperBox262 δ' Ns' ∧
        Set.InjOn (doubledPt264 Ns') ↑(cubeBox263 m) ∧
        Set.InjOn (modMap262 Ns') ↑A₀ ∧
        (∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m, v + b - b' ∈ M) ∧
        (∀ z ∈ A₀, z ∈ M →
          rPlus262 (A₀.image (modMap262 Ns'))
              (modMap262 Ns' z + modMap262 Ns' z)
            = rPlus262 A₀ (z + z)) ∧
        (A₀.image (modMap262 Ns')).card = A₀.card ∧
        density261 A₀ (box261 Ns') / 2
          ≤ (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
              if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
            / ((cubeBox263 m).card : ℝ) ^ 2

  /-- Call-site (Dbl)/(Eta)/η-fit/`hPof` conjunction for stage 3, per
  stage-2 pair `(X, Y)`: `Dpar ≤ d0`, doubling `|X+Bohr(Γ,ρ)| ≤ K|X|`
  with `K ≤ 2^Dpar`, (Eta) `|Y| ≤ |{-F}|` for
  `F = negSublevel269 A2 (1/16)`, η-fit `2^{-Dpar} ≤ |Y|/|{-F}|`, and
  a Prop-7.7 progression `P` inside every produced Bohr set with
  properness, rank bound `≤ #Γ + K63·(d0+2)^8`, and record size bound.
  REMAINING (Sub326 `Dbl269` density route is for `A2`, not `X`;
  `P` size/rank via Sub323 `exists_properProg_product4π270` +
  `exponent_domination4π270` under an `hlog` ρ′-floor bound). -/
  hDblEta270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), (Dpar : ℝ) ≤ d0 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))

  /-- B3′: stage-3 assembly, specific-pairs conclusion
  (`Stage3InputSpecific269`, Sub321) from the conjunction of the
  call-site hypotheses: Sub316 h85 ∀-form, Sub326-shape hSS51
  ∀-form, 4π Prop 7.7 field, Sub330 `m1a_closed271`-shaped M1a
  argument at `(X, Y, -F)` with `ε85 = 1/512` and `Css271`
  (translate at `(X, Y, -F)`), and `hDblEta270`-shaped call-site
  conjunction. Discharge path: Sub316 `stage3_core268`/
  Sub323 `stage3_core4π270` + Sub330 `m1a_closed271` + Sub321
  `stage3Input810_from_stage2_269` (see report §4 for the
  `P`-properness carry-through and `Dpar = ⌈d0⌉₊+1` patches). -/
  hB3stage3_270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {k' : ℕ} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      1 ≤ k' →
            (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
        {ε ν η Dexp D263 : ℝ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
        η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
        2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp →
        2 * Dexp + 4 * Real.log 2 ≤ D263 →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
          (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
          ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
          (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
              (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
          (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
            ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
          (∀ γ ∈ Finset.univ.filter
              (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                ‖fourierCoeff (densityOfSubset X) ψ‖),
            ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
          (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              4 * ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (∀ x,
            ‖convExp (iterConv (densityOfSubset X) k)
                (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
            2 * Real.log 2 ≤ D263)) →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
        (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
        (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
        (M.card : ℝ) ≤ (L.card : ℝ) →
        ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
          Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
            k ε Dexp) →
      Prop77Field4π810 →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
        X.Nonempty → Y.Nonempty →
        (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
          (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
        ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
        (Dpar : ℝ) ≤ d0 →
        innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 (1 / 16)) ≤ 1 / 128 →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          ∃ P : Finset (∀ i, ZMod (Ns' i)),
            P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
          (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
          (z t : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
            + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
          (((ρ * ν * (1 / 2 : ℝ) ^ 2)
              / (1000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
          (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
          (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 X) (indFun263 Y))
                (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
              - convExp (convExp (indFun263 X) (indFun263 Y))
                  (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
              4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((Y.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
          0 < ν ∧ ν ≤ 1
            ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
          P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64) →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), (Dpar : ℝ) ≤ d0 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))) →
      ∃ rbound sbound : ℝ,
        Stage3InputSpecific269 A2 (bohrSet Γ ρ) k' (1 / 4) rbound sbound ∧
        rbound ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ sbound

  /-- B4′: packaging with the missing `A' ⊆ A` (Sub312 `nextPack267`). -/
  hNextPack : ∀ {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
      {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
      {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ},
      A' ⊆ A →
      A2 = ((A'.image φ810).image (modMap262 Ns')) →
      IsProperProg262 P R →
      Freiman2HomG262 ((A'.image φ810).filter
        (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') →
      Freiman2Hom261 A' φ810 →
      Set.InjOn (modMap262 Ns') ↑(A'.image φ810) →
      ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
        Anext ⊆ box261 Nsnext ∧
        (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
          = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
        ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
        (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ)




noncomputable def Closs270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  Csize * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)
    + C10 + Cd2 * (2 + Cstep265 * (K63 : ℝ))
    + Cr * (2 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) + 1



/-- Total exponent coefficient in `2^{-(C0total270·D^12)}`:
terminal many-progressions loss + density term `D` + twice the
total size loss `2·n·Closs·D^11`. -/
noncomputable def C0total270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  Cprog * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)
    + 2 + 2 * Cstep265 * Closs270 h

/-- **The assembled KM constant**:
`Cexpl270 h = C0total270 h · 3^12 / (log 2)^11`
(`531441 = 3^12`; the `4096·C₀·(ln 2)⁻¹¹` shape of the task, with
`4096 = 2^12` replaced by the cruder `3^12` from
`d0+2 ≤ 3·log(2M/|T|)/log 2`). -/
noncomputable def Cexpl270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) : ℝ :=
  C0total270 h * 531441 / (Real.log 2) ^ 11




/-! ## §2. Dischargers for the proved fields -/

/-- `Css269 = 12·C0268 + 1 ≤ Css271 = 78643200·C0268 + 1`
(`C0268 = 4096001 ≥ 0`, Sub317). -/
theorem Css269_le_Css271 : Css269 ≤ Css271 := by
  rw [Css269_eq269]
  unfold Css271
  have hC0 : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have h1 : (12 : ℝ) * C0268 ≤ 78643200 * C0268 :=
    mul_le_mul_of_nonneg_right (by norm_num) hC0
  linarith

/-- **N3′ discharged**: `RelTransfer267 (1/64) (1/32)` verbatim,
Sub310 `relTransfer267_one_div_64`. -/
theorem relTransfer270_proved {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ) :=
  relTransfer267_one_div_64

/-- Dichotomy form from the `hRel270` field (Sub310
`rel_dichotomy267_of_transfer267` at the field). -/
theorem relPerStep270_of_relTransfer270
    (hRel : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ))
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    RelPerStep270 (G := G) := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  exact rel_dichotomy267_of_transfer267 (hRel (G := G)) γ hρ0 hρ2
    hreg hdpos hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink hc1le hVrel

/-- **B1 discharged at record `Css`**: Sub326
`hB1ss51_discharge269` (at `Css269`, via Sub317 `ss51_unconditional268`
at `C0268 = 4096001`) weakened to any `Css ≥ Css269`. -/
theorem hB1ss51_270_of_326 {Css : ℝ} (hCss : Css269 ≤ Css) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
        ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      (M.card : ℝ) ≤ (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp := by
  intro G _ _ _ Γ₀ ρ0 A M L k ε Dpar hρ0 hρ2 hreg hdpos hA hM hL hε0
    hkle hεge hKex hηfit hEta
  obtain ⟨Dexp, hle, hSS⟩ := hB1ss51_discharge269 hρ0 hρ2 hreg hdpos hA hM
    hL hε0 hkle hεge hKex hηfit hEta
  exact ⟨Dexp, le_trans hle
    (mul_le_mul_of_nonneg_right hCss (pow_nonneg (by positivity) 6)), hSS⟩

/-- Alternative budget route (Sub318 `budget_threshold269`, `C0268 = 4096001`):
at `d0 ≥ 142` the `ε = 1/2`-scale allowance fits `(d0+2)^8` even at unit
coefficient. Not needed for the `Css271`/`K63` form of `step270`
(`rank_allowance271` absorbs it), recorded for the patch. -/
theorem budget_threshold270 {d0 : ℝ} (hd0 : 142 ≤ d0) :
    2 * (48 * C0268 * (d0 + 2) ^ 4 + 1) + 4 * Real.log 2 ≤ (d0 + 2) ^ 8 :=
  budget_threshold269 hd0

/-- **Prime supply discharged**: Sub324 `hPrimeSupply270_of_309`
verbatim (the `hPrime270` field form). -/
theorem hPrime270_proved (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
      A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
      (∀ i, X₀ ≤ δ * (Ns i : ℝ) → OddPrimeInInterval δ (Ns i)) ∧
      (∀ i, δ * (Ns i : ℝ) < X₀ → SliceFixedAt Ns A i) ∧
      ((∀ i, X₀ ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns) :=
  hPrimeSupply270_of_309 r

/-- **Smoothing, bounded-`p` form discharged** (Sub315
`smoothing810_268`): at `2r'δ ≤ 1/512` the `ε' = 2r'δ` form with
factor `(1 - ε'/2)` implies the `(1 - (1/512)/2)` bound by density
monotonicity. Extra hypotheses vs Sub331's ∀-form: `3 ≤ pᵢ`,
`(pᵢ+1) ≤ δ·Ns'ᵢ`, `δ ≤ 1/40`, `r'δ ≤ 1/1024` (exactly the
`prop810810268_discharged` bounded range). -/
theorem hSmooth270_bounded_proved {r' : ℕ} {Ns' : Fin r' → ℕ}
    {A' : Finset (Fin r' → ℤ)} {δ : ℝ} {p : Fin r' → ℕ}
    (hA' : A' ⊆ box261 Ns') (hN : ∀ i, 0 < Ns' i) (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i)
    (hpsucc : ∀ i, (p i : ℝ) + 1 ≤ δ * (Ns' i : ℝ))
    (hεrel : (r' : ℝ) * δ ≤ 1 / 1024) :
    SmoothingInput810 δ (1 / 512) Ns' A' p := by
  have hsm := (smoothing810_268 (δ := δ) (ε := 2 * (r' : ℝ) * δ)
    (Ns := Ns') (p := p) (A := A') hA' hN hδ0 hδle hp3 hpsucc
    (by ring)).1
  intro A'' hA''
  obtain ⟨h1, h2⟩ := hsm A'' hA''
  have hε'le : (1 - (1 / 512 : ℝ) / 2) ≤ 1 - (2 * (r' : ℝ) * δ) / 2 := by
    linarith
  have hdnn : (0 : ℝ) ≤ density261 A'' (box261 Ns') := density261_nonneg _ _
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hε'le hdnn) h1,
    le_trans (mul_le_mul_of_nonneg_right hε'le hdnn) h2⟩

/-- **Alignment, bounded-`p` form discharged** (Sub315
`alignment810_268`): `0 ≤ δ ≤ 1/40`, `3 ≤ pᵢ`. -/
theorem hAlign270_bounded_proved {r' : ℕ} {δ : ℝ} {p : Fin r' → ℕ}
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    AlignmentInput810 δ p :=
  alignment810_268 hδ0 hδle hp3

/-- **Ex73 shrunk-cube width case discharged** (Sub304
`exists_regular_bohr_eq_doubledCube_shrunk266` verbatim): exact
Bohr equality for `shrunkM265 δ Ns'` under the pairwise width
hypothesis and `12 ≤ δ·Ns'ᵢ`. -/
theorem hEx73_shrunk_of_width270 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)] (hr' : 0 < r')
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (Ns' i : ℝ))
    (hwidth : ∀ i j,
      ((100 * (r' : ℝ) + 1) / (100 * (r' : ℝ) - 1)) *
          sliceLo266 Ns' (shrunkM265 δ Ns') i <
        sliceHi266 Ns' (shrunkM265 δ Ns') j) :
    ∃ ρ' : ℝ, doubledCube263 Ns' (shrunkM265 δ Ns')
        = bohrSet (gamma265 Ns') ρ' ∧
      IsRegularBohr (gamma265 Ns') ρ' ∧
      inSliceInterval266 Ns' (shrunkM265 δ Ns') ρ' ∧
      (gamma265 Ns').card = r' :=
  exists_regular_bohr_eq_doubledCube_shrunk266 hr' hprime hδ0 hδle hlarge hwidth

/-- **Ex73 sandwich discharged unconditionally** (Sub301
`exists_regular_bohr_sandwich265` verbatim): regular radius with
inclusions `doubledCube(shrunkM) ⊆ Bohr(γ,ρ') ⊆ doubledCube(upperM)`.
The unconditional replacement for the exact form (report §5). -/
theorem hEx73_sandwich270_proved {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ ρ' : ℝ, Real.pi * δ / 6 ≤ ρ' ∧ ρ' ≤ Real.pi * δ / 3 ∧
      IsRegularBohr (gamma265 Ns') ρ' ∧
      doubledCube263 Ns' (shrunkM265 δ Ns') ⊆ bohrSet (gamma265 Ns') ρ' ∧
      bohrSet (gamma265 Ns') ρ' ⊆
        doubledCube263 Ns' (bohrUpperM265 ρ' Ns') ∧
      (∀ i, ((bohrUpperM265 ρ' Ns' i : ℕ) : ℝ) ≤
        Real.pi * δ * (Ns' i : ℝ) / 12 + 1) ∧
      (gamma265 Ns').card = r' :=
  exists_regular_bohr_sandwich265 hprime hδ0 hδle

/-- **B2 consumption at record constants**: Sub331 `hProp810_v3`
(modulo the three interface fields + `Rank1Form270`) at enlarged
`Cp271/Cs271`, dominated at the instance rank by `hCpDom270`/
`hCsDom270` (∀d0 form), then `Sub313B2.outcome_mono` to record
`Cprog`/`Csize`. This is the exact `step270` B2-branch input;
for the ∀r form see Sub331 `hProp810_v3_of_le271`. -/
theorem hProp810_270_of_record {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hr2 : 2 ≤ r) (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) Cprog Csize :=
  outcome_mono (by omega) (h.hCpDom270 hd0 hrbound) (h.hCsDom270 hd0 hrbound)
    (hProp810_v3 h.hRed270 h.hSmooth270 h.hAlign270 h.hRank1Form270 hr2 hsub)




theorem logb2_one_add_nonneg270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
      ∧ 0 ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) := by
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  constructor
  · exact Real.logb_nonneg (by norm_num) (by linarith)
  · exact Real.logb_nonneg (by norm_num) (by linarith)



theorem Closs270_nonneg {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 ≤ Closs270 h := by
  obtain ⟨hlog1, hlog2⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have t1 : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog1 h9)
    exact mul_nonneg h.hCsize (by linarith)
  have t3 : (0 : ℝ) ≤ Cd2 * (2 + Cstep265 * (K63 : ℝ)) :=
    mul_nonneg h.hCd2 (by linarith)
  have t4 : (0 : ℝ) ≤ Cr * (2 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog2 h9)
    exact mul_nonneg h.hCr (by linarith)
  unfold Closs270
  linarith [t1, t3, t4, h.hC10]



theorem C0total270_ge_one {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) :
    1 ≤ C0total270 h := by
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have t1 : (0 : ℝ) ≤ Cprog * (1 + Cstep265 * (K63 : ℝ)) *
      (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
    apply mul_nonneg _ (add_nonneg hlog1 h9)
    exact mul_nonneg h.hCprog (by linarith)
  have t3 : (0 : ℝ) ≤ 2 * Cstep265 * Closs270 h :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      (Closs270_nonneg h)
  unfold C0total270
  linarith [t1, t3]



theorem Cexpl270_pos {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) :
    0 < Cexpl270 h := by
  have hC0 : (0 : ℝ) < C0total270 h :=
    lt_of_lt_of_le (by norm_num) (C0total270_ge_one h)
  unfold Cexpl270
  exact div_pos (mul_pos hC0 (by norm_num))
    (pow_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) 11)




theorem loss_bound270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {r : ℕ}
    (hr : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    loss270 Csize C10 Cd2 Cr d0 r ≤ Closs270 h * (d0 + 2) ^ 11 := by
  obtain ⟨hlog1, hlog2⟩ := logb2_one_add_nonneg270 h
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hLc : (0 : ℝ) ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) := hlog1
  have hLc2 : (0 : ℝ) ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) := hlog2
  have h9log : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63 D := by
    unfold Rbound270
    positivity
  have hlogD : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hRb : Rbound270 K63 D = (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 := rfl
  have hr1_le : (r : ℝ) + 1 ≤ (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 := by
    have hD9ge1 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    have hr' : (r : ℝ) ≤ Rbound270 K63 D := hr
    rw [hRb] at hr'
    have hstep : (r : ℝ) + 1 ≤ (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 + D ^ 9 := by
      linarith [hr', hD9ge1]
    have heq : (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 + D ^ 9
        = (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 := by ring
    rwa [heq] at hstep
  have hR2pos : (0 : ℝ) < (2 + Cstep265 * (K63 : ℝ)) * D ^ 9 :=
    mul_pos (by linarith) (pow_pos hDpos 9)
  have hlogRb : Real.logb 2 (Rbound270 K63 D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    rw [hRb, Real.logb_mul (by linarith : (1 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hLc
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hlogR2 : Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)
      ≤ (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    rw [Real.logb_mul (by linarith : (2 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLc2D : Real.logb 2 (2 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hLc2
      simpa using h1
    push_cast
    linarith [hLc2D, h9D]
  have hcomp1 : Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
      ≤ (Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 11 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.cast_zero, mul_zero, Real.logb_zero, zero_mul]
      have hnn : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
        apply mul_nonneg _ (add_nonneg hLc h9log)
        exact mul_nonneg h.hCsize (by linarith)
      exact mul_nonneg hnn (pow_nonneg hDpos.le 11)
    · have hrpos : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr0
      have hr1 : (1 : ℝ) ≤ (r : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hr' : (r : ℝ) ≤ Rbound270 K63 D := hr
      have hlogr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Rbound270 K63 D) :=
        logb2_mono265 hrpos hr'
      have hlogrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
        Real.logb_nonneg (by norm_num) hr1
      have hstep1 : Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
          ≤ Csize * (Rbound270 K63 D) * Real.logb 2 (Rbound270 K63 D) := by
        have h1 : (r : ℝ) * Real.logb 2 (r : ℝ)
            ≤ (Rbound270 K63 D) * Real.logb 2 (Rbound270 K63 D) :=
          mul_le_mul hr' hlogr hlogrnn hRbnn
        have h2 := mul_le_mul_of_nonneg_left h1 h.hCsize
        calc Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
            = Csize * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
          _ ≤ Csize * ((Rbound270 K63 D) * Real.logb 2 (Rbound270 K63 D)) := h2
          _ = Csize * (Rbound270 K63 D) * Real.logb 2 (Rbound270 K63 D) := by ring
      have hstep2 : Csize * (Rbound270 K63 D) * Real.logb 2 (Rbound270 K63 D)
          ≤ Csize * (Rbound270 K63 D) *
              ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D) :=
        mul_le_mul_of_nonneg_left hlogRb (mul_nonneg h.hCsize hRbnn)
      have hstep3 : Csize * (Rbound270 K63 D) *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
          = (Csize * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
        rw [hRb]; ring
      have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
      refine le_trans hstep1 (le_trans hstep2 (le_trans (le_of_eq hstep3) ?_))
      have hnn : (0 : ℝ) ≤ Csize * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
        apply mul_nonneg _ (add_nonneg hLc h9log)
        exact mul_nonneg h.hCsize (by linarith)
      exact mul_le_mul_of_nonneg_left hD10le11 hnn
  have hcomp2 : C10 * D ^ 10 ≤ C10 * D ^ 11 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) h.hC10
  have hcomp3 : Cd2 * D ^ 2 * ((r : ℝ) + 1)
      ≤ (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * D ^ 11 := by
    have h1 : Cd2 * D ^ 2 * ((r : ℝ) + 1)
        ≤ Cd2 * D ^ 2 * ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      mul_le_mul_of_nonneg_left hr1_le (mul_nonneg h.hCd2 (pow_nonneg hDpos.le 2))
    refine le_trans h1 (le_of_eq ?_)
    have hpow : D ^ 2 * D ^ 9 = D ^ 11 := by rw [← pow_add]
    calc Cd2 * D ^ 2 * ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)
        = (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * (D ^ 2 * D ^ 9) := by ring
      _ = (Cd2 * (2 + Cstep265 * (K63 : ℝ))) * D ^ 11 := by rw [hpow]
  have hcomp4 : Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
      ≤ (Cr * (2 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 11 := by
    have hlogr1 : Real.logb 2 ((r : ℝ) + 1)
        ≤ Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      logb2_mono265 (by positivity) hr1_le
    have hlogr1nn : (0 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by
        have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith)
    have hstep1 : ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
        ≤ ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) :=
      mul_le_mul hr1_le hlogr1 hlogr1nn hR2pos.le
    have hstep2 : Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1))
        ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)) :=
      mul_le_mul_of_nonneg_left hstep1 h.hCr
    have hstep3 : Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
          Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9))
        ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlogR2 hR2pos.le) h.hCr
    refine le_trans (by
      calc Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
          = Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) := by ring
        _ ≤ Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
              Real.logb 2 ((2 + Cstep265 * (K63 : ℝ)) * D ^ 9)) := hstep2) ?_
    have heq4 : Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D))
        = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
            (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
      have hpow : D ^ 9 * D = D ^ 10 := by rw [← pow_succ]
      calc Cr * (((2 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D))
          = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2))
              * (D ^ 9 * D) := by ring
        _ = (Cr * (2 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2))
              * D ^ 10 := by rw [hpow]
    have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
    have hnn4 : (0 : ℝ) ≤ Cr * (2 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
      apply mul_nonneg _ (add_nonneg hLc2 h9log)
      exact mul_nonneg h.hCr (by linarith)
    refine le_trans hstep3 (le_trans heq4.le ?_)
    exact mul_le_mul_of_nonneg_left hD10le11 hnn4
  have hcomp5 : (1 : ℝ) ≤ D ^ 11 := one_le_pow₀ hD1
  unfold loss270 Closs270
  rw [← hDdef]
  linarith [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5]




/-- The `Csize` component of `loss270` is dominated by the full loss. -/
theorem csizeterm_le_loss270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (r : ℕ) :
    Csize * (r : ℝ) * Real.logb 2 (r : ℝ) ≤ loss270 Csize C10 Cd2 Cr d0 r := by
  unfold loss270
  have hC10nn : (0 : ℝ) ≤ C10 * (d0 + 2) ^ 10 :=
    mul_nonneg h.hC10 (pow_nonneg (by linarith) 10)
  have hCd2nn : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg h.hCd2 (pow_nonneg (by linarith) 2))
    positivity
  have hCrnn : (0 : ℝ) ≤ Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg h.hCr (by positivity))
    apply Real.logb_nonneg (by norm_num)
    have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith
  linarith [hC10nn, hCd2nn, hCrnn]




/-! ## §3. `step270` (Sub322 `step269` skeleton + amendments) -/


theorem step270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) (c : Cfg265)
    (hsub : c.2.2 ⊆ box261 c.2.1)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density265 c)
    (hrbound : (c.1 : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    ManyProps270 (Cprog := Cprog) c ∨
      ∃ c' : Cfg265, StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c' := by
  classical
  obtain ⟨r, Ns, A⟩ := c
  have hμd0 : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := hdens
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hAne : A.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [hcon]
      simp
    linarith [hμpos, hμ0.le]
  by_cases hr0 : r = 0
  · -- Rank 0: `A` is a singleton in the one-point space.
    subst hr0
    left
    have hboxcard : (box261 Ns).card = 1 := by
      rw [card_box261]
      simp
    have hAcard : A.card = 1 := by
      have hle : A.card ≤ 1 := by
        have h1 := Finset.card_le_card hsub
        rw [hboxcard] at h1
        exact h1
      have hge : 1 ≤ A.card := Finset.card_pos.mpr hAne
      omega
    obtain ⟨a, haA⟩ := Finset.card_eq_one.mp hAcard
    have hmid : midCount261 A = 1 := by
      rw [haA]
      unfold midCount261 midTripleSet261
      rw [Finset.filter_true_of_mem]
      · simp
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_singleton] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        rw [h1, h2, h3]
    have hμeq : density261 A (box261 Ns) = 1 := by
      unfold density261
      rw [hAcard, hboxcard]
      norm_num
    show (1 / 4 : ℝ) * (((0 : ℕ) : ℝ)) ^ (-(Cprog * ((0 : ℕ) : ℝ)))
      * density261 A (box261 Ns)
      * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
    rw [hmid, hμeq]
    simp [hAcard]
    norm_num
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    by_cases hr1eq : r = 1
    · subst hr1eq
      by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · have hfield : Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) := hRank1Needed271_of_roth271 h.hRank1Needed270
        rcases hfield hd0 hsub hdens hμle with hm | hstep
        · exact Or.inl (manyProps270_rank1_iff.mpr hm)
        · exact Or.inr hstep
      · rcases h.hRank1High270 hd0 hsub hdens (not_le.mp hμle) with hm | hstep
        · exact Or.inl (manyProps270_rank1_iff.mpr hm)
        · exact Or.inr hstep
    · have hr2 : 2 ≤ r := by omega
      have h810 := hProp810_270_of_record h hd0 hrbound hr2 hsub
      unfold Prop810Outcome810 at h810
      rcases h810 with h810 | h810
      · left
        show (1 / 4 : ℝ) * ((r : ℝ)) ^ (-(Cprog * (r : ℝ))) * density261 A (box261 Ns)
          * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
        have hnn : (0 : ℝ) ≤ ((r : ℝ)) ^ (-(Cprog * (r : ℝ)))
            * density261 A (box261 Ns) * (A.card : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (density261_nonneg _ _)) (by positivity)
        linarith [h810, hnn]
      · obtain ⟨r', Ns', A', φ810, hA'sub, hφbox, hφfree, hr'le, hsize310,
          hbranch⟩ := h810
        have hinj810 : Set.InjOn φ810 ↑A' :=
          fun x hx y hy hxy => hφfree.injOn261 x hx y hy hxy
        have hcardIm810 : (A'.image φ810).card = A'.card :=
          Finset.card_image_of_injOn hinj810
        have hsize2 : (r : ℝ) ^ (-(Csize * (r : ℝ))) * (A.card : ℝ)
            ≤ ((A'.image φ810).card : ℝ) := by
          rw [hcardIm810]
          exact hsize310
        have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hsize2pow : (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
              * (A.card : ℝ)
            ≤ ((A'.image φ810).card : ℝ) := by
          have heq : (r : ℝ) ^ (-(Csize * (r : ℝ)))
              = (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ))) :=
            rpow_eq265 hrposR
          rw [heq] at hsize2
          exact hsize2
        rcases hbranch with ⟨hdensret, hNice⟩ | hdensinc
        · -- Nice branch: Prop. 8.9 (Sub295) + Lem. 8.4 (Sub294) + B4.
          by_cases hr'0 : r' = 0
          · subst hr'0
            have hbox1 : (box261 Ns').card = 1 := by
              rw [card_box261]
              simp
            have hA'ne : A'.Nonempty := by
              by_contra hcon
              rw [Finset.not_nonempty_iff_eq_empty] at hcon
              have h0 : (A'.card : ℝ) = 0 := by rw [hcon]; simp
              have hpos : (0 : ℝ) < (1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns) :=
                mul_pos (by norm_num)
                  (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0)
              rw [h0, zero_div] at hdensret
              linarith [hpos, hdensret]
            have hImcard1 : (A'.image φ810).card = 1 := by
              have hsubbox : A'.image φ810 ⊆ box261 Ns' := by
                intro x hx
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact hφbox a ha
              have hle1 : (A'.image φ810).card ≤ 1 := by
                have h1 := Finset.card_le_card hsubbox
                rw [hbox1] at h1
                exact h1
              have hge1 : 1 ≤ (A'.image φ810).card :=
                Finset.card_pos.mpr (hA'ne.image _)
              omega
            have hmidIm : midCount261 (A'.image φ810) = 1 := by
              obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hImcard1
              rw [ha0]
              unfold midCount261 midTripleSet261
              rw [Finset.filter_true_of_mem]
              · simp
              · intro x hx
                simp only [Finset.mem_product, Finset.mem_singleton] at hx
                obtain ⟨h1, h2, h3⟩ := hx
                rw [h1, h2, h3]
            by_cases hμsmall : (1 + 1 / 1024) * density261 A (box261 Ns) ≤ 1
            · right
              refine ⟨⟨0, Ns', A'.image φ810⟩, ?_, ?_, ?_, ?_, ?_⟩
              · intro x hx
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact hφbox a ha
              · show (1 + 1 / 1024) * density261 A (box261 Ns)
                  ≤ density261 (A'.image φ810) (box261 Ns')
                have hdens1 : density261 (A'.image φ810) (box261 Ns') = 1 := by
                  unfold density261
                  rw [hImcard1, hbox1]
                  norm_num
                rw [hdens1]
                exact hμsmall
              · show ((0 : ℕ) : ℝ) ≤ (r : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
                have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
                  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 8)
                have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
                simp only [Nat.cast_zero]
                exact add_nonneg hrnn hKnn
              · show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
                  ≤ ((A'.image φ810).card : ℝ)
                rw [hImcard1]
                simp only [Nat.cast_one]
                have hle := csizeterm_le_loss270 h hd0 r
                have hmul : (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
                    ≤ (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                      * (A.card : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by linarith [hle])
                have h2 := hsize2pow
                rw [hImcard1] at h2
                simp only [Nat.cast_one] at h2
                exact le_trans hmul h2
              · show ((midCount261 (A'.image φ810) : ℕ) : ℝ)
                  ≤ ((midCount261 A : ℕ) : ℝ)
                rw [hmidIm]
                simp only [Nat.cast_one]
                have hh1 : A.card ≤ midCount261 A := card_le_midCount271 A
                have hh2 : 1 ≤ A.card := Finset.card_pos.mpr hAne
                exact_mod_cast le_trans hh2 hh1
            · left
              show (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ))) * density261 A (box261 Ns)
                * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
              have hA'card1 : A'.card = 1 := by
                rw [← hcardIm810]
                exact hImcard1
              have hsizeA : (r : ℝ) ^ (-(Csize * (r : ℝ))) * (A.card : ℝ) ≤ 1 := by
                have hh := hsize310
                rw [hA'card1] at hh
                simpa using hh
              have hAle : (A.card : ℝ) ≤ (r : ℝ) ^ (Csize * (r : ℝ)) := by
                have hpos : (0 : ℝ) < (r : ℝ) ^ (Csize * (r : ℝ)) :=
                  Real.rpow_pos_of_pos hrposR _
                have he : (r : ℝ) ^ (Csize * (r : ℝ))
                    * (r : ℝ) ^ (-(Csize * (r : ℝ))) = 1 := by
                  rw [← Real.rpow_add hrposR, add_neg_cancel, Real.rpow_zero]
                calc (A.card : ℝ)
                    = ((r : ℝ) ^ (Csize * (r : ℝ))
                        * (r : ℝ) ^ (-(Csize * (r : ℝ)))) * (A.card : ℝ) := by
                      rw [he, one_mul]
                  _ = (r : ℝ) ^ (Csize * (r : ℝ))
                        * ((r : ℝ) ^ (-(Csize * (r : ℝ))) * (A.card : ℝ)) := by ring
                  _ ≤ (r : ℝ) ^ (Csize * (r : ℝ)) * 1 :=
                      mul_le_mul_of_nonneg_left hsizeA hpos.le
                  _ = (r : ℝ) ^ (Csize * (r : ℝ)) := mul_one _
              have hAle2 : (A.card : ℝ) ≤ (r : ℝ) ^ (Cprog * (r : ℝ)) :=
                le_trans hAle (Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))
                  (mul_le_mul_of_nonneg_right h.hCsize_le_Cprog (Nat.cast_nonneg _)))
              have hPQ : (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                  * (r : ℝ) ^ (Cprog * (r : ℝ)) = 1 := by
                rw [← Real.rpow_add hrposR, neg_add_cancel, Real.rpow_zero]
              have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
              have hfacnn : (0 : ℝ) ≤ (r : ℝ) ^ (-(Cprog * (r : ℝ))) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              have hμle1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
              have hstep1 : (A.card : ℝ) ^ 2
                  ≤ (A.card : ℝ) * (r : ℝ) ^ (Cprog * (r : ℝ)) := by
                rw [sq]
                exact mul_le_mul_of_nonneg_left hAle2 hAnn
              have hstep2 : (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                    * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ))) * (A.card : ℝ) ^ 2 := by
                have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                    * (A.card : ℝ) ^ 2 :=
                  mul_nonneg (mul_nonneg (by norm_num) hfacnn) (sq_nonneg _)
                calc (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                      * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                    = ((1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                        * (A.card : ℝ) ^ 2) * density261 A (box261 Ns) := by ring
                  _ ≤ ((1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                        * (A.card : ℝ) ^ 2) * 1 :=
                      mul_le_mul_of_nonneg_left hμle1 hnn
                  _ = (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                        * (A.card : ℝ) ^ 2 := by ring
              have hstep3 : (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                    * (A.card : ℝ) ^ 2
                  ≤ (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                    * ((A.card : ℝ) * (r : ℝ) ^ (Cprog * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (by norm_num) hfacnn)
              have hstep4 : (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                    * ((A.card : ℝ) * (r : ℝ) ^ (Cprog * (r : ℝ)))
                  = (1 / 4 : ℝ) * (A.card : ℝ) := by
                calc (1 / 4 : ℝ) * (r : ℝ) ^ (-(Cprog * (r : ℝ)))
                      * ((A.card : ℝ) * (r : ℝ) ^ (Cprog * (r : ℝ)))
                    = (1 / 4 : ℝ)
                        * ((r : ℝ) ^ (-(Cprog * (r : ℝ)))
                          * (r : ℝ) ^ (Cprog * (r : ℝ))) * (A.card : ℝ) := by ring
                  _ = (1 / 4 : ℝ) * (A.card : ℝ) := by rw [hPQ]; ring
              have hcardleR : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
                exact_mod_cast card_le_midCount271 A
              exact le_trans hstep2 (le_trans hstep3 (le_trans (le_of_eq hstep4)
                (le_trans (by linarith [hAnn] : (1 / 4 : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ))
                  hcardleR)))
          · right
            have hr'pos : 0 < r' := Nat.pos_of_ne_zero hr'0
            unfold IsNice810 at hNice
            obtain ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩ := hNice
            set A₀ : Finset (Fin r' → ℤ) := A'.image φ810 with hA₀def
            have hNice' : IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns' A₀ := by
              refine ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩
            obtain ⟨v, m, Mmid, δ', hδ'pos, hδ'le, hmrep, hA₀U, hinjCube,
              hinjMod, hvmid, hR, hcardIm, h3rep⟩ := h.hRepair hNice'
            have hNpos : ∀ i, 0 < Ns' i := fun i => (hprime i).1.pos
            haveI : ∀ i, NeZero (Ns' i) := fun i => ⟨(hNpos i).ne'⟩
            obtain ⟨Γ, ρ, hB_eq, hreg, hΓ1, hΓle, hρpos, hρle1⟩ :=
              h.hEx73_270 (Ns' := Ns') (m := m) hr'pos hNpos
                (h.hWidth270 hprime hinjNs hδ'pos hδ'le hmrep)
            have hdensA₀ : density261 A₀ (box261 Ns')
                = (A'.card : ℝ) / ((box261 Ns').card : ℝ) := by
              unfold density261
              rw [hcardIm810]
            have hdensA₀ge : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                ≤ density261 A₀ (box261 Ns') := by
              rw [hdensA₀]
              exact hdensret
            have hdensA₀half : (2 : ℝ) ^ (-(d0 + 1))
                ≤ density261 A₀ (box261 Ns') := by
              have hstep : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A₀ (box261 Ns') := by
                have hf : (1 : ℝ) / 2 ≤ 1 - 5 * (1 / 512) := by norm_num
                have hmul := mul_le_mul_of_nonneg_right hf hμnn
                have hmul2 : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A (box261 Ns) / 2 :=
                  div_le_div_of_nonneg_right hμd0 (by norm_num)
                have h1 : (2 : ℝ) ^ (-d0) / 2
                    ≤ (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns) := by
                  linarith [hmul, hmul2]
                exact le_trans h1 hdensA₀ge
              rw [rpow_neg_add_one265]
              exact hstep
            have h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
                ≤ ((A₀.card : ℝ) / ((box261 Ns').card : ℝ)) / 4 * (A₀.card : ℝ) := by
              intro z hz
              have h4z := h4nice z hz
              unfold density261 at h4z
              exact h4z
            have hBoxpos : (0 : ℝ) < ((box261 Ns').card : ℝ) := by
              have hpos : 0 < (box261 Ns').card := by
                rw [card_box261]
                exact Finset.prod_pos (fun i _ => hNpos i)
              exact_mod_cast hpos
            have hA'ne : A'.Nonempty := by
              by_contra hcon
              rw [Finset.not_nonempty_iff_eq_empty] at hcon
              have h0 : (A'.card : ℝ) = 0 := by rw [hcon]; simp
              have hpos : (0 : ℝ) < (1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns) :=
                mul_pos (by norm_num)
                  (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0)
              rw [h0, zero_div] at hdensret
              linarith [hpos, hdensret]
            have hA₀ne : A₀.Nonempty := hA'ne.image _
            set dℕ : ℕ := ⌈d0 + 1⌉₊ with hdℕdef
            have hμd : ((2 : ℝ) ^ dℕ)⁻¹ ≤ density261 A₀ (box261 Ns') := by
              have h1 : ((2 : ℝ) ^ dℕ)⁻¹ = (2 : ℝ) ^ (-(dℕ : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              rw [h1]
              refine le_trans ?_ hdensA₀half
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              have hceil : d0 + 1 ≤ (dℕ : ℝ) := Nat.le_ceil _
              linarith
            have hkchoice : (2 : ℝ) ^ (dℕ + 1) ≤ (3 / 2) ^ (4 * (dℕ + 1)) := by
              calc (2 : ℝ) ^ (dℕ + 1) ≤ ((3 / 2) ^ 4) ^ (dℕ + 1) :=
                    pow_le_pow_left₀ (by norm_num) (by norm_num) _
                _ = (3 / 2) ^ (4 * (dℕ + 1)) := by rw [← pow_mul]
            have hkE : Even (4 * (dℕ + 1)) := ⟨2 * (dℕ + 1), by ring⟩
            have hk2 : 2 ≤ 4 * (dℕ + 1) := by omega
            obtain ⟨k2, hk2pos, -, hnorm⟩ :=
              prop89_bohr_of_niceness34_264 hA₀ne hBoxpos hinjCube hvmid hR
                hcardIm cardK265 h4 hkE hk2 hkchoice h3rep hμd hρpos.le hB_eq hreg
            have hsafe : IsSafe262 A₀ (modMap262 Ns') (bohrSet Γ ρ) :=
              bohr_isSafe_of_doubledCube_eq264 hNpos hδ'pos hδ'le hmrep hA₀U hB_eq
            have hφadd : ∀ a b, modMap262 Ns' (a + b)
                = modMap262 Ns' a + modMap262 Ns' b :=
              fun a b => modMap_add264 a b
            have h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
                {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
                {ε ν η Dexp D263 : ℝ},
                0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
                M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
                η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
                2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
                Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
                  k ε Dexp →
                2 * Dexp + 4 * Real.log 2 ≤ D263 →
                ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
                  (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
                  T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
                  0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
                  ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
                  (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
                      (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
                  (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
                    ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
                  (∀ γ ∈ Finset.univ.filter
                      (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                        ‖fourierCoeff (densityOfSubset X) ψ‖),
                    ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
                  (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
                    ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
                      convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
                      4 * ε * (((A.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((M.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  (∀ x,
                    ‖convExp (iterConv (densityOfSubset X) k)
                        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
                      convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
                      ε * (((A.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((M.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
                    2 * Real.log 2 ≤ D263) := by
              intro Γ0 ρ0 A M L k ε ν η Dexp D263 hρ0 hρ2 hreg0 hdpos hM hL
                hε0 hν0 hν1 hηdef hνle hdecay hSS hD263bd
              exact Sub298CrootSisask.exists_km85_of_ss51_output264
                hρ0 hρ2 hreg0 hdpos hM hL hε0 hν0 hν1 hηdef hνle hdecay
                hSS hD263bd
            have h77 : Prop77Field4π810 := h.hProp77_270
            have hdensA2 : (2 : ℝ) ^ (-(d0 + 1))
                ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
              rw [hcardIm, cardK265]
              exact hdensA₀half
            have hSS51_270 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
                {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
                0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
                A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
                (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
                (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
                  ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
                (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
                (M.card : ℝ) ≤ (L.card : ℝ) →
                ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
                  Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
                    k ε Dexp := by
              intro Γ0 ρ0 A M L k ε Dpar hρ0 hρ2 hreg0 hdpos hA hM hL hε0 hkle hεge hKex hηfit hEta
              exact h.hB1ss51_270 hρ0 hρ2 hreg0 hdpos hA hM hL hε0 hkle hεge hKex hηfit hEta
            have hK63ge271 : 512 * Css271 + 16 ≤ (K63 : ℝ) := by
              have hh1 : (512 : ℝ) * Css271 ≤ 512 * Css :=
                mul_le_mul_of_nonneg_left h.hCss271ge (by norm_num)
              linarith [h.hK63ge, hh1]
            have hM1a_270 : ∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
                X.Nonempty → Y.Nonempty →
                (Y.card : ℝ) ≤ ((negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16)).card : ℝ) →
                (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
                  (Y.card : ℝ) / ((negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16)).card : ℝ) →
                1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
                ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
                (Dpar : ℝ) ≤ d0 →
                innerExp259 (convR260 (densR259 X) (densR259 Y))
                  (subInd262 (A₀.image (modMap262 Ns')) (1 / 16)) ≤ 1 / 128 →
                (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
                  0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
                  ∃ P : Finset (∀ i, ZMod (Ns' i)),
                    P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
                ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
                  (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
                  (z t : ∀ i, ZMod (Ns' i)),
                  T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
                  0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
                  ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
                    + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
                  (((ρ * ν * (1 / 2 : ℝ) ^ 2)
                      / (1000000 * (Γ.card : ℝ) ^ 2
                        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
                  (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
                      / (8000000 * (Γ.card : ℝ) ^ 2
                        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
                  (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
                    ‖convExp (convExp (indFun263 X) (indFun263 Y))
                        (indFun263 (negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16))) (x + t)
                      - convExp (convExp (indFun263 X) (indFun263 Y))
                          (indFun263 (negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16))) x‖ ≤
                      4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((Y.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
                  0 < ν ∧ ν ≤ 1
                    ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
                  P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
                    innerExp259 (densR259 P') (subInd262 (A₀.image (modMap262 Ns')) (1 / 16)) ≤ 1 / 64 := by
              intro X Y Dpar K hX hY hEta hηfit hK1 hKle hdbl hDparle htrig hPof
              exact m1a_closed271 hρpos (le_trans hρle1 (by norm_num)) hreg
                (by exact_mod_cast (lt_of_lt_of_le (show (0 : ℕ) < 1 by norm_num) hΓ1) :
                  (0 : ℝ) < (Γ.card : ℝ))
                hX hY (hA₀ne.image _) hEta hηfit hK1 hKle hdbl hd0 hDparle hK63ge271 htrig hPof
            obtain ⟨rbound, sbound, hspec, hrbound2, hsbound⟩ :=
              h.hB3stage3_270 hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle
                (hA₀ne.image _) hdensA2 hk2pos h85 hSS51_270 h77 hM1a_270
                (h.hDblEta270 hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle (hA₀ne.image _) hdensA2 hd0)
            -- Lem. 8.4 nice branch. The Sub294/Sub291 wrappers
            -- (`nice_then_increment810`, `prop89_then_lemma84_of_stage12_263`)
            -- carry an explicit `[Fintype H]` hypothesis, unavailable at
            -- `H = Fin r' → ℤ`; reproved here from Sub291 stages 1+2 and
            -- Sub288 `lemma84_of_inputs262` at the finite group, plus the
            -- safety pullback directly from `IsSafe262`.
            have hstage1 := stage1_strong269 (G := ∀ i, ZMod (Ns' i))
              (hA₀ne.image _) hρpos.le hΓ1 (by norm_num) (by norm_num) hk2pos
              hreg hnorm
            obtain ⟨P, Rprog, θ, hprog, hPsub, hrankP, hsboundP, hdensP⟩ :=
              lemma84_of_stage2_specific269 (G := ∀ i, ZMod (Ns' i)) (hA₀ne.image _)
                ⟨0, zero_mem_bohrSet hρpos.le⟩ hk2pos (by norm_num) (by norm_num)
                hstage1 hspec
            have h32 : (1 : ℝ) + 1 / 4 / 8 = 1 + 1 / 32 := by norm_num
            rw [h32] at hdensP
            have hfreePull : Freiman2HomG262
                (A₀.filter (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') := by
              intro x hx y hy u hu v hv hsum
              have hs := hsafe θ
              rw [Finset.mem_filter] at hx hy hu hv
              exact hs x (Finset.mem_filter.mpr ⟨hx.1, hPsub hx.2⟩)
                y (Finset.mem_filter.mpr ⟨hy.1, hPsub hy.2⟩)
                u (Finset.mem_filter.mpr ⟨hu.1, hPsub hu.2⟩)
                v (Finset.mem_filter.mpr ⟨hv.1, hPsub hv.2⟩) hsum
            obtain ⟨Nsnext, Anext, hAnextsub, hdensNextEq, hcountNext,
              hcardNext⟩ :=
              h.hNextPack (Ns := Ns) (A := A) (A' := A') (φ810 := φ810) (P := P)
                (A2 := A₀.image (modMap262 Ns')) hA'sub rfl hprog hfreePull hφfree
                hinjMod
            refine ⟨⟨Rprog, Nsnext, Anext⟩, hAnextsub, ?_, ?_, ?_, hcountNext⟩
            · -- Density increment `(1+1/1024)·μ ≤ μ_next`.
              show (1 + 1 / 1024) * density261 A (box261 Ns)
                ≤ density261 Anext (box261 Nsnext)
              have hdensNextEq' : density261 Anext (box261 Nsnext)
                  = ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) :=
                hdensNextEq
              rw [hdensNextEq']
              have hGcyc : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
                  = ((box261 Ns').card : ℝ) := cardK265
              have hA2card : ((A₀.image (modMap262 Ns')).card : ℝ)
                  = (A₀.card : ℝ) := by exact_mod_cast hcardIm
              have hstep1 : (1 + 1 / 1024) * density261 A (box261 Ns)
                  ≤ (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)) := by
                have hfac := (factor_unified810).1
                have hmul := mul_le_mul_of_nonneg_right hfac hμnn
                have heq : (1 + 1 / 32) * (1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)
                    = (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)) := by ring
                rw [heq] at hmul
                exact hmul
              have hstep2 : (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                    * density261 A (box261 Ns))
                  ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) := by
                have h1 : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                    ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
                  rw [hA2card, hGcyc]
                  exact hdensA₀ge
                have hmul := mul_le_mul_of_nonneg_left h1
                  (show (0 : ℝ) ≤ 1 + 1 / 32 by norm_num)
                exact le_trans hmul hdensP
              exact le_trans hstep1 hstep2
            · -- Rank step.
              show (Rprog : ℝ) ≤ (r : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
              have hΓle' : (Γ.card : ℝ) ≤ (r : ℝ) := by
                refine le_trans hΓle ?_
                exact_mod_cast hr'le
              linarith [hrankP, hrbound, hΓle']
            · -- Size step.
              show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
                ≤ (Anext.card : ℝ)
              have hGcycpos : (0 : ℝ)
                  < ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
                exact_mod_cast Fintype.card_pos
              have hPpos : (0 : ℝ) < (P.card : ℝ) := by
                have hsbpos : (0 : ℝ) < sbound :=
                  lt_of_lt_of_le (mul_pos hGcycpos
                    (Real.rpow_pos_of_pos (by norm_num) _)) hsbound
                exact lt_of_lt_of_le hsbpos hsboundP
              have hPge : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                    (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                      + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                      + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                  ≤ (P.card : ℝ) :=
                le_trans hsbound hsboundP
              set loss3' : ℝ := C10 * (d0 + 2) ^ 10
                + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) with hloss3'def
              have hstep1 : (2 : ℝ) ^ (-loss3')
                    * ((A₀.image (modMap262 Ns')).card : ℝ)
                  ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := by
                have hmul1 : (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ)
                    ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) :=
                  (le_div_iff₀ hPpos).mp hdensP
                have hnn1 : (0 : ℝ) ≤ (1 + 1 / 32) *
                    (((A₀.image (modMap262 Ns')).card : ℝ) /
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) := by
                  apply mul_nonneg (by norm_num)
                  positivity
                have hmul2 := mul_le_mul_of_nonneg_left hPge hnn1
                have hGne : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≠ 0 :=
                  hGcycpos.ne'
                have heq2 : (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) *
                        (2 : ℝ) ^ (-loss3'))
                    = (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                      (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                        (2 : ℝ) ^ (-loss3')) := by
                  field_simp
                have hge1 : (1 : ℝ) ≤ 1 + 1 / 32 := by norm_num
                have hnn2 : (0 : ℝ) ≤ ((A₀.image (modMap262 Ns')).card : ℝ) *
                    (2 : ℝ) ^ (-loss3') :=
                  mul_nonneg (Nat.cast_nonneg _)
                    (Real.rpow_pos_of_pos (by norm_num) _).le
                calc (2 : ℝ) ^ (-loss3')
                      * ((A₀.image (modMap262 Ns')).card : ℝ)
                    = ((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3') := by ring
                  _ = 1 * (((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3')) := by ring
                  _ ≤ (1 + 1 / 32) * (((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3')) :=
                      mul_le_mul_of_nonneg_right hge1 hnn2
                  _ = (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                      (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                        (2 : ℝ) ^ (-loss3')) := heq2
                  _ ≤ (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ) :=
                      mul_le_mul_of_nonneg_left hPge hnn1
                  _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hmul1
              have hloss3le : loss3'
                  ≤ loss270 Csize C10 Cd2 Cr d0 r
                    - Csize * (r : ℝ) * Real.logb 2 (r : ℝ) := by
                have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
                have hCd2le : Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    ≤ Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith)
                    (mul_nonneg h.hCd2 (pow_nonneg (by linarith) 2))
                have hCrle : Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                    ≤ Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
                  have hlogmono : Real.logb 2 ((r' : ℝ) + 1)
                      ≤ Real.logb 2 ((r : ℝ) + 1) :=
                    logb2_mono265 (by positivity) (by linarith)
                  have hlognn : (0 : ℝ) ≤ Real.logb 2 ((r' : ℝ) + 1) :=
                    Real.logb_nonneg (by norm_num) (by
                      have hcc : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg _
                      linarith)
                  have hstep : ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                      ≤ ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) :=
                    mul_le_mul (by linarith) hlogmono hlognn (by positivity)
                  calc Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                      = Cr * (((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)) := by ring
                    _ ≤ Cr * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) :=
                        mul_le_mul_of_nonneg_left hstep h.hCr
                    _ = Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by ring
                unfold loss270
                rw [hloss3'def]
                linarith [hCd2le, hCrle]
              have hA2cardR : ((A₀.image (modMap262 Ns')).card : ℝ)
                  = ((A'.image φ810).card : ℝ) := by
                rw [hcardIm, hcardIm810]
              rw [hcardNext]
              have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
              calc (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
                  ≤ (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                    * (2 : ℝ) ^ (-loss3') * (A.card : ℝ) := by
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    apply mul_le_mul_of_nonneg_right _ hAcardnn
                    apply Real.rpow_le_rpow_of_exponent_le
                      (by norm_num : (1 : ℝ) ≤ 2)
                    linarith [hloss3le]
                _ = ((2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                    * (A.card : ℝ)) * (2 : ℝ) ^ (-loss3') := by ring
                _ ≤ ((A₀.image (modMap262 Ns')).card : ℝ) * (2 : ℝ) ^ (-loss3') := by
                    rw [hA2cardR]
                    exact mul_le_mul_of_nonneg_right hsize2pow
                      (Real.rpow_pos_of_pos (by norm_num) _).le
                _ = (2 : ℝ) ^ (-loss3')
                    * ((A₀.image (modMap262 Ns')).card : ℝ) := by ring
                _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hstep1
        · -- Direct branch: density factor `1+ε/2 = 1+1/1024`.
          right
          refine ⟨⟨r', Ns', A'.image φ810⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            exact hφbox a ha
          · show (1 + 1 / 1024) * density261 A (box261 Ns)
              ≤ density261 (A'.image φ810) (box261 Ns')
            have hfac : (1 + (1 / 512 : ℝ) / 2) = 1 + 1 / 1024 := by norm_num
            unfold density261
            rw [hcardIm810, ← hfac]
            exact hdensinc
          · show (r' : ℝ) ≤ (r : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
            have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
            have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 8)
            linarith [hr'cast, hKnn]
          · show (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
              ≤ ((A'.image φ810).card : ℝ)
            have hle := csizeterm_le_loss270 h hd0 r
            have hmul : (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 r)) * (A.card : ℝ)
                ≤ (2 : ℝ) ^ (-(Csize * (r : ℝ) * Real.logb 2 (r : ℝ)))
                  * (A.card : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [hle])
            exact le_trans hmul hsize2pow
          · show ((midCount261 (A'.image φ810) : ℕ) : ℝ)
              ≤ ((midCount261 A : ℕ) : ℝ)
            have h1 : midCount261 (A'.image φ810) ≤ midCount261 A' :=
              midCount_image_le261 hφfree
            have h2 : midCount261 A' ≤ midCount261 A :=
              midCount261_mono hA'sub
            exact_mod_cast le_trans h1 h2



noncomputable def nextCfg270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265) :
    Cfg265 :=
  @dite Cfg265 ((∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c')
      ∧ ¬ManyProps270 (Cprog := Cprog) c) (Classical.propDecidable _)
    (fun hex => Classical.choose hex.1) (fun _ => c)

theorem nextCfg270_of_not {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265)
    (hcond : ¬ ((∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c')
      ∧ ¬ManyProps270 (Cprog := Cprog) c)) :
    nextCfg270 h d0 c = c := by
  unfold nextCfg270
  rw [dif_neg hcond]

theorem nextCfg270_step {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265)
    (hcond : (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c')
      ∧ ¬ManyProps270 (Cprog := Cprog) c) :
    StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c (nextCfg270 h d0 c) := by
  unfold nextCfg270
  rw [dif_pos hcond]
  exact Classical.choose_spec hcond.1

/-- Iterated greedy chain from an initial configuration. -/
noncomputable def seqCfg270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ)
    (c0 : Cfg265) (n : ℕ) : Cfg265 :=
  Nat.rec c0 (fun _ c => nextCfg270 h d0 c) n

theorem seqCfg270_zero {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c0 : Cfg265) :
    seqCfg270 h d0 c0 0 = c0 := rfl

theorem seqCfg270_succ {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c0 : Cfg265)
    (n : ℕ) :
    seqCfg270 h d0 c0 (n + 1) = nextCfg270 h d0 (seqCfg270 h d0 c0 n) := rfl

/-- Terminal predicate for the chain: many-progressions already, or
no Lemma 6.6 step exists (spread; many then follows from `step270`). -/
def TerminalAt270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) (d0 : ℝ) (c : Cfg265) :
    Prop :=
  ManyProps270 (Cprog := Cprog) c ∨ ¬∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c'




/-! ## §4. Final arithmetic at `κ = 1/4` -/


theorem final_arith270 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css)
    {M cardT rn n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (1 / 4 : ℝ) * (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hrn : (rn : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl270 h
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC0nn : (0 : ℝ) ≤ C0total270 h :=
    le_trans (show (0 : ℝ) ≤ 1 by norm_num) (C0total270_ge_one h)
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total270 h * D ^ 12 * Real.log 2
      ≤ Cexpl270 h * ℓ ^ 12 := by
    unfold Cexpl270
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC0nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total270 h * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total270 h * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total270 h * D ^ 12 * Real.log 2
        = (C0total270 h * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total270 h * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63 : ℝ) := Nat.cast_nonneg _
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63 D := by
    unfold Rbound270; positivity
  have hlogDle : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogDle (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hlogRb : Real.logb 2 (Rbound270 K63 D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D := by
    unfold Rbound270
    rw [Real.logb_mul (by linarith : (1 + Cstep265 * (K63 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hlog1
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hRbge1 : (1 : ℝ) ≤ Rbound270 K63 D := by
    unfold Rbound270
    have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound270 K63 D) :=
    Real.logb_nonneg (by norm_num) hRbge1
  have hr' : (rn : ℝ) ≤ Rbound270 K63 D := hrn
  have hrankfactor : (2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
        * Real.logb 2 (Rbound270 K63 D)))
      ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) := by
    by_cases hrn0 : rn = 0
    · subst hrn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      have hnn : (0 : ℝ) ≤ Cprog * Rbound270 K63 D
          * Real.logb 2 (Rbound270 K63 D) :=
        mul_nonneg (mul_nonneg h.hCprog hRbnn) hlogRbnn
      calc (2 : ℝ) ^ (-(Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D)))
          ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    · have hrnpos : (0 : ℝ) < (rn : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hrn0
      have hrn1 : (1 : ℝ) ≤ (rn : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrn0
      have heq : (rn : ℝ) ^ (-(Cprog * (rn : ℝ)))
          = (2 : ℝ) ^ (-(Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ))) :=
        rpow_eq265 hrnpos
      rw [heq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlogmono : Real.logb 2 (rn : ℝ) ≤ Real.logb 2 (Rbound270 K63 D) :=
        logb2_mono265 hrnpos hr'
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (rn : ℝ) :=
        Real.logb_nonneg (by norm_num) hrn1
      have hmul : Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ)
          ≤ Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D) := by
        have h1 : (rn : ℝ) * Real.logb 2 (rn : ℝ)
            ≤ Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D) :=
          mul_le_mul hr' hlogmono hlognn hRbnn
        calc Cprog * (rn : ℝ) * Real.logb 2 (rn : ℝ)
            = Cprog * ((rn : ℝ) * Real.logb 2 (rn : ℝ)) := by ring
          _ ≤ Cprog * (Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D)) :=
              mul_le_mul_of_nonneg_left h1 h.hCprog
          _ = Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D) := by ring
      linarith [hmul]
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have hterm1 : Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D)
      ≤ (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
          (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 12 := by
    have hstep1 : Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D)
        ≤ Cprog * Rbound270 K63 D *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D) :=
      mul_le_mul_of_nonneg_left hlogRb (mul_nonneg h.hCprog hRbnn)
    have heq1 : Cprog * Rbound270 K63 D *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
        = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
            (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
      unfold Rbound270
      have hpow : D ^ 9 * D = D ^ 10 := by rw [← pow_succ]
      calc Cprog * ((1 + Cstep265 * (K63 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) * D)
          = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) *
              (D ^ 9 * D) := by ring
        _ = (Cprog * (1 + Cstep265 * (K63 : ℝ)) *
              (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2)) *
              D ^ 10 := by rw [hpow]
    have hnn1 : (0 : ℝ) ≤ Cprog * (1 + Cstep265 * (K63 : ℝ)) *
        (Real.logb 2 (1 + Cstep265 * (K63 : ℝ)) + 9 / Real.log 2) := by
      apply mul_nonneg _ (add_nonneg hlog1
        (div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le))
      exact mul_nonneg h.hCprog (by linarith)
    refine le_trans hstep1 (le_trans heq1.le ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD1 (by norm_num : 10 ≤ 12)) hnn1
  have hterm2 : D + 2 ≤ 2 * D ^ 12 := D_add_two_le271 hD2
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs270 h * D ^ 11))
      ≤ (2 * Cstep265 * Closs270 h) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs270 h := Closs270_nonneg h
    have hstep : (n : ℝ) * (Closs270 h * D ^ 11)
        ≤ (Cstep265 * D) * (Closs270 h * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs270 h * D ^ 11))
        = (2 * Cstep265 * Closs270 h) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs270 h) * D ^ 12 := by rw [hpow]
  have hE : Cprog * Rbound270 K63 D * Real.logb 2 (Rbound270 K63 D) + D + 2
        + 2 * ((n : ℝ) * (Closs270 h * D ^ 11))
      ≤ C0total270 h * D ^ 12 := by
    unfold C0total270
    linarith [hterm1, hterm2, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total270 h * D ^ 12)) ≤ midn := by
    have hfac1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul1 : (2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
            * Real.logb 2 (Rbound270 K63 D))) * (2 : ℝ) ^ (-D)
        ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn :=
      mul_le_mul hrankfactor hμn
        (Real.rpow_pos_of_pos (by norm_num) _).le hfac1
    have hnn1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn :=
      mul_nonneg hfac1 hμnn
    have h2 : ((2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
              * Real.logb 2 (Rbound270 K63 D))) * (2 : ℝ) ^ (-D))
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ ((rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_le_mul hmul1 hAn2 (by positivity) hnn1
    have hhalf : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      have he : (-(2 : ℝ)) = (-(1 : ℝ)) + (-(1 : ℝ)) := by ring
      rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
      norm_num
    have hE' : (2 : ℝ) ^ (-(C0total270 h * D ^ 12))
        ≤ (2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
            * Real.logb 2 (Rbound270 K63 D))) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(2 : ℝ))
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total270 h * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
              * Real.logb 2 (Rbound270 K63 D))) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(2 : ℝ))
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (1 / 4 : ℝ) * (((2 : ℝ) ^ (-(Cprog * Rbound270 K63 D
              * Real.logb 2 (Rbound270 K63 D))) * (2 : ℝ) ^ (-D))
            * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs270 h * D ^ 11))))
              * (cardT : ℝ) ^ 2)) := by rw [hhalf]; ring
      _ ≤ (1 / 4 : ℝ) * (((rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn) * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (1 / 4 : ℝ) * (rn : ℝ) ^ (-(Cprog * (rn : ℝ))) * μn * An ^ 2 := by ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total270 h * D ^ 12))
      = Real.exp (-(C0total270 h * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])



/-! ## §5. Main assembly -/


/-- **KMInput230 assembled from the five named inputs** (corrected
range `T.card ≤ M`; see §0 for the literal form's falsity).
`Cexpl270 h` is explicit in the record constants. -/
theorem kmInput230_of_inputs270
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css) :
    KMInput230le265 (Cexpl270 h) ∧ 0 < Cexpl270 h := by
  classical
  refine ⟨?_, Cexpl270_pos h⟩
  intro M T hTsub hTpos hTcardle
  have hM1 : 1 ≤ M := by omega
  have hcardTle : T.card ≤ M + 1 := by
    have h1 := Finset.card_le_card hTsub
    rw [Int.card_Icc] at h1
    simp at h1
    exact h1
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hcardTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [le_div_iff₀ hcardTposR]
    have hcast : (T.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcardTle
    linarith
  have hd0nn : 0 ≤ d0 := by
    rw [hd0def]
    exact Real.logb_nonneg (by norm_num) hratio1
  set c0 : Cfg265 := ⟨1, fun _ => M + 1, initA0265 T⟩ with hc0def
  have hc0sub : c0.2.2 ⊆ box261 c0.2.1 := initA0265_subset hTsub
  have hc0card : c0.2.2.card = T.card := initA0265_card T
  have hc0boxcard : (box261 c0.2.1).card = M + 1 := box261_one_card M
  have hμ0eq : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    rw [hd0def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num)
        (div_pos (by positivity) hcardTposR), inv_div]
  have hdens0 : density265 c0 = (2 : ℝ) ^ (-d0) := by
    unfold density265 density261
    rw [hc0card, hc0boxcard, hμ0eq]
    push_cast
    ring
  set seq : ℕ → Cfg265 := seqCfg270 h d0 c0 with hseqdef
  have hseq0 : seq 0 = c0 := seqCfg270_zero h d0 c0
  have hseqsucc : ∀ i, seq (i + 1) = nextCfg270 h d0 (seq i) :=
    fun i => seqCfg270_succ h d0 c0 i
  have hinvar : ∀ i, (seq i).2.2 ⊆ box261 (seq i).2.1
      ∧ (2 : ℝ) ^ (-d0) ≤ density265 (seq i) := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact ⟨hc0sub, hdens0.ge⟩
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 (seq i) c')
          ∧ ¬ManyProps270 (Cprog := Cprog) (seq i)
      · have hstep := nextCfg270_step h d0 (seq i) hcond
        refine ⟨hstep.1, ?_⟩
        have hμnn : (0 : ℝ) ≤ density265 (seq i) := by
          unfold density265
          exact density261_nonneg _ _
        have hge : density265 (seq i)
            ≤ (1 + 1 / 1024) * density265 (seq i) := by
          have h1 : (1 : ℝ) ≤ 1 + 1 / 1024 := by norm_num
          calc density265 (seq i) = 1 * density265 (seq i) := by ring
            _ ≤ (1 + 1 / 1024) * density265 (seq i) :=
                mul_le_mul_of_nonneg_right h1 hμnn
        exact le_trans ih.2 (le_trans hge hstep.2.1)
      · rw [nextCfg270_of_not h d0 _ hcond]
        exact ih
  have hcardpos_seq : ∀ i, 0 < (seq i).2.2.card := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hcard0 : (seq i).2.2.card = 0 := by omega
    have hμ0 : density265 (seq i) = 0 := by
      unfold density265 density261
      rw [hcard0]
      simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hle := (hinvar i).2
    rw [hμ0] at hle
    linarith
  have hstep_at : ∀ i, ¬TerminalAt270 h d0 (seq i) →
      StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 (seq i) (seq (i + 1)) := by
    intro i hterm
    have hcond : (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 (seq i) c')
        ∧ ¬ManyProps270 (Cprog := Cprog) (seq i) := by
      unfold TerminalAt270 at hterm
      push_neg at hterm
      exact ⟨hterm.2, hterm.1⟩
    rw [hseqsucc i]
    exact nextCfg270_step h d0 _ hcond
  have hfreeze : ∀ i, TerminalAt270 h d0 (seq i) → seq (i + 1) = seq i := by
    intro i hterm
    rw [hseqsucc i]
    apply nextCfg270_of_not
    rintro ⟨hex, hnmany⟩
    unfold TerminalAt270 at hterm
    rcases hterm with hm | hno
    · exact hnmany hm
    · exact hno hex
  have hfreeze_all : ∀ {j : ℕ}, TerminalAt270 h d0 (seq j) →
      ∀ n, seq (j + n) = seq j := by
    intro j hj n
    induction n with
    | zero => simp
    | succ n ih =>
      have hterm_n : TerminalAt270 h d0 (seq (j + n)) := by
        unfold TerminalAt270 at hj ⊢
        rw [ih]
        exact hj
      have h1 : seq (j + n + 1) = seq (j + n) := hfreeze _ hterm_n
      have h2 : j + (n + 1) = j + n + 1 := by ring
      rw [h2, h1, ih]
  have hnotterm_prefix : ∀ {i : ℕ}, ¬TerminalAt270 h d0 (seq i) →
      ∀ j, j < i → ¬TerminalAt270 h d0 (seq j) := by
    intro i hi j hj htermj
    apply hi
    have h1 : seq i = seq j := by
      have h2 := hfreeze_all htermj (i - j)
      rwa [Nat.add_sub_cancel' hj.le] at h2
    unfold TerminalAt270 at htermj ⊢
    rw [h1]
    exact htermj
  set Dchain : ℝ := d0 + 2 with hDchaindef
  have hDchain1 : (1 : ℝ) ≤ Dchain := by rw [hDchaindef]; linarith [hd0nn]
  have hDchainpos : (0 : ℝ) < Dchain := by linarith
  have hμle : ∀ i, density265 (seq i) ≤ 1 := by
    intro i
    unfold density265
    exact density261_le_one (hinvar i).1
  have hμ0D : (2 : ℝ) ^ (-Dchain) ≤ density265 (seq 0) := by
    rw [hseq0, hdens0]
    show (2 : ℝ) ^ (-(d0 + 2)) ≤ (2 : ℝ) ^ (-d0)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hpre_n : ∀ i, (∀ j, j < i → ¬TerminalAt270 h d0 (seq j)) →
      (i : ℝ) ≤ Cstep265 * Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        (1 + 1 / 1024) * density265 (seq j) ≤ density265 (seq (j + 1)) :=
      fun j hj => (hstep_at j (hi j hj)).2.1
    have hdens := density_iter_prefix810 (μ := fun i => density265 (seq i))
      (γ := 1 / 1024) (by norm_num) i hsteps
    have hle1 : density265 (seq 0) * (1 + 1 / 1024) ^ i ≤ 1 := by
      have h1 : (1 + 1 / 1024) ^ i * density265 (seq 0)
          ≤ density265 (seq i) := hdens
      rw [mul_comm] at h1
      exact le_trans h1 (hμle i)
    have hlog := log_steps_bound261 (ε := 1 / 1024) (d := Dchain)
      (a := density265 (seq 0)) (n := i) (by norm_num) hμ0D hle1
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * Dchain
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hlog
  have hpre_r : ∀ i, (∀ j, j < i → ¬TerminalAt270 h d0 (seq j)) →
      ((seq i).1 : ℝ) ≤ Rbound270 K63 Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        ((seq (j + 1)).1 : ℝ) ≤ ((seq j).1 : ℝ)
          + (K63 : ℝ) * Dchain ^ 8 :=
      fun j hj => (hstep_at j (hi j hj)).2.2.1
    have hdim := dim_iter_prefix810 (rseq := fun i => (seq i).1)
      (K := K63) (c := 8) (d := Dchain) i hsteps
    have hi_le := hpre_n i hi
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hdim
    have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hmul : (i : ℝ) * ((K63 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hi_le hKnn
    have heq : (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    unfold Rbound270
    linarith [hdim, hmul, hD9ge1]
  obtain ⟨n, hnterm, hnlog, hrn_n, hsn⟩ :=
    exists_terminal810 (TerminalAt := fun i => TerminalAt270 h d0 (seq i))
      (μ := fun i => density265 (seq i)) (rseq := fun i => (seq i).1)
      (s := fun i => Real.logb 2 ((seq i).2.2.card : ℝ))
      (γ := 1 / 1024) (d := Dchain)
      (L := Closs270 h * Dchain ^ 11) (K := K63) (c := 8)
      (by norm_num)
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμ0D)
      hμ0D hμle
      (by
        intro i
        by_cases hterm : TerminalAt270 h d0 (seq i)
        · exact Or.inl hterm
        · exact Or.inr (hstep_at i hterm).2.1)
      (by
        intro i hterm
        exact (hstep_at i hterm).2.2.1)
      (by
        intro i hterm
        show Real.logb 2 ((seq i).2.2.card : ℝ)
            - Closs270 h * Dchain ^ 11
          ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ)
        have hstep := hstep_at i hterm
        have hr_i : ((seq i).1 : ℝ) ≤ Rbound270 K63 (d0 + 2) :=
          hpre_r i (hnotterm_prefix hterm)
        have hloss := loss_bound270 h hd0nn hr_i
        have hsize_mul := hstep.2.2.2.1
        have hcardpos_i : (0 : ℝ) < ((seq i).2.2.card : ℝ) := by
          exact_mod_cast hcardpos_seq i
        have hexple : -(Closs270 h * (d0 + 2) ^ 11)
            ≤ -(loss270 Csize C10 Cd2 Cr d0 (seq i).1) := by linarith [hloss]
        have hge : (2 : ℝ) ^ (-(Closs270 h * Dchain ^ 11))
              * ((seq i).2.2.card : ℝ)
            ≤ ((seq (i + 1)).2.2.card : ℝ) := by
          refine le_trans ?_ hsize_mul
          apply mul_le_mul_of_nonneg_right _ hcardpos_i.le
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexple
        calc Real.logb 2 ((seq i).2.2.card : ℝ) - Closs270 h * Dchain ^ 11
            = Real.logb 2 ((2 : ℝ) ^ (-(Closs270 h * Dchain ^ 11))
                * ((seq i).2.2.card : ℝ)) := by
              rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
                hcardpos_i.ne', logb2_rpow_neg265]
              ring
          _ ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ) :=
              logb2_mono265
                (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcardpos_i) hge)
  have hmany_n : ManyProps270 (Cprog := Cprog) (seq n) := by
    rcases hnterm with hm | hno
    · exact hm
    · have hn_le_n : (n : ℝ) ≤ Cstep265 * (d0 + 2) := by
        have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
          Real.log_pos (by norm_num)
        have hstep_eq : Cstep265 * (d0 + 2)
            = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
          rw [hDchaindef]
          unfold Cstep265
          ring
        rw [hstep_eq, le_div_iff₀ hlogpos]
        exact hnlog
      have hrbound_n : ((seq n).1 : ℝ) ≤ Rbound270 K63 (d0 + 2) := by
        have hr0 : ((seq 0).1 : ℝ) = 1 := by
          rw [hseq0]
          rfl
        rw [hr0] at hrn_n
        have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * Dchain ^ 8 :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
        have hn_le' : (n : ℝ) ≤ Cstep265 * Dchain := hn_le_n
        have hmul : (n : ℝ) * ((K63 : ℝ) * Dchain ^ 8)
            ≤ (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8) :=
          mul_le_mul_of_nonneg_right hn_le' hKnn
        have heq : (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
            = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
          calc (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
              = (Cstep265 * (K63 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
            _ = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
                rw [← pow_succ']
        rw [heq] at hmul
        have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
        have htarget : ((seq n).1 : ℝ) ≤ Rbound270 K63 Dchain := by
          unfold Rbound270
          linarith [hrn_n, hmul, hD9ge1]
        exact htarget
      have hstep := step270 h hd0nn (seq n) (hinvar n).1 (hinvar n).2 hrbound_n
      rcases hstep with hm | ⟨c', hc'⟩
      · exact hm
      · exact absurd ⟨c', hc'⟩ hno
  have hcount : ∀ i, ((midCount261 (seq i).2.2 : ℕ) : ℝ) ≤ midRepInt T := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact (initA0265_midCount T).le
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 (seq i) c')
          ∧ ¬ManyProps270 (Cprog := Cprog) (seq i)
      · exact le_trans (nextCfg270_step h d0 _ hcond).2.2.2.2 ih
      · rw [nextCfg270_of_not h d0 _ hcond]
        exact ih
  have hn_le : (n : ℝ) ≤ Cstep265 * (d0 + 2) := by
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * (d0 + 2)
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      rw [hDchaindef]
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hnlog
  have hrn_n' : ((seq n).1 : ℝ) ≤ Rbound270 K63 (d0 + 2) := by
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hrn_n
    have hKnn : (0 : ℝ) ≤ (K63 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hn_le' : (n : ℝ) ≤ Cstep265 * Dchain := hn_le
    have hmul : (n : ℝ) * ((K63 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hn_le' hKnn
    have heq : (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    have htarget : ((seq n).1 : ℝ) ≤ Rbound270 K63 Dchain := by
      unfold Rbound270
      linarith [hrn_n, hmul, hD9ge1]
    exact htarget
  have hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * (d0 + 2) ^ 11)))
      * (T.card : ℝ) ≤ ((seq n).2.2.card : ℝ) := by
    have hcardpos_n : (0 : ℝ) < ((seq n).2.2.card : ℝ) := by
      exact_mod_cast hcardpos_seq n
    have hs0eq : Real.logb 2 ((seq 0).2.2.card : ℝ)
        = Real.logb 2 (T.card : ℝ) := by
      rw [hseq0]
      show Real.logb 2 (c0.2.2.card : ℝ) = Real.logb 2 (T.card : ℝ)
      rw [hc0card]
    rw [hs0eq] at hsn
    have hLHS : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * Dchain ^ 11)))
          * (T.card : ℝ)
        = (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)
            - (n : ℝ) * (Closs270 h * Dchain ^ 11)) := by
      have e1 : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * Dchain ^ 11)))
            * (T.card : ℝ)
          = (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * Dchain ^ 11)))
            * (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)) := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1) hcardTposR]
      rw [e1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have htarget : (2 : ℝ) ^ (-((n : ℝ) * (Closs270 h * Dchain ^ 11)))
          * (T.card : ℝ)
        ≤ ((seq n).2.2.card : ℝ) := by
      rw [hLHS, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) hcardpos_n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsn
    exact htarget
  have hμn' : (2 : ℝ) ^ (-(d0 + 2)) ≤ density265 (seq n) := by
    refine le_trans ?_ (hinvar n).2
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hμnn' : (0 : ℝ) ≤ density265 (seq n) := by
    unfold density265
    exact density261_nonneg _ _
  have hm : (1 / 4 : ℝ) * ((seq n).1 : ℝ) ^ (-(Cprog * ((seq n).1 : ℝ)))
      * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
      ≤ midRepInt T := by
    have hm1 : (1 / 4 : ℝ) * ((seq n).1 : ℝ) ^ (-(Cprog * ((seq n).1 : ℝ)))
        * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
        ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ) := hmany_n
    exact le_trans hm1 (hcount n)
  exact final_arith270 h hM1 hTpos hTcardle hd0nn hd0def hm hμn' hAn
    hn_le hrn_n' hμnn'


/-- The literal `KMInput230 (Cexpl270 h)` modulo the edge case
`T.card > M` (which includes the unsatisfiable `M = 1, T = {0,1}`
case; see `not_kmInput230265`). -/
theorem kmInput230_full_of_inputs270
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs270 K63 Cprog Csize C10 Cd2 Cr Css)
    (hedge : ∀ (M : ℕ) (T : Finset ℤ),
      T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card → M < T.card →
      (T.card : ℝ) ^ 2
        * Real.exp (-(Cexpl270 h
            * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T) :
    KMInput230 (Cexpl270 h) := by
  intro M T hsub hpos
  by_cases hle : T.card ≤ M
  · exact (kmInput230_of_inputs270 h).1 M T hsub hpos hle
  · exact hedge M T hsub hpos (lt_of_not_ge hle)




end Erdos787Analytic.Sub336Capstone

#print axioms Erdos787Analytic.Sub336Capstone.step270

#print axioms Erdos787Analytic.Sub336Capstone.kmInput230_of_inputs270

#print axioms Erdos787Analytic.Sub336Capstone.relPerStep270_proved
