import Erdos787Analytic.Sub419CoreS
import Erdos787Analytic.Sub421AvgPair1
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub263SignedMain
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub216L2Pair

/-!
# Sub422 (scratch): inside hunt — exhaustive audit of Sub215/Sub216/Sub218/
# Sub219/Sub263 for `Inside419`; precise gap (no discharge)

Scratch only: `C:\Temp\opencode\sub422_insidehunt.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub422_insidehunt.lean` from
`proofs\analytic` (retry once). No `lake build`, no `sorry`.

## Verdict

`Inside419` (Sub419CoreS:485-508, absolute form
`InsideAbs419 ≤ (1/4)ατ(r)#good_r` at produced/`D219` data) is **not**
discharged by any candidate in the five audited files. Precise reasons,
all formalized below:

1. `CoreS419` itself is the *signed* bound
   `-allowance ≤ Re(errSumPart_{M_D∖{0}})` (Sub419CoreS:123-147, verbatim
   Sub417 `CoreS416`), i.e. `SignedRe422` (§0, `Iff.rfl`). Sub419's
   proof `coreS419_of_inside419` uses only `Re ≥ -InsideAbs419`
   (`inside419_re_ge`); so a signed candidate at allowance scale would
   suffice for `CoreS419`/`WeightedAt` even though the absolute
   `Inside419` is strictly stronger (and not implied by any signed
   bound: `signed_not_implies_absolute422`).
2. The *unconditional* signed bound in-tree is only
   `neg_main0_le_re_errSumPart216` (Sub216:1176-1186):
   `Re(inside) ≥ -main0`, `main0 = Σ_{good}α|E_y|`, from
   `part216_nonneg216` (`0 ≤ Part216`, Sub216:1071). Since
   `main0 ≥ ατ(r)#good_r` (`alpha_tau_card_le_main0216`), this is weaker
   than the allowance `-(1/4)ατ(r)#good_r` by the unbounded factor
   `main0/(ατ#good) ≥ 1` (scalar counterexample
   `main0_not_implies_signed422`).
3. Via `Part216 = main0 + Re(inside)` (rfl, §2), the signed bound is
   *equivalent* to `Part216 ≥ main0 - (1/4)ατ(r)#good_r`
   (`signedReLevel_iff_part422`). Every Part-scale candidate in scope
   gives less: `Part216 ≥ 0` unconditionally (Sub216 §6); PartLower257
   `(3/8)·ατ#good` (Sub263:100-105, a *definition*, implied by—not
   proving—`SignedMainInput257`, Sub263:117); TripleTau218
   `(3/4)·ατ#good` (Sub218:500-505, a definition; proved implications
   are `SignedMain216 ⇒ TripleTau218` Sub218:535,
   `hMainAll ⇒ TripleTau218` Sub218:553,
   `TriplePerFibre218 ⇒ TripleTau218` Sub218:612 — all conditional on
   the signed bound or an unproved per-fibre claim);
   `Part216 ≥ (|M_D|/N)Σ N_y/|E_y|` resp. `pair(E_y)/|E_y|`
   (Sub218:459,478 — no ατ-scale numeric lower bound proved;
   the pair route is the target itself). Since
   `main0 - (1/4)X ≥ (3/4)X` for `X = ατ#good ≤ main0`
   (`neededPart_ge_triple422`), even TripleTau at (3/4) is weaker than
   needed unless `main0 = X` (scalar `partScale_not_implies_inside422`,
   with `I ≥ -Re` from `inside419_re_ge`).
4. Sub219 is outside-only: `A219_le_of_not_mem_closure219` requires
   `ψ+ψ ∉ closure(D)` (Sub219:465-472), `sum_sq_out_le219` sums over
   `outSet216 D` (Sub219:691), `exists_eta_D219` gives the tiny `η`
   with `η² ≤ term219(r) = τ(r)³#good_r/(16(r+1)N²|S|^{r+1})`
   (Sub219:740-744,803-813) and `Spec_η ⊆ closure(D)` — its gain is
   exactly outside `M_D`. No inside bound is stated.
5. Sub421 reconciliation (§3): `spec419 S ⊆ mainSet215 D` at any `D`
   with the α/2 outside bound (hence at D219), but the reverse fails:
   `M_D` characters need not lie in the α/2-spectrum. Sub421's
   `errIn419+errOut419` is the *total* `errSum215` at `r=1`
   (`MainSigned419` ⇔ signed bound on the total), while the Sub419
   split is `total = inside_{M_D} + outside_{M_D}`. Combining a total
   signed bound with the outside *norm* bound (`tailCS216 ≤ allowance`
   = TailGain217, Sub219-proved) gives
   `Re(inside_{M_D}) ≥ -Cmain - allowance` at `r=1` only
   (`re_insideM_of_mainSigned_total422`); the allowance form needs
   `Cmain ≤ 0`, which no candidate proves (total signed ≥ -main0 is
   the available bound), and only at `r=1` versus all `1≤r<kf`.

Closest miss (quantified): unconditional `Re ≥ -main0` vs needed
`Re ≥ -(1/4)ατ(r)#good_r`; ratio `main0/((1/4)ατ#good) ≥ 4`, unbounded
above. Conditional-on-TripleTau `(3/4)`: `Re ≥ (3/4)X - main0`, still
short by `main0 - X ≥ 0`. The `D219` package itself (Sub219) is fully
available (`exists_D219_tail422`below); the missing input is exactly
`SignedRe422`/`SignedMainInput257(D219)`, restated, not proved.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub419CoreS
open Erdos787Analytic.Sub421AvgPair1
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub422InsideHunt

set_option maxRecDepth 8192

/-! ## §0. The signed form: `CoreS419` *is* the signed inside bound -/

/-- Level signed inside bound (`SignedReLevel422`): verbatim the
conclusion inequality of `CoreS419` (Sub419CoreS:138-147) at a single
level, for general `S τ₁ K D`. -/
def SignedReLevel422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
    ≤ (errSumPart215 S τ₁ K r
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

/-- `SignedRe422`: `CoreS419`'s antecedents (produced tuple, D219-data
`η D` with αη/α/2 outside bounds and `TailGain217`) with the signed
conclusion at every `1 ≤ r < kf`. This is what a signed candidate
would have to prove; it is strictly weaker than `Inside419`. -/
def SignedRe422 (kf : ℕ) : Prop :=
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
        SignedReLevel422 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r D

/-- `SignedRe422` is definitionally `CoreS419` (Sub419:123-147). -/
theorem signedRe422_iff_coreS419 (kf : ℕ) :
    SignedRe422 kf ↔ CoreS419 kf :=
  Iff.rfl

/-- Level form: `SignedMainInput257` (Sub263:87-93) is `SignedReLevel422`
restricted to `1 ≤ r < kf`. -/
theorem signedMainInput257_iff_signedReLevel422 {kf N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    SignedMainInput257 (kf := kf) S τ₁ K D
      ↔ ∀ r : ℕ, 1 ≤ r → r < kf → SignedReLevel422 S τ₁ K r D :=
  Iff.rfl

/-- Level-unrestricted form: `SignedMain216` (Sub216:563-569). -/
theorem signedMain216_iff_signedReLevel422 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    SignedMain216 S τ₁ K D
      ↔ ∀ r : ℕ, 1 ≤ r → SignedReLevel422 S τ₁ K r D :=
  Iff.rfl

/-- A signed candidate at allowance scale closes `CoreS419` (hence
`SignedMainInput257`/`WeightedAt` via Sub419/Sub417) — the absolute
`Inside419` is not needed for this chain. -/
theorem coreS419_of_signedRe422 {kf : ℕ} (h : SignedRe422 kf) :
    CoreS419 kf :=
  (signedRe422_iff_coreS419 kf).mp h

/-- `Inside419 ⇒ SignedRe422` (Sub419 `coreS419_of_inside419`): the
absolute form is sufficient, via `inside419_re_ge` only. -/
theorem signedRe422_of_inside419 {kf : ℕ} (hI : Inside419 kf) :
    SignedRe422 kf :=
  (signedRe422_iff_coreS419 kf).mpr (coreS419_of_inside419 hI)

/-- **A signed bound does not imply the absolute bound**
(scalar form): `Re ≥ -(1/4)X` and `-Re ≤ I` (the only relation
`inside419_re_ge` gives between `Re` and `InsideAbs`) do not give
`I ≤ (1/4)X` — cancellation among the `ψ`-terms is invisible to the
signed sum. Hence no signed candidate (even `SignedRe422` itself)
discharges `Inside419` as stated. -/
theorem signed_not_implies_absolute422 :
    ¬ ∀ X Re I : ℝ, 0 ≤ X → -((1 / 4) * X) ≤ Re → -Re ≤ I
      → I ≤ (1 / 4) * X := by
  intro h
  have h1 := h 4 0 100 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-! ## §1. The unconditional signed bound in-tree: `Re ≥ -main0` only -/

/-- Main term `main0` (Sub216 `part216` first summand):
`Σ_{good_r} α|E_y|`. -/
noncomputable def main0_422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) : ℝ :=
  ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
    ((S.card : ℝ) / (N : ℝ))
      * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- `Part216 = main0 + Re(inside)` (definition of `part216`,
Sub216:434-440; cf. Sub417 `part216_eq_main_add_re416`). -/
theorem part216_eq_main0_add_re422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    part216 S τ₁ K r D
      = main0_422 S τ₁ K r
        + (errSumPart215 S τ₁ K r
            ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re :=
  rfl

/-- **Closest unconditional signed candidate** (Sub216
`neg_main0_le_re_errSumPart216`, via `part216_nonneg216`):
`-main0 ≤ Re(inside)` for every `D` (in particular D219), odd `N`.
This is the strongest proved lower bound on the inside signed sum in
the audited files; compare the needed `-(1/4)ατ(r)#good_r`. -/
theorem re_inside_ge_neg_main0_422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    -(main0_422 S τ₁ K r)
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re :=
  neg_main0_le_re_errSumPart216 hNodd S τ₁ K r D

/-- `X := ατ(r)#good_r ≤ main0` at `1 ≤ r` (Sub216
`alpha_tau_card_le_main0216`): the allowance `X/4 ≤ main0`, so §1's
bound is weaker than needed by the factor `main0/(X/4) ≥ 4`. -/
theorem alphaTau_le_main0_422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ main0_422 S τ₁ K r :=
  alpha_tau_card_le_main0216 S τ₁ K hr

/-- **`-main0 ≤ Re` does not imply the allowance bound** (scalar):
with `main0` large relative to `X = ατ#good` (allowed by
`X ≤ main0`), `Re = -90`, `main0 = 100`, `X = 4` satisfies §1 but
violates `Re ≥ -(1/4)X = -1`. -/
theorem main0_not_implies_signed422 :
    ¬ ∀ main0 X Re : ℝ, 0 ≤ X → X ≤ main0 → -main0 ≤ Re
      → -((1 / 4) * X) ≤ Re := by
  intro h
  have h1 := h 100 4 (-90) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-! ## §2. Part-scale characterization: exactly what Part bound is needed -/

/-- **Signed ⇔ Part ≥ main0 − allowance** (level form). The needed
Part lower bound is `main0 - (1/4)ατ(r)#good_r`, *not* a multiple of
`ατ#good` alone. -/
theorem signedReLevel_iff_part422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    SignedReLevel422 S τ₁ K r D
      ↔ main0_422 S τ₁ K r
          - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ part216 S τ₁ K r D := by
  unfold SignedReLevel422
  rw [part216_eq_main0_add_re422]
  constructor <;> intro h <;> linarith [h]

/-- Any Part-scale lower bound `Part ≥ c·X` converts to
`Re ≥ c·X - main0` (Sub263 PartLower `c=3/8`, Sub218 TripleTau
`c=3/4` are the cases used below). -/
theorem re_ge_of_partLower422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} {r : ℕ} {D : Finset (AddChar (ZMod N) ℂ)} {c : ℝ}
    (hPart : c * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ part216 S τ₁ K r D) :
    c * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        - main0_422 S τ₁ K r
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  rw [part216_eq_main0_add_re422] at hPart
  linarith [hPart]

/-- PartLower257 level `(3/8)X ≤ Part` (Sub263:100-105, a definition
implied by SignedMainInput257, *not* proved) gives only
`Re ≥ (3/8)X - main0`. -/
theorem re_ge_of_partLower257_level422 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    {r : ℕ} (hr1 : 1 ≤ r) (hrkf : r < kf)
    (hPart : PartLower257 (kf := kf) S τ₁ K D) :
    (3 / 8) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        - main0_422 S τ₁ K r
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  have h := hPart r hr1 hrkf
  have h' : (3 / 8) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ part216 S τ₁ K r D := by linarith [h]
  exact re_ge_of_partLower422 h'

/-- TripleTau218 level `(3/4)X ≤ Part` (Sub218:500-505, proved only
conditionally: from SignedMain216 Sub218:535, from hMainAll
Sub218:553, or from TriplePerFibre218 Sub218:612 — none discharged)
gives only `Re ≥ (3/4)X - main0`. -/
theorem re_ge_of_tripleTau_level422 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    {r : ℕ} (_hr1 : 1 ≤ r)
    (hPart : (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ part216 S τ₁ K r D) :
    (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
        - main0_422 S τ₁ K r
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re :=
  re_ge_of_partLower422 hPart

/-- The needed Part bound dominates TripleTau's: for `X ≤ main0`,
`(3/4)X ≤ main0 - (1/4)X`, with equality iff `X = main0`. -/
theorem neededPart_ge_triple422 {main0 X : ℝ} (h : X ≤ main0) :
    (3 / 4) * X ≤ main0 - (1 / 4) * X := by
  linarith [h]

/-- **All Part-scale candidates together do not imply the signed
bound, nor `InsideAbs ≤ allowance`** (scalar model): `main0=100`,
`X=4`, `Re=-90`, `I=90` satisfies `0≤X`, `X≤main0`, `-main0≤Re` (§1),
`(3/4)X ≤ main0+Re` (TripleTau), `(3/8)X ≤ main0+Re` (PartLower),
`0≤I`, `-Re≤I` (the `inside419_re_ge` relation), but violates both
`Re ≥ -(1/4)X` and `I ≤ (1/4)X`. -/
theorem partScale_not_implies_inside422 :
    ¬ ∀ main0 X Re I : ℝ, 0 ≤ X → X ≤ main0 → -main0 ≤ Re
      → (3 / 4) * X ≤ main0 + Re → (3 / 8) * X ≤ main0 + Re
      → 0 ≤ I → -Re ≤ I
      → -((1 / 4) * X) ≤ Re ∧ I ≤ (1 / 4) * X := by
  intro h
  have h1 := h 100 4 (-90) 90 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1

/-- Sub218's lossy Part lower bounds (no ατ numeric content):
`Part216 ≥ (|M_D|/N)·Σ_{good} N_y/|E_y|` (Sub218:459-474) and
`Part216 ≥ (|M_D|/N)·Σ_{good} pair(E_y)/|E_y|` (Sub218:478-493),
restated. The pair sum is the `AvgPair` target itself; neither sum
is lower-bounded at the `ατ#good` scale in the audited files. -/
theorem part216_ge_pairCoset422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            (pairCosetCount218 S (Sub38ExtensionEnergy.extSet38 S r y) D : ℝ)
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
      ≤ part216 S τ₁ K r D :=
  part216_ge_pairCoset218 hNodd S τ₁ K r D

theorem part216_ge_pairEnergy422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ)
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹)
      ≤ part216 S τ₁ K r D :=
  part216_ge_pairEnergy218 hNodd S τ₁ K r D

/-! ## §3. Reconciling the splits: Sub421 `spec419` vs Sub419 `M_D` -/

/-- `spec419 S ⊆ mainSet215 D` at any `D` with the α/2 outside bound
(in particular at D219, whose outside bounds are `≤ αη ≤ α/2`):
`ψ ∈ spec419` means `‖Ŝ(ψ+ψ)‖ > α/2`, forcing `ψ+ψ ∈ closure(D)`.
(Cf. Sub421 `exists_mainSet_superset_spec419`, existential at the
η=1/2 Chang `D`.) The reverse inclusion is *not* available: no
hypothesis in scope lower-bounds `‖Ŝ‖` inside `closure(D)`. -/
theorem spec419_subset_mainSet422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2) :
    spec419 S ⊆ mainSet215 D := by
  intro ψ hψ
  have hlt : ((S.card : ℝ) / (N : ℝ)) / 2
      < ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := mem_spec419.mp hψ
  have hmem : ψ + ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
    by_contra hc
    have hle := hDtail (ψ + ψ) hc
    linarith [hlt, hle]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hmem⟩

/-- Contrapositive: Sub419's outside set sits inside Sub421's
`errOut` set: `outSet216 D ⊆ {ψ ∉ spec419 S}`. The intermediate set
`M_D ∖ spec419` (inside for Sub419, outside for Sub421) is in neither
split's proved region. -/
theorem outSet216_subset_specCompl422 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {D : Finset (AddChar (ZMod N) ℂ)}
    (hDtail : ∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2) :
    outSet216 D
      ⊆ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spec419 S) := by
  intro ψ hψ
  have hnotM : ψ ∉ mainSet215 D := by
    rw [outSet216_eq, Finset.mem_filter] at hψ
    exact hψ.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ,
    fun hspec => hnotM (spec419_subset_mainSet422 hDtail hspec)⟩

/-- Sub421's `errIn419 + errOut419` is the *total* error at `r=1`
(Sub215 split at `M = spec419 S`). -/
theorem errIn_add_errOut_eq_total422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) (τ₁ K : ℝ) :
    errIn419 S τ₁ K + errOut419 S τ₁ K = errSum215 S τ₁ K 1 := by
  unfold errIn419 errOut419
  exact (errSum215_eq_main_add_tail215 S τ₁ K 1 (spec419 S)
    (zero_mem_spec419 hS)).symm

/-- Hence Sub421's `MainSigned419` (Sub421:824-826) is a signed bound
on the *total* error at `r=1`, not on the `M_D`-inside part. -/
theorem mainSigned419_iff_total422 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) (τ₁ K Cmain : ℝ) :
    MainSigned419 S τ₁ K Cmain
      ↔ -Cmain ≤ (errSum215 S τ₁ K 1).re := by
  unfold MainSigned419
  rw [errIn_add_errOut_eq_total422 hS]

/-- **Bridge at `r=1` (conditional)**: a total signed bound
`MainSigned419 Cmain` plus the outside *norm* bound
`tailCS216 ≤ allowance` (TailGain217's level bound, Sub219-proved at
D219) gives `Re(inside_{M_D}) ≥ -Cmain - allowance` at `r=1`, via
Sub419's split `total = inside + outside` and
`Re(outside) ≤ ‖outside‖ ≤ tailCS216`. The allowance form
(`SignedReLevel422` at `r=1`) needs `Cmain ≤ 0`; no candidate proves
`0 ≤ Re(total)` (the available total bound is ≥ -main0), and this is
`r=1` only, not all `1 ≤ r < kf`. -/
theorem re_insideM_of_mainSigned_total422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hS : 0 < S.card) {τ₁ K Cmain : ℝ}
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hMain : MainSigned419 S τ₁ K Cmain)
    (hTail1 : tailCS216 S τ₁ K 1 D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K 1
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)) :
    -Cmain - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K 1
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ (errSumPart215 S τ₁ K 1
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  classical
  have htotal : -Cmain ≤ (errSum215 S τ₁ K 1).re :=
    (mainSigned419_iff_total422 hS τ₁ K Cmain).mp hMain
  have hsplit := cores419_split_re S τ₁ K 1 D
  have hnorm := norm_errSumPart_out216_le_cs hNodd S τ₁ K 1 D
  have habs := Complex.abs_re_le_norm (errSumPart215 S τ₁ K 1 (outSet216 D))
  have hle2 := le_abs_self (errSumPart215 S τ₁ K 1 (outSet216 D)).re
  linarith [htotal, hsplit, hnorm, habs, hle2, hTail1]

/-- Corollary: *if* `MainSigned419` held with `Cmain = 0` at `r=1`
and TailGain at level 1, the signed bound at `r=1` would follow.
No in-tree candidate supplies `Cmain ≤ 0` (see module header §5). -/
theorem signedReLevel_one_of_mainSigned_zero422 {N : ℕ} [NeZero N]
    (hNodd : Odd N) {S : Finset (ZMod N)} (hS : 0 < S.card) {τ₁ K : ℝ}
    {D : Finset (AddChar (ZMod N) ℂ)}
    (hMain : MainSigned419 S τ₁ K 0)
    (hTail1 : tailCS216 S τ₁ K 1 D
      ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K 1
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)) :
    SignedReLevel422 S τ₁ K 1 D := by
  have h := re_insideM_of_mainSigned_total422 hNodd hS hMain hTail1
  unfold SignedReLevel422
  linarith [h]

/-! ## §4. D219 anchors: what Sub219 proves (outside only) -/

/-- `term219` verbatim (Sub219:740-744):
`τ(r)³·#good_r / (16(r+1)N²|S|^{r+1})`, the `η²` budget. -/
theorem term219_eq422 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) :
    term219 S τ₁ K r
      = (Sub44Propagation.tau44 τ₁ K r) ^ 3
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) :=
  rfl

/-- Sub219 outside gain verbatim (Sub219:465-472): the hypothesis
`ψ+ψ ∉ closure(D)` is essential — this is `ψ ∉ M_D`, exactly the
complement of the inside region. At D219 the η-span hypothesis is
discharged by `exists_eta_D219`; the conclusion never applies inside. -/
theorem outsideA422 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {η : ℝ} (hη : 0 ≤ η)
    (hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
    (r : ℕ) (ψ : AddChar (ZMod N) ℂ)
    (hψ : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    A219 S r ψ ≤ ((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) :=
  A219_le_of_not_mem_closure219 hNodd S D hη hspan r ψ hψ

/-- Sub219 outside `ΣB²` bound verbatim (Sub219:691-700): sum over
`outSet216 D` only. -/
theorem sumSqOut422 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ)) {η : ℝ} (hη : 0 ≤ η)
    (hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
          / Sub44Propagation.tau44 τ₁ K r)
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) :=
  sum_sq_out_le219 hNodd hSpos hτ₁pos hKpos hr D hη hspan

/-- The full produced D219 package (Sub219
`tailGain217_at_produced219` via Sub419 `exists_D219_tail419`):
tiny `η`, dissociated `D`, αη/α/2 outside bounds, `Σ_out B²` level
bounds, `TailGain217`. Fully discharged in-tree — but every clause
is outside `closure(D)`; no clause bounds the inside sum. -/
theorem exists_D219_tail422 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D :=
  exists_D219_tail419 hprod

/-- The inside absolute sum over the *whole* nonzero set (Sub215
`norm_errSum215_le`, 446-450) upper-bounds the total error norm, but
its restriction to `M_D∖{0}` is `InsideAbs419` itself and no numeric
`≤ allowance` bound is proved for it (Sub419 `insideAbs419_le_crude`:
`≤ |S|#good_r`, exceeding the allowance by `4N/τ(r)`). Restated as
the anchor for that negative audit item. -/
theorem norm_insideAbs_le_total422 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    ‖errSumPart215 S τ₁ K r
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))‖
      ≤ InsideAbs419 S τ₁ K r D := by
  classical
  unfold InsideAbs419
  rw [errSumPart_eq_wSpec216 S τ₁ K r
    ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))]
  have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
  rw [norm_mul, hnormN]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_wSpec216_le S τ₁ K r ψ) (norm_nonneg _)

end Erdos787Analytic.Sub422InsideHunt

#print axioms Erdos787Analytic.Sub422InsideHunt.signedRe422_iff_coreS419
#print axioms Erdos787Analytic.Sub422InsideHunt.signedMainInput257_iff_signedReLevel422
#print axioms Erdos787Analytic.Sub422InsideHunt.signedMain216_iff_signedReLevel422
#print axioms Erdos787Analytic.Sub422InsideHunt.coreS419_of_signedRe422
#print axioms Erdos787Analytic.Sub422InsideHunt.signedRe422_of_inside419
#print axioms Erdos787Analytic.Sub422InsideHunt.signed_not_implies_absolute422
#print axioms Erdos787Analytic.Sub422InsideHunt.part216_eq_main0_add_re422
#print axioms Erdos787Analytic.Sub422InsideHunt.re_inside_ge_neg_main0_422
#print axioms Erdos787Analytic.Sub422InsideHunt.alphaTau_le_main0_422
#print axioms Erdos787Analytic.Sub422InsideHunt.main0_not_implies_signed422
#print axioms Erdos787Analytic.Sub422InsideHunt.signedReLevel_iff_part422
#print axioms Erdos787Analytic.Sub422InsideHunt.re_ge_of_partLower422
#print axioms Erdos787Analytic.Sub422InsideHunt.re_ge_of_partLower257_level422
#print axioms Erdos787Analytic.Sub422InsideHunt.re_ge_of_tripleTau_level422
#print axioms Erdos787Analytic.Sub422InsideHunt.neededPart_ge_triple422
#print axioms Erdos787Analytic.Sub422InsideHunt.partScale_not_implies_inside422
#print axioms Erdos787Analytic.Sub422InsideHunt.part216_ge_pairCoset422
#print axioms Erdos787Analytic.Sub422InsideHunt.part216_ge_pairEnergy422
#print axioms Erdos787Analytic.Sub422InsideHunt.spec419_subset_mainSet422
#print axioms Erdos787Analytic.Sub422InsideHunt.outSet216_subset_specCompl422
#print axioms Erdos787Analytic.Sub422InsideHunt.errIn_add_errOut_eq_total422
#print axioms Erdos787Analytic.Sub422InsideHunt.mainSigned419_iff_total422
#print axioms Erdos787Analytic.Sub422InsideHunt.re_insideM_of_mainSigned_total422
#print axioms Erdos787Analytic.Sub422InsideHunt.signedReLevel_one_of_mainSigned_zero422
#print axioms Erdos787Analytic.Sub422InsideHunt.term219_eq422
#print axioms Erdos787Analytic.Sub422InsideHunt.outsideA422
#print axioms Erdos787Analytic.Sub422InsideHunt.sumSqOut422
#print axioms Erdos787Analytic.Sub422InsideHunt.exists_D219_tail422
#print axioms Erdos787Analytic.Sub422InsideHunt.norm_insideAbs_le_total422
