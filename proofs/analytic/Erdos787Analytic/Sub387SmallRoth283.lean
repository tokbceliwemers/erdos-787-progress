import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub382SmallRoth
import Erdos787Analytic.Sub378Rank1Term
import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub380Packaging
import Erdos787Analytic.Sub377DomInput
import Erdos787Analytic.Sub376RothDichotomy

/-!
# Sub284: discharge of the Sub385 `hSmallRoth283` field, amended form

Scratch only: `C:\Temp\opencode\sub284_smallroth283.lean` (+ report
`C:\Temp\opencode\sub284_smallroth283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub284_smallroth283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub387SmallRoth283`.

## Verbatim target (Sub385Capstone10, §6, lines 5532-5540)

`SmallRoth283` (the `hSmallRoth283` field of `KmInputs280`):
```
∀ {d0}, 0 ≤ d0 → ∀ {Ns : Fin 1 → ℕ} {A}, A ⊆ box261 Ns →
  2^{-d0} ≤ density261 A (box261 Ns) → Ns 0 < N0_279 →
  Absorb282 C0total278 d0 Ns A ∨ ManyPropsKM282 C0total278 d0 Ns A ∨
  ∃ c', StepProps270 (Sub385 local, 278 constants) d0 ⟨1, Ns, A⟩ c'
```
Note (answering the assignment's query): the terminal predicate of
the verbatim field is the **KM form** `ManyPropsKM282 C0total278 d0`
(coefficient `2^{-C0total278·(d0+2)^12}`), *not* the `κ = 2^{-62}`
form (`ManyProps279` in Sub385, consumed by `final_arith279` with a
rank factor).  There is therefore **no** absorb/terminal mismatch:
`Absorb282` is the first disjunct verbatim, and it converts to the
second disjunct by diagonal triples (`manyKM284_of_absorb284` below,
Sub378 `manyKM282_of_absorb282` + `card_le_midCount282`).  The field
also has **no** `μ ≤ 1/2` and **no** `2 < μ|A|` hypotheses — those
two absences are where the verbatim discharge breaks (below).

## Inputs (exactly (i), (ii), (iii), at the Sub385 278 constants)

* (i) `PackagingInput281Amended284`: the conclusion of Sub380
  `amended281` at the 278 constants, with the Sanders/Chang
  hypotheses as antecedents (copy in §1).  In fact dischargeable
  unconditionally (`packagingInput281Amended284_of_sub380`, using
  `1000 ≤ C10_278`), but taken here as a hypothesis as instructed
  and used genuinely in the large-prime dom-high branch (§4).
  Content: `Packaging282` (card/box/**density**, *no* midCount
  clause) ∧ `Bsize281`, for Sanders pieces only
  (`DissociatedSet D'`, every `γ ∈ D'` `1/4`-large,
  `ρ' = 1/(4(|D'|+1))`).
* (ii) `DomInput281Amended284`: Sub377 `DomInput281Amended282`
  verbatim type at the 278 constants (`ManyPropsWeak (1/4)` ∨
  `StepProps275` successor in the dom setup).  Also dischargeable
  unconditionally modulo signs (`domInput281Amended284_of_sub377`);
  used in the large-prime dom-low branch.
* (iii) `RothInput271284`: Sub329 `RothInput271` verbatim type at
  the 278 constants (`μ ≤ 1/2`, `2 < μ|A|` ⇒ `ManyPropsWeak (1/4)` ∨
  `StepProps269` successor).  **Not** discharged anywhere; this is
  the one genuinely remaining input, used in the small-`N` /
  Roth regime.

## Verdict (honest)

* **Amended field proved** (`hSmallRoth283_discharge284`):
  `SmallRoth284` = verbatim field with one extra disjunct
  `∃ c', StepProps275 …` (Sub351, 278 constants), modulo exactly
  (i)+(ii)+(iii) (in the `N < N0_279` regime only (iii) is
  consumed; (i),(ii) are consumed by the large-prime routing §4).
  Case split: absorb ⇒ first disjunct (verbatim); `μ|A| ≤ 2` ⇒
  KM terminal (diagonal `ManyPropsWeak (1/4)`, weakened to the KM
  coefficient); `μ ≤ 1/2`, `μ|A| > 2` ⇒ (iii) gives `Many` (⇒ KM)
  or a `StepProps269` successor, converted to the field's local
  `StepProps270` (density `(1+1/1024)μ` in both Sub322/Sub385
  forms; conversion `step270284_of_step269284` via Sub376
  `step270361_of_step269281` + Sub385
  `stepProps270_local_of_361279`); `μ > 1/2` ⇒ `StepProps275`
  successor (unconditional modulo signs, Sub376
  `step275_successor281`).
* **Verbatim field in the Roth regime proved**
  (`smallRoth283_verbatim_of_mu_le_half284`): under the extra
  antecedent `μ ≤ 1/2` the verbatim three-disjunct conclusion
  follows modulo (iii) alone (same route, `μ > 1/2` branch
  excluded).
* **Precise failing clause of the verbatim field:** the
  `StepProps270` disjunct in the regime `μ > 1/2`, `¬Absorb282`,
  `Ns 0 < N0_279`.  None of (i),(ii),(iii) applies there:
  (ii),(iii) require `μ ≤ 1/2` by their verbatim statements; (i)
  requires a prime `p ∈ (2N, (5/2)N]`, which `prime_large281` /
  `hprime279` supply only for `N ≥ N0_279` — the exact opposite
  of the field's hypothesis — and even at a prime it yields only
  a NoMid successor in the Sanders (dom-high) case and nothing
  in the `¬dom` case (§4).  The unconditional successor in this
  regime is `StepProps275` (density `(1/4)μ`), which the verbatim
  field does not accept.  Hence verbatim `SmallRoth283` does
  **not** follow from (i)+(ii)+(iii) as formalized; the amended
  `StepProps275` disjunct is necessary.  (No counterexample to
  the verbatim statement itself is claimed: `ManyPropsKM282`
  might hold in this regime by arguments not in (i)-(iii); the
  claim is exactly that the stated inputs do not imply it by any
  formalized route, and the missing content is isolated above.)
* **Large-prime routing** (`large_prime_routing284`, assignment
  case (b)): for `N ≥ N0_279` (prime from Sub385 `hprime279`,
  i.e. Sub376 `prime_large281`), `μ ≤ 1/2`, `2 < μ|A|`:
  - `¬dom`: only `StepProps275` is available.  The off-spectrum
    piece (`sanders_step_offspec263`) has `D' ⊆ {γ : ‖μ̂γ‖ < 1/4}`,
    so the `hDspec` antecedent of (i) fails and
    `bsize282_sanders` (Chang at `1/4`) does not apply; (i)'s
    `Packaging282` also lacks the midCount clause genuine
    `StepProps270` needs.  Gain (`not_dom_gain281`) alone is a
    `dens127` inequality, not a successor.
  - `dom`, `specFourth ≥ 3589/512`: the dom piece is a Sanders
    piece (`dom_dens_gain283`/`dom_piece_sanders283`), so (i)
    applies verbatim and yields a `StepProps270NoMid282`
    successor (density `(1+1/1024)μ`, size, rank; **no**
    midCount).  A genuine `StepProps270` successor needs the
    further input `DomPackaging283` (Sub381: `Packaging281`
    incl. `midCount261 A' ≤ midCount261 A`, restricted to
    Sanders dom pieces) — this is **not** (i): `Packaging282`
    deliberately deletes the midCount clause (Sub380 §4:
    compression can raise `midCount261`), and no formalized
    implication (i) ⇒ `DomPackaging283` exists.  Corollary
    `dom_high_genuine284` records the genuine form modulo
    exactly that extra input.
  - `dom`, `specFourth < 3589/512`: the `(1+1/1024)μ` target is
    not reached by the dom dens127 bound uniformly over
    `p ≤ (5/2)N` (Sub377 `threshold_iff282`,
    `dom_gain_lt_needed_at_endpoint282`); (ii) gives
    `ManyPropsWeak (1/4)` (⇒ KM terminal) or `StepProps275`.
* **Consumption note:** `SmallRoth284`'s `StepProps275` disjunct
  is syntactically the third disjunct of Sub385 `step280_rank1`,
  so a patched `step280_rank1` consumes the amended field
  directly in its small-`N` case (`hs275 ↦ Or.inr (Or.inr hs275)`).
  `StepProps275` steps are consumed by the Sub378
  `Rank1State282`/`exists_seq282` iteration (`d_j = d0 + 2j`,
  `WeakSucc277` steps, diagonal termination
  `iter_terminal_diag282` ⇒ KM terminal at the initial config) —
  **not** by `seqCfg277`, which requires the genuine
  `(1+1/1024)` density increment of `StepProps270` at every step.
  The NoMid disjunct of §4 fits neither chain (it lacks
  midCount monotonicity) and is recorded as routing information
  only.  Corollary `step280_rank1_284` states the
  `step280_rank1`-shaped conclusion (KM ∨ Step270 ∨ Step275,
  all `N`) modulo (iii) alone.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub378Rank1Term
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub385Capstone10

namespace Erdos787Analytic.Sub387SmallRoth283

/-! ## §1. The three inputs, verbatim at the 278 constants -/

/-- `1000 ≤ C10_278` (record-scale bound needed by Sub380
`bsize282_sanders` / Sub381 `dom_conversion283_genuine`):
`C10_278 = 269 · K63_278` with `K63_278 ≥ 4`. -/
theorem C10_278_ge_1000 : (1000 : ℝ) ≤ C10_278 := by
  have hK : 4 ≤ K63_278 := by decide
  have hKR : (4 : ℝ) ≤ (K63_278 : ℝ) := by exact_mod_cast hK
  unfold C10_278
  linarith

/-- **Input (i): `PackagingInput281Amended284`** — Sub380
`amended281` conclusion at the 278 constants, statement copied
from Sub380Packaging.lean:423-438 with its Sanders/Chang
hypotheses as antecedents: for every rank-1 config
(`2^{-d0} ≤ μ`), every prime `p ∈ (2N, (5/2)N]`, every
**dissociated** `D'` in the `1/4`-large spectrum of
`S = A.image (castP276 p)` at radius
`ρ' = 1/(4(|D'|+1))`, and every centre `x`: `Packaging282`
(cardinality, box size, density `= dens127`; **no** midCount
clause) ∧ `Bsize281` at the 278 constants. -/
def PackagingInput281Amended284 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ {D' : Finset (AddChar (ZMod p) ℂ)}, DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        ∀ {ρ' : ℝ}, ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        ∀ (x : ZMod p),
          Packaging282 (A := A) D' ρ' x ∧
            Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- Input (i) is in fact a theorem (Sub380 `amended281` at the
278 constants, using `C10_278_ge_1000`); it is nevertheless kept
as a named hypothesis in the discharge theorems below, per the
assignment, and consumed genuinely in `large_prime_routing284`. -/
theorem packagingInput281Amended284_of_sub380 :
    PackagingInput281Amended284 := by
  intro d0 hd0 Ns A hsub hdens p _inst hpgt hp25 D' hDdis hDspec ρ' hρeq x
  exact amended281 C10_278_ge_1000 Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq x

/-- **Input (ii): `DomInput281Amended284`** — Sub377
`DomInput281Amended282` statement verbatim (Sub377DomInput.lean:
297-309), at the Sub385 278 constants: in the dom setup
(`μ ≤ 1/2`, `2 < μ|A|`, `p > 2N`, domination at
`compFourth < (1/2)·specFourth`), `ManyPropsWeak (1/4)` or a
`StepProps275` successor. -/
abbrev DomInput281Amended284 : Prop :=
  DomInput281Amended282 (K63 := K63_278) (Csize := Csize278)
    (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)

/-- Input (ii) is in fact a theorem modulo record signs
(Sub377 `DomInput281_amended281_uncond282`); kept as a named
hypothesis per the assignment, consumed in the dom-low branch
of `large_prime_routing284`. -/
theorem domInput281Amended284_of_sub377 : DomInput281Amended284 :=
  DomInput281_amended281_uncond282 C10_278_nonneg Cd2_278_nonneg
    Cr_278_nonneg

/-- **Input (iii): `RothInput271284`** — Sub329 `RothInput271`
statement verbatim (Sub329Rank1Fix.lean:230-238), at the Sub385
278 constants: for `μ ≤ 1/2` and `2 < μ|A|`,
`ManyPropsWeak (1/4)` or a `StepProps269` successor (Sub322
form, density `(1+1/1024)μ`).  This input is **not** discharged
here or (to our knowledge) in-tree; it is the genuine remaining
Roth content in the small-`N`/Roth regime. -/
abbrev RothInput271284 : Prop :=
  RothInput271 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
    (Cd2 := Cd2_278) (Cr := Cr_278)

/-! ## §2. Amended field and terminal conversions -/

/-- **Amended field `SmallRoth284`**: Sub385 `SmallRoth283`
verbatim (same `d0`-quantification, same `Ns 0 < N0_279`
antecedent, same first three disjuncts at
`C = C0total278`, `ℓ = d0`) plus the fourth disjunct
`∃ c', StepProps275 …` (Sub351 at the 278 constants) — the
disjunct that absorbs the `μ > 1/2` regime (and, in the
large-prime routing, the `¬dom` and dom-low regimes), where no
`(1+1/1024)`-density successor is supplied by (i)-(iii). -/
def SmallRoth284 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Ns 0 < N0_279 →
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c')

/-- Absorb ⇒ KM terminal at the field's constants (Sub378
`manyKM282_of_absorb282` with diagonal triples
`card_le_midCount282`; the `iter_terminal_diag282` diagonal
case): `|A| ≥ μ|A|²·2^{-C0total278·(d0+2)^12}` is exactly
`μ|A| ≤ 2^{C0total278·(d0+2)^12}`. -/
theorem manyKM284_of_absorb284 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hAbs : Absorb282 C0total278 d0 Ns A) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM282_of_absorb282 hAbs (card_le_midCount282 A)

/-- `¬Absorb` lower-bounds `N` by the absorb threshold
`T = 2^{C0total278·(d0+2)^12}` (Sub382
`two_rpow_lt_N_of_not_absorb283` at `ℓ = d0`, via
`μ|A| ≤ Ns 0`): the field's absorb case split is exactly the
comparison of `μ|A|` with `T`, not with `Ns 0` itself. -/
theorem two_rpow_lt_N_of_not_absorb284 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hna : ¬ Absorb282 C0total278 d0 Ns A) :
    (2 : ℝ) ^ (C0total278 * (d0 + 2) ^ 12) < (Ns 0 : ℝ) :=
  Erdos787Analytic.Sub382SmallRoth.two_rpow_lt_N_of_not_absorb283
    hsub hna

/-- `ManyPropsWeak (1/4)` ⇒ KM terminal at the field's
constants (Sub385 `manyKM280_of_manyWeak280`: coefficient
`2^{-C0total278·(d0+2)^12} ≤ 1/4`). -/
theorem manyKM284_of_many14 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hm : ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM280_of_manyWeak280 hd0
    (two_rpow_neg_C0total280_le_quarter280 hd0) hm

/-- Diagonal regime `μ|A| ≤ 2` ⇒ KM terminal (Sub329
`many14_of_small271` then coefficient weakening). -/
theorem manyKM284_of_smallDiag {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (h : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM284_of_many14 hd0 (many14_of_small271 h)

/-- **Conversion `StepProps269 ⇒ StepProps270` (local)**: the
Sub329 `RothInput271` successor is a Sub322 `StepProps269`
(density `(1+1/1024)μ`, `loss269`); Sub376
`step270361_of_step269281` identifies it with the Sub361
`StepProps270` (identical fields modulo
`loss361_eq_loss269281`), and Sub385
`stepProps270_local_of_361279` with the field's local
`StepProps270` (identical loss formula).  Both Sub322
`StepProps269` (line 79-86) and Sub385 `StepProps270`
(lines 285-292) have density clause `(1 + 1/1024) * density265`. -/
theorem step270284_of_step269284 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') :
    StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  stepProps270_local_of_361279 (step270361_of_step269281 h)

/-- Unconditional `StepProps275` successor at the 278 constants
(Sub376 `step275_successor281` = Sub351
`exists_step275_of_config275`, modulo record signs): the
successor recorded by the amended disjunct. -/
theorem step275succ284 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  step275_successor281 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens

/-! ## §3. Main discharge (amended field) and verbatim restriction -/

/-- **`hSmallRoth283_discharge284` (amended field form).**
The Sub385 `hSmallRoth283` field, amended by the
`StepProps275` disjunct (`SmallRoth284` above), modulo exactly
(i) `PackagingInput281Amended284`, (ii) `DomInput281Amended284`,
(iii) `RothInput271284` at the 278 constants.  In the field
regime `Ns 0 < N0_279` only (iii) is consumed (the prime route
of (i)/(ii) needs `Ns 0 ≥ N0_279`); (i) and (ii) are consumed
by `large_prime_routing284` below.  Cases (assignment (a),(c)
merged): absorb ⇒ verbatim first disjunct; diagonal
`μ|A| ≤ 2` ⇒ KM terminal; `μ ≤ 1/2` non-diagonal ⇒ (iii):
Many (⇒ KM) or `StepProps269` successor (⇒ local
`StepProps270`); `μ > 1/2` ⇒ `StepProps275` successor — the
branch the verbatim field cannot accept (see header). -/
theorem hSmallRoth283_discharge284
    (_hPack284 : PackagingInput281Amended284)
    (_hDom284 : DomInput281Amended284)
    (hRoth284 : RothInput271284) :
    SmallRoth284 := by
  intro d0 hd0 Ns A hsub hdens _hNlt
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM284_of_smallDiag hd0 hdiag))
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · rcases hRoth284 hd0 hsub hdens hμle (not_le.mp hdiag) with
          hm | ⟨c', hc'⟩
        · exact Or.inr (Or.inl (manyKM284_of_many14 hd0 hm))
        · exact Or.inr (Or.inr (Or.inl ⟨c', step270284_of_step269284 hc'⟩))
      · exact Or.inr (Or.inr (Or.inr (step275succ284 hd0 hsub hdens)))

/-- **Verbatim `SmallRoth283` in the Roth regime.**  With the
extra antecedent `μ ≤ 1/2` (absent from the verbatim field),
the verbatim three-disjunct conclusion (Sub385
`SmallRoth283` body) follows modulo (iii) alone — in fact
modulo (i)+(ii)+(iii) as stated, (i)/(ii) unused.  This
isolates the verbatim failure to the single omitted branch
`μ > 1/2` (header). -/
theorem smallRoth283_verbatim_of_mu_le_half284
    (_hPack284 : PackagingInput281Amended284)
    (_hDom284 : DomInput281Amended284)
    (hRoth284 : RothInput271284) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      Ns 0 < N0_279 →
      Absorb282 C0total278 d0 Ns A ∨
      ManyPropsKM282 C0total278 d0 Ns A ∨
      ∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
        (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
        d0 ⟨1, Ns, A⟩ c' := by
  intro d0 hd0 Ns A hsub hdens hμle _hNlt
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM284_of_smallDiag hd0 hdiag))
    · rcases hRoth284 hd0 hsub hdens hμle (not_le.mp hdiag) with
        hm | ⟨c', hc'⟩
      · exact Or.inr (Or.inl (manyKM284_of_many14 hd0 hm))
      · exact Or.inr (Or.inr ⟨c', step270284_of_step269284 hc'⟩)

/-- **`step280_rank1`-shaped conclusion, all `N`** (consumption
form): `ManyPropsKM282 C0total278 d0` ∨ local `StepProps270`
successor ∨ `StepProps275` successor — syntactically the RHS
of Sub385 `step280_rank1` — modulo (iii) alone (absorb ⇒ KM by
diagonal; diagonal ⇒ KM; `μ ≤ 1/2` non-diagonal ⇒ (iii);
`μ > 1/2` ⇒ `StepProps275`).  A patched `step280_rank1` can
consume `SmallRoth284` in place of `SmallRoth283` by mapping
the new fourth disjunct to this third disjunct; the
`StepProps275` branch then feeds the Sub378
`Rank1State282` iteration, not `seqCfg277`. -/
theorem step280_rank1_284
    (hRoth284 : RothInput271284) {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl (manyKM284_of_absorb284 hAbs)
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (manyKM284_of_smallDiag hd0 hdiag)
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · rcases hRoth284 hd0 hsub hdens hμle (not_le.mp hdiag) with
          hm | ⟨c', hc'⟩
        · exact Or.inl (manyKM284_of_many14 hd0 hm)
        · exact Or.inr (Or.inl ⟨c', step270284_of_step269284 hc'⟩)
      · exact Or.inr (Or.inr (step275succ284 hd0 hsub hdens))

/-! ## §4. Large-prime routing (assignment case (b)) -/

/-- **Large-prime routing, `Ns 0 ≥ N0_279`** (prime
`p ∈ (2N, (5/2)N]` from Sub385 `hprime279` = Sub376
`prime_large281`): in the Roth setup (`μ ≤ 1/2`, `2 < μ|A|`),
modulo (i) and (ii):
* `¬dom` ⇒ `StepProps275` successor (the genuine
  `(1+1/1024)` successor is **not** obtained: (i) is
  inapplicable to the off-spectrum piece, whose coefficients
  are `< 1/4`, so `Bsize281` is unsupplied, and `Packaging282`
  lacks midCount — see header);
* `dom` + `specFourth ≥ 3589/512` ⇒ `StepProps270NoMid282`
  successor via (i) applied to the Sanders dom piece
  (`dom_dens_gain283`: dissociated, `1/4`-large spectrum,
  `ρ' = 1/(4(|D'|+1))`, `(1+1/1024)μ ≤ dens127`) +
  Sub380 `step270NoMid_of_packaging282` — every genuine
  `StepProps270` field except midpoint monotonicity;
* `dom` + `specFourth < 3589/512` ⇒ KM terminal (via (ii)'s
  `ManyPropsWeak (1/4)`) or `StepProps275` successor (via (ii)). -/
theorem large_prime_routing284
    (hPack284 : PackagingInput281Amended284)
    (hDom284 : DomInput281Amended284)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0_279 ≤ Ns 0) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270NoMid282 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hlarge
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · by_cases hspec : (3589 / 512 : ℝ)
        ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
    · obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
        dom_dens_gain283 hsub hdens hpgt hp25 hspec
      obtain ⟨hpack282, hBsize⟩ :=
        hPack284 hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq x
      exact Or.inr (Or.inl (step270NoMid_of_packaging282
        hd0 hsub hdens hg hpack282 hBsize))
    · rcases hDom284 hd0 hsub hdens hμle hndiag hpgt hdom with
        hm | hs275
      · exact Or.inl (manyKM284_of_many14 hd0 hm)
      · exact Or.inr (Or.inr hs275)
  · exact Or.inr (Or.inr (step275succ284 hd0 hsub hdens))

/-- **Dom-high genuine successor, modulo the extra input
`DomPackaging283`** (Sub381 §4: genuine `Packaging281`
including `midCount261 A' ≤ midCount261 A`, restricted to
Sanders dom pieces).  This input is **not** (i):
`PackagingInput281Amended284` supplies `Packaging282`
(no midCount clause) + `Bsize281` for Sanders pieces, which
yields exactly the NoMid successor of `large_prime_routing284`;
the midCount clause is the sole missing field
(`step270361_iff_noMid_and_mid283`).  Via Sub381
`dom_conversion283_genuine` (needs `1000 ≤ C10_278`,
`C10_278_ge_1000` above) + Sub385 local conversion. -/
theorem dom_high_genuine284
    (hDomPack283 : DomPackaging283)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨c', hc'⟩ :=
    dom_conversion283_genuine C10_278_ge_1000 Cd2_278_nonneg
      Cr_278_nonneg hDomPack283 hd0 hsub hdens hpgt hp25 hspec
  exact ⟨c', stepProps270_local_of_361279 hc'⟩

end Erdos787Analytic.Sub387SmallRoth283

#print axioms Erdos787Analytic.Sub387SmallRoth283.C10_278_ge_1000
#print axioms Erdos787Analytic.Sub387SmallRoth283.packagingInput281Amended284_of_sub380
#print axioms Erdos787Analytic.Sub387SmallRoth283.domInput281Amended284_of_sub377
#print axioms Erdos787Analytic.Sub387SmallRoth283.manyKM284_of_absorb284
#print axioms Erdos787Analytic.Sub387SmallRoth283.two_rpow_lt_N_of_not_absorb284
#print axioms Erdos787Analytic.Sub387SmallRoth283.manyKM284_of_many14
#print axioms Erdos787Analytic.Sub387SmallRoth283.manyKM284_of_smallDiag
#print axioms Erdos787Analytic.Sub387SmallRoth283.step270284_of_step269284
#print axioms Erdos787Analytic.Sub387SmallRoth283.step275succ284
#print axioms Erdos787Analytic.Sub387SmallRoth283.hSmallRoth283_discharge284
#print axioms Erdos787Analytic.Sub387SmallRoth283.smallRoth283_verbatim_of_mu_le_half284
#print axioms Erdos787Analytic.Sub387SmallRoth283.step280_rank1_284
#print axioms Erdos787Analytic.Sub387SmallRoth283.large_prime_routing284
#print axioms Erdos787Analytic.Sub387SmallRoth283.dom_high_genuine284
