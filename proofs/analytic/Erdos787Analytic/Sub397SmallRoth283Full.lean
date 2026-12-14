import Erdos787Analytic.Sub395Capstone12
import Erdos787Analytic.Sub391DomPackaging
import Erdos787Analytic.Sub382SmallRoth
import Erdos787Analytic.Sub378Rank1Term
import Erdos787Analytic.Sub376RothDichotomy

/-!
# Sub286: discharge of the Sub395 `hSmallRoth283` field (amended form)

Scratch only: `C:\Temp\opencode\sub286_smallroth283.lean` (+ report
`C:\Temp\opencode\sub286_smallroth283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub286_smallroth283.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.
Namespace `Erdos787Analytic.Sub397SmallRoth283Full`.

Sibling check at start: `C:\Temp\opencode\sub285_dompack.lean`
(task 1 deliverable) **present**; it is merged in-tree as
`Sub391DomPackaging` (`Packaging285` growth form +
`domPackaging283_discharge285` + `StepProps285` +
`dom_conversion285`). The Packaging286-amended statement below is
copied from that sibling (growth clause
`midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A`), strengthened
to all Bohr pieces with the `Bsize281` conjunct (see (F3)).

## Verbatim target (Sub395Capstone12 §6, lines 5552-5560)

`SmallRoth283` (the `hSmallRoth283` field of `KmInputs280`, deleted
in `KmInputs282` in favour of the §7 amended discharge):

```
∀ {d0}, 0 ≤ d0 → ∀ {Ns A}, A ⊆ box261 Ns →
  2^{-d0} ≤ density261 A (box261 Ns) → Ns 0 < N0_279 →
  Absorb282 C0total278 d0 Ns A ∨ ManyPropsKM282 C0total278 d0 Ns A ∨
  ∃ c', StepProps270 (Sub395-local, 278 constants) d0 ⟨1, Ns, A⟩ c'
```

Consumption (`step280_rank1`, Sub395 lines 5756-5760): applied
exactly in the `Ns 0 < N0_279` branch, at **every** `μ` (the
`μ ≤ 1/2` split is nested inside the `N ≥ N0_279` branch), output
absorbed into `KM ∨ Step270 ∨ Step275`. Terminal predicate is the
KM form `ManyPropsKM282 C0total278 d0` (coefficient
`2^{-C0total278·(d0+2)^12}`), confirmed against Sub378
`manyKM282_of_absorb282` + `card_le_midCount282`.

## What is proved (honest verdict)

* **Amended field proved** (`hSmallRoth283_discharge286`):
  `SmallRoth286` = verbatim antecedents (incl. `Ns 0 < N0_279`)
  with conclusion `Absorb282 ∨ ManyPropsKM282 ∨ (∃ L c',
  StepProps285 L) ∨ (∃ c', StepProps275)`, modulo exactly
  (i) `Packaging286Amended` (strong growth packaging, §1),
  (ii) `RothInput271285` (Sub329 verbatim at the 278 constants,
  Sub395 §7 abbrev), (iii) `PrimeSupply286` (prime
  `p ∈ (2N,(5/2)N]` for `N ≥ N0_279`; a theorem, §1 via Sub395
  `hprime279` = Sub376 `prime_large281`). Proof goes through the
  all-`N` step form `step280_rank1_286` (§5 trichotomy), so
  (i)/(iii) are consumed in the large-`N` prime branch and are
  vacuous under the field's small-`N` antecedent; (ii) is consumed
  in the small-`N` informative branch. `DomInput281Amended285`
  (Sub377) is integrated as a theorem
  (`domInput281Amended285_of_sub377`), not a hypothesis.
* **Cases** (`step280_rank1_286`, the assignment trichotomy):
  (a) absorb ⇒ KM terminal (Sub378 diagonal,
  `manyKM285_of_absorb285`); diagonal `μ|A| ≤ 2` ⇒ KM
  (`manyKM285_of_smallDiag`). (b) `N ≥ N0_279` (prime route needs
  only `N ≥ N0_279`, **not** `N ≥ T := max(N0,2^{C(d0+2)^12})`):
  prime `p ∈ (2N,(5/2)N]`; `¬dom` ⇒ `StepProps285` at
  `L = lossMid285 p` via `not_dom_gain281` (Sub376: the
  `dens127 ≥ (1+1/1024)μ` inequality, internalising the
  `3α ≥ (6/5)μ` estimate at `p ≤ (5/2)N`, Sub364
  `needed_le_three_mul_alpha_of_p_le_five_half278`) +
  `Packaging286Amended` + Sub391 `step285_of_packaging285`;
  `dom` + `specFourth ≥ 3589/512` ⇒ same via Sub381
  `dom_dens_gain283` + (i); `dom` + low spectrum ⇒ KM or
  `StepProps275` (Sub377 amended dom input). (c) `N < N0_279`:
  `μ ≤ 1/2` nondiagonal ⇒ Roth input (KM or genuine
  `StepProps270` ⇒ `StepProps285` at `L = 0`); `μ > 1/2` ⇒
  unconditional `StepProps275`. Threshold lemma (§3):
  `¬Absorb282 ⇒ 2^{C0total278·(d0+2)^12} < Ns 0` (Sub382
  `two_rpow_lt_N_of_not_absorb283`); the mid-range
  `N < N0_279 ∧ ¬absorb` is the Roth regime (no comparison
  between the abstract PNT threshold `N0_279` and
  `2^{C(d0+2)^12}` is available or needed). No separate
  `N < 5` argument: the Roth route is prime-free.
* **Verbatim field in the Roth regime**
  (`smallRoth283_verbatim286_of_mu_le_half`): with the extra
  antecedent `μ ≤ 1/2` the verbatim three-disjunct conclusion
  (with genuine `StepProps270`) follows modulo `RothInput271285`
  alone (Roth route at every `N`; (i)/(iii) unused). This is the
  Sub394 `smallRoth283_verbatim_of_mu_le_half285` argument
  restated in the Sub395 lineage.
* **Consumption**: `step280_rank1_286` has exactly the
  `step280_rank1` output shape (with the growth successor in
  place of genuine `StepProps270`); the `StepProps275` disjunct
  feeds the Sub378 `Rank1State282` iteration (`seq286_exists`,
  §6: `exists_seq282`, `d_j = d0 + 2j`, `WeakSucc277` steps —
  hence the amended field is accepted by the `seqCfg`-style
  iteration, Sub378 `iter_terminal_diag282` endpoint transfer
  cited in the report); the growth disjunct telescopes by
  Sub391 `seq_midCount_le_pow285` (cited in the report).
* **Precise failing clauses of the verbatim field** (from the
  stated inputs (i)-(iii)):
  (F1) `μ > 1/2 ∧ ¬Absorb282 ∧ ¬diag`: the verbatim field demands
  KM-terminal or genuine `StepProps270`. Every informative
  producer has a `μ ≤ 1/2` antecedent (`RothInput271`,
  `DomInput281Amended282`); the dom conversion needs
  `dom ∧ specFourth ≥ 3589/512` at a prime `p ∈ (2N,(5/2)N]`,
  unavailable at `N < N0_279` (no prime supply) and false in the
  `¬dom`/low-spectrum large cases. The only unconditional
  producer is `step275succ285` (`StepProps275` at the `(1/4)μ`
  scale), which the verbatim field does not accept. Note
  `step280_rank1`'s `μ > 1/2` handling (`StepProps275`) is nested
  in its large-`N` branch only, so the verbatim field's small-`N`
  application is exactly where (F1) bites.
  (F2) genuine vs growth: under (i) the dom-high and `¬dom`
  producers yield `StepProps285` at `L = lossMid285 p`, not the
  genuine sharp-`midCount` `StepProps270`. The genuine upgrade
  is precisely the sharp `DomPackaging285` field
  (`KmInputs282.hPackaging285`), whose Sub380 compression
  construction is refuted for the sharp clause
  (Sub391 `compression_sharp_false285`); the sibling task proves
  the growth form for Sanders pieces unconditionally
  (`packaging286_sanders285` below). At `L = 0`,
  `StepProps285` recovers genuine `StepProps270`
  (`step270_of_step285_zero285`), and the Roth branch lands at
  `L = 0` (`step285_of_genuine270_286`).
  (F3) `¬dom` size: the off-spectrum gain piece does not satisfy
  the `1/4`-large-spectrum antecedent of `bsize282_sanders`
  (Sub380 §3; Sub376 `sanders_bound_not_Blarge281`), so
  `Bsize281` for that piece is not a theorem from the in-tree
  inputs. The strong form of (i) (`Packaging286Amended`: growth
  packaging **and** `Bsize281` for every Bohr piece) isolates
  exactly this content; its Sanders subcase is a theorem (§1).
  With the Sanders-only reading of (i), the `¬dom` branch
  degrades to `StepProps275` (as in Sub394/Sub395 §7).
-/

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
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub391DomPackaging
open Erdos787Analytic.Sub395Capstone12

namespace Erdos787Analytic.Sub397SmallRoth283Full

/-! ## §1. The three inputs (i) packaging, (ii) Roth, (iii) prime -/

/-- **Input (i) `Packaging286Amended`**: the sibling
`sub285_dompack.lean` growth-form packaging (Sub391 `Packaging285`:
Sub376 `Packaging281` with the sharp clause replaced by
`midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A`), for **every**
Bohr piece at a prime `p ∈ (2N, (5/2)N]`, conjoined with
`Bsize281`. The ∀-piece quantification is the strong form: the
Sanders-dom subcase is a theorem (`packaging286_sanders285`
below: Sub391 `domPackaging283_discharge285` + Sub380
`bsize282_sanders`); the off-spectrum `Bsize281` conjunct is the
isolated content needed by the `¬dom` branch (F3). -/
def Packaging286Amended : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        Packaging285 (A := A) D' ρ' x ∧
          Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- **Sanders subcase of (i) is a theorem**: at a dissociated
`1/4`-large-spectrum piece, growth packaging (sibling
`domPackaging283_discharge285`) and `Bsize281`
(`bsize282_sanders`, using `C10_278_ge_1000_285`). -/
theorem packaging286_sanders285 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    (hρeq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Packaging285 (A := A) D' ρ' x ∧
      Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') :=
  ⟨domPackaging283_discharge285 hd0 hsub hdens hpgt hp25 D' ρ' x
      hDdis hDspec hρeq,
    bsize282_sanders (Csize := Csize278) C10_278_ge_1000_285
      Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens hpgt hp25 hDdis
      hDspec hρeq⟩

/-- **Input (iii) `PrimeSupply286`**: a prime
`p ∈ (2N, (5/2)N]` for every `N ≥ N0_279` (the `p ≤ 3N` and
`B279` conjuncts of Sub376 `prime_large281` dropped; `(5/2)N`
implies the `(2N, 4N]` window of the Sub345 cast form). -/
def PrimeSupply286 : Prop :=
  ∀ N : ℕ, N0_279 ≤ N →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ (p : ℝ) ≤ 5 * (N : ℝ) / 2

/-- Input (iii) is a theorem (Sub395 `hprime279` = Sub376
`prime_large281`, PNT `ε = 1/4`, nonconstructive `N0_279`). -/
theorem primeSupply286_proved : PrimeSupply286 := by
  intro N hN
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 N hN
  exact ⟨p, hpprime, hpgt, hp25⟩

/-- **Input (ii) `RothInput271286`**: Sub329 `RothInput271`
verbatim at the 278 constants (Sub395 §7 `RothInput271285`
abbrev): `μ ≤ 1/2`, `2 < μ|A|` ⇒ `ManyPropsWeak (1/4)` or a
`StepProps269` successor. Genuine remaining Roth content. -/
abbrev RothInput271286 : Prop :=
  RothInput271285

/-! ## §2. Conversions: genuine `StepProps270` ⇒ growth form at `L = 0` -/

/-- **Genuine ⇒ growth at loss `0`**: a Sub395-local genuine
`StepProps270` successor (278 constants) satisfies Sub391
`StepProps285` at `L = 0` (the four NoMid fields verbatim — the
`loss270` formulas agree after unfolding, as in Sub395
`stepProps270_local_of_361279` — and `midCount' ≤ midCount` is
`midCount' ≤ 2^0 · midCount`). -/
theorem step285_of_genuine270_286 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') :
    StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) 0
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have hloss : loss270 Csize278 C10_278 Cd2_278 Cr_278 d0 1
        = Erdos787Analytic.Sub361Capstone6.loss270 Csize278
          C10_278 Cd2_278 Cr_278 d0 1 := by
      simp only [loss270, Erdos787Analytic.Sub361Capstone6.loss270]
    rw [← hloss]
    exact h4
  · simpa using h5

/-! ## §3. Threshold arithmetic -/

/-- **Non-absorbance lower-bounds `N`** (Sub382
`two_rpow_lt_N_of_not_absorb283` at `C = C0total278`, `ℓ = d0`):
`¬Absorb282 C0total278 d0 Ns A ⇒ 2^{C0total278·(d0+2)^12} < Ns 0`.
In particular the trichotomy threshold
`T = max(N0_279, 2^{C0total278·(d0+2)^12})` satisfies: `N ≥ T`
implies the prime case `N ≥ N0_279` (by `le_max_left`), but the
prime route needs only `N ≥ N0_279`; the remaining regime
`N < N0_279 ∧ ¬absorb` (where `2^{C(d0+2)^12} < N < N0_279` is
possible, the PNT threshold being abstract) is the Roth regime
of §5(c). -/
theorem two_rpow_lt_of_not_absorb286 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hna : ¬ Absorb282 C0total278 d0 Ns A) :
    (2 : ℝ) ^ (C0total278 * (d0 + 2) ^ 12) < (Ns 0 : ℝ) :=
  Erdos787Analytic.Sub382SmallRoth.two_rpow_lt_N_of_not_absorb283
    hsub hna

/-! ## §4. Amended field `SmallRoth286` -/

/-- **Amended field `SmallRoth286`**: the Sub395 `SmallRoth283`
field (§6 verbatim antecedents, incl. `Ns 0 < N0_279`) with
(iii) the genuine `StepProps270` successor replaced by the
growth successor `∃ (L : ℝ) (c'), StepProps285 L …` (Sub391:
the four NoMid fields + `midCount' ≤ 2^L · midCount`; `L = 0`
recovers genuine, §2) and (iv) a fourth disjunct
`∃ c', StepProps275 …` absorbing the `μ > 1/2` regime (F1).
At `C = C0total278`, `ℓ = d0`. -/
def SmallRoth286 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Ns 0 < N0_279 →
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), StepProps285 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c')

/-! ## §5. Large-prime routing and the step form (trichotomy) -/

/-- **Large-prime routing** (`N ≥ N0_279`, Roth setup), modulo
(i) `Packaging286Amended` and (iii) `PrimeSupply286`
(`DomInput281Amended285` is a theorem, Sub377):
`¬dom` ⇒ `StepProps285` at `L = lossMid285 p` (gain
`not_dom_gain281`: `dens127 ≥ (1+1/1024)μ` from the off-spectrum
`3α` bound at `p ≤ (5/2)N`, packaged by (i));
`dom` + `specFourth ≥ 3589/512` ⇒ `StepProps285` (Sub381
`dom_dens_gain283` gain, packaged by (i));
`dom` + low spectrum ⇒ KM terminal or `StepProps275`
(Sub377 amended dom input). -/
theorem largePrimeRouting286
    (hPack286 : Packaging286Amended)
    (hPrime286 : PrimeSupply286)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0_279 ≤ Ns 0) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), StepProps285 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨p, hpprime, hpgt, hp25⟩ := hPrime286 (Ns 0) hlarge
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · by_cases hspec : (3589 / 512 : ℝ)
        ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
    · obtain ⟨D', ρ', x, -, -, -, hg, -⟩ :=
        dom_dens_gain283 hsub hdens hpgt hp25 hspec
      obtain ⟨hpack285, hBsize⟩ :=
        hPack286 hd0 hsub hdens hpgt hp25 D' ρ' x
      exact Or.inr (Or.inl ⟨lossMid285 p,
        step285_of_packaging285 hd0 hsub hdens hg hpack285 hBsize⟩)
    · rcases domInput281Amended285_of_sub377 hd0 hsub hdens hμle
        hndiag hpgt hdom with hm | hs275
      · exact Or.inl (manyKM285_of_many14 hd0 hm)
      · exact Or.inr (Or.inr hs275)
  · obtain ⟨D', ρ', x, hg⟩ :=
      Erdos787Analytic.Sub376RothDichotomy.not_dom_gain281 hd0
        hsub hdens hpgt hp25 hdom
    obtain ⟨hpack285, hBsize⟩ :=
      hPack286 hd0 hsub hdens hpgt hp25 D' ρ' x
    exact Or.inr (Or.inl ⟨lossMid285 p,
      step285_of_packaging285 hd0 hsub hdens hg hpack285 hBsize⟩)

/-- **`step280_rank1_286` (step form, all `N`)**: KM terminal ∨
growth successor ∨ `StepProps275` successor at every rank-1
config, modulo exactly (i) `Packaging286Amended`, (ii)
`RothInput271286`, (iii) `PrimeSupply286`. This is the output
shape of Sub395 `step280_rank1` with the genuine successor
replaced by the growth successor; trichotomy: (a) absorb /
diagonal ⇒ KM; (b) `N ≥ N0_279` ⇒ large-prime routing (§5);
(c) `μ ≤ 1/2`, `N < N0_279` ⇒ Roth input; `μ > 1/2` ⇒
unconditional `StepProps275`. -/
theorem step280_rank1_286
    (hPack286 : Packaging286Amended)
    (hRoth286 : RothInput271286)
    (hPrime286 : PrimeSupply286)
    {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), StepProps285 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl (manyKM285_of_absorb285 hAbs)
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (manyKM285_of_smallDiag hd0 hdiag)
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · by_cases hlarge : N0_279 ≤ Ns 0
        · exact largePrimeRouting286 hPack286 hPrime286 hd0 hsub
            hdens hμle (not_le.mp hdiag) hlarge
        · rcases hRoth286 hd0 hsub hdens hμle (not_le.mp hdiag) with
            hm | ⟨c', hc'⟩
          · exact Or.inl (manyKM285_of_many14 hd0 hm)
          · exact Or.inr (Or.inl ⟨0, c',
              step285_of_genuine270_286
                (step270285_of_step269285 hc')⟩)
      · exact Or.inr (Or.inr (step275succ285 hd0 hsub hdens))

/-- **`hSmallRoth283_discharge286`**: the amended field
`SmallRoth286` modulo (i) `Packaging286Amended`, (ii)
`RothInput271286`, (iii) `PrimeSupply286`. Via the all-`N` step
form (§5); under the field's `Ns 0 < N0_279` antecedent the
prime branch (iii)/(i) is vacuous and the Roth branch (ii)
carries the informative case (§5(c)); the absorb disjunct is
not needed separately since absorb ⇒ KM
(`manyKM285_of_absorb285`) lands in the second disjunct.
This replaces the `KmInputs280.hSmallRoth283` field where the
informative (growth/`StepProps275`) branches are wanted. -/
theorem hSmallRoth283_discharge286
    (hPack286 : Packaging286Amended)
    (hRoth286 : RothInput271286)
    (hPrime286 : PrimeSupply286) :
    SmallRoth286 := by
  intro d0 hd0 Ns A hsub hdens _hNlt
  rcases step280_rank1_286 hPack286 hRoth286 hPrime286 hd0 hsub
      hdens with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **Verbatim `SmallRoth283` under `μ ≤ 1/2`** (extra
antecedent absent from the verbatim field; cf. (F1)): the
verbatim three-disjunct conclusion — `Absorb282 ∨
ManyPropsKM282 ∨ ∃ c', StepProps270` genuine — modulo
`RothInput271286` alone (Roth route at every `N`; (i)/(iii)
unused). Restatement of Sub394
`smallRoth283_verbatim_of_mu_le_half285` in the Sub395
lineage. -/
theorem smallRoth283_verbatim286_of_mu_le_half
    (hRoth286 : RothInput271286) :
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
    · exact Or.inr (Or.inl (manyKM285_of_smallDiag hd0 hdiag))
    · rcases hRoth286 hd0 hsub hdens hμle (not_le.mp hdiag) with
        hm | ⟨c', hc'⟩
      · exact Or.inr (Or.inl (manyKM285_of_many14 hd0 hm))
      · exact Or.inr (Or.inr
          ⟨c', step270285_of_step269285 hc'⟩)

/-! ## §6. Consumption: `StepProps275` chain (`seqCfg286` state form) -/

/-- **Step275 chain from the amended field**: the
`StepProps275` disjunct of `SmallRoth286`/`step280_rank1_286`
feeds the Sub378 `Rank1State282` iteration (`exists_seq282` at
the 278 constants): a state sequence with `seq 0` the initial
config, `d_j = d0 + 2j`, `WeakSucc277` steps and a
`StepProps275` successor fact at each step (endpoint/diagonal
transfer: Sub378 `iter_terminal_diag282`). -/
theorem seq286_exists {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, StepProps275 (K63 := K63_278) (Csize := Csize278)
        (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) (seq j).d
        ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns, (seq (j + 1)).A⟩ := by
  obtain ⟨seq, h0, hstep⟩ :=
    exists_seq282 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
      hd0 hsub hdens
  exact ⟨seq, h0, fun j => (hstep j).2.2.1⟩

end Erdos787Analytic.Sub397SmallRoth283Full

#print axioms Erdos787Analytic.Sub397SmallRoth283Full.hSmallRoth283_discharge286
#print axioms Erdos787Analytic.Sub397SmallRoth283Full.step280_rank1_286
#print axioms Erdos787Analytic.Sub397SmallRoth283Full.largePrimeRouting286
#print axioms Erdos787Analytic.Sub397SmallRoth283Full.smallRoth283_verbatim286_of_mu_le_half
#print axioms Erdos787Analytic.Sub397SmallRoth283Full.primeSupply286_proved
#print axioms Erdos787Analytic.Sub397SmallRoth283Full.packaging286_sanders285
