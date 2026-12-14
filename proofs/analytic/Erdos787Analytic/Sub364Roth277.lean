import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub357RothInput
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Sub278: audit / amended discharge of `hRothInput277`

Scratch only: `C:\Temp\opencode\sub278_roth277.lean` (+ report
`C:\Temp\opencode\sub278_roth277.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub278_roth277.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub364Roth277`.

## Verbatim field

`Sub361Capstone6.KmInputs277` (lines 453-454):

```lean
  hRothInput277 : RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10)
    (Cd2 := Cd2) (Cr := Cr)
```

`Sub329Rank1Fix.RothInput271` (lines 230-238):

```lean
def RothInput271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
```

Consumption (`Sub361Capstone6.step277`, μ ≤ 1/2 rank-1 branch,
lines 2862-2873): `h.hRothInput277` feeds
`hRank1Needed271_of_roth271`; the resulting `StepProps269`
successor is used, by definitional equality, as a `StepProps270`
successor.  Both step predicates have the density clause
`(1 + 1/1024) * density265 c ≤ density265 c'`
(`Sub322KmRecord2.StepProps269`, lines 79-86;
`Sub361Capstone6.StepProps270`, lines 228-235).

The field therefore does **not** demand `dom ⇒ Many(1/4)`.
Sub357 refutes that implication (proved below, §4), but the
field's successor disjunct is not touched by that refutation;
indeed §5 proves a genuine `StepProps269` successor for the
Sub357 counterexample configuration itself (zero constants),
by shrinking its box.  Status of the verbatim field: **not
discharged and not refuted here**; §2 shows the Sub293 gain
routes (τ-step and off-spectrum step in `ZMod p`) cannot
supply it as stated, and §7 records the exact remaining
input (`Step269Input276`, Sub357).

## Corrections to the naive audit

* `box261 Ns = ∏ [1, Ns i]`, so `(box261 Ns).card = Ns 0` at
  rank 1 — not `Ns 0 + 1`.  Hence for `S = cast(A)` in
  `ZMod p`, `α = |A|/p = μ·N/p` with `N = Ns 0` (§3).
* A Sub293 gain `dens127 S B' x ≥ 3α` is a density inside the
  Bohr translate `x' + B'`.  Packaged into an integer box
  `tt` it becomes `dens127 · |B'| / |box261 tt|` (§2); it
  equals `dens127` only if `|box261 tt| = |B'|`.  Sub345's
  packaging (`packaging274`) has this property only for its
  special transfer slice `B' = univ ×ˢ {0}` in
  `ZMod p × ZMod 2` (where `|B'| = p = |box261 (fun _ => p)|`),
  not for a general Bohr set `B'` from `sanders_step_offspec263`
  / `sanders_step_tau263` in `ZMod p`.  Size retention and
  midpoint monotonicity for a general packaged translate are
  likewise not supplied by Sub293.
* Sharp arithmetic thresholds (§2, `μ > 0`, `α = μN/p`):
  τ-step: `2α < μ < (1+1/1024)μ` for every `p > 2N` — always
  insufficient.  Off-spectrum: `3α ≥ (1+1/1024)μ` iff
  `p ≤ (3072/1025)·N ≈ 2.997N`; in particular `p ≤ 3N` does
  **not** suffice (`p = 3N` gives `3α = μ`), while
  `p ≤ (5/2)N` does.  At the Bertrand range `p ≤ 4N` one only
  gets `3α ≥ (3/4)μ` and `2α ≥ (1/2)μ`, i.e. the
  `StepProps275` density scale `(1/4)μ`, not `StepProps270`.

## Prime supply (§6)

Mathlib's explicit Chebyshev bounds
(`theta_le_log4_mul_x`, `theta_ge`, `psi_ge`,
`pi_ge_of_four_le`, `pi_le_log4_mul_div`; no
Rosser--Schoenfeld constants in the vendored Mathlib) have
linear coefficients `log 2` (lower) vs `log 4` (upper), and
`3·log 2 − 2·log 4 = −log 2 < 0`: they cannot give a prime
in `(2N, 3N]`.  Sub337's quantitative Erdős argument gives
many primes in `(x/2, x]` (`x ≥ 16384`) but does not localize
to `(2x/3, x]`.  What is proved here: by Mathlib's PNT
small-gaps theorem (`Nat.eventually_exists_prime_mem_Ioc`
with `ε = 1/4`), there is a (nonconstructive) `N₀` such that
every `N ≥ N₀` has a prime in `(2N, (5/2)N] ⊆ (2N, 3N]`;
and every `1 ≤ N ≤ 50` has a prime in `(2N, 3N]` by
explicit witnesses.  The intermediate range `50 < N < N₀` is **not**
closed here (the PNT threshold is existential with no
explicit bound), so `∀ N ≥ 1, ∃ p ∈ (2N, 3N]` prime is not
proved in this scratch — and by the sharp threshold above,
`(2N, 3N]` would not suffice for the gain arithmetic anyway.

## Amended field (§7)

`RothInput278` is `RothInput271` with the successor amended
to `StepProps275` (density `(1/4)·μ`, Sub351).  It is proved
modulo the record sign hypotheses `0 ≤ C10, Cd2, Cr`
(`hRothInput278_discharge278`), via Sub351's unconditional
`exists_step275_of_config275`, in both the dom and ¬dom
cases.  This is **not** a drop-in replacement for
`hRothInput277`: `StepProps275` does not fit the
`StepProps270` chain in `Sub361Capstone6.seqCfg277`
(density `(1+1/1024)μ` per step), so adopting it requires
the chain/final-arithmeticalong the Sub351/Sub357 lines
(density shift `d0 + 2`, `kmExponent12_shift275`).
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
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub342Capstone2
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub361Capstone6

namespace Erdos787Analytic.Sub364Roth277

/-! ## §1. The verbatim field and its consumption -/

/-- The `hRothInput277` field of `KmInputs277` is definitionally
`RothInput271` at the record constants (projection). -/
theorem hRothInput277_projection278 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs277 K63 Cprog Csize C10 Cd2 Cr Css) :
    RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) :=
  h.hRothInput277

/-- Consumption in `step277`: the field gives `Rank1Needed271`
via `hRank1Needed271_of_roth271` (Sub329). -/
theorem roth277_consumption278 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs277 K63 Cprog Csize C10 Cd2 Cr Css) :
    Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) :=
  hRank1Needed271_of_roth271 h.hRothInput277

/-- Density clause of `StepProps270` (Sub361), verbatim:
`(1 + 1/1024) * density265 c ≤ density265 c'`. -/
theorem stepProps270_density278 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    (1 + 1 / 1024) * density265 c ≤ density265 c' :=
  h.2.1

/-- Density clause of `StepProps269` (Sub322), the successor
predicate inside `RothInput271`: the same `(1 + 1/1024)` factor. -/
theorem stepProps269_density278 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    (1 + 1 / 1024) * density265 c ≤ density265 c' :=
  h.2.1

/-- Density clause of the amended `StepProps275` (Sub351):
`(1/4) * density265 c ≤ density265 c'`. -/
theorem stepProps275_density278 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    (1 / 4 : ℝ) * density265 c ≤ density265 c' :=
  h.2.1

/-! ## §2. Gain arithmetic audit (sharp thresholds)

All lemmas are at the `ZMod p` scale of Sub357, where
`α = |S|/p = μ·N/p`, `μ = density261 A (box261 Ns)`,
`N = Ns 0` (§3).  They concern the `dens127` values produced
by Sub293; packaging into an integer box is §2.2. -/

/-- **τ-step always insufficient.**  For every `p > 2N`,
`2α = 2μN/p < μ < (1+1/1024)μ`.  The `sanders_dichotomy263`
success branch (`2α ≤ dens127`, τ = √α/2 step) can therefore
never supply the `StepProps270` density clause, for any
prime `p`, however chosen. -/
theorem two_mul_alpha_lt_needed278 {μ N p : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 2 * N < p) :
    2 * (μ * N / p) < (1 + 1 / 1024) * μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hfrac : N / p < 1 / 2 := by
    rw [div_lt_iff₀ hp0]
    linarith
  have hmul : μ * (N / p) < μ * (1 / 2) :=
    mul_lt_mul_of_pos_left hfrac hμ
  have heq : μ * N / p = μ * (N / p) := by ring
  rw [heq]
  linarith [hmul, hμ]

/-- **Off-spectrum step succeeds arithmetically at
`p ≤ (5/2)N`.**  Then `3α ≥ (6/5)μ ≥ (1+1/1024)μ`. -/
theorem needed_le_three_mul_alpha_of_p_le_five_half278 {μ N p : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p) (hple : p ≤ 5 * N / 2) :
    (1 + 1 / 1024) * μ ≤ 3 * (μ * N / p) := by
  have hfrac : (2 : ℝ) / 5 ≤ N / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hmul : μ * (2 / 5 : ℝ) ≤ μ * (N / p) :=
    mul_le_mul_of_nonneg_left hfrac hμ.le
  have heq : μ * N / p = μ * (N / p) := by ring
  rw [heq]
  linarith [hmul, hμ.le]

/-- **Sharpness:** if `p > (3072/1025)·N` then
`3α < (1+1/1024)μ`.  The threshold is exact:
`3N/p ≥ 1025/1024 ↔ p ≤ 3072N/1025`. -/
theorem three_mul_alpha_lt_needed_of_gt278 {μ N p : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 3072 / 1025 * N < p) :
    3 * (μ * N / p) < (1 + 1 / 1024) * μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hfrac : N / p < 1025 / 3072 := by
    rw [div_lt_iff₀ hp0]
    linarith
  have hmul : μ * (N / p) < μ * (1025 / 3072 : ℝ) :=
    mul_lt_mul_of_pos_left hfrac hμ
  have heq : μ * N / p = μ * (N / p) := by ring
  rw [heq]
  linarith [hmul, hμ]

/-- **Endpoint `p = 3N` fails:** `3α = μ < (1+1/1024)μ`.
So a prime in `(2N, 3N]` (even if available for all `N`)
does not suffice for the off-spectrum gain arithmetic. -/
theorem three_mul_alpha_eq_mu_of_p_eq_three_mul278 {μ N : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) :
    3 * (μ * N / (3 * N)) = μ ∧
    3 * (μ * N / (3 * N)) < (1 + 1 / 1024) * μ := by
  have hNne : N ≠ 0 := ne_of_gt hN
  have heq : 3 * (μ * N / (3 * N)) = μ := by
    field_simp
  exact ⟨heq, by rw [heq]; linarith [hμ]⟩

/-- **Bertrand range `p ≤ 4N` gives only the `(3/4)μ` scale:**
`3α ≥ (3/4)μ`, hence in particular the `StepProps275`
density bound `(1/4)μ ≤ 3α` — but not `(1+1/1024)μ`
uniformly (cf. sharpness above). -/
theorem three_mul_alpha_ge_three_quarter_mu_of_p_le_four278
    {μ N p : ℝ} (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p)
    (hple : p ≤ 4 * N) :
    (3 / 4 : ℝ) * μ ≤ 3 * (μ * N / p) ∧
    (1 / 4 : ℝ) * μ ≤ 3 * (μ * N / p) := by
  have hfrac : (1 : ℝ) / 4 ≤ N / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hmul : μ * (1 / 4 : ℝ) ≤ μ * (N / p) :=
    mul_le_mul_of_nonneg_left hfrac hμ.le
  have heq : μ * N / p = μ * (N / p) := by ring
  rw [heq]
  constructor <;> linarith [hmul, hμ.le]

/-- **τ-step at the `StepProps275` scale:** for `p ≤ 4N`,
`2α ≥ (1/2)μ ≥ (1/4)μ`.  So even the τ gain clears the
amended `(1/4)μ` clause arithmetically — the obstruction
for `StepProps270` is the factor `1+1/1024`, and for both
clauses the packaging (§2.2). -/
theorem quarter_mu_le_two_mul_alpha_of_p_le_four278 {μ N p : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p) (hple : p ≤ 4 * N) :
    (1 / 4 : ℝ) * μ ≤ 2 * (μ * N / p) := by
  have hfrac : (1 : ℝ) / 4 ≤ N / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hmul : μ * (1 / 4 : ℝ) ≤ μ * (N / p) :=
    mul_le_mul_of_nonneg_left hfrac hμ.le
  have heq : μ * N / p = μ * (N / p) := by ring
  rw [heq]
  linarith [hmul, hμ.le]

/-! ### §2.2. Packaging conversion: `dens127` vs box density -/

/-- **Packaging conversion.**  If a packaged successor `A'`
in a box `tt` has `|A'| = inter` (the translateBack count,
`inter = dens · |B'|`) and `|box261 tt| = boxcard`, then its
box density is `dens · (|B'| / boxcard)`, not `dens`. -/
theorem packaged_density_eq_dens_mul278 {inter dens Bcard boxcard : ℝ}
    (hB : Bcard ≠ 0) (hbox : boxcard ≠ 0)
    (hinter : inter = dens * Bcard) :
    inter / boxcard = dens * (Bcard / boxcard) := by
  rw [hinter]
  field_simp

/-- The equality `density' = dens127` holds iff
`|box261 tt| = |B'|` (given the card identification).  This
is the Sub345 special-slice situation (`|B'| = p`,
`tt ≡ p`); Sub293 supplies no such `tt` for a general
Bohr set `B' ⊆ ZMod p`. -/
theorem packaged_density_eq_of_boxcard_eq278 {inter dens Bcard boxcard : ℝ}
    (hB : Bcard ≠ 0) (hinter : inter = dens * Bcard)
    (hboxcard : boxcard = Bcard) :
    inter / boxcard = dens := by
  rw [hinter, hboxcard]
  field_simp

/-- If `|B'| ≤ |box261 tt|` and `dens ≥ 0`, packaging can
only lose density: `density' ≤ dens127`, with equality iff
`|B'| = |box261 tt|` (or `dens = 0`). -/
theorem packaged_density_le_dens278 {inter dens Bcard boxcard : ℝ}
    (hB : Bcard ≠ 0) (hbox : 0 < boxcard) (hdens : 0 ≤ dens)
    (hle : Bcard ≤ boxcard) (hinter : inter = dens * Bcard) :
    inter / boxcard ≤ dens := by
  have hfrac : Bcard / boxcard ≤ 1 := (div_le_one hbox).mpr hle
  rw [packaged_density_eq_dens_mul278 hB hbox.ne' hinter]
  have h := mul_le_mul_of_nonneg_left hfrac hdens
  simpa using h

/-! ## §3. The `ZMod p` density identification `α = μN/p` -/

/-- For `S = A.image (castP276 p)` (Sub357) and `p > 2N`,
`|S| / |ZMod p| = μ · N / p` where `μ = |A|/N` is the
rank-1 box density.  (`box261` is `[1,N]`, of card `N`.) -/
theorem alpha_eq_mu_mul_div278 {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) :
    (((A.image (castP276 p)).card : ℝ) / (Fintype.card (ZMod p) : ℝ))
      = density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ) := by
  have hNne : ((Ns 0 : ℝ)) ≠ 0 := by exact_mod_cast hN.ne'
  unfold density261
  rw [card_castP276 hsub hpgt, ZMod.card p, card_box261_one274,
    div_mul_cancel₀ _ hNne]

/-! ## §4. ¬dom gain audit; dom case refuted as a route -/

/-- **¬dom audit (Sub293 off-spectrum gain, Sub357
instantiation).**  In the ¬dom case there are `D', ρ', x`
with `3α ≤ dens127 S (Bohr D' ρ') x`, `α = μN/p`; for
`p ≤ 4N` this clears the `(1/4)μ` scale, and for
`p ≤ (5/2)N` it clears `(1+1/1024)μ` — as a `dens127`
inequality.  This is **not** a `StepProps269/270`
successor: no integer-box packaging with
`|box261 tt| = |Bohr D' ρ'|` (§2.2), size retention, or
midpoint monotonicity is supplied by Sub293 for general
`D'`.  The Step275 successor in the second component is
Sub351's sign-character route (Sub357), available in all
cases. -/
theorem not_dom_gain_audit278 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) (hple4 : p ≤ 4 * Ns 0)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    (∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      3 * (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ))
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
      (1 / 4 : ℝ) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x) ∧
    (∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨hNpos, -⟩ := config_pos274 hdens
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  obtain ⟨⟨D', ρ', x, hgain3⟩, hstep275⟩ :=
    not_dom_gain_step275276 hC10 hCd2 hCr hd0 hsub hdens hpgt hnd
  rw [alpha_eq_mu_mul_div278 hsub hNpos hpgt] at hgain3
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  have hple4R : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by
    have h := hple4
    exact_mod_cast h
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hq := (three_mul_alpha_ge_three_quarter_mu_of_p_le_four278
    hμpos hNposR hpposR hple4R).2
  exact ⟨⟨D', ρ', x, hgain3, le_trans hq hgain3⟩, hstep275⟩

/-- **¬dom audit at `p ≤ (5/2)N`:** the off-spectrum gain
then also clears the `StepProps270` density constant
`(1+1/1024)μ` — still only as `dens127`, cf. the packaging
caveat in `not_dom_gain_audit278`.  Such primes exist for
all large `N` (§6) but the packaging gap is untouched. -/
theorem not_dom_gain_needed_of_p_le_five_half278
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hple : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
  obtain ⟨hNpos, -⟩ := config_pos274 hdens
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := by
    obtain ⟨-, hAne⟩ := config_pos274 hdens
    exact hAne.image _
  obtain ⟨D', ρ', x, -, -, -, -, -, -, hgain3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  rw [alpha_eq_mu_mul_div278 hsub hNpos hpgt] at hgain3
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hneed := needed_le_three_mul_alpha_of_p_le_five_half278
    hμpos hNposR hpposR hple
  exact ⟨D', ρ', x, le_trans hneed hgain3⟩

/-- **Dom route refuted (Sub357, `m = 5` digit family).**
Domination `compFourth < (1/2)·specFourth` at `η = 1/4`
holds for `S276 ⊆ ZMod 487`, in the RothInput regime
(`μ ≤ 1/2`, `μ|A| > 2`), yet `ManyPropsWeak (1/4)` fails.
Hence `dom ⇒ Many(1/4)` is false, and no fixed `κ > 0`
version of it along this family (ratio `(3/4)^m → 0`,
Sub357 report).  This does **not** refute `RothInput271`:
see §5. -/
theorem dom_without_many278 :
    compFourth S276 (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S276 (1 / 4 : ℝ) ∧
    density261 A276 (box261 Ns276) ≤ 1 / 2 ∧
    2 < density261 A276 (box261 Ns276) * (A276.card : ℝ) ∧
    ¬ ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ :=
  dom_not_many276

/-! ## §5. The counterexample configuration has a Step269 successor

At zero constants and `d0 = 3`, shrinking the box from
`243` to `123` (the actual maximum of `A276` is `122`)
doubles the density, keeps the same set (hence the same
midpoint count and cardinality), and satisfies every
`StepProps269` clause.  So `A276` satisfies the
`RothInput271` disjunction through its successor branch,
despite `¬ManyPropsWeak (1/4)` and despite domination. -/

/-- Sharp bound for the digit set: `x ∈ D276 n → 2x+1 ≤ 3^n`
(Sub357's `D276_bound` is the weaker `x < 3^n`). -/
theorem D276_two_mul_add_one_le278 : ∀ (n : ℕ) {x : ℕ},
    x ∈ D276 n → 2 * x + 1 ≤ 3 ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [D276_zero, Finset.mem_singleton] at hx
    subst hx
    norm_num
  | succ n ih =>
    intro x hx
    rw [D276_succ, Finset.mem_union] at hx
    have h3 : (3 : ℕ) ^ (n + 1) = 3 * 3 ^ n := by
      rw [pow_succ]; ring
    rcases hx with hx | hx
    · have h := ih hx
      have hle : 3 ^ n ≤ 3 ^ (n + 1) := by
        rw [h3]; omega
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have h := ih hy
      omega

set_option maxRecDepth 4096 in
/-- `A276 ⊆ box261 (fun _ => 123)`: elements are `n+1` with
`n ∈ D276 5`, so `n ≤ 121`.  (Proof route as in Sub357's
`A276_subset_box276`: `image_subset_iff`, avoiding
`mem_image.mp` on the recursively defined `D276 5`.) -/
theorem A276_subset_box123_278 : A276 ⊆ box261 (fun _ => 123) := by
  unfold A276
  rw [Finset.image_subset_iff]
  intro n hn
  have hbound : 2 * n + 1 ≤ 243 := D276_two_mul_add_one_le278 5 hn
  have hn121 : n ≤ 121 := by omega
  rw [mem_box261]
  intro i
  show (1 : ℤ) ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ (123 : ℤ)
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have h123 : n + 1 ≤ 123 := by omega
  have hcast2 : (n : ℤ) + 1 ≤ (123 : ℤ) := by exact_mod_cast h123
  exact ⟨by linarith, hcast2⟩

/-- **A genuine `StepProps269` successor for `A276`** at
`K63 = Csize = C10 = Cd2 = Cr = 0`, `d0 = 3`: same set,
box shrunk `243 → 123`; density `32/123 ≥ (1+1/1024)·32/243`. -/
theorem step269_A276_zero278 :
    ∃ c', StepProps269 (K63 := 0) (Csize := 0) (C10 := 0)
      (Cd2 := 0) (Cr := 0) 3 ⟨1, Ns276, A276⟩ c' := by
  have hdens123 : density261 A276 (box261 (fun _ => 123)) = 32 / 123 := by
    unfold density261
    rw [card_A276, card_box261_one274]
    norm_num
  have hloss : loss269 (0 : ℝ) 0 0 0 3 1 = 1 := by
    simp [loss269]
  refine ⟨⟨1, fun _ => 123, A276⟩, A276_subset_box123_278, ?_, ?_, ?_, ?_⟩
  · show (1 + 1 / 1024)
        * density261 A276 (box261 Ns276)
      ≤ density261 A276 (box261 (fun _ => 123))
    rw [density_A276, hdens123]
    norm_num
  · show ((1 : ℕ) : ℝ) ≤ 1 + (0 : ℝ) * (3 + 2) ^ 8
    norm_num
  · show (2 : ℝ) ^ (-(loss269 (0 : ℝ) 0 0 0 3 1)) * (A276.card : ℝ)
      ≤ (A276.card : ℝ)
    rw [hloss, Real.rpow_neg_one, card_A276]
    norm_num
  · show ((midCount261 A276 : ℕ) : ℝ) ≤ ((midCount261 A276 : ℕ) : ℝ)
    exact le_refl _

/-- Hence the `RothInput271` disjunction holds for `A276`
at zero constants, through the successor branch — the dom
counterexample refutes only the `dom ⇒ Many` route. -/
theorem roth_disjunction_A276_zero278 :
    ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ ∨
    ∃ c', StepProps269 (K63 := 0) (Csize := 0) (C10 := 0)
      (Cd2 := 0) (Cr := 0) 3 ⟨1, Ns276, A276⟩ c' :=
  Or.inr step269_A276_zero278

/-! ## §6. Prime inventory: `(2N, 3N]` and `(2N, (5/2)N]`

Exact Mathlib constants (vendored `Mathlib/NumberTheory/Chebyshev.lean`):

* `Chebyshev.theta_le_log4_mul_x : 0 ≤ x → θ x ≤ log 4 * x`
* `Chebyshev.theta_ge : n·log 2 − log(n+1) − 2√n·log n ≤ θ n`
* `Chebyshev.psi_ge : n·log 2 − log(n+1) ≤ ψ n`
  (also `psi_ge_of_seven_le : 7 ≤ n → n·log 2 ≤ ψ n`)
* `Chebyshev.pi_ge_of_four_le : 4 ≤ n → n·log 2 / log n ≤ π n`
* `Chebyshev.pi_le_log4_mul_div : 1 < x →
  π⌊x⌋₊ ≤ log 4 * x / log √x + √x`

No Rosser--Schoenfeld-type bounds (e.g. `0.92129·x/log x`)
were found in the vendored Mathlib (grep over
`.lake/packages/mathlib`).  The linear-coefficient
computation below shows these bounds cannot localize a
prime to `(2N, 3N]`: the putative lower bound for
`θ(3N) − θ(2N)` has main term `(3 log 2 − 2 log 4)·N =
−(log 2)·N < 0`, and the error terms only make it worse.

Sub337's explicit Erdős central-binomial argument
(`primeCounting_half_sub_ge272`: `π(x) − π(x/2) ≥
x/(20 log x)` for `x ≥ 16384`, via the `log 4 / 6` margin
at `8192`) gives many primes in `(x/2, x]` but does not
localize to `(2x/3, x]`.

The large-`N` result below instead uses Mathlib's PNT in
the form `Nat.eventually_exists_prime_mem_Ioc`
(`Mathlib/NumberTheory/LSeries/WeakPNT.lean` line 180):
for every `ε > 0`, eventually there is a prime in
`(x, (1+ε)x]`.  With `ε = 1/4` and `x = 2N` this gives a
prime in `(2N, (5/2)N]`, which is stronger than `(2N, 3N]`
and meets the sharp gain threshold of §2.  The threshold
`N₀` is existential (extracted from `∀ᶠ`), with no explicit
bound; the finite check `N ≤ 50` does not close the gap
`50 < N < N₀`. -/

/-- The Chebyshev linear coefficients cancel (with sign) on
`(2N, 3N]`: `3·log 2 − 2·log 4 = −log 2 < 0`. -/
theorem chebyshev_interval_coeff_neg278 :
    (3 : ℝ) * Real.log 2 - 2 * Real.log 4 = -Real.log 2 ∧
    (3 : ℝ) * Real.log 2 - 2 * Real.log 4 < 0 := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hpos : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  constructor <;> linarith [hlog4, hpos]

/-- **Large-`N` prime in `(2N, (5/2)N]`** (hence in
`(2N, 3N]`), from Mathlib PNT small prime gaps
(`Nat.eventually_exists_prime_mem_Ioc`, `ε = 1/4`).
`N₀` is nonconstructive: no explicit bound is available
from the asymptotic statement. -/
theorem exists_prime_large278 :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 3 * N ∧
        (p : ℝ) ≤ 5 * (N : ℝ) / 2 := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_exists_prime_mem_Ioc (ε := (1 / 4 : ℝ))
      (by norm_num))
  refine ⟨⌈X₀ / 2⌉₊, fun N hN => ?_⟩
  have hNX₀ : X₀ ≤ ((2 * N : ℕ) : ℝ) := by
    have hceil : X₀ / 2 ≤ (⌈X₀ / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((⌈X₀ / 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hN
    push_cast
    linarith
  obtain ⟨p, hpprime, hpmem⟩ := hX₀ (((2 * N : ℕ)) : ℝ) hNX₀
  have h1 : (((2 * N : ℕ)) : ℝ) < (p : ℝ) := hpmem.1
  have h2 : (p : ℝ) ≤ 5 * (N : ℝ) / 2 := by
    have hle := hpmem.2
    push_cast at hle ⊢
    linarith [hle]
  refine ⟨p, hpprime, ?_, ?_, h2⟩
  · exact_mod_cast h1
  · have h3 : (p : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
      push_cast
      have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith [h2, hnn]
    exact_mod_cast h3

/-- **Finite small check:** every `1 ≤ N ≤ 50` has a prime
in `(2N, 3N]`, by `interval_cases` with explicit prime
witnesses (a blanket `decide` exceeds the elaborator
recursion limit on the bounded-existential statement). -/
theorem prime_in_two_mul_three_mul_le_50_278 :
    ∀ N ∈ Finset.Icc 1 50,
      ∃ p ∈ Finset.Ioc (2 * N) (3 * N), p.Prime := by
  intro N hN
  rw [Finset.mem_Icc] at hN
  obtain ⟨h1, h2⟩ := hN
  interval_cases N
  all_goals
    first
    | exact ⟨3, by decide, by norm_num⟩
    | exact ⟨5, by decide, by norm_num⟩
    | exact ⟨7, by decide, by norm_num⟩
    | exact ⟨11, by decide, by norm_num⟩
    | exact ⟨13, by decide, by norm_num⟩
    | exact ⟨17, by decide, by norm_num⟩
    | exact ⟨19, by decide, by norm_num⟩
    | exact ⟨23, by decide, by norm_num⟩
    | exact ⟨29, by decide, by norm_num⟩
    | exact ⟨31, by decide, by norm_num⟩
    | exact ⟨37, by decide, by norm_num⟩
    | exact ⟨41, by decide, by norm_num⟩
    | exact ⟨43, by decide, by norm_num⟩
    | exact ⟨47, by decide, by norm_num⟩
    | exact ⟨53, by decide, by norm_num⟩
    | exact ⟨59, by decide, by norm_num⟩
    | exact ⟨61, by decide, by norm_num⟩
    | exact ⟨67, by decide, by norm_num⟩
    | exact ⟨71, by decide, by norm_num⟩
    | exact ⟨73, by decide, by norm_num⟩
    | exact ⟨79, by decide, by norm_num⟩
    | exact ⟨83, by decide, by norm_num⟩
    | exact ⟨89, by decide, by norm_num⟩
    | exact ⟨97, by decide, by norm_num⟩
    | exact ⟨101, by decide, by norm_num⟩

/-! ## §7. Amended field `RothInput278` and exact remaining input -/

/-- **Amended rank-1 field `RothInput278`**: the
`RothInput271` shape (`μ ≤ 1/2`, `μ|A| > 2`, Many at
`κ = 1/4`) with the successor amended to `StepProps275`
(density `(1/4)μ`, Sub351).  Same shape as Sub357's
`Rank1Needed276`. -/
def RothInput278 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **`hRothInput278` discharged (amended field).**  Modulo
only the record sign hypotheses `0 ≤ C10, Cd2, Cr`, the
successor branch is always available (Sub351
`exists_step275_of_config275`, sign-character route in
`ZMod p × ZMod 2`); the Many branch is never needed.  This
covers both the dom case (where Many can fail, §4) and the
¬dom case (where the Sub293 gain does not package, §4).
It is **not** a discharge of `hRothInput277`: `StepProps275`
density `(1/4)μ` does not fit the `StepProps270` chain
(`(1+1/1024)μ` per step) consumed in `step277`/`seqCfg277`. -/
theorem hRothInput278_discharge278 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    RothInput278 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens _ _
  exact Or.inr (exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens)

/-- The original field remains open modulo exactly Sub357's
`Step269Input276` (a genuine `StepProps269` successor in
the non-diagonal `μ ≤ 1/2` regime), via
`hRank1Needed271_of_step269input276`: neither
`dom ⇒ Many(1/4)` (false, §4) nor the Sub293 general Bohr
gain (packaging gap, §2.2/§4) supplies it. -/
theorem rank1Needed271_modulo278 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hstep : Step269Input276 (K63 := K63) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr)) :
    Rank1Needed271 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) :=
  hRank1Needed271_of_step269input276 hstep

end Erdos787Analytic.Sub364Roth277

-- Inventory checks (exact Mathlib names relied on above).
#check @Chebyshev.theta_le_log4_mul_x
#check @Chebyshev.theta_ge
#check @Chebyshev.psi_ge
#check @Chebyshev.pi_ge_of_four_le
#check @Chebyshev.pi_le_log4_mul_div
#check @Nat.eventually_exists_prime_mem_Ioc
#check @Nat.exists_prime_lt_and_le_two_mul
#check @Erdos787Analytic.Sub364Roth277.hRothInput278_discharge278
#check @Erdos787Analytic.Sub364Roth277.exists_prime_large278
#check @Erdos787Analytic.Sub364Roth277.dom_without_many278
#check @Erdos787Analytic.Sub364Roth277.step269_A276_zero278

#print axioms Erdos787Analytic.Sub364Roth277.hRothInput278_discharge278
#print axioms Erdos787Analytic.Sub364Roth277.exists_prime_large278
#print axioms Erdos787Analytic.Sub364Roth277.dom_without_many278
#print axioms Erdos787Analytic.Sub364Roth277.step269_A276_zero278
#print axioms Erdos787Analytic.Sub364Roth277.not_dom_gain_needed_of_p_le_five_half278
