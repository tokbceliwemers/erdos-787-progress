import Erdos787Analytic.Sub397SmallRoth283Full
import Erdos787Analytic.Sub357RothInput
import Erdos787Analytic.Sub376RothDichotomy
import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub380Packaging
import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub391DomPackaging
import Erdos787Analytic.Sub364Roth277

/-!
# Sub287: `RothInput271` discharge attempt via Bertrand (amended form)

Scratch only: `C:\Temp\opencode\sub287_roth271.lean` (+ report
`C:\Temp\opencode\sub287_roth271.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub287_roth271.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub403Roth271`.

## Verbatim target (`Sub329Rank1Fix.RothInput271`, lines 230-238)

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

Consumption (`Sub397SmallRoth283Full.step280_rank1_286`, small-`N`
branch lines 380-385; `Sub395Capstone12.hSmallRoth283_discharge285`
lines 6300-6306): in the `μ ≤ 1/2`, non-diagonal, `Ns 0 < N0_279`
branch, `RothInput271286` (`RothInput271285`, Sub329 verbatim at the
278 constants) is consumed as `ManyPropsWeak (1/4) ⇒ ManyPropsKM282`
(Sub395 `manyKM285_of_many14`) or `StepProps269 ⇒ StepProps270`
(Sub395-local genuine, `step270285_of_step269285`) `⇒ StepProps285`
at `L = 0` (Sub397 `step285_of_genuine270_286`); the output shape is
`KM ∨ Step285 ∨ Step275`, and the amended `SmallRoth286` field
(Sub397 §4) already accepts a fourth `StepProps275` disjunct.

## Verdict (honest)

* **Amended discharge proved** (`rothInput271_discharge287`):
  `RothInput287` below — `RothInput271` with the successor amended
  to `StepProps275` (density `(1/4)μ`, Sub351) — at the 278
  constants, **no `N0` hypothesis**, modulo the restricted
  `Packaging287Amended` (§4; dissociated `ρ' = 1/(4(|D'|+1))`
  pieces at `p ∈ (2N,4N]`).  In fact the stronger
  `rothInput271_discharge287_uncond` needs **no packaging at all**:
  the `StepProps275` successor is Sub351's sign-character successor
  (`exists_step275_of_config275`), available in every regime modulo
  the record signs, which are theorems at the 278 constants
  (`C10_278_nonneg` etc.).  Bertrand enters that successor's proof
  internally (Sub345 `exists_prime_gt_two_mul_le_four_mul274`,
  Mathlib `Nat.exists_prime_lt_and_le_two_mul` at `2N`); §1 reproves
  the prime supply directly.  The packaging hypothesis is therefore
  **unused** for the amended conclusion — it is the hypothesis the
  informative `StepProps285` route (§6) consumes, and that route
  needs strictly more than Bertrand (below).
* **Bertrand covers all `N ≥ 1`** (§1): Mathlib
  `Nat.exists_prime_lt_and_le_two_mul (2N)` gives a prime
  `p ∈ (2N, 4N]` for every `N ≥ 1` (config densities give `N ≥ 1`
  by `config_pos274`).  No `N ≤ 4` finite check is needed; §5 still
  proves the requested small-`N` absorb arithmetic
  (`Ns 0 ≤ 4 ⇒ Absorb282 ⇒ KM`) for the record.
* **Tree convention correction:** `|box261 Ns| = Ns 0` (`card_box261_one274`),
  so `α = μN/p`, **not** `μ(N+1)/p`.  All arithmetic below uses `α = μN/p`.
* **Dens127 level at `p ≤ 4N` (§§2-3):** `α ≥ μ/4`;
  `¬dom ⇒ dens127 ≥ 3α ≥ (3/4)μ` (Sub293 off-spectrum step, off-spec
  piece: `D'` dissociated in the complement frequencies, coefficient
  bound `< 1/4` fails — Chang at `1/4` does not apply);
  `dom ⇒ dens127 ≥ α(1+(sf-1)/4) ≥ μ/4` (Sanders piece,
  `D' ⊆ Spec_{1/4}∖{0}`), and at `sf ≥ 3589/512`,
  `dens127 ≥ (5125/8192)μ`.  All clear the `StepProps275` density
  scale `(1/4)μ` — at the `dens127`/packaged-density level.
* **Step270 density fails at Bertrand range (§2, formalised
  counterexamples):** `(1+1/1024)μ` needs `3α ≥ (1+1/1024)μ`, i.e.
  `p ≤ (3072/1025)N`, in the `¬dom` case, and
  `sf ≥ 833/64` in the dom case at `p = 4N`.  Minimal parameters:
  `μ = 1/2, N = 5, p = 20`: `3α = 3/8 < 1025/2048`; and
  `sf = 3589/512`: `(μ/4)(1+(sf-1)/4) = 5125/16384 < 1025/2048`.
  (Assignment's `2.75` factor was wrong: at `sf = 3589/512` the
  factor is `1+(sf-1)/4 = 5125/2048 ≈ 2.502`.)
* **Compressed-box `StepProps275` also fails the size clause (§2):**
  packaged size `|A'| = dens127·|B'|` with `Bsize281`
  (`|B'| ≥ 2^{-loss}N`) gives only the factor
  `(dens127/α)·(N/p) ≤ 3/4` (`¬dom`, `p=4N`) resp. `5125/8192`
  (dom-high) of the required `2^{-loss}|A|`; dom-low (`sf=1`) gives
  `1/4`.  So neither `Step270` nor (via the Sub293 piece)
  `Step275` follows from packaging+Bsize at `p ≤ 4N`.  The genuine
  `StepProps275` successor comes from Sub351's different piece
  (`|A'| = |A|`, `|B'| = p` in `ZMod p × ZMod 2`).
* **Packaging at `p ≤ 4N` (§4):** growth packaging `Packaging285`
  (Sub391/Sub398 form) holds for **every** piece unconditionally
  (`packaging285_of_any287`); `Bsize281` for Sanders pieces
  (dissociated in `Spec_{1/4}`, `ρ'` formula) is proved at
  `p ≤ 4N` (`bsize287_sanders`: the Sub380 proof with
  `log(p/|A|) ≤ log(4·2^{d0}) ≤ d0+2` in place of `5/2`), giving
  `packaging287_and_bsize287_sanders` at the 278 constants.
  For non-Sanders arising pieces (off-spectrum `¬dom` piece,
  τ-piece), `Bsize281` is isolated exactly as `NonsandersBsize287`;
  `Packaging287Amended` is that input restricted to arising
  (dissociated, `ρ'`-formula) pieces.  (Unrestricted ∀-piece
  packaging is false: Sub380 §1.)
* **Informative `StepProps285` route (§6):** at a prime
  `p ≤ (5/2)N` (extra hypothesis beyond Bertrand; in-tree supply
  is `PrimeSupply286` for `N ≥ N0_279`), `¬dom` and dom-high give
  `StepProps285` at `L = lossMid285 p` modulo
  `Packaging287Amended`; dom-low gives `StepProps275`
  (Sub377 `dom_case_step275_282`, no `p`-range at all).
* **Consumption (§5):** `rothConsumed287` is the Sub397 small-`N`
  output shape with a genuine-`Step270` disjunct present but unused
  (proved via the `StepProps275` disjunct);
  `smallN_branch287` drops the `Many` disjunct via
  `manyKM285_of_many14`; `seq287_exists` restates Sub397
  `seq286_exists`: `StepProps275` successors feed the Sub378
  `Rank1State282` iteration (`d_j = d0+2j`).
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
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub391DomPackaging
open Erdos787Analytic.Sub395Capstone12

namespace Erdos787Analytic.Sub403Roth271

/-! ## §1. Bertrand prime supply for all `N ≥ 1` (no `N0`) -/

/-- **Bertrand at `2N`** (Mathlib `Nat.exists_prime_lt_and_le_two_mul`,
statement `Nat.bertrand`): a prime `p ∈ (2N, 4N]` for every `N ≥ 1`.
No small-`N` exception: `2N ≥ 1` is all the hypothesis needs. -/
theorem bertrand_prime287 {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N := by
  obtain ⟨p, hpprime, hplt, hple⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hpprime, hplt, by omega⟩

/-- Prime supply at Bertrand range, all `N ≥ 1` (cf. Sub397
`PrimeSupply286`, which needs `N ≥ N0_279` for the `(5/2)N` bound). -/
def PrimeSupply287 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N

theorem primeSupply287_proved : PrimeSupply287 :=
  fun N hN => bertrand_prime287 hN

/-! ## §2. Density and size arithmetic at `p ≤ 4N` (pure reals) -/

/-- `α = μN/p ≥ μ/4` when `p ≤ 4N` (Sub377 `alpha_ge_quarter_mu282`). -/
theorem alpha_ge_quarter287 {μ N p : ℝ} (hμ : 0 ≤ μ) (hN : 0 < N)
    (hp : 0 < p) (hp4 : p ≤ 4 * N) : μ / 4 ≤ μ * N / p :=
  alpha_ge_quarter_mu282 hμ hN hp hp4

/-- `¬dom` off-spectrum gain at Bertrand range: `3α ≥ (3/4)μ`
(Sub364 `three_mul_alpha_ge_three_quarter_mu_of_p_le_four278`). -/
theorem three_alpha_ge287 {μ N p : ℝ} (hμ : 0 < μ) (hN : 0 < N)
    (hp : 0 < p) (hp4 : p ≤ 4 * N) :
    (3 / 4 : ℝ) * μ ≤ 3 * (μ * N / p) ∧ (1 / 4 : ℝ) * μ ≤ 3 * (μ * N / p) :=
  Erdos787Analytic.Sub364Roth277.three_mul_alpha_ge_three_quarter_mu_of_p_le_four278
    hμ hN hp hp4

/-- **`Step270` density fails in the `¬dom` case at Bertrand range:**
if `p > (3072/1025)N` then `3α < (1+1/1024)μ`
(Sub364 `three_mul_alpha_lt_needed_of_gt278`, exact threshold). -/
theorem three_alpha_lt_needed287 {μ N p : ℝ} (hμ : 0 < μ) (hN : 0 < N)
    (hp : 3072 / 1025 * N < p) :
    3 * (μ * N / p) < (1 + 1 / 1024) * μ :=
  Erdos787Analytic.Sub364Roth277.three_mul_alpha_lt_needed_of_gt278 hμ hN hp

/-- Minimal counterexample parameters (`¬dom` density):
`μ = 1/2, N = 5, p = 20 = 4N`: the guaranteed gain `3α = 3/8`
is below `(1+1/1024)μ = 1025/2048`. -/
theorem notdom_step270_density_fails287 :
    3 * ((1 / 2 : ℝ) * 5 / 20) < (1 + 1 / 1024) * (1 / 2 : ℝ) := by norm_num

/-- Dom gain at the `Step275` density scale, all `sf ≥ 1`:
`μ/4 ≤ α(1+(sf-1)/4) ≤ dens` when `p ≤ 4N`
(Sub377 `quarter_mu_le_of_dom_gain282`). -/
theorem dom_gain_ge_quarter287 {μ N p dens sf : ℝ}
    (hμ : 0 ≤ μ) (hN : 0 < N) (hp : 0 < p) (hp4 : p ≤ 4 * N)
    (hsf : (1 : ℝ) ≤ sf)
    (hgain : (μ * N / p) * (1 + (sf - 1) / 4) ≤ dens) :
    μ / 4 ≤ dens :=
  quarter_mu_le_of_dom_gain282 hμ hN hp hp4 hsf hgain

/-- Dom-high gain at Bertrand range but below `3589/512`-at-`(5/2)N`
strength: `sf ≥ 3589/512` gives factor `5125/2048`, hence
`dens ≥ (5125/8192)μ ≥ μ/4` (still `Step275` scale, not `Step270`). -/
theorem dom_high_ge287 {μ N p sf dens : ℝ}
    (hμ : 0 ≤ μ) (hN : 0 < N) (hp : 0 < p) (hp4 : p ≤ 4 * N)
    (hsf : (3589 / 512 : ℝ) ≤ sf)
    (hgain : (μ * N / p) * (1 + (sf - 1) / 4) ≤ dens) :
    (5125 / 8192 : ℝ) * μ ≤ dens := by
  have hα := alpha_ge_quarter287 hμ hN hp hp4
  have hfact : (5125 / 2048 : ℝ) ≤ 1 + (sf - 1) / 4 := by linarith
  have hαnn : (0 : ℝ) ≤ μ * N / p :=
    div_nonneg (mul_nonneg hμ hN.le) hp.le
  have hprod : (μ / 4) * (5125 / 2048 : ℝ)
      ≤ (μ * N / p) * (1 + (sf - 1) / 4) :=
    mul_le_mul hα hfact (by norm_num) hαnn
  calc (5125 / 8192 : ℝ) * μ = (μ / 4) * (5125 / 2048 : ℝ) := by ring
    _ ≤ (μ * N / p) * (1 + (sf - 1) / 4) := hprod
    _ ≤ dens := hgain

/-- **Exact dom `Step270`-density threshold at `p = 4N`:**
`(1+1/1024)μ ≤ (μ/4)(1+(sf-1)/4) ↔ sf ≥ 833/64`.
The `3589/512 ≈ 7.01` threshold of the `(5/2)N` range is far below. -/
theorem dom_step270_threshold_four287 {μ sf : ℝ} (hμ : 0 < μ) :
    ((1 + 1 / 1024) * μ ≤ (μ / 4) * (1 + (sf - 1) / 4))
      ↔ (833 / 64 : ℝ) ≤ sf := by
  have e1 : (1 + 1 / 1024 : ℝ) * μ = μ * (1025 / 1024) := by ring
  have e2 : (μ / 4 : ℝ) * (1 + (sf - 1) / 4)
      = μ * ((1 + (sf - 1) / 4) / 4) := by ring
  constructor
  · intro h
    rw [e1, e2] at h
    have hh := le_of_mul_le_mul_left h hμ
    linarith
  · intro hsf
    have hfact : (1025 / 1024 : ℝ) ≤ (1 + (sf - 1) / 4) / 4 := by linarith
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hfact hμ.le

/-- Minimal counterexample parameters (dom density):
`μ = 1/2, N = 5, p = 20, sf = 3589/512`: the dom bound
`(μ/4)(1+(sf-1)/4) = 5125/16384` is below `(1+1/1024)μ`. -/
theorem dom_step270_density_fails287 :
    ((1 / 2 : ℝ) / 4) * (1 + ((3589 / 512 : ℝ) - 1) / 4)
      < (1 + 1 / 1024) * (1 / 2 : ℝ) := by norm_num

/-- **Compressed-box size factor, `¬dom` case (failing clause):**
at the minimal gain `dens = 3α` and minimal `Bsize281`
`|B'| = 2^{-loss}N`, with `p = 4N`, the packaged card is
`(3/4)·2^{-loss}|A| < 2^{-loss}|A|` (`|A| = μN`): the `StepProps275`
size clause cannot be closed from `Packaging285 + Bsize281` alone. -/
theorem compressed_size_notdom287 {μ N loss : ℝ} (hμ : 0 < μ) (hN : 0 < N) :
    3 * (μ * N / (4 * N)) * ((2 : ℝ) ^ (-loss) * N)
      < (2 : ℝ) ^ (-loss) * (μ * N) := by
  have hα : μ * N / (4 * N) = μ / 4 := by
    field_simp [hN.ne'] <;> ring
  rw [hα]
  have hX : (0 : ℝ) < (2 : ℝ) ^ (-loss) * (μ * N) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hμ hN)
  calc 3 * (μ / 4) * ((2 : ℝ) ^ (-loss) * N)
      = (3 / 4 : ℝ) * ((2 : ℝ) ^ (-loss) * (μ * N)) := by ring
    _ < 1 * ((2 : ℝ) ^ (-loss) * (μ * N)) :=
        mul_lt_mul_of_pos_right (by norm_num) hX
    _ = (2 : ℝ) ^ (-loss) * (μ * N) := one_mul _

/-- **Compressed-box size factor, dom-high case (failing clause):**
minimal gain `(5125/8192)μ` and minimal `Bsize281` at `p = 4N`
give `(5125/8192)·2^{-loss}|A| < 2^{-loss}|A|`. -/
theorem compressed_size_domhigh287 {μ N loss : ℝ} (hμ : 0 < μ) (hN : 0 < N) :
    (5125 / 8192 : ℝ) * μ * ((2 : ℝ) ^ (-loss) * N)
      < (2 : ℝ) ^ (-loss) * (μ * N) := by
  have hX : (0 : ℝ) < (2 : ℝ) ^ (-loss) * (μ * N) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hμ hN)
  calc (5125 / 8192 : ℝ) * μ * ((2 : ℝ) ^ (-loss) * N)
      = (5125 / 8192 : ℝ) * ((2 : ℝ) ^ (-loss) * (μ * N)) := by ring
    _ < 1 * ((2 : ℝ) ^ (-loss) * (μ * N)) :=
        mul_lt_mul_of_pos_right (by norm_num) hX
    _ = (2 : ℝ) ^ (-loss) * (μ * N) := one_mul _

/-- Sub293's Bohr size bound `(ρ'/10)^d · p` is below
`(1025/3072)p` for `d ≥ 1`, `ρ' ≤ 1/4` (Sub376
`sanders_bound_not_Blarge281`): the off-spectrum/τ piece size
bound supplied by Sub293 cannot give `Bsize`-strength conclusions
at the `Step270` scale. -/
theorem offspec_bohr_size_bound_insufficient287 {p : ℕ} {ρ' : ℝ} {d : ℕ}
    (hp : 0 < (p : ℝ)) (hρ0 : 0 ≤ ρ') (hρ : ρ' ≤ 1 / 4) (hd : 1 ≤ d) :
    ((ρ' / 10) ^ d) * (p : ℝ) < (1025 / 3072) * (p : ℝ) :=
  sanders_bound_not_Blarge281 hp hρ0 hρ hd

/-! ## §3. Bertrand dichotomy at the `dens127` level -/

/-- **`¬dom` piece at Bertrand range:** Sub293 off-spectrum step
(`D'` dissociated, `ρ' = 1/(4(|D'|+1))`, closeness on the
complement frequencies) gives `3α ≤ dens127`, hence
`(3/4)μ ≤ dens127` at `p ≤ 4N`.  The piece is off-spectrum:
`∀ γ ∈ D', ‖μ̂γ‖ < 1/4` is the defining alternative to the Sanders
condition (the Sub293 statement records it via the closeness
clause for the off-spec filter), so Chang at `1/4` / `bsize282_sanders`
do not apply to it. -/
theorem not_dom_dens287 {d0 : ℝ} {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ))
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      (3 / 4 : ℝ) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
  obtain ⟨hNpos, hAne⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hDdis, hρeq, -, -, -, -, hdens3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  rw [alpha_eq281 hsub hNpos hpgt] at hdens3
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have h34 := (three_alpha_ge287 hμpos hNposR hpposR hp4).1
  exact ⟨D', ρ', x, hDdis, hρeq, le_trans h34 hdens3⟩

/-- **Dom Sanders piece at Bertrand range:** Sub381
`dom_piece_sanders283` (`D'` dissociated in `Spec_{1/4}∖{0}`,
`ρ'` formula) with `dens127 ≥ α(1+(sf-1)/4) ≥ μ/4` at `p ≤ 4N`
(no `hp25` needed at the `(1/4)μ` scale; Sub377
`packaged_density_ge_quarter282` is the packaged-density form). -/
theorem dom_dens287 {d0 : ℝ} {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧
      (∀ γ ∈ D', (1 / 4 : ℝ)
        ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) ∧
      ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      (1 / 4 : ℝ) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
  obtain ⟨hNpos, hAne⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hgain, -, -⟩ :=
    dom_piece_sanders283 hSne
  rw [alpha_eq281 hsub hNpos hpgt] at hgain
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hsf1 : (1 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ) :=
    one_le_specFourth263 hSne
  have hq := dom_gain_ge_quarter287 hμnn hNposR hpposR hp4 hsf1 hgain
  exact ⟨D', ρ', x, hDdis, hDspec, hρeq, by linarith [hq]⟩

/-- **Bertrand dichotomy (dens127 level), all `N ≥ 1`, no `N0`:**
some prime `p ∈ (2N,4N]` and either the dom Sanders piece with
`(1/4)μ ≤ dens127`, or the `¬dom` off-spectrum piece with
`(3/4)μ ≤ dens127`.  (Successor packaging is §4/§5; the
`StepProps275` successor is Sub351's, §5.) -/
theorem bertrand_routing287 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧ ∀ [NeZero p],
      ((compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
          < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) ∧
        ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
          DissociatedSet D' ∧
          (∀ γ ∈ D', (1 / 4 : ℝ)
            ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) ∧
          ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
          (1 / 4 : ℝ) * density261 A (box261 Ns)
            ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x) ∨
       (¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
          < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) ∧
        ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
          DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
          (3 / 4 : ℝ) * density261 A (box261 Ns)
            ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)) := by
  obtain ⟨hNpos, -⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  obtain ⟨p, hpprime, hpgt, hp4nat⟩ := bertrand_prime287 hNpos
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by exact_mod_cast hp4nat
  refine ⟨p, hpprime, hpgt, hp4nat, ?_⟩
  intro _instNe
  by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · exact Or.inl ⟨hdom, dom_dens287 hsub hdens hpgt hp4⟩
  · exact Or.inr ⟨hdom, not_dom_dens287 hsub hdens hpgt hp4 hdom⟩

/-! ## §4. Packaging at `p ≤ 4N`: growth packaging for all pieces,
`Bsize281` for Sanders pieces, off-spectrum `Bsize281` isolated -/

/-- **Growth packaging for every piece** (Sub391 `Packaging285` =
Sub398 `Packaging286`, growth clause `midCount' ≤ 2^{lossMid285 p}·midCount`):
Sub380 compression (`packaging282_of_any`, no hypotheses) +
Sub391 `midCount_growth285` (`|A'| ≤ p`, `A` nonempty). -/
theorem packaging285_of_any287 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    Packaging285 (A := A) D' ρ' x := by
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'⟩ :=
    packaging282_of_any (A := A) D' ρ' x
  have hAne : A.Nonempty :=
    (Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens).2
  have hA'cardNat : A'.card
      = (Erdos787Analytic.Sub333Rank1Succ.translateBack272
          (A.image (castP276 p)) (bohrSet D' ρ') x).card := by
    exact_mod_cast hAcard
  have hmlep : A'.card ≤ p := by
    rw [hA'cardNat]
    refine le_trans (Finset.card_le_card
      (Erdos787Analytic.Sub333Rank1Succ.translateBack272_subset272 _ _ _)) ?_
    have hh := Finset.card_le_univ (bohrSet D' ρ')
    rwa [ZMod.card p] at hh
  exact ⟨tt, A', hAsub, hAcard, hboxcard, hdensA',
    midCount_growth285 hAne hmlep⟩

/-- **`Bsize281` for Sanders pieces at `p ≤ 4N`** (Sub380
`bsize282_sanders` at Bertrand range): Chang at `1/4` gives
`|D'| ≤ 32(d0+2)` from `log(p/|A|) ≤ log(4·2^{d0}) ≤ d0+2`
(the only place `p ≤ (5/2)N` was used; `log 4 ≤ 2` suffices);
the rest of the Sub380 proof is unchanged. -/
theorem bsize287_sanders {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ))
    {D' : Finset (AddChar (ZMod p) ℂ)} (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    {ρ' : ℝ} (hρ'eq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := by
  classical
  obtain ⟨hNpos, hAne⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  have hScard : (A.image (castP276 p)).card = A.card :=
    card_castP276 hsub hpgt
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  have hμeq : density261 A (box261 Ns) = (A.card : ℝ) / (Ns 0 : ℝ) := by
    unfold density261
    rw [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274]
  have hAN : (2 : ℝ) ^ (-d0) * (Ns 0 : ℝ) ≤ (A.card : ℝ) := by
    have hh := hdens
    rw [hμeq] at hh
    exact (le_div_iff₀ hNposR).mp hh
  have hpowinv : (2 : ℝ) ^ d0 * (2 : ℝ) ^ (-d0) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hNA : (Ns 0 : ℝ) ≤ (2 : ℝ) ^ d0 * (A.card : ℝ) := by
    calc (Ns 0 : ℝ) = (2 : ℝ) ^ d0 * ((2 : ℝ) ^ (-d0) * (Ns 0 : ℝ)) := by
          rw [← mul_assoc, hpowinv, one_mul]
      _ ≤ (2 : ℝ) ^ d0 * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hAN
            (Real.rpow_nonneg (by norm_num) _)
  have hpAle : (p : ℝ) / (A.card : ℝ) ≤ 4 * (2 : ℝ) ^ d0 := by
    rw [div_le_iff₀ hAposR]
    calc (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := hp4
      _ ≤ 4 * ((2 : ℝ) ^ d0 * (A.card : ℝ)) := by linarith [hNA]
      _ = (4 * (2 : ℝ) ^ d0) * (A.card : ℝ) := by ring
  have hlogple : Real.log ((p : ℝ) / (A.card : ℝ)) ≤ d0 + 2 := by
    calc Real.log ((p : ℝ) / (A.card : ℝ))
        ≤ Real.log (4 * (2 : ℝ) ^ d0) :=
          Real.log_le_log (div_pos hpposR hAposR) hpAle
      _ = Real.log (4 : ℝ) + d0 * Real.log 2 := by
          rw [Real.log_mul (by norm_num)
            (Real.rpow_pos_of_pos (by norm_num) d0).ne',
            Real.log_rpow (by norm_num)]
      _ ≤ 2 + d0 := by
          have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
            linarith [Real.log_two_lt_d9]
          have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
            have hh : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
              push_cast
              ring
            rw [hh]
            linarith
          have h3 : d0 * Real.log 2 ≤ d0 := by
            have hh := mul_le_mul_of_nonneg_left hlog2le hd0
            simpa using hh
          linarith
      _ = d0 + 2 := by ring
  have hChang := card_mul_sq_le_two_mul_log_of_dissociated hSne hDdis
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) hDspec
  rw [ZMod.card p, hScard] at hChang
  have hdle : (D'.card : ℝ) ≤ 32 * (d0 + 2) := by
    norm_num at hChang
    linarith [hChang, hlogple]
  have hdnn : (0 : ℝ) ≤ (D'.card : ℝ) := Nat.cast_nonneg _
  have hρ'pos : 0 < ρ' := by rw [hρ'eq]; positivity
  have hρ'le2 : ρ' ≤ 2 := by
    rw [hρ'eq]
    have h1 : (1 : ℝ) / (4 * ((D'.card : ℝ) + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [hdnn])
    linarith
  have hsize0 := pow_card_mul_le_card_bohrSet (Γ := D') (ρ := ρ')
    hρ'pos.le hρ'le2
  rw [ZMod.card p] at hsize0
  have hlossge : (1000 : ℝ) * (d0 + 2) ^ 10 + 1
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 := by
    rw [loss361_eq_loss269281,
      Erdos787Analytic.Sub345Rank1Realize.loss269_one_eq274]
    have ht1 : (1000 : ℝ) * (d0 + 2) ^ 10 ≤ C10 * (d0 + 2) ^ 10 :=
      mul_le_mul_of_nonneg_right hC10 (pow_nonneg (by linarith) 10)
    have ht2 : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * 2 :=
      mul_nonneg (mul_nonneg hCd2 (pow_nonneg (by linarith) 2)) (by norm_num)
    have ht3 : (0 : ℝ) ≤ Cr * 2 := mul_nonneg hCr (by norm_num)
    linarith
  have hDd : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hlogargnn : (0 : ℝ) ≤ Real.logb 2 (40 * ((D'.card : ℝ) + 1)) :=
    Real.logb_nonneg (by norm_num) (by linarith [hdnn])
  have h1320 : Real.logb 2 (1320 : ℝ) ≤ 11 := by
    calc Real.logb 2 (1320 : ℝ) ≤ Real.logb 2 (2048 : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 11 := by
          rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
  have hlogDd : Real.logb 2 (d0 + 2) ≤ 2 * (d0 + 2) :=
    logb2_le_two_mul282 (by linarith)
  have hlogargle : Real.logb 2 (40 * ((D'.card : ℝ) + 1)) ≤ 11 + 2 * (d0 + 2) := by
    calc Real.logb 2 (40 * ((D'.card : ℝ) + 1))
        ≤ Real.logb 2 (1320 * (d0 + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith [hdnn])
            (by linarith [hdle, hDd])
      _ = Real.logb 2 (1320 : ℝ) + Real.logb 2 (d0 + 2) :=
          Real.logb_mul (by norm_num) (by linarith)
      _ ≤ 11 + 2 * (d0 + 2) := add_le_add h1320 hlogDd
  have hprod : (D'.card : ℝ) * Real.logb 2 (40 * ((D'.card : ℝ) + 1))
      ≤ (32 * (d0 + 2)) * (11 + 2 * (d0 + 2)) :=
    mul_le_mul hdle hlogargle hlogargnn (by linarith [hd0])
  have hDd8 : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hDd 8
  have hDd9 : (512 : ℝ) ≤ (d0 + 2) ^ 9 := by
    calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
      _ ≤ (d0 + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) hDd 9
  have hA256 : (256 : ℝ) * (d0 + 2) ^ 2 ≤ (d0 + 2) ^ 10 := by
    calc (256 : ℝ) * (d0 + 2) ^ 2 ≤ (d0 + 2) ^ 8 * (d0 + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hDd8 (pow_nonneg (by linarith) 2)
      _ = (d0 + 2) ^ 10 := by ring
  have hB512 : (512 : ℝ) * (d0 + 2) ≤ (d0 + 2) ^ 10 := by
    calc (512 : ℝ) * (d0 + 2) ≤ (d0 + 2) ^ 9 * (d0 + 2) :=
          mul_le_mul_of_nonneg_right hDd9 (by linarith)
      _ = (d0 + 2) ^ 10 := by ring
  have hpoly : (32 * (d0 + 2)) * (11 + 2 * (d0 + 2))
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 := by
    have hexpand : (32 * (d0 + 2)) * (11 + 2 * (d0 + 2))
        = 64 * (d0 + 2) ^ 2 + 352 * (d0 + 2) := by ring
    rw [hexpand]
    linarith [hA256, hB512, hlossge]
  have hlogbloss : (D'.card : ℝ) * Real.logb 2 (40 * ((D'.card : ℝ) + 1))
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 :=
    le_trans hprod hpoly
  have hXnn : (0 : ℝ) < 40 * ((D'.card : ℝ) + 1) := by linarith [hdnn]
  have hkey : (40 * ((D'.card : ℝ) + 1)) ^ D'.card
      ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1 + 1) := by
    have hlogpow : Real.logb 2 ((40 * ((D'.card : ℝ) + 1)) ^ D'.card)
        ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 := by
      rw [Real.logb_pow]
      exact hlogbloss
    exact (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hXnn _)).mp hlogpow
  have hInv : (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
        Csize C10 Cd2 Cr d0 1 + 1))
      ≤ ((40 * ((D'.card : ℝ) + 1)) ^ D'.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (pow_pos hXnn _) hkey
  have hρ'10 : ρ' / 10 = (40 * ((D'.card : ℝ) + 1))⁻¹ := by
    have hd1 : ((D'.card : ℝ) + 1) ≠ 0 := by positivity
    rw [hρ'eq]
    field_simp
    ring
  have hρ'pow : (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
        Csize C10 Cd2 Cr d0 1 + 1)) ≤ (ρ' / 10) ^ D'.card := by
    rw [hρ'10, inv_pow]
    exact hInv
  have hNleP2 : (Ns 0 : ℝ) ≤ (p : ℝ) / 2 := by
    have hh : ((2 * Ns 0 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    push_cast at hh
    linarith
  unfold Bsize281
  rw [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274]
  calc (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1)) * (Ns 0 : ℝ)
      ≤ (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1)) * ((p : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hNleP2 (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1 + 1)) * (p : ℝ) := by
        rw [show (-(Erdos787Analytic.Sub361Capstone6.loss270
              Csize C10 Cd2 Cr d0 1 + 1))
            = (-(Erdos787Analytic.Sub361Capstone6.loss270
              Csize C10 Cd2 Cr d0 1)) + (-1) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
        ring
    _ ≤ ((ρ' / 10) ^ D'.card) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hρ'pow hpposR.le
    _ ≤ ((bohrSet D' ρ').card : ℝ) := hsize0

/-- **Sanders subcase of packaging at `p ≤ 4N` is a theorem**
(at the 278 constants): `Packaging285 ∧ Bsize281` for dissociated
`Spec_{1/4}` pieces with the `ρ'` formula.  This is Sub398
`packaging286_and_bsize286` with `hp25` weakened to `hp4`. -/
theorem packaging287_and_bsize287_sanders {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ))
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    (hρeq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Packaging285 (A := A) D' ρ' x ∧
      Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') :=
  ⟨packaging285_of_any287 hdens D' ρ' x,
    bsize287_sanders C10_278_ge_1000_285 Cd2_278_nonneg Cr_278_nonneg
      hd0 hsub hdens hpgt hp4 hDdis hDspec hρeq⟩

/-- **Isolated off-spectrum `Bsize281` input** (the precise content
of `Packaging287Amended` beyond the Sanders theorem): `Bsize281`
for arising pieces that are *not* Sanders pieces
(`¬ ∀ γ ∈ D', (1/4) ≤ ‖μ̂γ‖` — e.g. the `¬dom` off-spectrum piece,
whose frequencies lie in the complement spectrum).  Not supplied
by Sub293 (size bound insufficient, §2) nor by Chang at `1/4`. -/
def NonsandersBsize287 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 4 * (Ns 0 : ℝ) →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        (¬ ∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- **Restricted packaging input `Packaging287Amended`** (278 constants,
Bertrand range): growth packaging + `Bsize281` for every *arising*
piece (dissociated, `ρ' = 1/(4(|D'|+1))`) at `p ∈ (2N,4N]`.
Restriction to arising pieces is essential (unrestricted ∀-piece
`Bsize281` is false, Sub380 §1). -/
def Packaging287Amended : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 4 * (Ns 0 : ℝ) →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Packaging285 (A := A) D' ρ' x ∧
          Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- `Packaging287Amended` modulo exactly `NonsandersBsize287`:
the packaging clause is a theorem for all pieces (§4 first
theorem), the Sanders `Bsize281` clause is a theorem (§4), so the
input reduces precisely to the non-Sanders `Bsize281` clause. -/
theorem packaging287Amended_of_nonsanders287
    (hB : NonsandersBsize287) : Packaging287Amended := by
  intro d0 hd0 Ns A hsub hdens p _ hpgt hp4 D' ρ' x hDdis hρeq
  refine ⟨packaging285_of_any287 hdens D' ρ' x, ?_⟩
  by_cases hspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖
  · exact bsize287_sanders C10_278_ge_1000_285 Cd2_278_nonneg
      Cr_278_nonneg hd0 hsub hdens hpgt hp4 hDdis hspec hρeq
  · exact hB hd0 hsub hdens hpgt hp4 D' ρ' x hDdis hρeq hspec

/-! ## §5. Amended Roth statement, discharge, consumption, small-`N` -/

/-- **Amended Roth input `RothInput287`**: `RothInput271` (Sub329
verbatim antecedents: `μ ≤ 1/2`, non-diagonal) with the successor
amended from `StepProps269` (density `(1+1/1024)μ`) to
`StepProps275` (density `(1/4)μ`, Sub351). -/
def RothInput287 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c'

/-- **`RothInput287` modulo record signs** (generic constants):
the successor branch always holds (Sub351
`exists_step275_of_config275`; Bertrand prime `p ∈ (2N,4N]` and
(iii-W270) are used inside that proof, in-tree).  This is Sub357
`hRank1Needed276` restated. -/
theorem rothInput287_of_signs287 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    RothInput287 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens _ _
  exact Or.inr (exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens)

/-- **`rothInput271_discharge287_uncond`**: `RothInput287` at the
278 constants, no `N0`, no packaging hypothesis (record signs are
theorems: `C10_278_nonneg`, `Cd2_278_nonneg`, `Cr_278_nonneg`). -/
theorem rothInput271_discharge287_uncond :
    RothInput287 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) :=
  rothInput287_of_signs287 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg

/-- **`rothInput271_discharge287`** (requested interface): the
amended discharge modulo `Packaging287Amended` (restricted
packaging at Bertrand range, §4).  The packaging hypothesis is
genuinely unused — `rothInput271_discharge287_uncond` is the
stronger statement; packaging is consumed only by the informative
`StepProps285` route of §6, which needs `p ≤ (5/2)N` beyond
Bertrand.  Bertrand (ii) is used inside the Sub351 successor
proof (§1 reproves the prime supply). -/
theorem rothInput271_discharge287 (_hPack287 : Packaging287Amended) :
    RothInput287 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) :=
  rothInput271_discharge287_uncond

/-- **Consumed form** (Sub397 small-`N` output shape at the 278
constants): `KM ∨ genuine Step270 ∨ Step275 ∨ Many(1/4)`.
The genuine-`Step270` disjunct is present for interface
compatibility with `step280_rank1_286` but is not the branch used:
the proof lands in the `StepProps275` disjunct
(`step275succ285`, Sub395). -/
def RothConsumed287 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', Erdos787Analytic.Sub395Capstone12.StepProps270
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩

/-- Consumed form modulo `Packaging287Amended` (unused, cf.
`rothInput271_discharge287`): lands in the `StepProps275` disjunct
at every `N`, in particular in the small-`N` branch. -/
theorem rothConsumed287_of_packaging287 (_hPack287 : Packaging287Amended) :
    RothConsumed287 := by
  intro d0 hd0 Ns A hsub hdens _ _
  exact Or.inr (Or.inr (Or.inl (step275succ285 hd0 hsub hdens)))

/-- `ManyPropsWeak (1/4) ⇒ KM` conversion (Sub395
`manyKM285_of_many14`, the Sub397 manyKM285 form). -/
theorem manyKM287_of_many14 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hm : ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM285_of_many14 hd0 hm

/-- **Small-`N` branch form** (Sub397 `step280_rank1_286` output
shape, `Ns 0 < N0_279` antecedent kept but unused — the amended
successor is available at every `N`): `KM ∨ genuine Step270 ∨
Step275`, modulo `Packaging287Amended` (unused). -/
theorem smallN_branch287 (_hPack287 : Packaging287Amended) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      2 < density261 A (box261 Ns) * (A.card : ℝ) →
      Ns 0 < N0_279 →
      Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A ∨
      (∃ c', Erdos787Analytic.Sub395Capstone12.StepProps270
        (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
        (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
      (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
        (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
        (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') := by
  intro d0 hd0 Ns A hsub hdens _ _ _
  exact Or.inr (Or.inr (step275succ285 hd0 hsub hdens))

/-- **Small-`N` absorb arithmetic** (`Ns 0 ≤ 4 ⇒ Absorb282` at the
278 constants): `μ|A| ≤ |A| ≤ Ns 0 ≤ 4 ≤ 2^{C0total278·(d0+2)^12}`
(`C0total278 ≥ 2`, `(d0+2)^12 ≥ 1`).  Recorded for the assignment's
`N ≤ 4` case; the Bertrand/Sub351 route needs no case split. -/
theorem absorb_of_le_four287 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns) (hN : Ns 0 ≤ 4) :
    Absorb282 C0total278 d0 Ns A := by
  have hAcardle : A.card ≤ Ns 0 := by
    have h := Finset.card_le_card hsub
    rwa [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274] at h
  by_cases hN0 : Ns 0 = 0
  · have hA0 : A.card = 0 := by omega
    unfold Absorb282
    rw [mu277_eq_div277, hA0]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Real.rpow_nonneg (by norm_num) _
  · have hNpos : 0 < Ns 0 := by omega
    have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
    have hle1 : (A.card : ℝ) / (Ns 0 : ℝ) ≤ 1 :=
      (div_le_one hNposR).mpr (by exact_mod_cast hAcardle)
    have hprod : (A.card : ℝ) / (Ns 0 : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ) := by
      calc (A.card : ℝ) / (Ns 0 : ℝ) * (A.card : ℝ)
          ≤ 1 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
        _ = (A.card : ℝ) := one_mul _
    have hcard4 : (A.card : ℝ) ≤ 4 := by
      exact_mod_cast le_trans hAcardle hN
    have hC2 : (2 : ℝ) ≤ C0total278 := C0total278_ge_two280
    have hpow1 : (1 : ℝ) ≤ (d0 + 2) ^ 12 := one_le_pow₀ (by linarith)
    have hE : (2 : ℝ) ≤ C0total278 * (d0 + 2) ^ 12 := by
      have h := mul_le_mul hC2 hpow1 zero_le_one (by linarith)
      linarith
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hRHS : (4 : ℝ) ≤ (2 : ℝ) ^ (C0total278 * (d0 + 2) ^ 12) := by
      rw [h4eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    unfold Absorb282
    rw [mu277_eq_div277]
    linarith [hprod, hcard4, hRHS]

/-- Small-`N` KM terminal via absorption (`Ns 0 ≤ 4`, Sub395
`manyKM285_of_absorb285`). -/
theorem km_of_le_four287 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns) (hN : Ns 0 ≤ 4) :
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM285_of_absorb285 (absorb_of_le_four287 hd0 hsub hN)

/-- **Seq consumption note** (Sub397 `seq286_exists` pattern):
`StepProps275` successors feed the Sub378 `Rank1State282`
iteration (`seq 0` = initial config, `d_j = d0 + 2j` inside
`WeakSucc277` steps; cf. Sub378 `iter_terminal_diag282`).
So the amended small-`N` branch (`StepProps275` in place of
genuine `Step270`) is accepted by the `seqCfg`-style iteration. -/
theorem seq287_exists {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, Erdos787Analytic.Sub351Rank1Form.StepProps275
        (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
        (Cd2 := Cd2_278) (Cr := Cr_278) (seq j).d
        ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns, (seq (j + 1)).A⟩ :=
  Erdos787Analytic.Sub397SmallRoth283Full.seq286_exists hd0 hsub hdens

/-! ## §6. Informative `StepProps285` route: exact extra hypothesis
beyond Bertrand is `p ≤ (5/2)N` -/

/-- **`StepProps285` route at a `(5/2)N` prime** (278 constants,
modulo `Packaging287Amended`): `¬dom` ⇒ growth successor at
`L = lossMid285 p` (off-spectrum `3α ≥ (6/5)μ`, Sub364 threshold,
packaged by `Packaging287Amended` — here the non-Sanders `Bsize281`
clause is genuinely consumed); dom-high (`sf ≥ 3589/512`) ⇒ same
via the Sanders piece (Sub381 `dom_dens_gain283`); dom-low ⇒
`StepProps275` (Sub377 `dom_case_step275_282`, no `p`-range).
Compare §2: at Bertrand range alone (`p ≤ 4N`) the first two
branches fail the `(1+1/1024)μ` density (and the compressed size
factor), so `hp25` — in-tree supplied only for `N ≥ N0_279`
(`PrimeSupply286`) — is an extra hypothesis beyond Bertrand. -/
theorem step285_route287 (hPack287 : Packaging287Amended)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2) :
    (∃ (L : ℝ) (c' : Cfg265),
      Erdos787Analytic.Sub391DomPackaging.StepProps285
        (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
        (Cd2 := Cd2_278) (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨hNpos, hAne⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ) := by linarith [hp25, hNposR.le]
  by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · by_cases hspec : (3589 / 512 : ℝ)
        ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
    · obtain ⟨D', ρ', x, hDdis, -, hρeq, hg, -⟩ :=
        dom_dens_gain283 hsub hdens hpgt hp25 hspec
      obtain ⟨hpack285, hBsize⟩ :=
        hPack287 hd0 hsub hdens hpgt hp4 D' ρ' x hDdis hρeq
      obtain ⟨c', hc'⟩ :=
        step285_of_packaging285 hd0 hsub hdens hg hpack285 hBsize
      exact Or.inl ⟨lossMid285 p, c', hc'⟩
    · exact Or.inr (dom_case_step275_282 C10_278_nonneg Cd2_278_nonneg
        Cr_278_nonneg hd0 hsub hdens hμle hndiag hpgt hdom)
  · have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
    obtain ⟨D', ρ', x, hDdis, hρeq, -, -, -, -, hdens3, -⟩ :=
      sanders_step_offspec263 hSne hdom
    rw [alpha_eq281 hsub hNpos hpgt] at hdens3
    have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
    have hpposR : (0 : ℝ) < (p : ℝ) := by
      have hh : 0 < p := by omega
      exact_mod_cast hh
    have hgneed :=
      Erdos787Analytic.Sub364Roth277.needed_le_three_mul_alpha_of_p_le_five_half278
        hμpos hNposR hpposR hp25
    have hg : (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
      le_trans hgneed hdens3
    obtain ⟨hpack285, hBsize⟩ :=
      hPack287 hd0 hsub hdens hpgt hp4 D' ρ' x hDdis hρeq
    obtain ⟨c', hc'⟩ :=
      step285_of_packaging285 hd0 hsub hdens hg hpack285 hBsize
    exact Or.inl ⟨lossMid285 p, c', hc'⟩

end Erdos787Analytic.Sub403Roth271

#print axioms Erdos787Analytic.Sub403Roth271.bertrand_prime287
#print axioms Erdos787Analytic.Sub403Roth271.dom_step270_threshold_four287
#print axioms Erdos787Analytic.Sub403Roth271.bertrand_routing287
#print axioms Erdos787Analytic.Sub403Roth271.bsize287_sanders
#print axioms Erdos787Analytic.Sub403Roth271.packaging287_and_bsize287_sanders
#print axioms Erdos787Analytic.Sub403Roth271.packaging287Amended_of_nonsanders287
#print axioms Erdos787Analytic.Sub403Roth271.rothInput271_discharge287_uncond
#print axioms Erdos787Analytic.Sub403Roth271.rothInput271_discharge287
#print axioms Erdos787Analytic.Sub403Roth271.rothConsumed287_of_packaging287
#print axioms Erdos787Analytic.Sub403Roth271.absorb_of_le_four287
#print axioms Erdos787Analytic.Sub403Roth271.seq287_exists
#print axioms Erdos787Analytic.Sub403Roth271.step285_route287
