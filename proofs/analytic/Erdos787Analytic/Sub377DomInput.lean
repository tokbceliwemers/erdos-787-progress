import Erdos787Analytic.Sub376RothDichotomy

/-!
# Sub282: `DomInput281` amended form (scratch only)

Scratch: `C:\Temp\opencode\sub282_dominput.lean`, report
`C:\Temp\opencode\sub282_dominput.md`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub282_dominput.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub377DomInput`.

## Verdict on the verbatim `DomInput281` (Sub376, §6)

Verbatim `DomInput281`: at every prime `p` with `2N < p` (box card is
`N := Ns 0`, since `card_box261_one274`), in the dom case
`compFourth < (1/2) * specFourth` at `S = A.image (castP276 p)`,
either `specFourth S (1/4) ≥ 3589/512` or `ManyPropsWeak (1/4)`.
This statement is **not** proved here, and the route proposed for it
cannot close in the middle regime:

* Dom spectrum step (Sub376 `dom_bohr_gain281`): some Bohr piece has
  `dens127 ≥ α * (1 + (specFourth - 1)/4)`, `α = μN/p`
  (`dom_gain_alpha_mu282` below).
* At the `StepProps270` density scale `(1+1/1024)μ` this reaches the
  target uniformly over `p ≤ (5/2)N` iff `specFourth ≥ 3589/512`
  (`threshold_iff282`, Sub376 `dom_gain_needed_of_spec_large281`),
  and at the endpoint `p = (5/2)N` the bound is *strictly below*
  target for every `specFourth < 3589/512`
  (`dom_gain_lt_needed_at_endpoint282`).  Given only `p > 2N`,
  `specFourth ≤ 641/128` already forces the bound below target
  (Sub376 `dom_gain_lt_needed_of_spec_small281`).
  Domination + Cauchy–Schwarz gives only
  `(2/3)(p/|S|²) < specFourth` (Sub376 `specFourth_lower_of_dom281`),
  `< 5/6` in the non-diagonal regime — nowhere near `641/128`.
* `dom ⇒ Many(1/4)` is false (Sub376 `dom_without_many281`, digit
  family).  Note precisely: the tree formally refutes the implication
  `dom ⇒ Many`; it does **not** formalize an upper bound
  `specFourth S276 < 3589/512`, so the verbatim disjunction
  `DomInput281` is not formally refuted by tree lemmas alone.  What
  is refuted is every argument for it through the
  `α(1+(sf-1)/4)` bound in the middle regime
  `sf ∈ [1, 3589/512)`.

## Amended form proved here

`DomInput281Amended282`: same rank-1 hypotheses (`μ ≤ 1/2`,
`μ|A| > 2`, dom at `p > 2N`), conclusion
`ManyPropsWeak (1/4) ∨ ∃ c', StepProps275 … c'` (density `(1/4)μ`).
Proved modulo the record signs `0 ≤ C10, Cd2, Cr` — and, in the
requested form `DomInput281_amended281`, also modulo Sub376's exact
`PackagingInput281`.  Honest bookkeeping: `PackagingInput281` is
**not used**; the stronger `DomInput281_amended281_uncond282` drops
it.  The successor is Sub376 `step275_successor281` (Sub351,
`ZMod p × ZMod 2` sign-character route, `|A'| = |A|`, density
`|A|/p ≥ μ/4`), available in *all* regimes, dom included.  The Bohr
route of §2 only delivers the density inequality
`dens127 ≥ μ/4` after packaging (`packaged_density_ge_quarter282`);
by itself it does not close the `StepProps275` *size* clause, whose
lower-bound chain carries the extra factor
`(N/p)(1+(sf-1)/4) < 1` in the middle regime
(`size_factor_iff282` at the endpoint).  Packaging remains essential
only at the `(1+1/1024)` / `StepProps270` scale
(Sub376 `step270_of_packaging281`).

Sibling check: `C:\Temp\opencode\sub282_packaging.lean` was absent at
writing time, and sibling scratch modules are not importable into the
lake tree anyway; `PackagingInput281` is therefore taken in its exact
Sub376 form as a hypothesis.

Concrete middle-regime witness: the digit family has dom and
`¬Many(1/4)`, yet a genuine `StepProps269` successor by shrinking
`243 → 123` at zero constants (`step269_A276_successor281`), hence a
`StepProps275` successor (`A276_step275_successor282`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub364Roth277
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub376RothDichotomy

namespace Erdos787Analytic.Sub377DomInput

/-! ## §1. Pure threshold arithmetic -/

/-- `α = μN/p ≥ μ/4` when `p ≤ 4N` (Bertrand range of Sub351). -/
theorem alpha_ge_quarter_mu282 {μ N p : ℝ} (hμ : 0 ≤ μ) (_hN : 0 < N)
    (hp : 0 < p) (hp4 : p ≤ 4 * N) : μ / 4 ≤ μ * N / p := by
  have hNp : (1 : ℝ) / 4 ≤ N / p := by
    rw [le_div_iff₀ hp]
    linarith [hp4]
  calc μ / 4 = μ * (1 / 4) := by ring
    _ ≤ μ * (N / p) := mul_le_mul_of_nonneg_left hNp hμ
    _ = μ * N / p := by ring

/-- `α = μN/p ≥ (2/5)μ` when `p ≤ (5/2)N` (large-prime range). -/
theorem alpha_ge_two_fifths_mu282 {μ N p : ℝ} (hμ : 0 ≤ μ) (_hN : 0 < N)
    (hp : 0 < p) (hp25 : p ≤ 5 * N / 2) : (2 / 5) * μ ≤ μ * N / p := by
  have hNp : (2 : ℝ) / 5 ≤ N / p := by
    rw [le_div_iff₀ hp]
    linarith [hp25]
  calc (2 / 5) * μ = μ * (2 / 5) := by ring
    _ ≤ μ * (N / p) := mul_le_mul_of_nonneg_left hNp hμ
    _ = μ * N / p := by ring

/-- Exact worst-case threshold at `p = (5/2)N`:
`(2/5)(1 + (sf-1)/4) ≥ 1025/1024` iff `sf ≥ 3589/512`. -/
theorem threshold_iff282 {sf : ℝ} :
    (1025 / 1024 : ℝ) ≤ (2 / 5) * (1 + (sf - 1) / 4)
      ↔ (3589 / 512 : ℝ) ≤ sf := by
  constructor <;> intro h <;> linarith

/-- Size-clause threshold at the endpoint (for the report's
bookkeeping): the factor `(N/p)(1+(sf-1)/4)` at `p = (5/2)N` is
`< 1` iff `sf < 7`. -/
theorem size_factor_iff282 {sf : ℝ} :
    (2 / 5) * (1 + (sf - 1) / 4) < 1 ↔ sf < 7 := by
  constructor <;> intro h <;> linarith

/-- **Endpoint insufficiency:** at `p = (5/2)N` the dom bound
`α(1+(sf-1)/4)` is `< (1+1/1024)μ` for every `sf < 3589/512`
(and `sf ≥ 1`).  So the middle regime `sf ∈ [1, 3589/512)` cannot
reach the `StepProps270` density scale through this bound at the
endpoint prime. -/
theorem dom_gain_lt_needed_at_endpoint282 {μ N sf : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (_hsf1 : (1 : ℝ) ≤ sf)
    (hsf : sf < 3589 / 512) :
    (μ * N / (5 * N / 2)) * (1 + (sf - 1) / 4) < (1 + 1 / 1024) * μ := by
  have hfact : 1 + (sf - 1) / 4 < 5125 / 2048 := by linarith
  have hpos : (0 : ℝ) < (2 / 5) * μ := mul_pos (by norm_num) hμ
  have hprod := mul_lt_mul_of_pos_left hfact hpos
  have heq : μ * N / (5 * N / 2) = (2 / 5) * μ := by
    field_simp [hN.ne']
  rw [heq]
  have hconst : (2 / 5 : ℝ) * μ * (5125 / 2048) = (1 + 1 / 1024) * μ := by
    ring
  rw [hconst] at hprod
  exact hprod

/-- The dom bound reaches `(1/4)μ` whenever `p ≤ 4N` and `sf ≥ 1`:
`dens127 ≥ α(1+(sf-1)/4) ≥ α ≥ μ/4`.  Pure real arithmetic. -/
theorem quarter_mu_le_of_dom_gain282 {μ N p dens sf : ℝ}
    (hμ : 0 ≤ μ) (hN : 0 < N) (hp : 0 < p) (hp4 : p ≤ 4 * N)
    (hsf : (1 : ℝ) ≤ sf)
    (hgain : (μ * N / p) * (1 + (sf - 1) / 4) ≤ dens) :
    μ / 4 ≤ dens := by
  have hα := alpha_ge_quarter_mu282 hμ hN hp hp4
  have hαnn : (0 : ℝ) ≤ μ * N / p :=
    div_nonneg (mul_nonneg hμ hN.le) hp.le
  have hfact : (1 : ℝ) ≤ 1 + (sf - 1) / 4 := by linarith
  have hle : μ * N / p ≤ (μ * N / p) * (1 + (sf - 1) / 4) := by
    calc μ * N / p = (μ * N / p) * 1 := (mul_one _).symm
      _ ≤ (μ * N / p) * (1 + (sf - 1) / 4) :=
          mul_le_mul_of_nonneg_left hfact hαnn
  linarith [hα, hle, hgain]

/-- Sufficiency wrapper (Sub376 `dom_gain_needed_of_spec_large281`):
`sf ≥ 3589/512` reaches `(1+1/1024)μ` uniformly over `p ≤ (5/2)N`. -/
theorem dom_gain_needed_of_spec_large282 {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p) (hp25 : p ≤ 5 * N / 2)
    (hspec : (3589 / 512 : ℝ) ≤ spec) :
    (1 + 1 / 1024) * μ ≤ (μ * N / p) * (1 + (spec - 1) / 4) :=
  Erdos787Analytic.Sub376RothDichotomy.dom_gain_needed_of_spec_large281
    hμ hN hp0 hp25 hspec

/-- Necessity wrapper (Sub376 `dom_gain_lt_needed_of_spec_small281`):
`sf ≤ 641/128` forces the dom bound `< (1+1/1024)μ` given only
`p > 2N`. -/
theorem dom_gain_lt_needed_of_spec_small282 {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 2 * N < p)
    (hspec1 : (1 : ℝ) ≤ spec) (hspec : spec ≤ 641 / 128) :
    (μ * N / p) * (1 + (spec - 1) / 4) < (1 + 1 / 1024) * μ :=
  Erdos787Analytic.Sub376RothDichotomy.dom_gain_lt_needed_of_spec_small281
    hμ hN hp hspec1 hspec

/-! ## §2. Dom Bohr gain in `α`-form -/

/-- **Dom gain, `α`-form.**  From Sub376 `dom_bohr_gain281` +
`specFourth_le281`: some Bohr piece satisfies
`dens127 ≥ α * (1 + (specFourth - 1)/4)` with
`α = |S| / |ZMod p|`, plus the usual weak Bohr size bound. -/
theorem dom_gain_alpha282 {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      ((S.card : ℝ) / (Fintype.card (ZMod p) : ℝ))
          * (1 + (specFourth S (1 / 4 : ℝ) - 1) / 4)
        ≤ dens127 S (bohrSet D' ρ') x ∧
      (bohrSet D' ρ').Nonempty ∧
      (((ρ' / 10) ^ D'.card) * (p : ℝ)
        ≤ ((bohrSet D' ρ').card : ℝ)) := by
  obtain ⟨D', ρ', x, hdensgain, hspecle, hBne, hsize⟩ :=
    Erdos787Analytic.Sub376RothDichotomy.dom_bohr_gain281 hS
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (Fintype.card (ZMod p) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum : specFourth S (1 / 4 : ℝ) - 1
      ≤ ∑ ψ ∈ Erdos787Analytic.Sub376RothDichotomy.specExcl281 S,
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
    linarith [hspecle]
  refine ⟨D', ρ', x, ?_, hBne, hsize⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hαnn) hdensgain
  linarith [hsum]

/-- **Dom gain in density form `α = μN/p`.**  Rank-1 version:
`dens127 ≥ (μN/p)(1+(sf-1)/4)` for some piece, and `1 ≤ sf`. -/
theorem dom_gain_alpha_mu282 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ))
          * (1 + (specFourth (A.image (castP276 p)) (1 / 4 : ℝ) - 1) / 4)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
      (1 : ℝ) ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ) ∧
      (bohrSet D' ρ').Nonempty ∧
      (((ρ' / 10) ^ D'.card) * (p : ℝ)
        ≤ ((bohrSet D' ρ').card : ℝ)) := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hgain, hBne, hsize⟩ := dom_gain_alpha282 hSne
  rw [Erdos787Analytic.Sub376RothDichotomy.alpha_eq281 hsub hNpos hpgt]
    at hgain
  exact ⟨D', ρ', x, hgain, one_le_specFourth263 hSne, hBne, hsize⟩

/-! ## §3. Packaging density conversion (density clause only) -/

/-- Under the `Packaging281` cardinal identifications
(`|box tt| = |B'|`, `|A'| = |translateBack|`), the packaged density
equals `dens127`: `density261 A' (box261 tt) = dens127 S B' x`.
This is the density computation inside Sub376
`step270_of_packaging281`. -/
theorem packaged_density_eq_dens127282 {p : ℕ} [NeZero p]
    {A : Finset (Fin 1 → ℤ)}
    {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ} {x : ZMod p}
    {tt : Fin 1 → ℕ} {A' : Finset (Fin 1 → ℤ)}
    (hAcard : (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ))
    (hboxcard : ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ)) :
    density261 A' (box261 tt)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
  unfold density261
  rw [hAcard, hboxcard, dens127_eq_translateBack272]

/-- **Packaged density `≥ (1/4)μ` via the dom bound** (density clause
only): with `p ≤ 4N`, `sf ≥ 1` automatic, the packaged density is
`dens127 ≥ α(1+(sf-1)/4) ≥ μ/4`.  This does **not** by itself give a
`StepProps275` successor: the size clause would need the extra
factor `(N/p)(1+(sf-1)/4) ≥ 1` (see `size_factor_iff282`), which the
middle regime does not supply.  The full successor in §4 comes from
Sub351, not from this piece. -/
theorem packaged_density_ge_quarter282 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp4 : (p : ℝ) ≤ 4 * (Ns 0 : ℝ))
    {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ} {x : ZMod p}
    {tt : Fin 1 → ℕ} {A' : Finset (Fin 1 → ℤ)}
    (hAcard : (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ))
    (hboxcard : ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ))
    (hgain : (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ))
        * (1 + (specFourth (A.image (castP276 p)) (1 / 4 : ℝ) - 1) / 4)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x) :
    (1 / 4 : ℝ) * density261 A (box261 Ns) ≤ density261 A' (box261 tt) := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) :=
    density261_nonneg A _
  have hsf1 : (1 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ) :=
    one_le_specFourth263 (hAne.image _)
  have hq := quarter_mu_le_of_dom_gain282 hμnn hNposR hpposR hp4 hsf1 hgain
  rw [packaged_density_eq_dens127282 hAcard hboxcard]
  linarith [hq]

/-! ## §4. Amended `DomInput281`: `Many(1/4) ∨ StepProps275` successor -/

/-- **Amended dom input** (`DomInput281` with the `StepProps270`
successor replaced by the `StepProps275` successor at density
`(1/4)μ`).  Hypotheses verbatim from Sub376 `DomInput281`:
rank-1, `2^{-d0} ≤ μ ≤ 1/2`, `2 < μ|A|`, `p > 2N`, dom at
`S = A.image (castP276 p)`. -/
def DomInput281Amended282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
        < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) →
      Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
      ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
        d0 ⟨1, Ns, A⟩ c'

/-- **Amended `DomInput281`, unconditional modulo record signs.**
In the dom case (in fact in every regime) the right disjunct holds:
Sub376 `step275_successor281` (Sub351 `exists_step275_of_config275`)
gives a genuine `StepProps275` successor with density `≥ (1/4)μ`,
full `2^{-loss270}` size retention (`|A'| = |A|`), rank step and
midpoint monotonicity.  The given prime `p`, domination, `μ ≤ 1/2`
and non-diagonality are all unused. -/
theorem DomInput281_amended281_uncond282 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    DomInput281Amended282 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens _hμle _hndiag p _inst _hpgt _hdom
  exact Or.inr
    (Erdos787Analytic.Sub376RothDichotomy.step275_successor281
      hC10 hCd2 hCr hd0 hsub hdens)

/-- **`DomInput281_amended281` (requested form): amended dom input
modulo Sub376's `PackagingInput281` (exact form) and the record
signs.**  The packaging hypothesis `_hpack` is genuinely unused —
`DomInput281_amended281_uncond282` shows it is redundant at the
`StepProps275` scale; packaging is essential only for the
`(1+1/1024)` `StepProps270` scale of Sub376
`step270_of_packaging281`. -/
theorem DomInput281_amended281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (_hpack : Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)) :
    DomInput281Amended282 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) :=
  DomInput281_amended281_uncond282 hC10 hCd2 hCr

/-- **Dom case covered by the successor disjunct.**  Specialized
form: at any rank-1 dom configuration (any `p > 2N`), a
`StepProps275` successor exists outright (no `Many` needed, no
`specFourth` threshold, no packaging).  This is the precise sense in
which Sub376 `amended_discharge281` covers the dom case: via the
Sub351 sign-character successor, not via the dom Bohr gain. -/
theorem dom_case_step275_282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (_hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (_hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    {p : ℕ} [NeZero p] (_hpgt : 2 * Ns 0 < p)
    (_hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub376RothDichotomy.step275_successor281
    hC10 hCd2 hCr hd0 hsub hdens

/-- Restatement check: Sub376 `amended_discharge281` is exactly
Sub364's `RothInput278` (`Many(1/4) ∨ StepProps275`), modulo record
signs. -/
theorem amended_discharge282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    Erdos787Analytic.Sub364Roth277.RothInput278 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
  Erdos787Analytic.Sub376RothDichotomy.amended_discharge281
    hC10 hCd2 hCr

/-! ## §5. Digit-family witness: dom, `¬Many`, shrink successor -/

/-- Domination does not give `Many(1/4)` (Sub376
`dom_without_many281`): the digit family is dom in the Roth regime
yet `¬ManyPropsWeak (1/4)`. -/
theorem dom_without_many282 :
    compFourth S276 (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth S276 (1 / 4 : ℝ) ∧
    density261 A276 (box261 Ns276) ≤ 1 / 2 ∧
    2 < density261 A276 (box261 Ns276) * (A276.card : ℝ) ∧
    ¬ Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ :=
  Erdos787Analytic.Sub376RothDichotomy.dom_without_many281

/-- The same digit family nevertheless has a genuine `StepProps275`
successor: Sub376 `step269_A276_successor281` (box shrink
`243 → 123` at zero constants, `d0 = 3`) weakened to the `(1/4)μ`
density clause by Sub351 `step275_of_step269275`.  So in the dom,
`¬Many` case the amended disjunction is realized by its successor
disjunct — already at the stronger `StepProps269` scale for this
concrete family. -/
theorem A276_step275_successor282 :
    ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := 0)
      (Csize := 0) (C10 := 0) (Cd2 := 0) (Cr := 0)
      3 ⟨1, Ns276, A276⟩ c' := by
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub376RothDichotomy.step269_A276_successor281
  exact ⟨c', step275_of_step269275 hc'⟩

end Erdos787Analytic.Sub377DomInput

#print axioms Erdos787Analytic.Sub377DomInput.dom_gain_alpha_mu282
#print axioms Erdos787Analytic.Sub377DomInput.packaged_density_ge_quarter282
#print axioms Erdos787Analytic.Sub377DomInput.DomInput281_amended281_uncond282
#print axioms Erdos787Analytic.Sub377DomInput.DomInput281_amended281
#print axioms Erdos787Analytic.Sub377DomInput.dom_case_step275_282
#print axioms Erdos787Analytic.Sub377DomInput.A276_step275_successor282
