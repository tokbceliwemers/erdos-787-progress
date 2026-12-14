import Erdos787Analytic.Sub377DomInput
import Erdos787Analytic.Sub380Packaging

/-!
# Sub283: `DomInput281` successor conversion (scratch only)

Scratch: `C:\Temp\opencode\sub283_domconv.lean`, report
`C:\Temp\opencode\sub283_domconv.md`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub283_domconv.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub381DomConv`.

## Verdict in one paragraph

Sub277/`step277` needs a genuine Sub361 `StepProps270` successor
(density `(1+1/1024)μ`, and `seqCfg277` consumes *every* field:
density `.2.1` for the invariant/step-count, size `.2.2.2.1` for
termination, midCount `.2.2.2.2` for the terminal bound).  In the dom
case the Sub293 spectrum step gives
`dens127 ≥ α(1+(sf-1)/4)`, `α = μN/p` (tree convention:
`|box261 Ns| = Ns 0 =: N` by `card_box261_one274`, so `α/μ = N/p`,
*not* `(N+1)/p`), `sf := specFourth S (1/4)`, `S = castP276(A)`.

* High regime `sf ≥ 3589/512`, `p ≤ (5/2)N`: the bound reaches
  `(1+1/1024)μ` uniformly (`dom_gain_needed283`, endpoint-sharp by
  Sub377 `threshold_iff282`).  The dom piece from Sub293
  `exists_bohr_density_increment_of_finset263` at
  `E = Spec_{1/4} ∖ {0}` is a *Sanders* piece (dissociated,
  `ρ' = 1/(4(|D'|+1))`, `D'` in the `1/4`-large spectrum), so
  Sub380 `bsize282_sanders` applies to it verbatim
  (`dom_piece_sanders283`, strengthening Sub376
  `dom_bohr_gain281` which discards these fields).  With Sub380
  `packaging282_of_any` (density `= dens127` exactly) this gives a
  `StepProps270NoMid282` successor (`dom_conversion283`).
  A genuine `StepProps270` successor is proved
  (`dom_conversion283_genuine`) modulo exactly one extra input
  `DomPackaging283`: Sub376 `Packaging281` (including the
  `midCount261 A' ≤ midCount261 A` clause) restricted to Sanders
  dom pieces.  This restriction is the exact gap: Sub380's
  compression representative has density/size/rank but its
  midCount can *increase*
  (`midCount_strictMono_compression282`), and
  `StepProps270 ↔ StepProps270NoMid ∧ midCount-clause`
  (`step270361_iff_noMid_and_mid283` below).
* Middle regime `sf < 3589/512`: at the endpoint `p = (5/2)N` the
  dom bound is `< (1+1/1024)μ`
  (`dom_gain_lt_needed283_endpoint`, Sub377
  `dom_gain_lt_needed_at_endpoint282`), and given only `p > 2N`
  already `sf ≤ 641/128` is below target
  (`dom_gain_lt_needed283_small`).  No dens127-route conversion
  exists uniformly over `p ≤ (5/2)N` in this regime; the available
  successor is the Sub377 `StepProps275` successor at density
  `(1/4)μ` (`dom_middle_step275_283`), which does not feed
  `seqCfg277`.
* Original-box repair: the cast-preimage piece `piece281 ⊆ A` has
  `midCount261` monotone for free, but its density in the original
  box is `dens127·|B'|/N` (`piece_density281`), *not* `dens127`.
  It gives a genuine `StepProps270` successor only under the
  extra hypothesis `N ≤ |B'|` (`dom_conversion283_originalBox`),
  which Sanders `Bsize281` (`2^{-loss}N ≤ |B'|`) does not supply.

Deliverables: `dom_conversion283` (NoMid conversion, high regime),
`dom_conversion283_genuine` (genuine, modulo `DomPackaging283`),
`dom_middle_step275_283`, `domInput283_at_prime`,
`domInput283_small`, `domInput283` (global large/small form with
`prime_large281` and Sub329 `RothInput271` as the small-range
hypothesis).  Domination `compFourth < (1/2)·specFourth` is in fact
*unused* by the high-regime spectrum conversion (the piece at
`E = Spec∖{0}` works for any `S` with large spectrum); it is kept
in the setup hypotheses to match the `DomInput281` shape.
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
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub380Packaging

namespace Erdos787Analytic.Sub381DomConv

/-! ## §1. Pure threshold arithmetic (Sub377 wrappers) -/

/-- High regime reaches the target uniformly over `p ≤ (5/2)N`:
`sf ≥ 3589/512 ⇒ (1+1/1024)μ ≤ (μN/p)(1+(sf-1)/4)`.
Sub377 `dom_gain_needed_of_spec_large282` (Sub376
`dom_gain_needed_of_spec_large281`). -/
theorem dom_gain_needed283 {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p) (hp25 : p ≤ 5 * N / 2)
    (hspec : (3589 / 512 : ℝ) ≤ spec) :
    (1 + 1 / 1024) * μ ≤ (μ * N / p) * (1 + (spec - 1) / 4) :=
  Erdos787Analytic.Sub377DomInput.dom_gain_needed_of_spec_large282
    hμ hN hp0 hp25 hspec

/-- **Endpoint insufficiency (middle regime):** at `p = (5/2)N` the
dom bound is `< (1+1/1024)μ` for every `sf < 3589/512`.  So no
uniform conversion over `p ∈ (2N, (5/2)N]` exists in the middle
regime through the `α(1+(sf-1)/4)` bound.  Sub377
`dom_gain_lt_needed_at_endpoint282`. -/
theorem dom_gain_lt_needed283_endpoint {μ N sf : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hsf1 : (1 : ℝ) ≤ sf)
    (hsf : sf < 3589 / 512) :
    (μ * N / (5 * N / 2)) * (1 + (sf - 1) / 4) < (1 + 1 / 1024) * μ :=
  Erdos787Analytic.Sub377DomInput.dom_gain_lt_needed_at_endpoint282
    hμ hN hsf1 hsf

/-- Necessity given only `p > 2N`: `sf ≤ 641/128` forces the dom
bound below target.  Sub377 `dom_gain_lt_needed_of_spec_small282`
(Sub376 `dom_gain_lt_needed_of_spec_small281`). -/
theorem dom_gain_lt_needed283_small {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 2 * N < p)
    (hspec1 : (1 : ℝ) ≤ spec) (hspec : spec ≤ 641 / 128) :
    (μ * N / p) * (1 + (spec - 1) / 4) < (1 + 1 / 1024) * μ :=
  Erdos787Analytic.Sub377DomInput.dom_gain_lt_needed_of_spec_small282
    hμ hN hp hspec1 hspec

/-! ## §2. The dom piece is a Sanders piece (strengthened
`dom_bohr_gain281`) -/

/-- **Dom piece, Sanders form.**  Sub376 `dom_bohr_gain281` applies
Sub293 `exists_bohr_density_increment_of_finset263` at
`E = specExcl281 S = Spec_{1/4} ∖ {0}` but its statement discards
`DissociatedSet D'`, `D' ⊆ E` and the `ρ'` formula.  Restoring
them (with `D' ⊆ E` giving the `1/4`-spectrum hypothesis of
Sub380 `bsize282_sanders`): some piece has density gain
`α(1+(sf-1)/4) ≤ dens127` in `α`-form, *and* is dissociated with
`ρ' = 1/(4(|D'|+1))` and every `γ ∈ D'` `1/4`-large. -/
theorem dom_piece_sanders283 {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧
      (∀ γ ∈ D', (1 / 4 : ℝ)
        ≤ ‖fourierCoeff (densityOfSubset S) γ‖) ∧
      ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      ((S.card : ℝ) / (Fintype.card (ZMod p) : ℝ))
          * (1 + (specFourth S (1 / 4 : ℝ) - 1) / 4)
        ≤ dens127 S (bohrSet D' ρ') x ∧
      (bohrSet D' ρ').Nonempty ∧
      (((ρ' / 10) ^ D'.card) * (p : ℝ)
        ≤ ((bohrSet D' ρ').card : ℝ)) := by
  have h0not : (0 : AddChar (ZMod p) ℂ) ∉ specExcl281 S := by
    intro hh
    exact (Finset.mem_erase.mp hh).1 rfl
  obtain ⟨D', ρ', x, hDdis, hDsub, hρeq, -, hBne, -, hdens, hsize⟩ :=
    exists_bohr_density_increment_of_finset263 hS (specExcl281 S) h0not
  rw [ZMod.card p] at hsize
  have hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset S) γ‖ := by
    intro γ hγ
    have hγE := hDsub hγ
    unfold specExcl281 at hγE
    rw [Finset.mem_erase] at hγE
    exact (Finset.mem_filter.mp hγE.2).2
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (Fintype.card (ZMod p) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hspecle := specFourth_le281 hS
  have hsum : specFourth S (1 / 4 : ℝ) - 1
      ≤ ∑ ψ ∈ specExcl281 S,
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
    linarith [hspecle]
  refine ⟨D', ρ', x, hDdis, hDspec, hρeq, ?_, hBne, hsize⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hαnn) hdens
  linarith [hsum]

/-- **Dom gain at the `(1+1/1024)` scale, Sanders piece.**  In the
high regime `sf ≥ 3589/512` at `p ≤ (5/2)N`, some Sanders piece
(as in `dom_piece_sanders283`) has
`(1+1/1024)μ ≤ dens127 S (bohrSet D' ρ') x`. -/
theorem dom_dens_gain283 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧
      (∀ γ ∈ D', (1 / 4 : ℝ)
        ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) ∧
      ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
      (bohrSet D' ρ').Nonempty := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hgain, hBne, -⟩ :=
    dom_piece_sanders283 hSne
  rw [alpha_eq281 hsub hNpos hpgt] at hgain
  have hgneed := dom_gain_needed283 hμpos hNposR hpposR hp25 hspec
  exact ⟨D', ρ', x, hDdis, hDspec, hρeq, le_trans hgneed hgain, hBne⟩

/-! ## §3. Exact field mismatch: genuine = NoMid + midCount -/

/-- **Field audit.**  Sub361 `StepProps270` and Sub380
`StepProps270NoMid282` have identical subset/density/rank/size
fields (same Sub361 `loss270`); the genuine predicate is the
NoMid predicate plus the single clause
`((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)`.
This is the exact mismatch of the Sub380 successor. -/
theorem step270361_iff_noMid_and_mid283 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ} {c c' : Cfg265} :
    Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c'
      ↔ Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
          (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
          (Cr := Cr) d0 c c'
        ∧ ((midCount261 c'.2.2 : ℕ) : ℝ)
          ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · intro h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, h5⟩

/-! ## §4. The remaining genuine-packaging input (restricted) -/

/-- **Remaining input `DomPackaging283`** (exact form): Sub376
`Packaging281` — `tt, A'` with `A' ⊆ box261 tt`,
`|A'| = |translateBack272 S (bohrSet D' ρ') x|`,
`|box261 tt| = |bohrSet D' ρ'|`, **and**
`midCount261 A' ≤ midCount261 A` — restricted to Sanders dom
pieces (`D'` dissociated in the `1/4`-large spectrum of
`S = castP276(A)`, `ρ' = 1/(4(|D'|+1))`) at primes
`p ∈ (2N, (5/2)N]`.  Unlike the verbatim `PackagingInput281`
(refuted in Sub380 §1 via `Bsize281` for arbitrary pieces), the
`Bsize281` conjunct is *not* assumed here: it is proved for these
pieces by Sub380 `bsize282_sanders`.  The only unproved content
is the midCount clause for some representative. -/
def DomPackaging283 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Erdos787Analytic.Sub376RothDichotomy.Packaging281
          (A := A) D' ρ' x

/-! ## §5. Conversion in the high regime -/

/-- **`dom_conversion283`: high-regime conversion, NoMid form.**
At `sf ≥ 3589/512`, `p ∈ (2N, (5/2)N]`, `1000 ≤ C10`,
`0 ≤ Cd2, Cr`: a successor `⟨1, tt, A'⟩` with all `StepProps270`
fields except midpoint monotonicity.  Density: packaged density
`= dens127 ≥ (1+1/1024)μ` (Sub380 `packaging282_of_any`).
Size: Sub380 `bsize282_sanders` on the Sanders dom piece
(`dom_dens_gain283`) + `step270NoMid_of_packaging282`.  Rank:
`1 ≤ 1 + K63·(d0+2)^8`.  Domination is not used. -/
theorem dom_conversion283 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
    dom_dens_gain283 hsub hdens hpgt hp25 hspec
  have hpack := Erdos787Analytic.Sub380Packaging.packaging282_of_any
    (A := A) D' ρ' x
  have hBsize := Erdos787Analytic.Sub380Packaging.bsize282_sanders
    (Csize := Csize) hC10 hCd2 hCr hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq
  exact Erdos787Analytic.Sub380Packaging.step270NoMid_of_packaging282
    hd0 hsub hdens hg hpack hBsize

/-- **`dom_conversion283_genuine`: high-regime conversion to a
genuine Sub361 `StepProps270` successor**, modulo exactly the
restricted packaging input `DomPackaging283` (the midCount
clause; §4).  Density and size are as in `dom_conversion283`;
the successor is Sub376 `step270_of_packaging281`. -/
theorem dom_conversion283_genuine {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hpack283 : DomPackaging283)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
    dom_dens_gain283 hsub hdens hpgt hp25 hspec
  have hpack281 := hpack283 hd0 hsub hdens hpgt hp25 D' ρ' x
    hDdis hDspec hρeq
  have hBsize := Erdos787Analytic.Sub380Packaging.bsize282_sanders
    (Csize := Csize) hC10 hCd2 hCr hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq
  exact Erdos787Analytic.Sub376RothDichotomy.step270_of_packaging281
    hd0 hsub hdens hg hpack281 hBsize

/-! ## §6. Original-box repair (genuine, but stronger size input) -/

/-- **Original-box genuine conversion.**  The cast-preimage piece
`piece281 A D' ρ' x ⊆ A` (Sub376) has `midCount261` monotone by
subset (`midCount261_mono`) and density in the *original* box
`dens127·|B'|/N` (`piece_density281`).  Hence in the high regime
it is a genuine `StepProps270` successor provided the extra
size hypothesis `N ≤ |B'|` holds for the Sanders dom piece
(`hBlarge`, universally quantified over Sanders pieces).  Sub380
`bsize282_sanders` supplies only `2^{-loss270}·N ≤ |B'|`, so
`hBlarge` is a strictly stronger, currently unsupplied input;
this theorem is the exact formal content of the original-box
repair route. -/
theorem dom_conversion283_originalBox {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (hBlarge : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ)
        (_x : ZMod p), DissociatedSet D' →
      (∀ γ ∈ D', (1 / 4 : ℝ)
        ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
      ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
      (Ns 0 : ℝ) ≤ ((bohrSet D' ρ').card : ℝ)) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, hBne⟩ :=
    dom_dens_gain283 hsub hdens hpgt hp25 hspec
  have hBcard : (Ns 0 : ℝ) ≤ ((bohrSet D' ρ').card : ℝ) :=
    hBlarge D' ρ' x hDdis hDspec hρeq
  have hBcardne : ((bohrSet D' ρ').card : ℝ) ≠ 0 :=
    (by exact_mod_cast Finset.card_pos.mpr hBne : (0 : ℝ)
      < ((bohrSet D' ρ').card : ℝ)).ne'
  have hdensnn : (0 : ℝ)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
    le_trans (mul_nonneg (by norm_num) hμpos.le) hg
  have hgainpiece : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (piece281 A D' ρ' x) (box261 Ns) := by
    rw [piece_density281 hsub hNpos hpgt D' ρ' x hBcardne]
    refine le_trans hg ?_
    rw [le_div_iff₀ hNposR]
    exact mul_le_mul_of_nonneg_left hBcard hdensnn
  have hpieceSubA : piece281 A D' ρ' x ⊆ A :=
    piece281_subset281 A D' ρ' x
  have hboxpos : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [card_box261_one274]; exact_mod_cast hNpos
  have hloss1 : (1 : ℝ) ≤ loss269 Csize C10 Cd2 Cr d0 1 :=
    loss269_one_ge_one274 hd0 hC10 hCd2 hCr
  have hlossle : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1)) ≤ 1 := by
    have hh := two_rpow_neg_loss_le_half274 hloss1
    linarith
  have hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((box261 Ns).card : ℝ) := by
    calc (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ)
        ≤ 1 * ((box261 Ns).card : ℝ) :=
          mul_le_mul_of_nonneg_right hlossle hboxpos.le
      _ = ((box261 Ns).card : ℝ) := one_mul _
  have hsize269 := size_retention_of_density_gain272
    (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) (d0 := d0)
    hboxpos hboxpos hgainpiece hboxratio
  refine ⟨⟨1, Ns, piece281 A D' ρ' x⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hsub (hpieceSubA ha)
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (piece281 A D' ρ' x) (box261 Ns)
    exact hgainpiece
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ ((piece281 A D' ρ' x).card : ℝ)
    rw [loss361_eq_loss269281]
    exact hsize269
  · show ((midCount261 (piece281 A D' ρ' x) : ℕ) : ℝ)
      ≤ ((midCount261 A : ℕ) : ℝ)
    exact_mod_cast midCount261_mono hpieceSubA

/-! ## §7. Middle regime: `StepProps275` successor only -/

/-- **Middle regime.**  At `sf < 3589/512` (dom setup:
`μ ≤ 1/2`, `μ|A| > 2`, `p > 2N`, domination) the available
successor is the Sub377 `StepProps275` successor at density
`(1/4)μ` (in fact available in every regime, modulo record
signs).  The hypothesis `sf < 3589/512` is *not* used: by
`dom_gain_lt_needed283_endpoint` no dens127-route upgrade to
`(1+1/1024)μ` exists uniformly over `p ≤ (5/2)N` here. -/
theorem dom_middle_step275_283 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (_hspecLt : specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < 3589 / 512) :
    ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub377DomInput.dom_case_step275_282
    hC10 hCd2 hCr hd0 hsub hdens hμle hndiag hpgt hdom

/-! ## §8. `domInput283` at a given prime, and global form -/

/-- **`domInput283_at_prime`**: at a prime `p ∈ (2N, (5/2)N]` in
the dom setup (`μ ≤ 1/2`, `μ|A| > 2`, domination),
`(sf ≥ 3589/512 ∧ p ≤ (5/2)N → ∃ c', StepProps270-successor)`
(genuine, modulo `DomPackaging283`) *or*
`ManyPropsWeak (1/4) ∨ ∃ c', StepProps275-successor`.
The second disjunct in fact always holds (Sub377); the first is
the informative high-regime conversion of §5. -/
theorem domInput283_at_prime {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hpack283 : DomPackaging283)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    (((3589 / 512 : ℝ)
        ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
      ∧ (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
        d0 ⟨1, Ns, A⟩ c')
    ∨ Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩
    ∨ ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
        d0 ⟨1, Ns, A⟩ c' := by
  by_cases hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · exact Or.inl (fun _ => dom_conversion283_genuine hC10 hCd2 hCr
      hpack283 hd0 hsub hdens hpgt hp25 hspec)
  · refine Or.inr (Or.inr ?_)
    exact Erdos787Analytic.Sub377DomInput.dom_case_step275_282
      (by linarith) hCd2 hCr hd0 hsub hdens hμle hndiag hpgt hdom

/-- **Small-range clause.**  Below any threshold `N0`, Sub329
`RothInput271` (exact statement: `μ ≤ 1/2`, `μ|A| > 2` ⇒
`ManyPropsWeak (1/4) ∨ ∃ c', StepProps269`) gives
`ManyPropsWeak (1/4) ∨ ∃ c', StepProps270` (genuine Sub361) via
Sub376 `small281_of_roth271`.  `RothInput271` is taken as a
hypothesis; it is not discharged here. -/
theorem domInput283_small {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hRoth271 : Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr))
    (N0 : ℕ)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hsmall : Ns 0 < N0) :
    Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub376RothDichotomy.small281_of_roth271
    hRoth271 N0 hd0 hsub hdens hμle hndiag hsmall

/-- **`domInput283` (global form).**  For every rank-1 setup
(`μ ≤ 1/2`, `μ|A| > 2`): `ManyPropsWeak (1/4) ∨ StepProps270`
genuine successor `∨ StepProps275` successor, modulo
`DomPackaging283` (§4), `1000 ≤ C10`, `0 ≤ Cd2, Cr`, and Sub329
`RothInput271` (small range).  Proof routes: large `N ≥ N0`
(Sub376 `prime_large281`: prime `p ∈ (2N, (5/2)N]`) — dom +
`sf ≥ 3589/512` gives the genuine successor
(`dom_conversion283_genuine`), dom + `sf < 3589/512` gives
`StepProps275` (`dom_middle_step275_283`), `¬dom` gives
`StepProps275` (Sub376 `step275_successor281`; the genuine
off-spectrum successor still needs off-spectrum packaging/Bsize,
not supplied by Sub380); small `N < N0` gives genuine via
`domInput283_small`.  Note the `StepProps275` disjunct is
unconditional modulo signs, so the global disjunction as stated
is weak; its informative content is the case routing above and
`domInput283_at_prime`. -/
theorem domInput283 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hpack283 : DomPackaging283)
    (hRoth271 : Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr)) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      2 < density261 A (box261 Ns) * (A.card : ℝ) →
      Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
      (∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
        d0 ⟨1, Ns, A⟩ c')
      ∨ ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
        (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  intro d0 hd0 Ns A hsub hdens hμle hndiag
  obtain ⟨N0, hN0⟩ := prime_large281
  by_cases hlarge : N0 ≤ Ns 0
  · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hN0 (Ns 0) hlarge
    haveI : NeZero p := ⟨hpprime.pos.ne'⟩
    by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
        < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
    · by_cases hspec : (3589 / 512 : ℝ)
          ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      · exact Or.inr (Or.inl (dom_conversion283_genuine hC10 hCd2 hCr
          hpack283 hd0 hsub hdens hpgt hp25 hspec))
      · exact Or.inr (Or.inr (dom_middle_step275_283 (by linarith)
          hCd2 hCr hd0 hsub hdens hμle hndiag hpgt hdom
          (not_le.mp hspec)))
    · exact Or.inr (Or.inr (step275_successor281 (by linarith)
        hCd2 hCr hd0 hsub hdens))
  · have hsmall : Ns 0 < N0 := not_le.mp hlarge
    rcases domInput283_small hRoth271 N0 hd0 hsub hdens hμle hndiag
        hsmall with hm | hg
    · exact Or.inl hm
    · exact Or.inr (Or.inl hg)

end Erdos787Analytic.Sub381DomConv

#print axioms Erdos787Analytic.Sub381DomConv.dom_gain_needed283
#print axioms Erdos787Analytic.Sub381DomConv.dom_gain_lt_needed283_endpoint
#print axioms Erdos787Analytic.Sub381DomConv.dom_piece_sanders283
#print axioms Erdos787Analytic.Sub381DomConv.dom_dens_gain283
#print axioms Erdos787Analytic.Sub381DomConv.step270361_iff_noMid_and_mid283
#print axioms Erdos787Analytic.Sub381DomConv.dom_conversion283
#print axioms Erdos787Analytic.Sub381DomConv.dom_conversion283_genuine
#print axioms Erdos787Analytic.Sub381DomConv.dom_conversion283_originalBox
#print axioms Erdos787Analytic.Sub381DomConv.dom_middle_step275_283
#print axioms Erdos787Analytic.Sub381DomConv.domInput283_at_prime
#print axioms Erdos787Analytic.Sub381DomConv.domInput283_small
#print axioms Erdos787Analytic.Sub381DomConv.domInput283
