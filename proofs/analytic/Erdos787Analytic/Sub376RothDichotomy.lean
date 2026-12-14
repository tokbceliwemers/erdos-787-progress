import Erdos787Analytic.Sub364Roth277
import Erdos787Analytic.Sub369Rank2Red
import Erdos787Analytic.Sub345Rank1Realize

/-!
# Sub281: prime-gap dichotomy discharge attempt for `hRothInput278`

Scratch only: `C:\Temp\opencode\sub281_rothdichotomy.lean` (+ report
`C:\Temp\opencode\sub281_rothdichotomy.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub281_rothdichotomy.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub376RothDichotomy`.

## Target (assignment form)

For every rank-1 configuration (Sub361 `Cfg265`-form `⟨1, Ns, A⟩`,
`A ⊆ box261 Ns`, `2^{-d0} ≤ μ := density261 A (box261 Ns) ≤ 1/2`,
non-diagonal `2 < μ * |A|`):

`ManyPropsWeak (1/4) ⟨1, Ns, A⟩` (the `κ = 1/4` form, equivalent at
rank 1 to Sub342 `ManyProps270`, `many270342_rank1_iff281` below)
`∨ ∃ c', StepProps270 (Sub361) d0 ⟨1, Ns, A⟩ c'`,

where Sub361 `StepProps270` (lines 228-235) is: subset,
`(1 + 1/1024) * μ ≤ μ'`, rank step `≤ K63 * (d0+2)^8`, size
`2^{-(loss270 … 1)} * |A| ≤ |A'|`, midpoint monotonicity.
`loss270` (Sub361) = `loss269` (Sub322) definitionally
(`loss361_eq_loss269281`).

## What is proved unconditionally here

* Large prime supply: `prime_large281` — some `N0` (from Sub364
  `exists_prime_large278`, Mathlib PNT `ε = 1/4` small gaps, so
  `p ∈ (2N, (5/2)N]`, nonconstructive threshold) and every
  `N ≥ max N0 (4*B279*(B279+1))` (Sub369 threshold) has such a prime.
* `¬dom` gain at `p ≤ (5/2)N`: `(1+1/1024)μ ≤ dens127 S (Bohr D' ρ') x`
  with `S = castP276(A)` (`not_dom_gain281`, Sub364).  The τ-step
  gain `2α` is always `< (1+1/1024)μ` for `p > 2N`
  (`tau_insufficient281`, Sub364).
* Preimage packaging with the *original* box (`piece281`): the piece
  `A1 = {a ∈ A : cast a ∈ x + B'}` satisfies `|A1| = |translateBack|`,
  `A1 ⊆ A`, `midCount A1 ≤ midCount A`, and
  `density A1 (box Ns) = dens127 * |B'| / N` (`piece_density281`).
  Hence `¬dom` gives a genuine Sub361 `StepProps270` successor
  *provided* `|B'| ≥ (1025/3072) * p` for the Sub293 Bohr piece
  (`not_dom_step270_of_Blarge281`).  Sub293's size bound
  `(ρ'/10)^d * p ≤ |B'|` is `< (1025/3072) * p` whenever `d ≥ 1`,
  `ρ' ≤ 1/4` (`sanders_bound_not_Blarge281`), so it cannot supply
  that hypothesis: the packaging/size gap of Sub364 §2.2/§4 stands.
  In particular the assignment's suggested box
  `tt := ⟨|B'| - 1⟩` does **not** work: the cast-preimage of
  `x + B'` lies in `[1, N]` (diameter `≤ N`), not in an interval of
  length `|B'|`; no translation of it lands in `box261 tt` with
  `|box261 tt| = |B'|` in general.
* Dom case, spectrum step: with `E = Spec_{1/4} \ {0}` the Sub293
  parametrized step gives
  `dens127 ≥ α * (1 + (∑_E ‖μ̂‖²)/4)` and
  `specFourth ≤ 1 + ∑_E ‖μ̂‖²` (`dom_bohr_gain281`, `specFourth_le281`),
  i.e. `dens127 ≥ α * (1 + (specFourth - 1)/4)`.
  Since `α = μN/p`, this reaches `(1+1/1024)μ` only if
  `specFourth > 641/128` (necessary given only `p > 2N`:
  `dom_gain_lt_needed_of_spec_small281`), and
  `specFourth ≥ 3589/512` is sufficient uniformly over
  `p ≤ (5/2)N` (`dom_gain_needed_of_spec_large281`).
  Domination plus Cauchy–Schwarz/Parseval gives only
  `(2/3) * (p / |S|²) < specFourth` (`specFourth_lower_of_dom281`),
  and non-diagonality with `p ≤ (5/2)N` gives `|S|²/p > 4/5`
  (`card_sq_div_p_gt281`), whence that lower bound is `< 5/6`
  (`cauchy_lower_lt_five_sixth281`) — far below `641/128`.
  So the dom spectrum gain provably does **not** reach
  `(1+1/1024)μ` from domination alone by this route.
  Dom `⇒ Many(1/4)` is false (`dom_without_many281`, Sub364/Sub357
  digit family; that configuration does have a `StepProps269`
  successor by box shrinking, `step269_A276_successor281`).
* Amended field, unconditional: `Many(1/4) ∨ ∃ StepProps275`
  successor (density `(1/4)μ`), modulo record signs
  (`amended_discharge281`, Sub364 `hRothInput278_discharge278` via
  Sub351).  This already covers the dom case; it does not fit the
  Sub361 `(1+1/1024)` chain.

## Conditional discharge (`hRothInput278_discharge281`)

The verbatim target (definition `RothInput281`) is proved modulo
three explicit remaining inputs, stated as definitions so the
remaining gap is exact:

* `PackagingInput281`: for every rank-1 config, every prime
  `p ∈ (2N, (5/2)N]`, and every Bohr piece `(D', ρ', x)` arising,
  packaging data (`tt, A'` with `A' ⊆ box tt`,
  `|A'| = |translateBack S (Bohr D' ρ') x|`, `|box tt| = |Bohr D' ρ'|`,
  `midCount A' ≤ midCount A`) and the Bohr size bound
  `2^{-(loss270…1)} * |box Ns| ≤ |Bohr D' ρ'|`.
  Given these, `step270_of_packaging281` gives a full
  `StepProps270` successor (density from the `dens127` gain, size
  from density gain + size bound via Sub333
  `size_retention_of_density_gain272`).
* `DomInput281`: in the dom case at such a prime, either
  `specFourth ≥ 3589/512` (then the spectrum step above plus
  packaging gives the successor, `dom_step270_of_packaging281`)
  or `ManyPropsWeak (1/4)` holds.  Neither disjunct is proved here;
  §4 shows the first is not forced by dom/Cauchy inequalities.
* `SmallInput281` (hypothesis of the main theorem, `N < N0`):
  the target disjunction below the nonconstructive PNT threshold
  `N0` (which also dominates Sub369's `4*B279*(B279+1)`).
  `small281_of_roth271` shows it follows from Sub329
  `RothInput271` (the original field restricted to small `N`);
  Sub369's small case is exactly this modulo `RothInput271`.

Large case (`large_discharge281`): `N ≥ N0`, prime
`p ∈ (2N, (5/2)N]`, split dom/¬dom via
`compFourth S (1/4) < (1/2) * specFourth S (1/4)` at
`S = A.image (castP276 p)` (Freiman transfer
`castP276_add_eq_iff276`, Sub357; `p > 2N` so no wrap).
`¬dom`: Sub293 off-spectrum `3α` gain.  `dom`: Sub293 spectrum
step at `E = Spec \ {0}` (above) — *not* `dom ⇒ Many`, which is
false.  Sub369's rank-2 alternative at the same threshold
(`large279_outcome281`: `ManyProps279 (κ_eff = 2^{-62}) ∨
StepProps270 ∨ NiceInterm279`) is recorded but not used: its many
coefficient is not `1/4` and its nice branch is not a successor.

Status of the verbatim field: **not discharged**.  Exact remaining
inputs are `PackagingInput281`, `DomInput281`, and the small-range
input.  The amended `StepProps275` field is discharged
unconditionally (modulo signs).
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

namespace Erdos787Analytic.Sub376RothDichotomy

/-! ## §1. Loss conversion, many equivalence, prime supply, gain audit -/

/-- Sub361 `loss270` and Sub322 `loss269` are the same formula. -/
theorem loss361_eq_loss269281 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) :
    Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 r
      = loss269 Csize C10 Cd2 Cr d0 r := by
  simp only [Erdos787Analytic.Sub361Capstone6.loss270,
    Erdos787Analytic.Sub322KmRecord2.loss269]

/-- A `StepProps269` (Sub322) successor is a `StepProps270` (Sub361)
successor: identical fields modulo the loss identification. -/
theorem step270361_of_step269281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : StepProps269 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 c c') :
    Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c' := by
  obtain ⟨hsub, hdens, hrank, hsize, hmid⟩ := h
  refine ⟨hsub, hdens, hrank, ?_, hmid⟩
  show (2 : ℝ)
      ^ (-(Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 c.1))
      * (c.2.2.card : ℝ) ≤ (c'.2.2.card : ℝ)
  rw [loss361_eq_loss269281]
  exact hsize

/-- At rank 1, Sub342 `ManyProps270` (`κ = 1/4`) is
`ManyPropsWeak (1/4)` (Sub313). -/
theorem many270342_rank1_iff281 {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    Erdos787Analytic.Sub342Capstone2.ManyProps270 (Cprog := Cprog)
        ⟨1, Ns, A⟩
      ↔ Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [Erdos787Analytic.Sub342Capstone2.ManyProps270,
      Erdos787Analytic.Sub313B2.ManyPropsWeak, density265] using hh
  · intro hh
    simpa [Erdos787Analytic.Sub342Capstone2.ManyProps270,
      Erdos787Analytic.Sub313B2.ManyPropsWeak, density265] using hh

/-- **Large prime supply with the Sub369 threshold.**  Some
(nonconstructive, PNT) `N0` such that every `N ≥ N0` has a prime
`p ∈ (2N, (5/2)N]` (hence in `(2N, 3N]`) and moreover
`N ≥ 4 * B279 * (B279 + 1)` (Sub369).  Verbatim `N0` form from
Sub364 `exists_prime_large278` (`Nat.eventually_exists_prime_mem_Ioc`,
`ε = 1/4`), maximised with the Sub369 threshold. -/
theorem prime_large281 :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 3 * N ∧
        (p : ℝ) ≤ 5 * (N : ℝ) / 2 ∧ 4 * B279 * (B279 + 1) ≤ N := by
  obtain ⟨N0, hN0⟩ := exists_prime_large278
  refine ⟨max N0 (4 * B279 * (B279 + 1)), fun N hN => ?_⟩
  have hN0le : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hBle : 4 * B279 * (B279 + 1) ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hN0 N hN0le
  exact ⟨p, hp1, hp2, hp3, hp4, hBle⟩

/-- `α = μN/p` identification (Sub364 `alpha_eq_mu_mul_div278`). -/
theorem alpha_eq281 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p) :
    (((A.image (castP276 p)).card : ℝ) / (Fintype.card (ZMod p) : ℝ))
      = density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ) :=
  alpha_eq_mu_mul_div278 hsub hN hpgt

/-- **¬dom gain clears `(1+1/1024)μ` as a `dens127` inequality** at
`p ≤ (5/2)N` (Sub364 `not_dom_gain_needed_of_p_le_five_half278`:
off-spectrum `3α` gain, `3α ≥ (6/5)μ`).  Packaging into an integer
box is §§2-3, not this statement. -/
theorem not_dom_gain281 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hple : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
  not_dom_gain_needed_of_p_le_five_half278 hd0 hsub hdens hpgt hple hnd

/-- **τ-step always insufficient** (Sub364): for `p > 2N`,
`2α < (1+1/1024)μ`.  The dom case cannot use the τ gain at the
`StepProps270` scale. -/
theorem tau_insufficient281 {μ N p : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 2 * N < p) :
    2 * (μ * N / p) < (1 + 1 / 1024) * μ :=
  two_mul_alpha_lt_needed278 hμ hN hp

/-! ## §2. Packaging input and the conditional successor

`Packaging281` is exactly the data Sub364 §2.2 identifies as missing
for a general Bohr piece: a representative `A'` in an integer box
`tt` with `|box tt| = |B'|`, `|A'| = |translateBack|`, and midpoint
monotonicity.  `Bsize281` is the size hypothesis
`2^{-(loss270…1)} * |box Ns| ≤ |B'|` (Sub345's `hBsize` is this for
its special piece `|B'| = p`; Sub293 supplies neither in general). -/

/-- Packaging data for a Bohr piece `Bohr(D',ρ') ⊆ ZMod p` at centre
`x`: an integer-box representative of the translate-back piece. -/
def Packaging281 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) : Prop :=
  ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
    A' ⊆ box261 tt ∧
    (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ) ∧
    ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ) ∧
    midCount261 A' ≤ midCount261 A

/-- Bohr size bound needed for the `StepProps270` size field. -/
def Bsize281 (Csize C10 Cd2 Cr d0 : ℝ) (Ns : Fin 1 → ℕ) {p : ℕ}
    (B' : Finset (ZMod p)) : Prop :=
  (2 : ℝ)
      ^ (-(Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1))
      * ((box261 Ns).card : ℝ)
    ≤ (B'.card : ℝ)

/-- **Packaging ⇒ successor.**  Given a `dens127` gain
`(1+1/1024)μ ≤ dens127 S (Bohr D' ρ') x`, packaging data, and the
Bohr size bound, there is a genuine Sub361 `StepProps270`
successor.  Density: `|A'|/|box tt| = dens127` (box card `= |B'|`).
Size: density gain + `|box tt| ≥ 2^{-loss}|box Ns|` via Sub333
`size_retention_of_density_gain272`. -/
theorem step270_of_packaging281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ}
    {x : ZMod p}
    (hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)
    (hpack : Packaging281 (A := A) D' ρ' x)
    (hBsize : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, -⟩ := config_pos274 hdens
  have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [card_box261_one274]
    exact_mod_cast hNpos
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ := hpack
  have hB : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := hBsize
  unfold Bsize281 at hB
  rw [loss361_eq_loss269281] at hB
  have hBpos : (0 : ℝ) < ((bohrSet D' ρ').card : ℝ) := by
    have hpos : (0 : ℝ)
        < (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hboxNs
    exact lt_of_lt_of_le hpos hB
  have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hBpos
  have hdensA' : density261 A' (box261 tt)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
    unfold density261
    rw [hAcard, hboxcard, dens127_eq_translateBack272]
  have hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hdensA']; exact hg
  have hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hB
  have hsize269 := size_retention_of_density_gain272
    (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) (d0 := d0)
    hboxNs hboxTt hgain hboxratio
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, ?_, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ)
    rw [loss361_eq_loss269281]
    exact hsize269
  · show ((midCount261 A' : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ)
    exact_mod_cast hmid

/-! ## §3. The preimage piece in the original box (packaging that *is*
available), and its exact size threshold -/

/-- The cast-preimage piece `A1 ⊆ A` of a Bohr translate. -/
noncomputable def piece281 {p : ℕ} [NeZero p] (A : Finset (Fin 1 → ℤ))
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    Finset (Fin 1 → ℤ) :=
  A.filter (fun a => castP276 p a ∈ (bohrSet D' ρ').image (fun b => x + b))

theorem piece281_subset281 {p : ℕ} [NeZero p] (A : Finset (Fin 1 → ℤ))
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    piece281 A D' ρ' x ⊆ A := by
  unfold piece281
  exact Finset.filter_subset _ _

theorem piece_card281 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    (piece281 A D' ρ' x).card
      = (translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card := by
  rw [card_translateBack272]
  apply Finset.card_bij (fun a _ => castP276 p a)
  · intro a ha
    unfold piece281 at ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨a, ha.1, rfl⟩, ha.2⟩
  · intro a ha b hb hab
    unfold piece281 at ha hb
    rw [Finset.mem_filter] at ha hb
    exact castP276_inj276 hsub hpgt a ha.1 b hb.1 hab
  · intro y hy
    rw [Finset.mem_inter] at hy
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hy.1
    refine ⟨a, ?_, rfl⟩
    unfold piece281
    rw [Finset.mem_filter]
    exact ⟨haA, hy.2⟩

theorem piece_density281 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hB : ((bohrSet D' ρ').card : ℝ) ≠ 0) :
    density261 (piece281 A D' ρ' x) (box261 Ns)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x
        * ((bohrSet D' ρ').card : ℝ) / (Ns 0 : ℝ) := by
  have hcardR : ((piece281 A D' ρ' x).card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ) := by
    exact_mod_cast piece_card281 hsub hpgt D' ρ' x
  have hNne : ((Ns 0 : ℝ)) ≠ 0 := by exact_mod_cast hN.ne'
  unfold density261
  rw [card_box261_one274, hcardR, dens127_eq_translateBack272]
  field_simp [hB, hNne] <;> ring

/-- **¬dom successor from a large Bohr piece (original-box packaging).**
If the Sub293 off-spectrum piece satisfies
`|B'| ≥ (1025/3072) * p`, then the preimage piece in the *original*
box already gives a Sub361 `StepProps270` successor: density
`dens127 * |B'| / N ≥ 3α * (1025/3072) * p / N = (1+1/1024)μ`, same
box (size via Sub333 retention at `tt = Ns`), subset midpoint
monotonicity.  The hypothesis is exactly what Sub293 does not give
(next lemma). -/
theorem not_dom_step270_of_Blarge281 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (hBlarge : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      3 * (((A.image (castP276 p)).card : ℝ)
          / (Fintype.card (ZMod p) : ℝ))
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x →
      (1025 / 3072) * (p : ℝ) ≤ ((bohrSet D' ρ').card : ℝ)) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, -, -, -, hBne, -, -, hg3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  have hαeq := alpha_eq281 hsub hNpos hpgt
  have hg3μ := hg3
  rw [hαeq] at hg3μ
  have hBcard : (1025 / 3072) * (p : ℝ)
      ≤ ((bohrSet D' ρ').card : ℝ) := hBlarge D' ρ' x hg3
  have hBcardne : ((bohrSet D' ρ').card : ℝ) ≠ 0 :=
    (by exact_mod_cast Finset.card_pos.mpr hBne : (0 : ℝ)
      < ((bohrSet D' ρ').card : ℝ)).ne'
  have hαnn : (0 : ℝ)
      ≤ density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ) :=
    div_nonneg (mul_nonneg hμpos.le hNposR.le) hpposR.le
  have hdensnn : (0 : ℝ)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
    le_trans (mul_nonneg (by norm_num) hαnn) hg3μ
  have hprod : (3 * (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ)))
        * ((1025 / 3072) * (p : ℝ))
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x
        * ((bohrSet D' ρ').card : ℝ) :=
    mul_le_mul hg3μ hBcard
      (mul_nonneg (by norm_num) hpposR.le) hdensnn
  have heq : (3 * (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ)))
        * ((1025 / 3072) * (p : ℝ)) / (Ns 0 : ℝ)
      = (1 + 1 / 1024) * density261 A (box261 Ns) := by
    field_simp [hNposR.ne', hpposR.ne'] <;> ring
  have hgainpiece : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 (piece281 A D' ρ' x) (box261 Ns) := by
    rw [piece_density281 hsub hNpos hpgt D' ρ' x hBcardne, ← heq]
    exact (div_le_div_iff_of_pos_right hNposR).mpr hprod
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

/-- Sub293's Bohr size lower bound is weaker than the `Blarge`
threshold: for `d ≥ 1`, `0 ≤ ρ' ≤ 1/4`, `(ρ'/10)^d * p ≤ p/40 <
(1025/3072) * p`.  So the size clause of `sanders_step_offspec263`
cannot supply `|B'| ≥ (1025/3072)p`. -/
theorem sanders_bound_not_Blarge281 {p : ℕ} {ρ' : ℝ} {d : ℕ}
    (hp : 0 < (p : ℝ)) (hρ0 : 0 ≤ ρ') (hρ : ρ' ≤ 1 / 4) (hd : 1 ≤ d) :
    ((ρ' / 10) ^ d) * (p : ℝ) < (1025 / 3072) * (p : ℝ) := by
  have ha0 : (0 : ℝ) ≤ ρ' / 10 := by linarith
  have ha1 : ρ' / 10 ≤ 1 := by linarith
  have hpow : (ρ' / 10) ^ d ≤ ρ' / 10 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [pow_succ']
    calc (ρ' / 10) * (ρ' / 10) ^ k ≤ (ρ' / 10) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) ha0
      _ = ρ' / 10 := mul_one _
  have hle : ((ρ' / 10) ^ d) * (p : ℝ) ≤ (p : ℝ) / 40 := by
    calc ((ρ' / 10) ^ d) * (p : ℝ) ≤ (ρ' / 10) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hp.le
      _ ≤ (1 / 40) * (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = (p : ℝ) / 40 := by ring
  have hlt : (p : ℝ) / 40 < (1025 / 3072) * (p : ℝ) := by
    have hh := mul_lt_mul_of_pos_right
      (show (1 / 40 : ℝ) < 1025 / 3072 by norm_num) hp
    linarith [hh]
  exact lt_of_le_of_lt hle hlt

/-! ## §4. Dom case: spectrum-concentration gain and its exact limits -/

/-- The non-trivial large spectrum `Spec_{1/4} \ {0}`. -/
noncomputable def specExcl281 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : Finset (AddChar G ℂ) :=
  (Finset.univ.filter
    (fun ψ : AddChar G ℂ =>
      (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)).erase 0

/-- `specFourth ≤ 1 + ∑_{Spec∖0} ‖μ̂‖²`: each spec term has
`‖μ̂‖ ≤ 1`, so `‖μ̂‖⁴ ≤ ‖μ̂‖²`, and the trivial term contributes 1. -/
theorem specFourth_le281 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : S.Nonempty) :
    specFourth S (1 / 4 : ℝ)
      ≤ 1 + ∑ ψ ∈ specExcl281 S,
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
  have h0mem : (0 : AddChar G ℂ) ∈ Finset.univ.filter
      (fun ψ : AddChar G ℂ =>
        (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ 0, ?_⟩
    rw [fourierCoeff_densityOfSubset_zero hS]
    norm_num
  have hterm : ∀ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ =>
          (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4
        ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
    intro ψ _
    have ha1 : ‖fourierCoeff (densityOfSubset S) ψ‖ ≤ 1 :=
      norm_fourierCoeff_densityOfSubset_le_one hS ψ
    have hann : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ :=
      norm_nonneg _
    have hsq : ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 ≤ 1 := by
      calc ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ hann ha1 2
        _ = 1 := one_pow 2
    calc ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4
        = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2
          * ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by ring
      _ ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg hann 2)
      _ = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := mul_one _
  calc specFourth S (1 / 4 : ℝ)
      = ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ =>
            (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 := rfl
    _ ≤ ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ =>
            (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ‖fourierCoeff (densityOfSubset S) (0 : AddChar G ℂ)‖ ^ 2
        + ∑ ψ ∈ specExcl281 S,
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
        symm
        unfold specExcl281
        exact Finset.add_sum_erase _ _ h0mem
    _ = 1 + ∑ ψ ∈ specExcl281 S,
          ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
        simp [fourierCoeff_densityOfSubset_zero hS]

/-- **Dom spectrum step (Sub293 parametrized step at `E = Spec∖0`).**
Some Bohr translate has density
`≥ α * (1 + (∑_E ‖μ̂‖²)/4) ≥ α * (1 + (specFourth - 1)/4)`, with the
usual (weak) Bohr size bound. -/
theorem dom_bohr_gain281 {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      ((S.card : ℝ) / (Fintype.card (ZMod p) : ℝ))
          * (1 + (∑ ψ ∈ specExcl281 S,
              ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2) / 4)
        ≤ dens127 S (bohrSet D' ρ') x ∧
      specFourth S (1 / 4 : ℝ)
        ≤ 1 + ∑ ψ ∈ specExcl281 S,
            ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 ∧
      (bohrSet D' ρ').Nonempty ∧
      (((ρ' / 10) ^ D'.card) * (p : ℝ)
        ≤ ((bohrSet D' ρ').card : ℝ)) := by
  have h0not : (0 : AddChar (ZMod p) ℂ) ∉ specExcl281 S := by
    intro hh
    exact (Finset.mem_erase.mp hh).1 rfl
  obtain ⟨D', ρ', x, -, -, -, -, hBne, -, hdens, hsize⟩ :=
    exists_bohr_density_increment_of_finset263 hS (specExcl281 S) h0not
  rw [ZMod.card p] at hsize
  exact ⟨D', ρ', x, hdens, specFourth_le281 hS, hBne, hsize⟩

/-- **Dom gain reaches `(1+1/1024)μ` if `specFourth ≥ 3589/512`**
(uniformly over `p ≤ (5/2)N`): pure arithmetic. -/
theorem dom_gain_needed_of_spec_large281 {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp0 : 0 < p) (hp25 : p ≤ 5 * N / 2)
    (hspec : (3589 / 512 : ℝ) ≤ spec) :
    (1 + 1 / 1024) * μ ≤ (μ * N / p) * (1 + (spec - 1) / 4) := by
  have hpN : p / N ≤ 5 / 2 := by
    rw [div_le_iff₀ hN]
    linarith [hp25]
  have hαnn : (0 : ℝ) ≤ μ * N / p :=
    div_nonneg (mul_nonneg hμ.le hN.le) hp0.le
  have hG : (5125 / 2048 : ℝ) ≤ 1 + (spec - 1) / 4 := by linarith [hspec]
  calc (1 + 1 / 1024) * μ = (μ * N / p) * ((1025 / 1024) * (p / N)) := by
        field_simp [hp0.ne', hN.ne'] <;> ring
    _ ≤ (μ * N / p) * ((1025 / 1024) * (5 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpN (by norm_num)) hαnn
    _ = (μ * N / p) * (5125 / 2048) := by ring
    _ ≤ (μ * N / p) * (1 + (spec - 1) / 4) :=
        mul_le_mul_of_nonneg_left hG hαnn

/-- **Dom gain provably insufficient below the threshold:** if
`specFourth ≤ 641/128` then the spectrum-step bound
`α * (1 + (specFourth-1)/4)` is `< (1+1/1024)μ` (given only
`p > 2N`).  So `specFourth > 641/128` is necessary for this route. -/
theorem dom_gain_lt_needed_of_spec_small281 {μ N p spec : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) (hp : 2 * N < p)
    (hspec1 : (1 : ℝ) ≤ spec) (hspec : spec ≤ 641 / 128) :
    (μ * N / p) * (1 + (spec - 1) / 4) < (1 + 1 / 1024) * μ := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hNp : N / p < 1 / 2 := by
    rw [div_lt_iff₀ hp0]
    linarith [hp]
  have hG2 : 1 + (spec - 1) / 4 ≤ 1025 / 512 := by linarith [hspec]
  have hGpos : (0 : ℝ) < 1 + (spec - 1) / 4 := by linarith [hspec1]
  have hprodlt : (N / p) * (1 + (spec - 1) / 4) < (1 / 2) * (1025 / 512) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hNp hGpos)
      (mul_le_mul_of_nonneg_left hG2 (by norm_num))
  calc (μ * N / p) * (1 + (spec - 1) / 4)
      = μ * ((N / p) * (1 + (spec - 1) / 4)) := by ring
    _ < μ * ((1 / 2) * (1025 / 512)) :=
        mul_lt_mul_of_pos_left hprodlt hμ
    _ = (1 + 1 / 1024) * μ := by ring

/-- **Cauchy–Schwarz lower bound for `specFourth` under domination:**
`(2/3) * (p / |S|²) < specFourth`.  (Parseval `∑‖μ̂‖² = p/|S|`,
Cauchy `(∑‖μ̂‖²)² ≤ p * (specFourth + compFourth)`, and
`compFourth < specFourth/2`.) -/
theorem specFourth_lower_of_dom281 {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : S.Nonempty)
    (hdom : compFourth S (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)) :
    (2 / 3) * ((p : ℝ) / (S.card : ℝ) ^ 2) < specFourth S (1 / 4 : ℝ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    rw [ZMod.card p] at hh
    exact_mod_cast hh
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hparseval := sum_norm_fourierCoeff_density_sq127 hS
  rw [ZMod.card p] at hparseval
  have hcardAdd : Fintype.card (AddChar (ZMod p) ℂ) = p := by
    rw [AddChar.card_eq, ZMod.card p]
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun ψ : AddChar (ZMod p) ℂ =>
      ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2)
  simp only [hparseval] at hcauchy
  have hcarduniv : (((Finset.univ : Finset (AddChar (ZMod p) ℂ)).card : ℕ) : ℝ)
      = (p : ℝ) := by
    rw [Finset.card_univ, hcardAdd]
  have hsum4 : (∑ ψ : AddChar (ZMod p) ℂ,
        (‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2) ^ 2)
      = ∑ ψ : AddChar (ZMod p) ℂ,
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 :=
    Finset.sum_congr rfl (fun ψ _ => by ring)
  simp only [hcarduniv, hsum4, ← specFourth_add_compFourth263] at hcauchy
  have hTlt : specFourth S (1 / 4 : ℝ) + compFourth S (1 / 4 : ℝ)
      < (3 / 2) * specFourth S (1 / 4 : ℝ) := by linarith [hdom]
  have hple : (p : ℝ) / (S.card : ℝ) ^ 2
      ≤ specFourth S (1 / 4 : ℝ) + compFourth S (1 / 4 : ℝ) := by
    have heq : ((p : ℝ) / (S.card : ℝ)) ^ 2
        = (p : ℝ) * ((p : ℝ) / (S.card : ℝ) ^ 2) := by
      field_simp [hSpos.ne'] <;> ring
    rw [heq] at hcauchy
    exact le_of_mul_le_mul_left hcauchy hppos
  calc (2 / 3) * ((p : ℝ) / (S.card : ℝ) ^ 2)
      ≤ (2 / 3) * (specFourth S (1 / 4 : ℝ) + compFourth S (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hple (by norm_num)
    _ < (2 / 3) * ((3 / 2) * specFourth S (1 / 4 : ℝ)) :=
        mul_lt_mul_of_pos_left hTlt (by norm_num)
    _ = specFourth S (1 / 4 : ℝ) := by ring

/-- Non-diagonality at `p ≤ (5/2)N` forces `|A|²/p > 4/5`:
`μ|A| = |A|²/N > 2` and `p ≤ (5/2)N`. -/
theorem card_sq_div_p_gt281 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hN : 0 < Ns 0) {p : ℕ} (hp : 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    (4 / 5 : ℝ) < (A.card : ℝ) ^ 2 / (p : ℝ) := by
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hN
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hμeq : density261 A (box261 Ns) = (A.card : ℝ) / (Ns 0 : ℝ) := by
    unfold density261
    rw [card_box261_one274]
  have h2N : 2 * (Ns 0 : ℝ) < (A.card : ℝ) ^ 2 := by
    have hh := hndiag
    rw [hμeq] at hh
    have heq : (A.card : ℝ) / (Ns 0 : ℝ) * (A.card : ℝ)
        = (A.card : ℝ) ^ 2 / (Ns 0 : ℝ) := by
      field_simp [hNposR.ne'] <;> ring
    rw [heq] at hh
    exact (lt_div_iff₀ hNposR).mp hh
  rw [lt_div_iff₀ hpposR]
  linarith [h2N, hp25]

/-- Hence the Cauchy lower bound `(2/3)/(|S|²/p)` is `< 5/6` in the
non-diagonal regime — weaker than the trivial `specFourth ≥ 1`,
and far below the `641/128` threshold of
`dom_gain_lt_needed_of_spec_small281`. -/
theorem cauchy_lower_lt_five_sixth281 {a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (h : (4 / 5 : ℝ) < a ^ 2 / p) :
    (2 / 3) * (p / a ^ 2) < 5 / 6 := by
  have hpos : (0 : ℝ) < a ^ 2 / p := div_pos (pow_pos ha 2) hp
  rw [show (2 / 3 : ℝ) * (p / a ^ 2) = (2 / 3) / (a ^ 2 / p) by
    field_simp [ha.ne', hp.ne'] <;> ring, div_lt_iff₀ hpos]
  linarith [h]

/-! ## §5. Per-case conditional successors at a large prime -/

/-- **Dom case, conditional:** if `specFourth ≥ 3589/512` and
packaging/size data are available for every Bohr piece, the
spectrum step gives a Sub361 `StepProps270` successor. -/
theorem dom_step270_of_packaging281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (hpack : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      Packaging281 (A := A) D' ρ' x
        ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hdensgain, hspecle, -, -⟩ :=
    dom_bohr_gain281 (S := A.image (castP276 p)) hSne
  have hαeq := alpha_eq281 hsub hNpos hpgt
  rw [hαeq] at hdensgain
  have hsumSpec : specFourth (A.image (castP276 p)) (1 / 4 : ℝ) - 1
      ≤ ∑ ψ ∈ specExcl281 (A.image (castP276 p)),
          ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) ψ‖ ^ 2 := by
    linarith [hspecle]
  have hαnn : (0 : ℝ)
      ≤ density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ) :=
    div_nonneg (mul_nonneg hμpos.le hNposR.le) hpposR.le
  have hgα : (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ))
        * (1 + (specFourth (A.image (castP276 p)) (1 / 4 : ℝ) - 1) / 4)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hαnn) hdensgain
    linarith [hsumSpec]
  have hgneed := dom_gain_needed_of_spec_large281
    (μ := density261 A (box261 Ns)) (N := (Ns 0 : ℝ)) (p := (p : ℝ))
    (spec := specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    hμpos hNposR hpposR hp25 hspec
  have hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
    le_trans hgneed hgα
  obtain ⟨hpack1, hB1⟩ := hpack D' ρ' x
  exact step270_of_packaging281 hd0 hsub hdens hg hpack1 hB1

/-- **¬dom case, conditional:** if packaging/size data are available
for every Bohr piece, the off-spectrum `3α` gain gives a Sub361
`StepProps270` successor. -/
theorem not_dom_step270_of_packaging281 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (hpack : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      Packaging281 (A := A) D' ρ' x
        ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, -, -, -, -, -, -, hg3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  have hαeq := alpha_eq281 hsub hNpos hpgt
  rw [hαeq] at hg3
  have hgneed := needed_le_three_mul_alpha_of_p_le_five_half278
    hμpos hNposR hpposR hp25
  have hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x :=
    le_trans hgneed hg3
  obtain ⟨hpack1, hB1⟩ := hpack D' ρ' x
  exact step270_of_packaging281 hd0 hsub hdens hg hpack1 hB1

/-! ## §6. Remaining inputs, target predicate, conditional discharge -/

/-- Remaining input 1: packaging + Bohr size for every Bohr piece
of every rank-1 configuration at every prime `p ∈ (2N, (5/2)N]`.
Not supplied by Sub293 (see `sanders_bound_not_Blarge281` and the
header) nor by Sub345 (whose packaging is only for its special
piece `|B'| = p` in `ZMod p × ZMod 2`). -/
def PackagingInput281 {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        Packaging281 (A := A) D' ρ' x
          ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')

/-- Remaining input 2 (dom case): at any prime `p > 2N`, either the
spectrum is large enough for the §4 gain (`specFourth ≥ 3589/512`)
or the many bound `ManyPropsWeak (1/4)` holds.  Domination alone
implies neither (§4; `dom_without_many281` refutes the second
disjunct in general — here it is a disjunction, so the input
asserts: whenever Many fails under domination, the spectrum is
large). -/
def DomInput281 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
        < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) →
      (3589 / 512 : ℝ)
          ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
        ∨ Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩

/-- Target predicate: rank-1 `κ = 1/4` many bound or genuine
Sub361 `StepProps270` successor, in the `μ ≤ 1/2` non-diagonal
regime (the `hRothInput277`/`RothInput271` shape with the Sub361
step predicate). -/
def RothInput281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c'

/-- **Large case (`N ≥ N0`), conditional on `PackagingInput281` and
`DomInput281`.**  Prime `p ∈ (2N, (5/2)N]` from `hprime`
(`prime_large281`); dom/¬dom split at `S = cast(A)`. -/
theorem large_discharge281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hpack : PackagingInput281 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr))
    (hdomIn : DomInput281)
    (N0 : ℕ) (hprime : ∀ N : ℕ, N0 ≤ N →
      ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 3 * N ∧
        (p : ℝ) ≤ 5 * (N : ℝ) / 2 ∧ 4 * B279 * (B279 + 1) ≤ N)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0 ≤ Ns 0) :
    Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime (Ns 0) hlarge
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpackp : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ)
      (x : ZMod p),
      Packaging281 (A := A) D' ρ' x
        ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') :=
    fun D' ρ' x => hpack hd0 hsub hdens hpgt hp25 D' ρ' x
  by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
  · rcases hdomIn hd0 hsub hdens hμle hndiag hpgt hdom with hspec | hmany
    · exact Or.inr (dom_step270_of_packaging281 hd0 hsub hdens
        hpgt hp25 hspec hpackp)
    · exact Or.inl hmany
  · exact Or.inr (not_dom_step270_of_packaging281 hd0 hsub hdens
      hpgt hp25 hdom hpackp)

/-- Small-range discharge modulo Sub329 `RothInput271` (any `N0`;
the hypothesis is only used as the case selector downstream, as in
Sub369 `small279_of_roth279`). -/
theorem small281_of_roth271 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr))
    (N0 : ℕ)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (_hsmall : Ns 0 < N0) :
    Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 ⟨1, Ns, A⟩ c' := by
  rcases hroth hd0 hsub hdens hμle hndiag with hm | ⟨c', hc'⟩
  · exact Or.inl hm
  · exact Or.inr ⟨c', step270361_of_step269281 hc'⟩

/-- **`hRothInput278_discharge281` (conditional form).**  The target
`RothInput281` (many `κ = 1/4` or Sub361 `StepProps270` successor
at rank 1, `μ ≤ 1/2` non-diagonal) modulo exactly:
`PackagingInput281`, `DomInput281`, and the small-range
disjunction below the threshold `N0` (which follows from
`RothInput271` by `small281_of_roth271`).  Large `N` uses the
prime-gap dichotomy (`prime_large281`, normalised to the
`N0`/`hprime` of `large_discharge281`); the three inputs are
**not** proved here — see the header for the per-case audit. -/
theorem hRothInput278_discharge281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hpack : PackagingInput281 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr))
    (hdomIn : DomInput281)
    (N0 : ℕ) (hprime : ∀ N : ℕ, N0 ≤ N →
      ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 3 * N ∧
        (p : ℝ) ≤ 5 * (N : ℝ) / 2 ∧ 4 * B279 * (B279 + 1) ≤ N)
    (hsmall : ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      2 < density261 A (box261 Ns) * (A.card : ℝ) →
      Ns 0 < N0 →
      Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
      ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
        d0 ⟨1, Ns, A⟩ c') :
    RothInput281 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμle hndiag
  by_cases hlarge : N0 ≤ Ns 0
  · exact large_discharge281 hpack hdomIn N0 hprime hd0 hsub hdens
      hμle hndiag hlarge
  · exact hsmall hd0 hsub hdens hμle hndiag (not_le.mp hlarge)

/-- **Sub369 large outcome at the same threshold** (recorded for
comparison; not used above): split + `Reduced810Form273` at
rank 2 gives `ManyProps279 (κ_eff = 2^{-62}) ∨ StepProps270
(Sub342) ∨ NiceInterm279`, under `1 ≤ C10`, `0 ≤ Cd2, Cr`, `1 ≤ K63`
(Sub369 `lossDom279_of_C10ge`, `rankStep279_of_K63ge`). -/
theorem large279_outcome281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) (hK63 : 1 ≤ K63)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hlarge : 4 * B279 * (B279 + 1) ≤ Ns 0) :
    LargeOutcome279 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) (d0 := d0) Ns A :=
  large279 hd0 (lossDom279_of_C10ge hd0 hC10 hCd2 hCr)
    (rankStep279_of_K63ge hd0 hK63) hsub hlarge

/-- **Amended field discharged unconditionally (modulo signs):**
Sub364 `RothInput278` (`Many(1/4) ∨ StepProps275` successor),
via Sub351.  Covers the dom case, where the `(1+1/1024)` gain is
unavailable (§4); does not fit the Sub361 chain. -/
theorem amended_discharge281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    Erdos787Analytic.Sub364Roth277.RothInput278 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) :=
  hRothInput278_discharge278 hC10 hCd2 hCr

/-- Amended successor in all regimes (Sub351, modulo signs). -/
theorem step275_successor281 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ c', StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' :=
  exists_step275_of_config275 hC10 hCd2 hCr hd0 hsub hdens

/-- **Domination does not give Many(1/4)** (Sub364 `dom_without_many278`,
Sub357 digit family at `m = 5`): dom holds in the Roth regime yet
`¬ManyPropsWeak (1/4)`. -/
theorem dom_without_many281 :
    compFourth S276 (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth S276 (1 / 4 : ℝ) ∧
    density261 A276 (box261 Ns276) ≤ 1 / 2 ∧
    2 < density261 A276 (box261 Ns276) * (A276.card : ℝ) ∧
    ¬ Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns276, A276⟩ :=
  dom_without_many278

/-- The Sub357 counterexample configuration nevertheless has a
genuine `StepProps269` successor (Sub364 §5: shrink the box
`243 → 123`, density doubles) — at zero constants, `d0 = 3`. -/
theorem step269_A276_successor281 :
    ∃ c', StepProps269 (K63 := 0) (Csize := 0) (C10 := 0)
      (Cd2 := 0) (Cr := 0) 3 ⟨1, Ns276, A276⟩ c' :=
  step269_A276_zero278

end Erdos787Analytic.Sub376RothDichotomy

#print axioms Erdos787Analytic.Sub376RothDichotomy.prime_large281
#print axioms Erdos787Analytic.Sub376RothDichotomy.not_dom_gain281
#print axioms Erdos787Analytic.Sub376RothDichotomy.step270_of_packaging281
#print axioms Erdos787Analytic.Sub376RothDichotomy.not_dom_step270_of_Blarge281
#print axioms Erdos787Analytic.Sub376RothDichotomy.dom_bohr_gain281
#print axioms Erdos787Analytic.Sub376RothDichotomy.specFourth_lower_of_dom281
#print axioms Erdos787Analytic.Sub376RothDichotomy.large_discharge281
#print axioms Erdos787Analytic.Sub376RothDichotomy.hRothInput278_discharge281
#print axioms Erdos787Analytic.Sub376RothDichotomy.amended_discharge281
#print axioms Erdos787Analytic.Sub376RothDichotomy.dom_without_many281
