import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub380Packaging
import Erdos787Analytic.Sub385Capstone10

/-!
# Sub284: discharge of the `hDomConv283` field (KmInputs280)

Scratch only: `C:\Temp\opencode\sub284_domconv283.lean` (+ report
`C:\Temp\opencode\sub284_domconv283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub284_domconv283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub386DomConv283`.

## Verbatim target (Sub385Capstone10, §6)

`StepProps270` (local, lines 285-292): subset,
`(1+1/1024) * density265 c ≤ density265 c'`, rank step,
`2^{-loss270 …} * |c.2.2| ≤ |c'.2.2|`, and the **sharp**
midpoint clause `((midCount261 c'.2.2 : ℕ) : ℝ)
≤ ((midCount261 c.2.2 : ℕ) : ℝ)` (no loss factor).

`DomConv283` (lines 5499-5518): for `0 ≤ d0`, `A ⊆ box261 Ns`,
`2^{-d0} ≤ μ ≤ 1/2`, `2 < μ|A|`, prime `p ∈ (2N, (5/2)N]`,
domination `compFourth … < (1/2)·specFourth …` and
`3589/512 ≤ specFourth …` (both at `S = castP276(A)`, `η = 1/4`):
`(∃ c', StepProps270-local c') ∨ ManyPropsWeak (1/4) ∨
(∃ c', StepProps275 c')` at the explicit 278 constants.
Record field: `KmInputs280.hDomConv283` (line 5656).
Consumption: `step280_rank1` (lines 5726-5734) forwards the three
disjuncts to `ManyPropsKM282 ∨ StepProps270 ∨ StepProps275`.

## Successor form needed: genuine, not NoMid

`seqCfg277` (Sub385, KmInputs279 chain) consumes **every**
`StepProps270` field: `.1` (subset) and `.2.1` (density) for the
invariant/step-count, `.2.2.1` (rank) for the rank bound,
`.2.2.2.1` (size) for termination, and `.2.2.2.2` (midCount) at
`hcount` (line 5217: `(nextCfg277_step …).2.2.2.2`) for the
terminal bound `midCount(seq n) ≤ midRepInt T`.  Hence a NoMid
successor (Sub380 `StepProps270NoMid282`) is **not** acceptable
to that chain without amending `seqCfg277`/`TerminalAt277`/`hcount`
(and `step277`) itself; there is no `seqCfg280` in Sub385.
`step270361_iff_noMid_and_mid283` (Sub381) and the local analogue
`stepProps270_local_iff_noMid_and_mid284` below make the gap exact:
genuine = NoMid ∧ sharp midCount.  The compressed representative
of Sub380 `packaging282_of_any` (full interval `[1,m]`) satisfies
the NoMid fields but its midCount can increase
(`compression_midCount_increase284` = Sub380
`midCount_strictMono_compression282`: `{1,2,4,8} → {1,2,3,4}`,
`4 → 8`); the cast-preimage piece in the original box has free
midCount monotonicity (`piece_midCount_le284`) but density
`dens127·|B'|/N` (`piece_density284` = Sub376
`piece_density281`), so it gives a genuine successor only under
the extra `N ≤ |B'|` input (`domConv283_originalBox284`), which
Sanders `bsize282_sanders` (`2^{-loss}·N ≤ |B'|`) does not supply.

## Deliverables

* `domConv283_genuine_or_many284`: the assigned two-disjunct form
  `∃ c', StepProps270-local c' ∨ ManyPropsWeak (1/4)` at every
  dom/high-`sf` setup, **modulo** Sub381 `DomPackaging283`
  (Packaging281 for Sanders dom pieces; restated there, hypothesis
  here verbatim — not proved here, and not implied by
  `packaging282_of_any`).  Via Sub381
  `dom_conversion283_genuine` (which routes through
  `dom_piece_sanders283`/`dom_dens_gain283` +
  `bsize282_sanders`), converted to the local predicate by
  Sub385 `stepProps270_local_of_361279`.  Domination/`μ ≤ 1/2`/
  non-diagonality are unused.
* `hDomConv283_discharge284`: Sub385-verbatim `DomConv283`
  modulo `DomPackaging283`, taking the genuine first disjunct.
* `domConv283_noMid284`: the unconditional NoMid successor
  (Sub381 `dom_conversion283`) at the 278 constants, for contrast.
* `hDomConv283_discharge284_uncond`: the verbatim field
  **unconditionally**, via the third disjunct `StepProps275`
  (Sub376 `step275_successor281`) — flagged non-informative:
  `StepProps275` (density `(1/4)μ`) does not feed `seqCfg277`
  (Sub385 lines 985-986), it is only forwarded by `step280_rank1`.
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

namespace Erdos787Analytic.Sub386DomConv283

/-! ## §1. Explicit-constant facts at the 278 record -/

/-- `1000 ≤ C10_278` (the hypothesis `bsize282_sanders` /
`dom_conversion283(_genuine)` need): `C10_278 = 269·K63_278` with
`K63_278 ≥ 4`. -/
theorem C10_278_ge_1000_284 :
    (1000 : ℝ) ≤ Erdos787Analytic.Sub385Capstone10.C10_278 := by
  have hK : (4 : ℝ)
      ≤ (Erdos787Analytic.Sub385Capstone10.K63_278 : ℝ) := by
    norm_num [Erdos787Analytic.Sub385Capstone10.K63_278]
  unfold Erdos787Analytic.Sub385Capstone10.C10_278
  linarith

/-! ## §2. Field audit: local genuine = NoMid ∧ sharp midCount -/

/-- The local (Sub385) and Sub361 `loss270` are the same formula. -/
theorem loss270_local_eq_361_284 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) :
    Erdos787Analytic.Sub385Capstone10.loss270 Csize C10 Cd2 Cr d0 r
      = Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 r :=
  rfl

/-- **Field audit (local form).**  Sub385-local `StepProps270` is
exactly Sub380 `StepProps270NoMid282` plus the sharp clause
`midCount261 c'.2.2 ≤ midCount261 c.2.2` (Sub381
`step270361_iff_noMid_and_mid283` is the Sub361 analogue). -/
theorem stepProps270_local_iff_noMid_and_mid284 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ} {c c' : Cfg265} :
    Erdos787Analytic.Sub385Capstone10.StepProps270 (K63 := K63)
        (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c'
      ↔ Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
          (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
          (Cr := Cr) d0 c c'
        ∧ ((midCount261 c'.2.2 : ℕ) : ℝ)
          ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨⟨h1, h2, h3, ?_⟩, h5⟩
    rw [loss270_local_eq_361_284] at h4
    exact h4
  · intro h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine ⟨h1, h2, h3, ?_, h5⟩
    rw [loss270_local_eq_361_284]
    exact h4

/-- NoMid successor + sharp midCount ⇒ genuine local successor. -/
theorem stepProps270_local_of_noMid284 {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ} {c c' : Cfg265}
    (h : Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 c c')
    (hmid : ((midCount261 c'.2.2 : ℕ) : ℝ)
      ≤ ((midCount261 c.2.2 : ℕ) : ℝ)) :
    Erdos787Analytic.Sub385Capstone10.StepProps270 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 c c' :=
  stepProps270_local_iff_noMid_and_mid284.mpr ⟨h, hmid⟩

/-- **The `hcount` consumption, abstractly.**  Along any chain of
genuine local steps, `midCount261` is nonincreasing — this is the
`.2.2.2.2` projection `seqCfg277`'s `hcount` induction consumes
(Sub385 line 5217).  A NoMid chain has no such invariant. -/
theorem midCount_seq_le284 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {seq : ℕ → Cfg265}
    (hstep : ∀ i, Erdos787Analytic.Sub385Capstone10.StepProps270
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 (seq i) (seq (i + 1))) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ ((midCount261 (seq 0).2.2 : ℕ) : ℝ) := by
  induction n with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (hstep k).2.2.2.2 ih

/-- Compression can increase `midCount261` (Sub380 §4): the
order-compressed representative `{1,2,3,4}` of `{1,2,4,8}` has
strictly more midpoint triples.  Hence `packaging282_of_any`
cannot supply the midCount clause of `Packaging281`. -/
theorem compression_midCount_increase284 :
    midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (4 : ℤ), fun _ : Fin 1 => (8 : ℤ)} :
      Finset (Fin 1 → ℤ))
      < midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (3 : ℤ), fun _ : Fin 1 => (4 : ℤ)} :
      Finset (Fin 1 → ℤ)) :=
  Erdos787Analytic.Sub380Packaging.midCount_strictMono_compression282

/-! ## §3. Original-box piece: free midCount, obstructed density -/

/-- The cast-preimage piece `piece281 A D' ρ' x ⊆ A` has
`midCount261` monotone for free (subset, `midCount261_mono`). -/
theorem piece_midCount_le284 {p : ℕ} [NeZero p]
    {A : Finset (Fin 1 → ℤ)} {D' : Finset (AddChar (ZMod p) ℂ)}
    {ρ' : ℝ} {x : ZMod p} :
    midCount261 (Erdos787Analytic.Sub376RothDichotomy.piece281
      A D' ρ' x) ≤ midCount261 A :=
  midCount261_mono
    (Erdos787Analytic.Sub376RothDichotomy.piece281_subset281 A D' ρ' x)

/-- Exact original-box density of the cast-preimage piece
(Sub376 `piece_density281`): `dens127 · |B'| / N`, **not**
`dens127`.  With `dens127 ≥ α(1+(sf-1)/4)`, `α = μN/p`
(Sub381 correction: `|box261 Ns| = Ns 0 = N`), this is
`≥ μ(1+(sf-1)/4)·|B'|/p` — the factor `|B'|/p` is what the
`2^{-loss}N ≤ |B'|` Sanders bound cannot make `≥ 1/2.75`. -/
theorem piece_density284 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hN : 0 < Ns 0)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hB : ((bohrSet D' ρ').card : ℝ) ≠ 0) :
    density261 (Erdos787Analytic.Sub376RothDichotomy.piece281
        A D' ρ' x) (box261 Ns)
      = dens127 (A.image
          (Erdos787Analytic.Sub357RothInput.castP276 p))
          (bohrSet D' ρ') x
        * ((bohrSet D' ρ').card : ℝ) / (Ns 0 : ℝ) :=
  Erdos787Analytic.Sub376RothDichotomy.piece_density281
    hsub hN hpgt D' ρ' x hB

/-- **Original-box genuine conversion at the 278 constants**
(Sub381 `dom_conversion283_originalBox` + Sub385
`stepProps270_local_of_361279`): genuine local successor in the
*original* box, under the extra hypothesis `hBlarge`
(`N ≤ |B'|` for every Sanders dom piece) that
`bsize282_sanders` does not supply. -/
theorem domConv283_originalBox284 :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
        (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
        (3589 / 512 : ℝ) ≤ specFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
            (1 / 4 : ℝ) →
        (∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ)
            (_x : ZMod p), DissociatedSet D' →
          (∀ γ ∈ D', (1 / 4 : ℝ)
            ≤ ‖fourierCoeff (densityOfSubset
                (A.image
                  (Erdos787Analytic.Sub357RothInput.castP276 p))) γ‖) →
          ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
          (Ns 0 : ℝ) ≤ ((bohrSet D' ρ').card : ℝ)) →
        ∃ c', Erdos787Analytic.Sub385Capstone10.StepProps270
          (K63 := Erdos787Analytic.Sub385Capstone10.K63_278)
          (Csize := Erdos787Analytic.Sub385Capstone10.Csize278)
          (C10 := Erdos787Analytic.Sub385Capstone10.C10_278)
          (Cd2 := Erdos787Analytic.Sub385Capstone10.Cd2_278)
          (Cr := Erdos787Analytic.Sub385Capstone10.Cr_278)
          d0 ⟨1, Ns, A⟩ c' := by
  intro d0 hd0 Ns A hsub hdens p hpNez hpgt hp25 hspec hBlarge
  haveI : NeZero p := hpNez
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub381DomConv.dom_conversion283_originalBox
      Erdos787Analytic.Sub385Capstone10.C10_278_nonneg
      Erdos787Analytic.Sub385Capstone10.Cd2_278_nonneg
      Erdos787Analytic.Sub385Capstone10.Cr_278_nonneg
      hd0 hsub hdens hpgt hp25 hspec hBlarge
  exact ⟨c', Erdos787Analytic.Sub385Capstone10.stepProps270_local_of_361279 hc'⟩

/-! ## §4. The discharge modulo `DomPackaging283` -/

/-- **Assigned two-disjunct form, modulo `DomPackaging283`.**
At every dom setup with `sf ≥ 3589/512` and `p ≤ (5/2)N`
(indeed domination, `μ ≤ 1/2` and non-diagonality are unused),
there is a genuine Sub385-local `StepProps270` successor — or
`ManyPropsWeak (1/4)`.  Route: Sub381 `dom_dens_gain283`
(Sanders piece from `dom_piece_sanders283` at
`E = Spec_{1/4} ∖ {0}`, density `(1+1/1024)μ ≤ dens127` via
`dom_gain_needed283`/`threshold_iff282`) +
`DomPackaging283` + Sub380 `bsize282_sanders`, i.e. Sub381
`dom_conversion283_genuine`, converted to the local predicate. -/
theorem domConv283_genuine_or_many284
    (hpack283 : Erdos787Analytic.Sub381DomConv.DomPackaging283) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      2 < density261 A (box261 Ns) * (A.card : ℝ) →
      ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
        (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
        compFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
            (1 / 4 : ℝ)
          < (1 / 2 : ℝ) * specFourth
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
              (1 / 4 : ℝ) →
        (3589 / 512 : ℝ) ≤ specFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
            (1 / 4 : ℝ) →
        (∃ c', Erdos787Analytic.Sub385Capstone10.StepProps270
          (K63 := Erdos787Analytic.Sub385Capstone10.K63_278)
          (Csize := Erdos787Analytic.Sub385Capstone10.Csize278)
          (C10 := Erdos787Analytic.Sub385Capstone10.C10_278)
          (Cd2 := Erdos787Analytic.Sub385Capstone10.Cd2_278)
          (Cr := Erdos787Analytic.Sub385Capstone10.Cr_278)
          d0 ⟨1, Ns, A⟩ c') ∨
        Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ := by
  intro d0 hd0 Ns A hsub hdens _hμle _hndiag p hpNez hpgt hp25
    _hdom hspec
  haveI : NeZero p := hpNez
  refine Or.inl ?_
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub381DomConv.dom_conversion283_genuine
      (K63 := Erdos787Analytic.Sub385Capstone10.K63_278)
      (Csize := Erdos787Analytic.Sub385Capstone10.Csize278)
      (C10 := Erdos787Analytic.Sub385Capstone10.C10_278)
      (Cd2 := Erdos787Analytic.Sub385Capstone10.Cd2_278)
      (Cr := Erdos787Analytic.Sub385Capstone10.Cr_278)
      C10_278_ge_1000_284
      Erdos787Analytic.Sub385Capstone10.Cd2_278_nonneg
      Erdos787Analytic.Sub385Capstone10.Cr_278_nonneg
      hpack283 hd0 hsub hdens hpgt hp25 hspec
  exact ⟨c', Erdos787Analytic.Sub385Capstone10.stepProps270_local_of_361279 hc'⟩

/-- **`hDomConv283_discharge284`: the Sub385-verbatim field**
`DomConv283` **modulo `DomPackaging283`** (Sub381 §4:
`Packaging281` — `tt, A'` with `|A'| = |translateBack|`,
`|box tt| = |B'|`, `midCount261 A' ≤ midCount261 A` — restricted
to Sanders dom pieces at `p ∈ (2N, (5/2)N]`), proved via the
genuine first disjunct (`domConv283_genuine_or_many284`).  This
is the form `step280_rank1` needs for its `StepProps270`
disjunct; the hypothesis is isolated, not discharged here. -/
theorem hDomConv283_discharge284
    (hpack283 : Erdos787Analytic.Sub381DomConv.DomPackaging283) :
    Erdos787Analytic.Sub385Capstone10.DomConv283 := by
  unfold Erdos787Analytic.Sub385Capstone10.DomConv283
  intro d0 hd0 Ns A hsub hdens hμle hndiag p hpNez hpgt hp25 hdom
    hspec
  haveI : NeZero p := hpNez
  rcases domConv283_genuine_or_many284 hpack283 hd0 hsub hdens hμle
      hndiag hpgt hp25 hdom hspec with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **Unconditional NoMid successor at the 278 constants**
(Sub381 `dom_conversion283`: `packaging282_of_any` density exact
`= dens127`, `bsize282_sanders` size).  Satisfies every local
`StepProps270` field except the sharp midCount clause; cf.
`stepProps270_local_iff_noMid_and_mid284`. -/
theorem domConv283_noMid284 :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
        (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
        (3589 / 512 : ℝ) ≤ specFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
            (1 / 4 : ℝ) →
        ∃ c', Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
          (K63 := Erdos787Analytic.Sub385Capstone10.K63_278)
          (Csize := Erdos787Analytic.Sub385Capstone10.Csize278)
          (C10 := Erdos787Analytic.Sub385Capstone10.C10_278)
          (Cd2 := Erdos787Analytic.Sub385Capstone10.Cd2_278)
          (Cr := Erdos787Analytic.Sub385Capstone10.Cr_278)
          d0 ⟨1, Ns, A⟩ c' := by
  intro d0 hd0 Ns A hsub hdens p hpNez hpgt hp25 hspec
  haveI : NeZero p := hpNez
  exact Erdos787Analytic.Sub381DomConv.dom_conversion283
    (K63 := Erdos787Analytic.Sub385Capstone10.K63_278)
    (Csize := Erdos787Analytic.Sub385Capstone10.Csize278)
    (C10 := Erdos787Analytic.Sub385Capstone10.C10_278)
    (Cd2 := Erdos787Analytic.Sub385Capstone10.Cd2_278)
    (Cr := Erdos787Analytic.Sub385Capstone10.Cr_278)
    C10_278_ge_1000_284
    Erdos787Analytic.Sub385Capstone10.Cd2_278_nonneg
    Erdos787Analytic.Sub385Capstone10.Cr_278_nonneg
    hd0 hsub hdens hpgt hp25 hspec

/-- **Verbatim `DomConv283`, unconditionally — via the
`StepProps275` third disjunct** (Sub376 `step275_successor281`,
density `(1/4)μ`).  Recorded for completeness and flagged
non-informative: this successor does not feed `seqCfg277`
(Sub385 lines 985-986); `step280_rank1` merely forwards it.
The `seqCfg277`-usable discharge is
`hDomConv283_discharge284` above. -/
theorem hDomConv283_discharge284_uncond :
    Erdos787Analytic.Sub385Capstone10.DomConv283 := by
  unfold Erdos787Analytic.Sub385Capstone10.DomConv283
  intro d0 hd0 Ns A hsub hdens _hμle _hndiag _p _hpNez _hpgt _hp25
    _hdom _hspec
  exact Or.inr (Or.inr
    (Erdos787Analytic.Sub376RothDichotomy.step275_successor281
      Erdos787Analytic.Sub385Capstone10.C10_278_nonneg
      Erdos787Analytic.Sub385Capstone10.Cd2_278_nonneg
      Erdos787Analytic.Sub385Capstone10.Cr_278_nonneg
      hd0 hsub hdens))

end Erdos787Analytic.Sub386DomConv283

#print axioms Erdos787Analytic.Sub386DomConv283.C10_278_ge_1000_284
#print axioms Erdos787Analytic.Sub386DomConv283.stepProps270_local_iff_noMid_and_mid284
#print axioms Erdos787Analytic.Sub386DomConv283.midCount_seq_le284
#print axioms Erdos787Analytic.Sub386DomConv283.domConv283_genuine_or_many284
#print axioms Erdos787Analytic.Sub386DomConv283.hDomConv283_discharge284
#print axioms Erdos787Analytic.Sub386DomConv283.domConv283_noMid284
#print axioms Erdos787Analytic.Sub386DomConv283.hDomConv283_discharge284_uncond
#print axioms Erdos787Analytic.Sub386DomConv283.domConv283_originalBox284
