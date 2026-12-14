import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub444Assembly
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub445G2k
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub448Recentre
import Erdos787Analytic.Sub437Scaled435
import Erdos787Analytic.Sub450RankStep

/-!
# Sub452 — final assembly modulo P-A/P-B/P-C/Init452/VolStep452

Scratch only: `C:\Temp\opencode\sub452_final.lean`.
Namespace `Erdos787Analytic.Sub454Final`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub452_final.lean`. No `lake build`.

## Assignment hypotheses (verbatim forms, §1 below)

* **P-A `OutSpanDev452`**: Sub449 `outspan448_core`'s in-span SUM bound
  (`hin : ‖inSum448‖ ≤ (|G|/|B|)(ε/2)`), in the `η`-form
  `‖inSum452‖ ≤ η·(|G|/√(|T||X'|))` with `η ≤ (ε/2)√(αδB)`
  (Sub449 `inSum_norm_le448` form), under the deviation hypothesis
  `hDev` of `outspan448_core` verbatim.
* **P-B `PairCap452`**: Sub451 `pair442448_of_outspan448`'s hypotheses
  verbatim — Sub446's out-of-span hypothesis `hOut` and the cap
  `εdef·δc/Llog ≤ min(εout²αδB, 1/16)` — with conclusion `Pair442`.
  Proved in-file from Sub446 `cor442_proved` (`pairCap452_proved452`),
  i.e. P-B as an implication is discharged in-tree; the step inputs
  are `hOut` (from P-A via `outspan452_core`) and the cap choice.
* **P-C `SamplerTransfer452`**: Sub439 `Sampler438` verbatim
  (`sampler438_verbatim442`), fed to Sub448
  `sampler438c448_of_sampler438` + `c2_gain448`/`g2k_gain448`.
* **`Init452`**: Sub447 `initial442_of_data`'s hypothesis list
  verbatim (paired-good densities `hdens`/`hdens_half` at nested
  regular widths).  The whole-group `initial442` form does NOT
  suffice (assignment §: `B_i=univ` gives no Row test).
* **`VolStep452`**: volume ratio `|B'|≤|B|/10` at a floor265 step
  (`floor265 Γ ρ τ X ≤ ρ' ≤ 2·floor265`, Sub300 def verbatim) plus
  the assignment's `ρ' ≥ 1/(10|Γ'|) ` invariant.  See report flag:
  literal `floor265` gives only `ρ' ≥ ρτ²/(2·10⁶|Γ|²(1+T))`.

## Discharged in-tree (cited, not hypotheses)

`RankStep442` (Sub450 `rankstep448442`, explicit
`Crank452 = 24000000·70000·11000²·9216 + 2`); `two_sided438`
(Sub441, via Sub444 `terminal_univ442`); `trim438` (Sub438Trim,
via Sub444 `trim_dichotomy442`); `gamma442` (Sub447, `C442g=5000`);
`vol442`/`dom442` modulo `RankStep442` (Sub447+Sub450) — here
`vol452` (new cost accounting from `ledger452` totals) + `dom452`
(Sub447 `dom442` wrapper, `C452 = Cvol452 + C442g + 10000` from
`dom442`'s proof); Row gain corrected form `row_gain452`
(Sub446 `cor442_proved` factor `min((ε/2)²αδB,1/16)/2` + Sub438
`inTree_gain438`); C2/G2k gains (Sub448 `c2_gain448`/`g2k_gain448`
modulo `Sampler438c448`; Sub445 `g2k_gain442` grid form).

## Proved here

`in_add_out452`/`outspan452_core` (Sub449 core reproved for the
expanded sums), `row_gain452`, `pairCap452_proved452`,
`ledger_fin452` (finite product ledger), `phase1_bound452`
(`Π_{s+1}≥100Π_s`, `≤1000H+1` steps), `row_steps_bound452`
(two-phase: `≤1000H+1+(16/(ε²δc))·4000H`), `c2/g2k_steps_bound452`,
`ledger452` (bundles + rank total `≤Ctot452·k¹⁰H⁷`),
`H_cube_le452` (`H³≤64k²`), `vol452` (`Vol442` form,
`Cvol452` explicit), `dom452`, `terminal452`.

## Remaining gap (flagged, not hidden)

`Iter452` (§1): existence of the abstract iteration sequences
(`αseq,Vseq,γC,γG,msize,costseq,Δrank`, finite gains of the
`ledger452` hypotheses, schedule/volume bounds) together with
terminal data (`X',W,γ,m` with `Z438 ≥ 2^{-k}`).  Step gains
(`row_gain452`, `c2_gain452`, `g2k_gain452`) are proved in-file
from P-A/P-C; constructing the sequences from the step gains
(dependent choice over per-coordinate updates, with the
monotonicity invariant for the non-gaining coordinate flagged
in Sub444 `ledger442`) is NOT formalized here.  `config452_final`
is therefore modulo P-A..P-C, Init452, VolStep452 **and** Iter452.
The `Zval438`/`Z438` identification (Sub444 `terminal442` remark)
is likewise not bridged here; `terminal452` proves the `Zval438`
bound, `Iter452` supplies the `Z438` bound at terminal data.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre

namespace Erdos787Analytic.Sub454Final

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Constants (all explicit) -/

/-- Rank-step constant `Crank452` (Sub450 `rankstep448442`):
`24000000·70000·11000²·9216 + 2`. -/
noncomputable def Crank452 : ℝ := 24000000 * 70000 * 11000 ^ 2 * 9216 + 2

/-- Total-rank constant `Ctot452`: Row `64000·9216²·92160000 + 1001`,
C2 `(128·9216·5000)·Crank452`, G2k `(128·5000)·Crank452`. -/
noncomputable def Ctot452 : ℝ :=
  1001 + 64000 * 9216 ^ 2 * 92160000 +
    (128 * 9216 * 5000) * Crank452 + (128 * 5000) * Crank452

/-- Log-radius coefficient: `log(100·Ctot452) + 117`. -/
noncomputable def CL452 : ℝ := Real.log (100 * Ctot452) + 117

/-- Volume constant `Cvol452 = Cinit452 + 1 + Ctot452·CL452·64 + 1`
(the `64` from `H³ ≤ 64k²`, `H_cube_le452`). -/
noncomputable def Cvol452 : ℝ := 20001 + 1 + Ctot452 * CL452 * 64 + 1

/-- Initial volume constant (Sub447 `C442vol = 20000`, plus `1` for
the `α/2` vs `α` factor). -/
noncomputable def Cinit452 : ℝ := 20001

/-- Row parameters at `d = 9216k²` (Sub438 `eps_delta438`):
`ε = 1/(9216k²)`, `δc = 1/(92160000k³)`. -/
noncomputable def eps452 (k : ℕ) : ℝ := 1 / (9216 * (k : ℝ) ^ 2)

noncomputable def deltac452 (k : ℕ) : ℝ := 1 / (92160000 * (k : ℝ) ^ 3)

/-- C2 gain `δ = (log 2 / 32) / (9216k²)` (Sub448 `c2_gain448`). -/
noncomputable def deltaC2452 (k : ℕ) : ℝ := (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)

/-- G2k gain `δ = (log 2 / 32) / k` (Sub448 `g2k_gain448`). -/
noncomputable def deltaG452 (k : ℕ) : ℝ := (Real.log 2 / 32) / (k : ℝ)

/-! ## §1. The five assignment hypotheses + iteration package (verbatim forms) -/

/-- Correlation term at `χ` (Sub449 `term448`, expanded). -/
noncomputable def term452 (W X' T : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * relCoeff264 W χ

/-- Out-of-span sum (Sub449 `outSum448`). -/
noncomputable def outSum452 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
    term452 W X' T χ

/-- In-span non-trivial sum (Sub449 `inSum448`). -/
noncomputable def inSum452 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0, term452 W X' T χ

/-- **P-A `OutSpanDev452`.**  For every step datum
(`γ, ρ, ε, α, δB, W, X', T` with regularity/density antecedents and
Sub449 `outspan448_core`'s deviation hypothesis `hDev` verbatim),
there is `η ≤ (ε/2)·√(αδB)` with
`‖inSum452‖ ≤ η·(|G|/√(|T||X'|))` — Sub449 `inSum_norm_le448`'s
conclusion form; `hin452_of_outSpanDev452` below converts it to
`outspan448_core`'s `hin`. -/
def OutSpanDev452 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ},
    0 < ρ → 0 ≤ ε → 0 < α → 0 < δB →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    α ≤ (X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- **P-B `PairCap452`.**  Sub451 `pair442448_of_outspan448`
verbatim: under Sub446's out-of-span hypothesis `hOut` and the cap
`εdef·δc/Llog ≤ min(εout²αδB, 1/16)` (both stated verbatim),
`Pair442` holds.  Proved in-file (`pairCap452_proved452`). -/
def PairCap452 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    ∀ {α δB εout : ℝ}, 0 < α → 0 < εout → 0 < δB →
    α ≤ (W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    α ≤ (X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εout ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ →
    ∀ {X : Finset G} {εdef δc Llog : ℝ},
    εdef * δc / Llog ≤ min (εout ^ 2 * α * δB) (1 / 16) →
    Pair442 γ ρ W T X εdef δc Llog

/-- **P-C `SamplerTransfer452`.**  Sub439 `Sampler438` verbatim,
quantified over step data (instantiated at steps with
`δs ≤ (log 2)p/(32s)` and the A.5 rank budget). -/
def SamplerTransfer452 : Prop :=
  ∀ (Γj : Finset (AddChar G ℂ)) (ρj : ℝ) (W T X : Finset G) (δs rankBd : ℝ),
    Sampler438 Γj ρj W T X δs rankBd

/-- **`Init452`.**  Sub447 `initial442_of_data`'s hypothesis list
verbatim: nested regular widths `σ` at a common `Γplus` with rank
`≤ C442·H442 k`, radius `≥ exp(-C442·H442 k)`, and paired-good
densities `hdens`/`hdens_half` (densities `≥ α/2` of `S` in each
`Bohr(Γplus, σ i)` and in `Bohr(Γplus, σ i / 2)`). -/
def Init452 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    ∃ (Γplus : Finset (AddChar (ZMod N) ℂ)) (σ : Fin k → ℝ),
      (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ 2) ∧
      (∀ i j : Fin k, i ≤ j → σ i ≤ σ j) ∧
      (∀ i, IsRegularBohr Γplus (σ i)) ∧
      ((Γplus.card : ℝ) ≤ C442 * H442 k) ∧
      (∀ i, Real.exp (-(C442 * H442 k)) ≤ σ i) ∧
      (∀ i, (α / 2) * ((bohrSet Γplus (σ i)).card : ℝ) ≤
        ((S ∩ bohrSet Γplus (σ i)).card : ℝ)) ∧
      (∀ i, (α / 2) * ((bohrSet Γplus (σ i / 2)).card : ℝ) ≤
        ((S ∩ bohrSet Γplus (σ i / 2)).card : ℝ))

/-- **`VolStep452`.**  At a Sub334 floor265 step
(`ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`, `floor265` =
Sub300 def verbatim `(ρ·½·τ²)/(10⁶|Γ|²(1+T))`): volume ratio
`|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/10`, and the assignment's
radius invariant `ρ' ≥ 1/(10·|insert χ Γ|)`.  Flag (report):
literal `floor265` yields only `ρτ²/(2·10⁶|Γ|²(1+T)) ≤ ρ'`; the
`1/(10|Γ'|)` form is the assignment-claimed consequence, taken
here as part of the hypothesis. -/
def VolStep452 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ τ : ℝ},
    0 < ρ → ρ ≤ 2 →
    0 < ((Finset.univ.image γ).card : ℝ) →
    IsRegularBohr (Finset.univ.image γ) ρ →
    ∀ {X : Finset G}, X.Nonempty → X ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < τ → τ ≤ 1 / 4 →
    ∀ {χ : AddChar G ℂ} {ρ' : ℝ},
    floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
    ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
    ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10 ∧
    (1 : ℝ) / (10 * ((insert χ (Finset.univ.image γ)).card : ℝ)) ≤ ρ'

/-- **`Iter452` (flagged remaining package).**  Abstract iteration
sequences satisfying the finite gain/volume hypotheses of
`ledger452`/`vol452`, a combined schedule/rank bound, and terminal
data at step `n0 = nR + nC + nG` with `Z438 ≥ 2^{-k}` (Sub440
count hypothesis).  Existence from the step gains
(`row_gain452`, `c2_gain452`, `g2k_gain452`) by dependent choice
is the open iteration construction (see header/report). -/
def Iter452 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    ∃ (αseq Vseq : ℕ → ℝ) (γC γG : ℕ → Fin k → ℝ)
      (msize costseq Δrank : ℕ → ℝ) (nR nC nG n0 : ℕ)
      (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      (∀ s, 0 < αseq s) ∧ (∀ s, αseq s ≤ 1) ∧
      (∀ s, 0 < Vseq s) ∧ (∀ s, Vseq s ≤ 1) ∧
      (∀ s, αseq s ≤ αseq (s + 1)) ∧ (∀ s, Vseq (s + 1) ≤ Vseq s / 10) ∧
      Real.exp (-(4000 * H442 k)) ≤ αseq 0 ∧
      (∀ s, s < nR → αseq s * (1 +
        min ((eps452 k) ^ 2 * (deltac452 k) * (αseq s / (Vseq s) ^ 2))
          (1 / 16) / 2) ≤ αseq (s + 1)) ∧
      (∀ s, s < nC → (∏ j, γC s j) * (1 + deltaC2452 k) ≤
        ∏ j, γC (s + 1) j) ∧
      (∀ s j, 0 < γC s j) ∧ (∀ s j, γC s j ≤ 1) ∧
      (∀ j, Real.exp (-(5000 * H442 k)) ≤ γC 0 j) ∧
      (∀ s, s < nG → (∏ j, γG s j) * (1 + deltaG452 k) ≤
        ∏ j, γG (s + 1) j) ∧
      (∀ s j, 0 < γG s j) ∧ (∀ s j, γG s j ≤ 1) ∧
      (∀ j, Real.exp (-(5000 * H442 k)) ≤ γG 0 j) ∧
      n0 = nR + nC + nG ∧
      (∀ s, Real.exp (-(costseq s)) * msize s ≤ msize (s + 1)) ∧
      (∀ s, 0 ≤ costseq s) ∧ (∀ s, 0 ≤ Δrank s) ∧
      (∀ s, costseq s ≤ Δrank s *
        (Real.log (100 * (Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) +
          100 * H442 k)) ∧
      (∑ i ∈ Finset.range n0, Δrank i ≤ (nR : ℝ) +
        (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
        (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) ∧
      (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ msize 0 ∧
      msize n0 = (m : ℝ) ∧
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ

/-! ## §2. Init452 ⇒ Initial442 ⇒ gamma442 (Sub447 wrappers) -/

/-- `Init452` gives Sub447 `Initial442` (`initial442_of_data`). -/
theorem initial452_of_init452 (hInit : Init452) {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1) :
    Initial442 (k := k) (N := N) S α := by
  obtain ⟨Γplus, σ, hσpos, hσ2, hσmono, hreg, hrank, hσlow, hdens,
    hdens_half⟩ := hInit S hαlow hα1
  exact initial442_of_data hσpos hσ2 hσmono hreg hrank hσlow hdens
    hdens_half

/-- `Init452` gives the `gamma442` bounds (`γ_j ≥ exp(-C442g·H)`,
`C442g = 5000`, Sub447 `gamma442`). -/
theorem gamma452_of_init452 (hInit : Init452) {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} (hNodd : Odd N) (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1) :
    ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
      Initial442Props442 Γv ρv S α ∧
      ∀ j, Real.exp (-(C442g * H442 k)) ≤
          gammaVal442 S (bohrSet (Γv j) (ρv j)) ∧
        Real.log (gammaVal442 S (bohrSet (Γv j) (ρv j)))⁻¹ ≤
          C442g * H442 k :=
  gamma442 hNodd hk2 hαlow hα1 (initial452_of_init452 hInit hαlow hα1)

/-! ## §3. P-A ⇒ `hin` ⇒ out-of-span (Sub449 core, reproved) -/

theorem term452_eq452 {W X' T : Finset G} (χ : AddChar G ℂ) :
    term452 W X' T χ =
      relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ) := by
  unfold term452
  rw [map_mul]; ring

theorem outSum452_eq_filter452 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) :
    outSum452 γ W X' T =
      ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ := by
  unfold outSum452 term452
  apply Finset.sum_congr _ (fun χ _ => rfl)
  ext χ; simp

/-- **P-A ⇒ `hin`** (Sub449 `outspan448_core` hypothesis form):
`‖inSum452‖ ≤ (|G|/|B|)·(ε/2)`. -/
theorem hin452_of_outSpanDev452 (hOutSpan : @OutSpanDev452 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hα : 0 < α) (hδB : 0 < δB)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ‖inSum452 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) := by
  obtain ⟨η, hηnn, hηle, hηbound⟩ :=
    hOutSpan γ hρ hε hα hδB hW hX' hT hX'dens hδdens hDev
  have hBpos : (0 : ℝ) < ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ.le⟩
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hTpos hX'pos)
  have hprod : α * δB ≤ ((T.card : ℝ) * (X'.card : ℝ)) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ^ 2 := by
    have h1 : α * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        (X'.card : ℝ) := (le_div_iff₀ hBpos).mp hX'dens
    have h2 : δB * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        (T.card : ℝ) := (le_div_iff₀ hBpos).mp hδdens
    have h3 : (α * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (δB * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
        (X'.card : ℝ) * (T.card : ℝ) :=
      mul_le_mul h1 h2 (mul_nonneg hδB.le hBpos.le) hX'pos.le
    rw [le_div_iff₀ (pow_pos hBpos 2)]
    calc α * δB * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ^ 2
        = (α * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (δB * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) := by ring
      _ ≤ (X'.card : ℝ) * (T.card : ℝ) := h3
      _ = (T.card : ℝ) * (X'.card : ℝ) := by ring
  have hsqrt : Real.sqrt (α * δB) ≤
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    calc Real.sqrt (α * δB)
        ≤ Real.sqrt (((T.card : ℝ) * (X'.card : ℝ)) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hprod
      _ = Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
          rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)), Real.sqrt_sq hBpos.le]
  have hGnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  have hε2 : (0 : ℝ) ≤ ε / 2 := by linarith [hε]
  have key : Real.sqrt (α * δB) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) ≤
      1 / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    rw [div_le_iff₀ hsqrtpos]
    calc Real.sqrt (α * δB)
        ≤ Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := hsqrt
      _ = (1 / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) := by
          rw [one_div, div_eq_mul_inv, mul_comm]
  calc ‖inSum452 γ W X' T‖
      ≤ η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := hηbound
    _ ≤ ((ε / 2) * Real.sqrt (α * δB)) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        mul_le_mul_of_nonneg_right hηle (div_nonneg hGnn hsqrtpos.le)
    _ = (ε / 2) * ((Fintype.card G : ℝ) *
          (Real.sqrt (α * δB) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) := by ring
    _ ≤ (ε / 2) * ((Fintype.card G : ℝ) *
          (1 / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left key hGnn) hε2
    _ = ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) := by ring

/-- Deviation split (Sub449 `in_add_out_eq448`, reproved):
`inSum452 + outSum452 = (|G|/|B|)(D - |B|/|G|)`. -/
theorem in_add_out452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) :
    inSum452 γ W X' T + outSum452 γ W X' T =
      (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
        (((discNorm442 B W X' T : ℝ) : ℂ) -
          (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
  classical
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have h0span : (0 : AddChar G ℂ) ∈ spanChars268 γ := by
    rw [mem_spanChars268]
    intro y _hy
    simp
  have hf0 : term452 W X' T 0 = 1 := by
    unfold term452
    simp [relCoeff264_zero hW, relCoeff264_zero hT, relCoeff264_zero hX']
  have hpart : (∑ χ ∈ spanChars268 γ, term452 W X' T χ) +
        outSum452 γ W X' T =
      ∑ χ, term452 W X' T χ := by
    unfold outSum452
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ) (term452 W X' T)]
    congr 1 <;> apply Finset.sum_congr _ (fun χ _ => rfl) <;> ext χ <;> simp
  have h2 : (1 : ℂ) + inSum452 γ W X' T =
      ∑ χ ∈ spanChars268 γ, term452 W X' T χ := by
    unfold inSum452
    simpa [hf0] using
      Finset.add_sum_erase (spanChars268 γ) (term452 W X' T) h0span
  have key : inSum452 γ W X' T + outSum452 γ W X' T =
      (∑ χ, term452 W X' T χ) - 1 := by
    linear_combination hpart + h2
  calc inSum452 γ W X' T + outSum452 γ W X' T
      = (∑ χ, term452 W X' T χ) - 1 := key
    _ = (∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ)) - 1 := by
        congr 1
        exact Finset.sum_congr rfl fun χ _ => term452_eq452 χ
    _ = (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
          (((discNorm442 B W X' T : ℝ) : ℂ) -
            (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
        rw [discNorm442_eq442 hB hW hX' hT]
        field_simp [hBc, hNc]

/-- **Core (Sub449 `outspan448_core`, reproved):** deviation `hDev`
plus in-span bound `hin` (from P-A) gives Sub446's `hOut` at
`ε' = ε/2`. -/
theorem outspan452_core {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W X' T : Finset G} (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hin : ‖inSum452 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2)) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖outSum452 γ W X' T‖ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hnorm_total : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε ≤
      ‖inSum452 γ W X' T + outSum452 γ W X' T‖ := by
    have heq : ‖inSum452 γ W X' T + outSum452 γ W X' T‖ =
        ((Fintype.card G : ℝ) / (B.card : ℝ)) *
          |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| := by
      rw [in_add_out452 hBne hW hX' hT, norm_mul]
      have hpre : ‖((Fintype.card G : ℂ)) / ((B.card : ℂ))‖ =
          (Fintype.card G : ℝ) / (B.card : ℝ) := by simp
      have hsub : (((discNorm442 B W X' T : ℝ) : ℂ) -
            (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) =
          (((discNorm442 B W X' T -
            (B.card : ℝ) / (Fintype.card G : ℝ) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hpre, hsub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hDev
      (div_nonneg hNpos.le hBpos.le)
  have htri : ‖inSum452 γ W X' T + outSum452 γ W X' T‖ ≤
      ‖inSum452 γ W X' T‖ + ‖outSum452 γ W X' T‖ := norm_add_le _ _
  linarith

/-- P-A ⇒ Sub446 `hOut` verbatim form at `ε/2`. -/
theorem outspan452_of_dev452 (hOutSpan : @OutSpanDev452 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hα : 0 < α) (hδB : 0 < δB)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
  have hin := hin452_of_outSpanDev452 hOutSpan γ hρ hε hα hδB hW hX' hT
    hX'dens hδdens hDev
  have hcore := outspan452_core hρ.le hW hX' hT hε hDev hin
  rwa [outSum452_eq_filter452] at hcore

/-! ## §4. Corrected Row gain (`row_gain452`) -/

/-- **Row gain modulo P-A (corrected factor).**  Trim carrier data
(`T ⊆ B`, densities `α, δB`, deviation `εdev`) + P-A (⇒ `hOut` at
`εdev/2`) + Sub446 `cor442_proved` (`min((εdev/2)²αδB,1/16) ≤ τE²`)
+ Sub438 `inTree_gain438`: endpoint `W` gains the factor
`1 + min((εdev/2)²αδB, 1/16)/2` in a regular sub-Bohr
`Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`, rank `+1`.
This replaces Sub444 `row_endpoint_gain442`'s (false, via verbatim
`Cor438`) factor `1 + εδc/2`. -/
theorem row_gain452 (hOutSpan : @OutSpanDev452 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  have hOut := outspan452_of_dev452 hOutSpan γ hρ0 hε.le hα hδB hW hX' hT
    hX'dens hδdens hDev
  obtain ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, hτbound, _hWne, _hWsub⟩ :=
    cor442_proved hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
      hα (half_pos hε) hδB hWdens hX'dens hδdens hsout hOut
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hact hτpos hτ14 hτcoeff
  refine ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, ?_⟩
  have hfac : (1 : ℝ) + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2 ≤
      1 + τE ^ 2 / 2 := by linarith [hτbound]
  exact le_trans (mul_le_mul_of_nonneg_left hfac
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

/-! ## §5. P-B ⇒ Pair442 (discharged) and sampler442 -/

/-- **P-B discharged:** `PairCap452` holds by Sub446
`cor442_proved` (Sub451 `pair442448_of_outspan448` reproved). -/
theorem pairCap452_proved452 : @PairCap452 G _ _ _ := by
  intro r γ ρ hρ0 hρ2 hreg hdpos W X' T hW hX' hT hWsub hX'sub hTsub
    α δB εout hα hεout hδB hWdens hX'dens hδdens hsout hOut
    X εdef δc Llog hcap x₀ _hx₀ _hdef
  obtain ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, hτbound, _hWne, _hWsub⟩ :=
    cor442_proved hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
      hα hεout hδB hWdens hX'dens hδdens hsout hOut
  exact ⟨χ, τE, hact, hτpos, hτ14, hτcoeff, le_trans hcap hτbound⟩

/-- `Pair442` at a step from P-B (`hOut` supplied by P-A via
`outspan452_of_dev452`, cap by parameter choice). -/
theorem pair442452_of_pairCap452 (hPairCap : @PairCap452 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB εout : ℝ} (hα : 0 < α) (hεout : 0 < εout) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hOut : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εout ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖)
    {X : Finset G} {εdef δc Llog : ℝ}
    (hcap : εdef * δc / Llog ≤ min (εout ^ 2 * α * δB) (1 / 16)) :
    Pair442 γ ρ W T X εdef δc Llog :=
  hPairCap γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα hεout hδB hWdens hX'dens hδdens hsout hOut hcap

/-- `sampler442` gain at a centre from `Pair442` (Sub443 `sampler442`). -/
theorem sampler442452 {r : ℕ} {γc : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γc) ρ)
    (hdpos : 0 < ((Finset.univ.image γc).card : ℝ))
    {W T X : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γc) ρ)
    {εdef δc Llog pA5 εA5 : ℝ} {rA5 : ℕ}
    (hLlog : 0 < Llog) (hpA5 : 0 ≤ pA5) (hεA5 : 0 < εA5)
    (hpair : Pair442 γc ρ W T X εdef δc Llog)
    {x₀ : G} (hx₀ : x₀ ∈ X)
    (hdefect : (1 + εdef) *
        density438 W (bohrSet (Finset.univ.image γc) ρ) ≤
      rowAvg438 W T x₀) :
    Gain442 γc ρ W εdef δc Llog pA5 εA5 rA5 :=
  sampler442 hρ0 hρ2 hreg hdpos hW hWsub hLlog hpA5 hεA5 hpair hx₀ hdefect

/-! ## §6. P-C ⇒ `Sampler438c448` ⇒ C2/G2k gains (Sub448) -/

/-- P-C (`Sampler438` verbatim) ⇒ `Sampler438c448` (Sub448
`sampler438c448_of_sampler438`, centre `0`). -/
theorem samplerC452_of_transfer452 (h : @SamplerTransfer452 G _ _ _)
    (Γj : Finset (AddChar G ℂ)) (ρj : ℝ) (W T X : Finset G)
    (δs rankBd : ℝ) :
    Sampler438c448 Γj ρj W T X δs rankBd :=
  sampler438c448_of_sampler438 (h Γj ρj W T X δs rankBd)

/-- **C2 gain modulo P-C** (Sub448 `c2_gain448`, factor
`1 + (log2/32)/(9216k²)` at a centre). -/
theorem c2_gain452 (h : @SamplerTransfer452 G _ _ _) {Γj : Finset (AddChar G ℂ)}
    {ρj : ℝ} {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 0 < k) (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1) (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        dens127 W (bohrSet Γ' ρ') c :=
  c2_gain448 hk hX hT hγpos hγ1 hp16 hmom
    (samplerC452_of_transfer452 h Γj ρj W T X δs rankBd) hδs

/-- **G2k gain modulo P-C, centred** (Sub448 `g2k_gain448`). -/
theorem g2k_gain452 (h : @SamplerTransfer452 G _ _ _) {Γj : Finset (AddChar G ℂ)}
    {ρj : ℝ} {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 1 ≤ k) (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1) (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        dens127 W (bohrSet Γ' ρ') c :=
  g2k_gain448 hk hX hT hγpos hγ1 hp16 hmom
    (samplerC452_of_transfer452 h Γj ρj W T X δs rankBd) hδs

/-- **G2k gain modulo P-C, grid form** (Sub445 `g2k_gain442`:
grid failure `uniformGridRawMoment (2k) (kp) > 2^(kp)` ⇒ thin
endpoint + moment + gain `1 + (log2)/(32k)`; `Sampler442` =
`Sampler438` verbatim via `sampler442_iff_sampler438`). -/
theorem g2k_gain442_452 (h : @SamplerTransfer452 G _ _ _) {Γj : Finset (AddChar G ℂ)}
    {ρj : ℝ} {W Xi Xj : Finset G} {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 1 ≤ k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (((k * p : ℕ) : ℝ)))) :
    ∃ r < 2 * k, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ (k * p)) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 + Real.log 2 / (32 * (k : ℝ))) * γ ≤
          density438 W (bohrSet Γ' ρ') :=
  Sub445G2k.g2k_gain442 hk hp16 hXi hXj hγpos hγ1 hgrid
    (fun T _hT => Sub445G2k.sampler442_iff_sampler438.mpr
      (h Γj ρj W T Xi δs rankBd)) hδs

/-! ## §7. VolStep452 consequences in tree (lower bound + log radius) -/

/-- Bohr size lower bound at a step (in-tree
`pow_card_mul_le_card_bohrSet`, Sub447 §2 reuse):
`|Bohr(Γ',ρ')| ≥ (ρ'/10)^{|Γ'|}·|G|` — the per-step lower volume
input behind `vol452`'s cost `Δrank·log(10/ρ')`. -/
theorem volStep_lower452 {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (hρ0 : 0 ≤ ρ') (hρ2 : ρ' ≤ 2) :
    ((ρ' / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
      ((bohrSet Γ ρ').card : ℝ) :=
  pow_card_mul_le_card_bohrSet hρ0 hρ2

/-- Assignment's radius invariant ⇒ `log(10/ρ') ≤ log(100·M)`
(`VolStep452` conjunct form; `M` = new rank). -/
theorem log_ten_div_rho_le452 {ρ' M : ℝ} (hM : 0 < M) (hρ' : 0 < ρ')
    (hρ : (1 : ℝ) / (10 * M) ≤ ρ') :
    Real.log (10 / ρ') ≤ Real.log (100 * M) := by
  have hle : 10 / ρ' ≤ 100 * M := by
    have hpos1 : (0 : ℝ) < 1 / (10 * M) := by positivity
    have h : 10 / ρ' ≤ 10 / ((1 : ℝ) / (10 * M)) :=
      div_le_div_of_nonneg_left (by norm_num) hpos1 hρ
    refine le_trans h (le_of_eq ?_)
    field_simp [hM.ne']
    norm_num
  exact Real.log_le_log (div_pos (by norm_num) hρ') hle

/-! ## §8. Finite ledger + two-phase Row ledger -/

/-- **Finite product ledger** (`ledger_fin452`): product density
gains `(1+δ)` at each of `steps` steps (Sub440 `ledger438` finite
form), `δ ≤ 1`, initial product `≥ αmin` ⇒
`steps ≤ (2/δ)·log αmin⁻¹`. -/
theorem ledger_fin452 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {δ αmin : ℝ}
    {steps : ℕ}
    (hδpos : 0 < δ) (hδle : δ ≤ 1) (hαpos : 0 < αmin)
    (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ s, s < steps → (∏ j, γseq s j) * (1 + δ) ≤
      ∏ j, γseq (s + 1) j) :
    (steps : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := by
  have hgrow : ∀ n, n ≤ steps → (1 + δ) ^ n * (∏ j, γseq 0 j) ≤
      ∏ j, γseq n j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn1 : n ≤ steps := le_trans (Nat.le_succ n) hn
      have hlt : n < steps := hn
      calc (1 + δ) ^ (n + 1) * (∏ j, γseq 0 j)
          = ((1 + δ) ^ n * (∏ j, γseq 0 j)) * (1 + δ) := by
            rw [pow_succ]; ring
        _ ≤ (∏ j, γseq n j) * (1 + δ) :=
            mul_le_mul_of_nonneg_right (ih hn1) (by linarith)
        _ ≤ ∏ j, γseq (n + 1) j := hstep n hlt
  have hprodle1 : ∏ j, γseq steps j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hpos steps j).le)
      (fun j _ => hle1 steps j)
  have hpowle : (1 + δ) ^ steps ≤ αmin⁻¹ := by
    have hαmul : (1 + δ) ^ steps * αmin ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hα0
        (pow_nonneg (by linarith) steps))
        (le_trans (hgrow steps le_rfl) hprodle1)
    have h := (le_div_iff₀ hαpos).mpr hαmul
    calc (1 + δ) ^ steps ≤ 1 / αmin := h
      _ = αmin⁻¹ := one_div αmin
  have hlogle : (steps : ℝ) * Real.log (1 + δ) ≤ Real.log αmin⁻¹ := by
    have h := Real.log_le_log (pow_pos (by linarith) steps) hpowle
    rwa [Real.log_pow] at h
  have hlogδ : δ / 2 ≤ Real.log (1 + δ) := log_one_add_ge_half438 hδpos hδle
  have hn2 : (steps : ℝ) * (δ / 2) ≤ Real.log αmin⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg steps)) hlogle
  calc (steps : ℝ) = ((steps : ℝ) * (δ / 2)) * (2 / δ) := by field_simp
    _ ≤ Real.log αmin⁻¹ * (2 / δ) :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
    _ = (2 / δ) * Real.log αmin⁻¹ := by ring

/-- `Π_{s+1} ≥ 100·Π_s` for `Π_s = α_s/V_s²` (α monotone,
`V_{s+1} ≤ V_s/10`). -/
theorem pi_mul100_452 {αseq Vseq : ℕ → ℝ}
    (hαpos : ∀ n, 0 < αseq n) (hVpos : ∀ n, 0 < Vseq n)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10) (n : ℕ) :
    αseq n / (Vseq n) ^ 2 * 100 ≤ αseq (n + 1) / (Vseq (n + 1)) ^ 2 := by
  have hV2 : (Vseq (n + 1)) ^ 2 ≤ (Vseq n) ^ 2 / 100 := by
    calc (Vseq (n + 1)) ^ 2 ≤ (Vseq n / 10) ^ 2 :=
          pow_le_pow_left₀ (hVpos (n + 1)).le (hVstep n) 2
      _ = (Vseq n) ^ 2 / 100 := by ring
  have hb : ((Vseq n) ^ 2) ≠ 0 := (pow_pos (hVpos n) 2).ne'
  have h1 : αseq n / (Vseq n) ^ 2 * 100 = αseq n / ((Vseq n) ^ 2 / 100) := by
    field_simp [hb]
  rw [h1]
  calc αseq n / ((Vseq n) ^ 2 / 100)
      ≤ αseq (n + 1) / ((Vseq n) ^ 2 / 100) :=
        div_le_div_of_nonneg_right (hαmono n)
          (div_nonneg (pow_nonneg (hVpos n).le 2) (by norm_num))
    _ ≤ αseq (n + 1) / (Vseq (n + 1)) ^ 2 :=
        div_le_div_of_nonneg_left
          (le_trans (hαpos n).le (hαmono n)) (pow_pos (hVpos (n + 1)) 2) hV2

/-- **Phase 1:** if `Π_s < 1` for all `s < n` and
`α_0 ≥ exp(-4000H)` (`exp(-4000H)` from `log α⁻¹ ≤ 4000H`,
Sub447 `log_alpha_inv_le442`), then `n ≤ 1000H + 1`
(`100^{n-1}·exp(-4000H) < 1`, `log 100 ≥ 4`). -/
theorem phase1_bound452 {αseq Vseq : ℕ → ℝ} {H : ℝ} (hH1 : 1 ≤ H)
    (hαpos : ∀ n, 0 < αseq n) (hVpos : ∀ n, 0 < Vseq n)
    (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H)) ≤ αseq 0) {n : ℕ}
    (hlt : ∀ s, s < n → αseq s / (Vseq s) ^ 2 < 1) :
    (n : ℝ) ≤ 1000 * H + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.cast_zero]
    linarith [hH1]
  have hPi100 : ∀ s, (100 : ℝ) ^ s * (αseq 0 / (Vseq 0) ^ 2) ≤
      αseq s / (Vseq s) ^ 2 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      calc (100 : ℝ) ^ (s + 1) * (αseq 0 / (Vseq 0) ^ 2)
          = ((100 : ℝ) ^ s * (αseq 0 / (Vseq 0) ^ 2)) * 100 := by
            rw [pow_succ]; ring
        _ ≤ (αseq s / (Vseq s) ^ 2) * 100 :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ αseq (s + 1) / (Vseq (s + 1)) ^ 2 :=
            pi_mul100_452 hαpos hVpos hαmono hVstep s
  have hPi0 : Real.exp (-(4000 * H)) ≤ αseq 0 / (Vseq 0) ^ 2 := by
    refine le_trans hα0 ?_
    have hV01 : (Vseq 0) ^ 2 ≤ 1 := pow_le_one₀ (hVpos 0).le (hVle1 0)
    have h := div_le_div_of_nonneg_left (hαpos 0).le (pow_pos (hVpos 0) 2) hV01
    simpa using h
  have h100 : (100 : ℝ) ^ (n - 1) * Real.exp (-(4000 * H)) < 1 :=
    lt_of_le_of_lt
      (le_trans (mul_le_mul_of_nonneg_left hPi0
        (pow_nonneg (by norm_num) _)) (hPi100 (n - 1)))
      (hlt (n - 1) (by omega))
  have hlog100 : (4 : ℝ) ≤ Real.log 100 := by
    have h10 : (2 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have he1 : Real.exp 1 ≤ 3 :=
        le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 10 := by norm_num
    have heq : Real.log 100 = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [h10, heq.le]
  have hloglt : ((n - 1 : ℕ) : ℝ) * Real.log 100 - (4000 * H) < 0 := by
    have h := Real.log_lt_log
      (mul_pos (pow_pos (by norm_num) _) (Real.exp_pos _)) h100
    rw [Real.log_mul (pow_ne_zero _ (by norm_num : (100 : ℝ) ≠ 0))
      (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, Real.log_one] at h
    linarith [h]
  have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hnpos, Nat.cast_one]
  have hge : ((n : ℝ) - 1) * 4 ≤ ((n : ℝ) - 1) * Real.log 100 := by
    apply mul_le_mul_of_nonneg_left hlog100
    rw [← hn1R]; positivity
  rw [hn1R] at hloglt
  linarith [hloglt, hge]

/-- **Two-phase Row ledger (`row_steps_bound452`).**  Row gains
`α_{s+1} ≥ α_s(1 + min(ε²δcΠ_s,1/16)/2)`, `Π_s = α_s/V_s²`,
`V` shrinks by `/10`, `α` monotone `≤ 1`, `α_0 ≥ exp(-4000H)`:
any `n` Row steps satisfy
`n ≤ 1000H + 1 + (16/(ε²δc))·4000H`
(Phase 1 `Π<1`: `≤1000H+1`; Phase 2 `Π≥1`: gain `≥1+ε²δc/8`
(written `16/(ε²δc)` via `ledger_fin452`), `log α⁻¹ ≤ 4000H`). -/
theorem row_steps_bound452 {αseq Vseq : ℕ → ℝ} {ε δc H : ℝ}
    (hH1 : 1 ≤ H) (hε : 0 < ε) (hδc : 0 < δc) (hεdc : ε ^ 2 * δc ≤ 1 / 16)
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hVpos : ∀ n, 0 < Vseq n) (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H)) ≤ αseq 0) {n : ℕ}
    (hgn : ∀ s, s < n → αseq s * (1 +
      min (ε ^ 2 * δc * (αseq s / (Vseq s) ^ 2)) (1 / 16) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ 1000 * H + 1 + (16 / (ε ^ 2 * δc)) * (4000 * H) := by
  have hαmono_all : ∀ s, αseq 0 ≤ αseq s := by
    intro s
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact le_trans ih (hαmono s)
  have hεdcpos : (0 : ℝ) < ε ^ 2 * δc := mul_pos (pow_pos hε 2) hδc
  by_cases hex : ∃ m, m ≤ n ∧ 1 ≤ αseq m / (Vseq m) ^ 2
  · obtain ⟨m0, hm0le, hm0⟩ := hex
    have hex' : ∃ s, 1 ≤ αseq s / (Vseq s) ^ 2 := ⟨m0, hm0⟩
    set m := Nat.find hex' with hmdef
    have hmPi : 1 ≤ αseq m / (Vseq m) ^ 2 := Nat.find_spec hex'
    have hmle : m ≤ n := le_trans (Nat.find_min' hex' hm0) hm0le
    have hbefore : ∀ s, s < m → αseq s / (Vseq s) ^ 2 < 1 :=
      fun s hs => lt_of_not_ge (Nat.find_min hex' hs)
    have hmBound : (m : ℝ) ≤ 1000 * H + 1 :=
      phase1_bound452 hH1 hαpos hVpos hVle1 hαmono hVstep hα0 hbefore
    have hPiStep : ∀ d, 1 ≤ αseq (m + d) / (Vseq (m + d)) ^ 2 := by
      intro d
      induction d with
      | zero =>
        simpa using hmPi
      | succ d ih =>
        have h100d := pi_mul100_452 hαpos hVpos hαmono hVstep (m + d)
        have hPiDpos : (0 : ℝ) < αseq (m + d) / (Vseq (m + d)) ^ 2 :=
          div_pos (hαpos (m + d)) (pow_pos (hVpos (m + d)) 2)
        have heq : m + (d + 1) = m + d + 1 := by omega
        rw [heq]
        calc (1 : ℝ) ≤ αseq (m + d) / (Vseq (m + d)) ^ 2 := ih
          _ ≤ αseq (m + d) / (Vseq (m + d)) ^ 2 * 100 :=
              le_mul_of_one_le_right hPiDpos.le (by norm_num)
          _ ≤ αseq (m + d + 1) / (Vseq (m + d + 1)) ^ 2 := h100d
    have hPiGe : ∀ s, m ≤ s → 1 ≤ αseq s / (Vseq s) ^ 2 := by
      intro s hs
      have h := hPiStep (s - m)
      rwa [Nat.add_sub_cancel' hs] at h
    have hαm : Real.exp (-(4000 * H)) ≤ αseq m :=
      le_trans hα0 (hαmono_all m)
    have hδpos : (0 : ℝ) < ε ^ 2 * δc / 8 := by positivity
    have hδle1 : ε ^ 2 * δc / 8 ≤ 1 := by linarith [hεdc, hεdcpos.le]
    have hlen := ledger_fin452 (γseq := fun i (_ : Fin 1) => αseq (m + i))
      (δ := ε ^ 2 * δc / 8) (αmin := Real.exp (-(4000 * H))) (steps := n - m)
      hδpos hδle1 (Real.exp_pos _) (by
        simp only [Fin.prod_univ_one, Nat.add_zero]
        exact hαm) (fun i _ => hαpos (m + i)) (fun i _ => hαle1 (m + i))
      (by
        intro i hi
        simp only [Fin.prod_univ_one]
        have hPiMi : 1 ≤ αseq (m + i) / (Vseq (m + i)) ^ 2 :=
          hPiGe (m + i) (Nat.le_add_right m i)
        have hlt : m + i < n := by omega
        have hgain_i := hgn (m + i) hlt
        have hfac : (1 : ℝ) + ε ^ 2 * δc / 8 ≤
            1 + min (ε ^ 2 * δc * (αseq (m + i) / (Vseq (m + i)) ^ 2))
              (1 / 16) / 2 := by
          have hge : ε ^ 2 * δc * 1 ≤
              ε ^ 2 * δc * (αseq (m + i) / (Vseq (m + i)) ^ 2) := by
            calc ε ^ 2 * δc * 1 = ε ^ 2 * δc * 1 := rfl
              _ ≤ ε ^ 2 * δc * (αseq (m + i) / (Vseq (m + i)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hPiMi hεdcpos.le
          have hmin : min (ε ^ 2 * δc) (1 / 16 : ℝ) ≤
              min (ε ^ 2 * δc * (αseq (m + i) / (Vseq (m + i)) ^ 2))
                (1 / 16) :=
            min_le_min (by simpa using hge) le_rfl
          rw [min_eq_left hεdc] at hmin
          linarith [hmin, hεdcpos.le]
        have hstep_i : αseq (m + i) * (1 + ε ^ 2 * δc / 8) ≤
            αseq (m + i + 1) :=
          le_trans (mul_le_mul_of_nonneg_left hfac (hαpos (m + i)).le)
            hgain_i
        have heq : m + (i + 1) = m + i + 1 := by omega
        rw [heq]
        exact hstep_i)
    have hlogαmin : Real.log (Real.exp (-(4000 * H)))⁻¹ = 4000 * H := by
      rw [Real.exp_neg, inv_inv, Real.log_exp]
    rw [hlogαmin] at hlen
    have heq2 : (2 : ℝ) / (ε ^ 2 * δc / 8) = 16 / (ε ^ 2 * δc) := by
      field_simp [hεdcpos.ne']
      norm_num
    rw [heq2] at hlen
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) :=
      Nat.cast_sub hmle
    linarith [hmBound, hlen, hcast]
  · push_neg at hex
    have h1 := phase1_bound452 hH1 hαpos hVpos hVle1 hαmono hVstep hα0
      (n := n + 1) (fun s hs => hex s (by omega))
    have hnn : (0 : ℝ) ≤ (16 / (ε ^ 2 * δc)) * (4000 * H) := by
      have hHnn : (0 : ℝ) ≤ H := by linarith [hH1]
      positivity
    have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1
    linarith [h1, hnn]

/-- C2 count: product gains `(1+(log2/32)/(9216k²))`,
`log(∏γ_0)⁻¹ ≤ 5000kH` ⇒
`steps ≤ (2/δ)·5000kH`. -/
theorem c2_steps_bound452 {k : ℕ} (hk : 2 ≤ k)
    {γseq : ℕ → Fin k → ℝ} {steps : ℕ}
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hγ0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γseq 0 j)
    (hstep : ∀ s, s < steps →
      (∏ j, γseq s j) * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        ∏ j, γseq (s + 1) j) :
    (steps : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hδpos : (0 : ℝ) < (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2) :=
    div_pos (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hδle1 : (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2) ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    have h1 : Real.log 2 / 32 ≤ 1 := by
      have := log_two_le_one442
      linarith
    have h2 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
      have hk2ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
      nlinarith [hk2ge]
    exact le_trans h1 h2
  have hα0 : (Real.exp (-(5000 * H442 k))) ^ k ≤ ∏ j, γseq 0 j := by
    calc (Real.exp (-(5000 * H442 k))) ^ k
        = ∏ _j : Fin k, Real.exp (-(5000 * H442 k)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j, γseq 0 j :=
          Finset.prod_le_prod₀ (fun _j _ => (Real.exp_pos _).le)
            (fun j _ => hγ0 j)
  have hlog : Real.log ((Real.exp (-(5000 * H442 k))) ^ k)⁻¹ =
      5000 * (k : ℝ) * H442 k := by
    rw [← Real.exp_nat_mul]
    have heq : ((k : ℕ) : ℝ) * (-(5000 * H442 k)) =
        -(5000 * (k : ℝ) * H442 k) := by push_cast; ring
    rw [heq, Real.exp_neg, inv_inv, Real.log_exp]
  have h := ledger_fin452 hδpos hδle1 (pow_pos (Real.exp_pos _) k) hα0
    hpos hle1 hstep
  rwa [hlog] at h

/-- G2k count: product gains `(1+(log2/32)/k)` ⇒
`steps ≤ (2/δ)·5000kH`. -/
theorem g2k_steps_bound452 {k : ℕ} (hk : 2 ≤ k)
    {γseq : ℕ → Fin k → ℝ} {steps : ℕ}
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hγ0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γseq 0 j)
    (hstep : ∀ s, s < steps →
      (∏ j, γseq s j) * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        ∏ j, γseq (s + 1) j) :
    (steps : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hδpos : (0 : ℝ) < (Real.log 2 / 32) / (k : ℝ) :=
    div_pos (by linarith [Real.log_two_gt_d9]) hkposR
  have hδle1 : (Real.log 2 / 32) / (k : ℝ) ≤ 1 := by
    apply div_le_one_of_le₀ _ hkposR.le
    have h1 : Real.log 2 / 32 ≤ 1 := by
      have := log_two_le_one442
      linarith
    exact le_trans h1 hk1R
  have hα0 : (Real.exp (-(5000 * H442 k))) ^ k ≤ ∏ j, γseq 0 j := by
    calc (Real.exp (-(5000 * H442 k))) ^ k
        = ∏ _j : Fin k, Real.exp (-(5000 * H442 k)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j, γseq 0 j :=
          Finset.prod_le_prod₀ (fun _j _ => (Real.exp_pos _).le)
            (fun j _ => hγ0 j)
  have hlog : Real.log ((Real.exp (-(5000 * H442 k))) ^ k)⁻¹ =
      5000 * (k : ℝ) * H442 k := by
    rw [← Real.exp_nat_mul]
    have heq : ((k : ℕ) : ℝ) * (-(5000 * H442 k)) =
        -(5000 * (k : ℝ) * H442 k) := by push_cast; ring
    rw [heq, Real.exp_neg, inv_inv, Real.log_exp]
  have h := ledger_fin452 hδpos hδle1 (pow_pos (Real.exp_pos _) k) hα0
    hpos hle1 hstep
  rwa [hlog] at h

/-- Row count, specialized parameters (`ε=1/(9216k²)`,
`δc=1/(92160000k³)`): `nR ≤ (64000·9216²·92160000+1001)·k¹⁰H⁷`. -/
theorem row_count_le452 {k : ℕ} (hk : 2 ≤ k) {nR : ℕ}
    (hnR : (nR : ℝ) ≤ 1000 * H442 k + 1 +
      (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k)) :
    (nR : ℝ) ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) *
      (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith
  have heq : (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k) =
      64000 * 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 * H442 k := by
    unfold eps452 deltac452
    field_simp [hkposR.ne']
    ring
  rw [heq] at hnR
  have hK7H : (k : ℝ) ^ 7 * H442 k ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (show 7 ≤ 10 by norm_num))
      (by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 7 by norm_num)) hHnn
      (pow_nonneg hkposR.le 10)
  have hHle : H442 k ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    le_trans (by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 7 by norm_num))
      (le_mul_of_one_le_left (pow_nonneg hHnn 7) (one_le_pow₀ hk1R))
  have h1le : (1 : ℝ) ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1R) (one_le_pow₀ hH1)
  have t1 : 1000 * H442 k + 1 ≤ 1001 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
    linarith [hHle, h1le]
  have t2 : 64000 * 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 * H442 k ≤
      (64000 * 9216 ^ 2 * 92160000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by
    calc 64000 * 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 * H442 k
        = (64000 * 9216 ^ 2 * 92160000) * ((k : ℝ) ^ 7 * H442 k) := by ring
      _ ≤ (64000 * 9216 ^ 2 * 92160000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hK7H (by norm_num)
  calc (nR : ℝ)
      ≤ 1000 * H442 k + 1 +
          64000 * 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 * H442 k := hnR
    _ ≤ 1001 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) +
          (64000 * 9216 ^ 2 * 92160000) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        add_le_add t1 t2
    _ = (64000 * 9216 ^ 2 * 92160000 + 1001) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        ring

/-- C2 count simplified (`log 2 ≥ 1/2`):
`nC ≤ (128·9216·5000)·k³H`. -/
theorem c2_count_le452 {k : ℕ} (hk : 2 ≤ k) {nC : ℕ}
    (hnC : (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfrac : (64 : ℝ) / Real.log 2 ≤ 128 := by
    rw [div_le_iff₀ hlog2pos]
    linarith [hlog2ge]
  have heq : (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
        (5000 * (k : ℝ) * H442 k) =
      (64 / Real.log 2) * (9216 * 5000 * (k : ℝ) ^ 3 * H442 k) := by
    field_simp [hkposR.ne', hlog2pos.ne']
    ring
  rw [heq] at hnC
  calc (nC : ℝ) ≤ (64 / Real.log 2) * (9216 * 5000 * (k : ℝ) ^ 3 * H442 k) :=
        hnC
    _ ≤ 128 * (9216 * 5000 * (k : ℝ) ^ 3 * H442 k) :=
        mul_le_mul_of_nonneg_right hfrac
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hkposR.le 3))
            (H442_pos k).le)
    _ = (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k := by ring

/-- G2k count simplified: `nG ≤ (128·5000)·k²H`. -/
theorem g2k_count_le452 {k : ℕ} (hk : 2 ≤ k) {nG : ℕ}
    (hnG : (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfrac : (64 : ℝ) / Real.log 2 ≤ 128 := by
    rw [div_le_iff₀ hlog2pos]
    linarith [hlog2ge]
  have heq : (2 / ((Real.log 2 / 32) / (k : ℝ))) *
        (5000 * (k : ℝ) * H442 k) =
      (64 / Real.log 2) * (5000 * (k : ℝ) ^ 2 * H442 k) := by
    field_simp [hkposR.ne', hlog2pos.ne']
    ring
  rw [heq] at hnG
  calc (nG : ℝ) ≤ (64 / Real.log 2) * (5000 * (k : ℝ) ^ 2 * H442 k) := hnG
    _ ≤ 128 * (5000 * (k : ℝ) ^ 2 * H442 k) :=
        mul_le_mul_of_nonneg_right hfrac
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hkposR.le 2))
            (H442_pos k).le)
    _ = (128 * 5000) * (k : ℝ) ^ 2 * H442 k := by ring

/-- **Rank total:** schedule bound + count bounds ⇒
`ΣΔrank ≤ Ctot452·k¹⁰H⁷` (Row rank `+1`/step, C2/G2k rank
`≤ Crank452·k⁵H²`/step via Sub450 `RankStep442`). -/
theorem rank_total452 {k : ℕ} (hk : 2 ≤ k) {nR nC nG : ℕ} {Δsum : ℝ}
    (hnR : (nR : ℝ) ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) *
      (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hnC : (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k)
    (hnG : (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k)
    (hΔ : Δsum ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    Δsum ≤ Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith
  have hCranknn : (0 : ℝ) ≤ Crank452 := by
    unfold Crank452; positivity
  have hmonoC : (k : ℝ) ^ 8 * (H442 k) ^ 3 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num))
      (pow_le_pow_right₀ hH1 (by norm_num)) (pow_nonneg hHnn 3)
      (pow_nonneg hkposR.le 10)
  have hmonoG : (k : ℝ) ^ 7 * (H442 k) ^ 3 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num))
      (pow_le_pow_right₀ hH1 (by norm_num)) (pow_nonneg hHnn 3)
      (pow_nonneg hkposR.le 10)
  have tC : (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) ≤
      ((128 * 9216 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    calc (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)
        ≤ ((128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k) *
            (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) :=
          mul_le_mul_of_nonneg_right hnC
            (mul_nonneg (mul_nonneg hCranknn (pow_nonneg hkposR.le 5))
              (pow_nonneg (H442_pos k).le 2))
      _ = ((128 * 9216 * 5000) * Crank452) * ((k : ℝ) ^ 8 * (H442 k) ^ 3) := by
          ring
      _ ≤ ((128 * 9216 * 5000) * Crank452) *
            ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hmonoC
            (mul_nonneg (by norm_num) hCranknn)
      _ = ((128 * 9216 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
          ring
  have tG : (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) ≤
      ((128 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    calc (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)
        ≤ ((128 * 5000) * (k : ℝ) ^ 2 * H442 k) *
            (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) :=
          mul_le_mul_of_nonneg_right hnG
            (mul_nonneg (mul_nonneg hCranknn (pow_nonneg hkposR.le 5))
              (pow_nonneg (H442_pos k).le 2))
      _ = ((128 * 5000) * Crank452) * ((k : ℝ) ^ 7 * (H442 k) ^ 3) := by ring
      _ ≤ ((128 * 5000) * Crank452) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_left hmonoG
            (mul_nonneg (by norm_num) hCranknn)
      _ = ((128 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring
  calc Δsum
      ≤ (nR : ℝ) + (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
          (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) := hΔ
    _ ≤ (64000 * 9216 ^ 2 * 92160000 + 1001) * (k : ℝ) ^ 10 * (H442 k) ^ 7 +
          ((128 * 9216 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 +
          ((128 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        linarith [hnR, tC, tG]
    _ = Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        unfold Ctot452; ring

/-- **Ledger452 (bundle).**  Two-phase Row count + C2/G2k counts +
rank total `ΣΔrank ≤ Ctot452·k¹⁰H⁷`, from the finite gain
hypotheses (Row gain `min(ε²δcΠ,1/16)/2` with
`ε=eps452 k`, `δc=deltac452 k`; C2/G2k product gains). -/
theorem ledger452 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq : ℕ → ℝ} {γC γG : ℕ → Fin k → ℝ} {nR nC nG n0 : ℕ}
    {Δrank : ℕ → ℝ}
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hVpos : ∀ n, 0 < Vseq n) (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hRowGain : ∀ s, s < nR → αseq s * (1 +
      min ((eps452 k) ^ 2 * (deltac452 k) * (αseq s / (Vseq s) ^ 2))
        (1 / 16) / 2) ≤ αseq (s + 1))
    (hC2Gain : ∀ s, s < nC → (∏ j, γC s j) * (1 + deltaC2452 k) ≤
      ∏ j, γC (s + 1) j)
    (hγCpos : ∀ s j, 0 < γC s j) (hγCle1 : ∀ s j, γC s j ≤ 1)
    (hγC0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γC 0 j)
    (hG2kGain : ∀ s, s < nG → (∏ j, γG s j) * (1 + deltaG452 k) ≤
      ∏ j, γG (s + 1) j)
    (hγGpos : ∀ s j, 0 < γG s j) (hγGle1 : ∀ s j, γG s j ≤ 1)
    (hγG0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γG 0 j)
    (hΔsched : ∑ i ∈ Finset.range n0, Δrank i ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    (nR : ℝ) ≤ 1000 * H442 k + 1 +
        (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k) ∧
      (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (∑ i ∈ Finset.range n0, Δrank i) ≤
        Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hεdc : (eps452 k) ^ 2 * (deltac452 k) ≤ 1 / 16 := by
    have heq : (eps452 k) ^ 2 * (deltac452 k) =
        1 / (9216 ^ 2 * 92160000 * (k : ℝ) ^ 7) := by
      unfold eps452 deltac452
      field_simp [hkposR.ne']
    rw [heq]
    apply one_div_le_one_div_of_le (by norm_num)
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 7 := one_le_pow₀ hk1R
    have h2 : (16 : ℝ) ≤ 9216 ^ 2 * 92160000 := by norm_num
    calc (16 : ℝ) ≤ 9216 ^ 2 * 92160000 := h2
      _ = (9216 ^ 2 * 92160000) * 1 := (mul_one _).symm
      _ ≤ (9216 ^ 2 * 92160000) * (k : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 := by ring
  have hnR := row_steps_bound452 (H442_ge_one k)
    (by unfold eps452; positivity) (by unfold deltac452; positivity) hεdc
    hαpos hαle1 hVpos hVle1 hαmono hVstep hα0 hRowGain
  have hnC := c2_steps_bound452 hk hγCpos hγCle1 hγC0 hC2Gain
  have hnG := g2k_steps_bound452 hk hγGpos hγGle1 hγG0 hG2kGain
  refine ⟨hnR, hnC, hnG, ?_⟩
  exact rank_total452 hk (row_count_le452 hk hnR) (c2_count_le452 hk hnC)
    (g2k_count_le452 hk hnG) hΔsched

/-! ## §9. Volume (`vol452`) and domination (`dom452`) -/

/-- `H442 k = log(2k)+1 ≤ 4k^{2/3}`, hence `(H442 k)³ ≤ 64k²`
(absorbs `k¹⁰H⁸ ≤ 64·k¹²H⁵` in `vol452`). -/
theorem H_cube_le452 {k : ℕ} (hk : 1 ≤ k) :
    (H442 k) ^ 3 ≤ 64 * (k : ℝ) ^ 2 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 3 * (k : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : Real.log ((2 * (k : ℝ)) ^ ((2 : ℝ) / 3)) ≤
        (2 * (k : ℝ)) ^ ((2 : ℝ) / 3) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow (by positivity : (0 : ℝ) < 2 * (k : ℝ))] at h1
    have h2 : (2 * (k : ℝ)) ^ ((2 : ℝ) / 3) ≤ 2 * (k : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
      have h22 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ 2 by norm_num)
          (show (2 : ℝ) / 3 ≤ 1 by norm_num)
        simpa using h
      exact mul_le_mul_of_nonneg_right h22
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith [h1, h2]
  have hk23ge : (1 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hk1R (by norm_num)
  have hHle : H442 k ≤ 4 * (k : ℝ) ^ ((2 : ℝ) / 3) := by
    unfold H442
    linarith [hlog2k, hk23ge]
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hcube : (H442 k) ^ 3 ≤ (4 * (k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ hHnn hHle 3
  have hpow_eq : ((k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  calc (H442 k) ^ 3 ≤ (4 * (k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := hcube
    _ = 64 * ((k : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by ring
    _ = 64 * (k : ℝ) ^ 2 := by rw [hpow_eq]

/-- **Volume (`vol452`).**  Modulo the per-step cost bound
`cost_s ≤ Δrank_s·(log(100·Γtot) + 100H)` (`Γtot = Ctot452·k¹⁰H⁷`;
the `log(10/ρ_s)` bound from `VolStep452`'s radius invariant,
`log_ten_div_rho_le452`) and the `ledger452` rank total
`ΣΔrank ≤ Ctot452·k¹⁰H⁷`, the terminal size is
`≥ Nα·exp(-Cvol452·k¹²H⁵)` (`Vol442` form), via Sub447
`iter_exp442` and `H_cube_le452`. -/
theorem vol452 {k N : ℕ} [NeZero N] {α : ℝ} (hk2 : 2 ≤ k) (hαpos : 0 < α)
    {msize costseq Δrank : ℕ → ℝ} {steps : ℕ}
    (hInit : (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n) (hΔnn : ∀ n, 0 ≤ Δrank n)
    (hcost : ∀ n, costseq n ≤ Δrank n *
      (Real.log (100 * (Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) +
        100 * H442 k))
    (hSum452 : ∑ i ∈ Finset.range steps, Δrank i ≤
      Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) :
    (N : ℝ) * α * Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
      msize steps := by
  set H : ℝ := H442 k with hHdef
  set K : ℝ := (k : ℝ) with hKdef
  have hk1 : (1 : ℝ) ≤ K := by
    rw [hKdef]; exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < K := by linarith [hk1]
  have hH1 : (1 : ℝ) ≤ H := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H := by linarith
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hCtot1 : (1 : ℝ) ≤ Ctot452 := by
    unfold Ctot452 Crank452; norm_num
  have hCtotnn : (0 : ℝ) ≤ Ctot452 := by linarith [hCtot1]
  have hCLnn : (0 : ℝ) ≤ CL452 := by
    unfold CL452
    have h : (0 : ℝ) ≤ Real.log (100 * Ctot452) :=
      Real.log_nonneg (by nlinarith [hCtot1])
    linarith
  have hX1 : (1 : ℝ) ≤ K ^ 12 * H ^ 5 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ hH1)
  have hXnn : (0 : ℝ) ≤ K ^ 12 * H ^ 5 := by linarith [hX1]
  have hH2X : H ^ 2 ≤ K ^ 12 * H ^ 5 := by
    have h1 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hH1 (by norm_num)
    have h2 : H ^ 5 ≤ K ^ 12 * H ^ 5 :=
      le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1)
    exact le_trans h1 h2
  have hinitX : (N : ℝ) * α *
      Real.exp (-((Cinit452 + 1) * (K ^ 12 * H ^ 5))) ≤ msize 0 := by
    refine le_trans ?_ hInit
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
    apply Real.exp_le_exp.mpr
    have hc1 : Cinit452 * (H ^ 2) ≤ Cinit452 * (K ^ 12 * H ^ 5) := by
      apply mul_le_mul_of_nonneg_left hH2X
      unfold Cinit452; norm_num
    have heq : (Cinit452 + 1) * (K ^ 12 * H ^ 5) =
        Cinit452 * (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by ring
    linarith [hc1, hXnn, heq.le]
  have hmsize0nn : (0 : ℝ) ≤ msize 0 :=
    le_trans (mul_nonneg (mul_nonneg hNnn hαpos.le) (Real.exp_pos _).le)
      hInit
  -- Log-radius bound: `Lρ ≤ CL452·H`.
  set Lρ : ℝ := Real.log (100 * (Ctot452 * K ^ 10 * H ^ 7)) + 100 * H with hLdef
  have hLnn : (0 : ℝ) ≤ Lρ := by
    rw [hLdef]
    have harg : (1 : ℝ) ≤ 100 * (Ctot452 * K ^ 10 * H ^ 7) := by
      have h1 : (1 : ℝ) ≤ Ctot452 * K ^ 10 * H ^ 7 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hCtot1 (one_le_pow₀ hk1))
          (one_le_pow₀ hH1)
      nlinarith [h1]
    have hlognn : (0 : ℝ) ≤ Real.log (100 * (Ctot452 * K ^ 10 * H ^ 7)) :=
      Real.log_nonneg harg
    linarith [hlognn, hHnn]
  have hLle : Lρ ≤ CL452 * H := by
    have hlogeq : Real.log (100 * (Ctot452 * K ^ 10 * H ^ 7)) =
        Real.log (100 * Ctot452) + 10 * Real.log K + 7 * Real.log H := by
      have hCtotNe : Ctot452 ≠ 0 := by linarith [hCtot1]
      have hHNe : H ≠ 0 := by linarith [hH1]
      have hassoc : (100 : ℝ) * (Ctot452 * K ^ 10 * H ^ 7) =
          ((100 * Ctot452) * K ^ 10) * H ^ 7 := by ring
      have h100ne : (100 : ℝ) ≠ 0 := by norm_num
      have h1ne : ((100 * Ctot452) * K ^ 10) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h100ne hCtotNe) (pow_ne_zero 10 hkposR.ne')
      rw [hassoc,
        Real.log_mul h1ne (pow_ne_zero 7 hHNe),
        Real.log_mul (mul_ne_zero h100ne hCtotNe) (pow_ne_zero 10 hkposR.ne'),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hlogK : Real.log K ≤ H := by
      rw [hKdef, hHdef]; exact log_le_H442 (by omega)
    have hlogH : Real.log H ≤ H := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H by linarith [hH1])
      linarith [h]
    have hlogCnn : (0 : ℝ) ≤ Real.log (100 * Ctot452) :=
      Real.log_nonneg (by nlinarith [hCtot1])
    have hlogCle : Real.log (100 * Ctot452) ≤ Real.log (100 * Ctot452) * H :=
      le_mul_of_one_le_right hlogCnn hH1
    rw [hLdef, hlogeq]
    unfold CL452
    have h10 : (10 : ℝ) * Real.log K ≤ 10 * H := by linarith [hlogK]
    have h7 : (7 : ℝ) * Real.log H ≤ 7 * H := by linarith [hlogH]
    linarith [hlogCle, h10, h7, hHnn]
  have hcost': ∀ n, costseq n ≤ Δrank n * Lρ := fun n => hcost n
  have hsumterm : ∑ i ∈ Finset.range steps, costseq i ≤
      (Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5) := by
    have hSumNN452 : (0 : ℝ) ≤ ∑ i ∈ Finset.range steps, Δrank i :=
      Finset.sum_nonneg fun i _ => hΔnn i
    have hHcube : H ^ 3 ≤ 64 * K ^ 2 :=
      H_cube_le452 (k := k) (by omega)
    have hmono : K ^ 10 * H ^ 8 ≤ 64 * (K ^ 12 * H ^ 5) := by
      calc K ^ 10 * H ^ 8 = K ^ 10 * (H ^ 5 * H ^ 3) := by ring
        _ ≤ K ^ 10 * (H ^ 5 * (64 * K ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hHcube (pow_nonneg hHnn 5))
              (pow_nonneg hkposR.le 10)
        _ = 64 * (K ^ 12 * H ^ 5) := by ring
    calc ∑ i ∈ Finset.range steps, costseq i
        ≤ ∑ i ∈ Finset.range steps, Δrank i * Lρ :=
          Finset.sum_le_sum fun i _ => hcost' i
      _ = (∑ i ∈ Finset.range steps, Δrank i) * Lρ := by
          rw [Finset.sum_mul]
      _ ≤ (Ctot452 * K ^ 10 * H ^ 7) * (CL452 * H) :=
          mul_le_mul hSum452 hLle hLnn (by
            refine le_trans hSumNN452 hSum452)
      _ = (Ctot452 * CL452) * (K ^ 10 * H ^ 8) := by ring
      _ ≤ (Ctot452 * CL452) * (64 * (K ^ 12 * H ^ 5)) :=
          mul_le_mul_of_nonneg_left hmono
            (mul_nonneg hCtotnn hCLnn)
      _ = (Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5) := by ring
  have hiter := iter_exp442 (s := msize) (c := costseq) (s0 := msize 0)
    hcostnn hstep rfl steps
  have hCvolX : Cvol452 * (K ^ 12 * H ^ 5) =
      (Cinit452 + 1) * (K ^ 12 * H ^ 5) +
        (Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by
    unfold Cvol452 Cinit452; ring
  calc (N : ℝ) * α * Real.exp (-(Cvol452 * K ^ 12 * H ^ 5))
      ≤ (N : ℝ) * α *
          Real.exp (-(((Cinit452 + 1) * (K ^ 12 * H ^ 5)) +
            ((Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5)))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
        apply Real.exp_le_exp.mpr
        linarith [hCvolX.le, hXnn]
    _ = ((N : ℝ) * α *
            Real.exp (-((Cinit452 + 1) * (K ^ 12 * H ^ 5)))) *
          Real.exp (-((Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5))) := by
        rw [show -(((Cinit452 + 1) * (K ^ 12 * H ^ 5)) +
              ((Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5))) =
            -((Cinit452 + 1) * (K ^ 12 * H ^ 5)) +
              -((Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5)) by ring,
          Real.exp_add]
        ring
    _ ≤ msize 0 *
          Real.exp (-((Ctot452 * CL452 * 64) * (K ^ 12 * H ^ 5))) :=
        mul_le_mul_of_nonneg_right hinitX (Real.exp_pos _).le
    _ ≤ msize 0 * Real.exp (-(∑ i ∈ Finset.range steps, costseq i)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hsumterm])) hmsize0nn
    _ ≤ msize steps := hiter

/-- **Dom452:** `Dom438` from `Vol442 Cvol452` + `gamma442` bound
`γ_j ≥ exp(-C442g·H)` at threshold `C452` — Sub447 `dom442`
wrapper (`C452 = Cvol452 + C442g + 10000` by `dom442`'s proof;
`dom442`'s remaining hypotheses after the `RankStep442`
discharge (Sub450) are exactly `Vol442` (from `vol452` above,
whose `RankStep442` input is discharged by `rankstep448442`
with `Crank452`) and the `gamma442` exponential bound). -/
theorem dom452 : ∃ C452 : ℝ, 0 < C452 ∧
    ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
      {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol442 Cvol452 α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, Real.exp (-C442g * H442 k) ≤ γ j) →
      oneThirteenthThreshold C452 k ≤ (N : ℝ) →
      Dom438 X' γ m := by
  obtain ⟨Cd, hCdpos, hCd⟩ := dom442 C442g Cvol452
    (by unfold C442g; norm_num)
    (by unfold Cvol452 CL452 Ctot452 Crank452; positivity)
  exact ⟨Cd, hCdpos, hCd⟩

/-! ## §10. Terminal (`terminal452`, Sub441 via Sub444) -/

/-- **Terminal452.**  All tests pass (Sub444 `rowPass442`/
`c2Pass442`/`g2kPass442` verbatim) ⇒ Sub441 `two_sided438`
(via Sub444 `terminal_univ442`): `2^{-k} ≤ Zval438 ≤ 2^{k}` at
`I = univ`.  (The `Zval438`/`Z438` identification needed to feed
Sub440 `config438_of_count` is not bridged here; see report.) -/
theorem terminal452 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (hrow : rowPass442 (Fij := Fij))
    (hC2 : c2Pass442 (Fij := Fij) (p := p))
    (hG2k : g2kPass442 (Fij := Fij) (p := p)) :
    ((2 : ℝ) ^ k)⁻¹ ≤ Erdos787Analytic.Sub441GraphInd.Zval438 Fij Finset.univ ∧
      Erdos787Analytic.Sub441GraphInd.Zval438 Fij Finset.univ ≤ (2 : ℝ) ^ k :=
  terminal_univ442 hB hp2 heven hpL hFB hrow hC2 hG2k

/-! ## §11. Final assembly -/

/-- **Main theorem (`config452_final`).**
`∃ C452 > 0, ∃ k0, ∀ k ≥ k0, Config C452 k` modulo exactly
P-A (`OutSpanDev452`), P-B (`PairCap452`), P-C
(`SamplerTransfer452`), `Init452`, `VolStep452` — plus the
flagged iteration package `Iter452` (abstract sequences +
terminal data; see header/report for the deviation and what
remains: constructing `Iter452`'s sequences from the in-file
step gains `row_gain452`/`c2_gain452`/`g2k_gain452`).
Proof: `Iter452` sequences ⇒ `ledger452` (rank total) ⇒
`vol452` (`Vol442 Cvol452`) ⇒ `dom452` (`Dom438` at threshold
`C452`, `C452 = Cvol452 + C442g + 10000` from `dom442`) ⇒
Sub440 `config438_of_count` (`Z438 ≥ 2^{-k}` from terminal
data). -/
theorem config452_final (hOutSpan : @OutSpanDev452 G _ _ _)
    (hPairCap : @PairCap452 G _ _ _)
    (hSampler : @SamplerTransfer452 G _ _ _) (hInit : Init452)
    (hVolStep : @VolStep452 G _ _) (hIter : Iter452) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  obtain ⟨C452, hCpos, hDom⟩ := dom452
  refine ⟨C452, hCpos, 2, ?_⟩
  intro k hk N _instN _hodd S hSd hThr
  have hk2 : 2 ≤ k := hk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  have hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α := by
    rw [hαdef, le_div_iff₀ hNpos]
    exact hSd
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hNpos]
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hαN : (N : ℝ) * α ≤ (S.card : ℝ) := by
    refine le_of_eq ?_
    rw [hαdef, mul_div_cancel₀ _ hNpos.ne']
  obtain ⟨αseq, Vseq, γC, γG, msize, costseq, Δrank, nR, nC, nG, n0,
    X', W, γ, m, hαpos, hαle1, hVpos, hVle1, hαmono, hVstep, hα0,
    hRowGain, hC2Gain, hγCpos, hγCle1, hγC0, hG2kGain, hγGpos, hγGle1,
    hγG0, _hn0eq, hmsizeStep, hcostnn, hΔnn, hcostb, hΔsched, hmsize0,
    hmsizen0, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ⟩ :=
    hIter S _hodd hαlow hα1 hαN
  obtain ⟨_hnR, _hnC, _hnG, hSumTot452⟩ := ledger452 hk2 hαpos hαle1 hVpos
    hVle1 hαmono hVstep hα0 hRowGain hC2Gain hγCpos hγCle1 hγC0
    hG2kGain hγGpos hγGle1 hγG0 hΔsched
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd (by omega))
  have hαpos' : (0 : ℝ) < α :=
    lt_of_lt_of_le
      (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hDdpos 4))) hαlow
  have hVol : (N : ℝ) * α *
      Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤ (m : ℝ) := by
    have h := vol452 hk2 hαpos' hmsize0 hmsizeStep hcostnn hΔnn hcostb
      hSumTot452
    rwa [hmsizen0] at h
  have hexpγ' : ∀ j, Real.exp (-C442g * H442 k) ≤ γ j := by
    intro j
    rw [neg_mul]
    exact hexpγ j
  have hDom438 : Dom438 X' γ m :=
    hDom hk2 hmpos hmcards hVol hαlow hα1 hexpγ' hThr
  obtain ⟨a, haS, hinj, hpair⟩ :=
    config438_of_count hmpos hmcards hγpos hXS hWS hZ hDom438
  exact ⟨a, haS, hinj, hpair⟩

#print axioms config452_final
#print axioms ledger452
#print axioms vol452
#print axioms dom452
#print axioms row_gain452
#print axioms pairCap452_proved452
#print axioms terminal452

end
end Erdos787Analytic.Sub454Final
