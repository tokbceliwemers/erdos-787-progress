import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub465LayerCake
import Erdos787Analytic.Sub467Terminal
import Erdos787Analytic.Sub461Iter
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub440Config
import Erdos787Analytic.BohrRegular

/-!
# Sub464 — final assembly modulo TauE464 / VolStep464 / Terminal464;
# dichotomy464 (τE branch ∨ coset branch)

Scratch only: `C:\Temp\opencode\sub464_final.lean`.
Namespaces `Erdos787Analytic.Sub470Final` (+ `Sub464Dichotomy`, §8).
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_final.lean`. No `lake build`,
no edits under `proofs/`.

Sibling check at start: `C:\Temp\opencode\sub464_terminal.md` is
**absent** (no `sub464*` file in `C:\Temp\opencode`), so the fallback
forms are used: `VolStep464` = Sub462 `VolStep460` verbatim (§5) and
`Terminal464` = Sub457 `Terminal455` fields verbatim plus the
`vol464` (Sub462 `vol460`-form) floor (§6).

## Modulo list (exact) for `config464_final`

* **H1 `TauE464`** (§1): Sub463 `tauE460_unscaled` conclusion
  verbatim, `min(εu²·αX·δB/4, 1/16) ≤ τE²`, modulo hypotheses
  **InSum464** := Sub463 `InSum460` verbatim at a chosen level `s`
  (`Sub463LayerCake.lean:696-700`) plus the level condition
  `(2·2^{-s})·(|G|/√(|T||X'|)) ≤ epss/2`, and **hDevS464** := Sub463
  scaled deviation hypothesis verbatim,
  `epss ≤ |scaledDisc455 B W X' T - 1|` (`:751-752`), with
  `epss = (|G|/|B|)·εu`.  Proved in-file (`tauE464_proved`) from
  Sub463 `tauE460` (`:740-853`), and `tauE464_unscaled_verbatim`
  from `tauE460_unscaled` (`:889-936`) directly.  Consumed by
  `row_gain464` (§2, Sub438 `inTree_gain438` finish as in Sub462).
  ⚠ This is **weaker** than Sub462 `TauE460`
  (`min(1/16, c460·ε²·α_{X'}·(|G|/|B|)/γ)`, `Sub462Final.lean:187-211`)
  by the factor `δB·γ·(|G|/|B|)/(4c460)`; at produced scales the
  resulting Row step count is `exp(4000H)·poly(k)` (`row_count464_exp`,
  §4), whose literal-floor cost `≈ exp(8000H)·k¹⁴H³` does **not** fit
  the threshold `C464·k¹³H⁹` (see §0 of the report
  `sub464_dichotomy.md`).  So H1 alone does not justify H3's floor.
* **H2 `VolStep464`** (§5): Sub462 `VolStep460` verbatim (literal
  `floor265` interval + shrink `|B'| ≤ |B|/10`); proved parts
  (`0<ρ'≤1/2`, `ρ'≤ρ`, `|B'|≤|B|`, log increment) reused from
  Sub462 `volStep460_proved_parts`.
* **H3 `Terminal464`** (§6): Sub457 `Terminal455` fields verbatim
  (`Sub457Iter.lean:630-639`) plus the `vol464` floor
  `Nα·exp(-Cvol452·k¹²H⁵) ≤ m` (Sub462 `Terminal460`,
  `Sub462Final.lean:858-869`).  `iter464_of_terminal464` via Sub457
  `iter452_construction455`; cf. Sub461 `iter460_construction`
  (`Sub461Iter.lean:1053-1058`, five hypotheses, its `Terminal460`
  at `:293-294` is `Terminal455` bare) and Sub460
  `terminal455_production458` (`Sub460Terminal.lean:1605-1611`,
  modulo `OutSpanDev458`/`Init452`/`VolStep458`/`StepSpec458` —
  note universal `Init452` is false, Sub462 header:75-79, so that
  route is superseded by H3 here).
* **SamplerTransfer464**: DISCHARGED (`§3`, = Sub462
  `samplerTransfer460_proved`: centred `Sampler438c448` at
  `rankBd452`, `kk` from Sub452 `exists_kk452`, doubling `K`
  internalised).  Setup list + regularity invariant + the
  `Γ = ∅` initial-step cases are formalised in §3
  (`setup464_of_nonempty`, `bohrSet_empty464`,
  `isRegularBohr_empty464`, `regular_dilate464`) and the
  `α = 1` / `S = univ` Config body in `alpha_eq_one_case464`.
  `IsRegularBohr` is the `δ ≤ 1/(100|Γ|)` form
  (`BohrSets.lean:98-103`): at `Γ = ∅` it is vacuous
  (`1/(100·0) = 0 < δ`), and the half-ratio `|B(ρ/2)| ≥ |B(ρ)|/2`
  does **not** follow (Sub462 §5 flag); the unconditional ratio is
  `10^{|Γ|}` (`Sub447Scales.card_bohr_le_half442`, `:211-218`), giving
  `gamma442`'s `γ_j ≥ exp(-5000H)` (`:470-534`, via
  `log_alpha_inv_le442`: `log α⁻¹ ≤ 4000H`, `:109-111`).  Reused as
  `gamma464_exp` (§6).

## Dichotomy464 (§8, namespace `Sub464Dichotomy`)

`dichotomy464`: under Sub463-scaled data, either the out-of-span τE
branch (`InSum` small ⇒ `tauE460` conclusion) or the coset branch
(`CosetGain464`: dens127 gain on a `coordKer γ`-coset inside
`Bohr(Γ,ρ/2)`, rank `+0`), modulo the single named extraction
hypothesis `hExtract464` (inSum-large ⇒ coset concentration), which
is **not** in tree: Sub458 §5 proves sampler part (b) ⇏ (c),(d)
(`ZMod 2` counterexamples), Sub463 §3/§6 (`not_sharp_transfer460`)
shows the layer-cake `L¹`/`ghat` route does not transfer to `rel_T`,
and no in-tree lemma decomposes `‖inSum448‖` into coset densities.
Exact needed statement is in the report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub470Final

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. H1 `TauE464` (Sub463 unscaled conclusion; InSum464 + hDevS464) -/

/-- **H1 `TauE464`.**  Sub463 `tauE460_unscaled` conclusion verbatim
(`min(εu²·αX·δB/4, 1/16) ≤ τE²`), modulo its hypotheses in the form
named in the assignment: **InSum464** = Sub463 `InSum460` verbatim at
the chosen level `s` (`Sub463LayerCake.lean:696-700`) with the level
condition `(2·2^{-s})·(|G|/√(|T||X'|)) ≤ epss/2`, and **hDevS464** =
Sub463 scaled deviation verbatim (`:751-752`) at
`epss = (|G|/|B|)·εu`.  `B = Bohr(univ.image γ, ρ)`. -/
def TauE464 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εu αX δB : ℝ} (s : ℕ),
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < εu → 0 < αX → 0 < δB →
    αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|) →
    Sub463LayerCake.InSum460 γ W X' T s →
    ((2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) / 2) →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2

/-- **H1 discharged modulo InSum464 + hDevS464:** `TauE464` holds,
from Sub463 `tauE460` (scaled) with `epss = (|G|/|B|)·εu` and the
`InSum460`-at-`s` bound + level condition giving
`‖inSum448‖ ≤ epss/2`; the scaled conclusion
`min(epss²·αX·δB·α_B²/4, 1/16) ≤ τE²` rewrites to the unscaled
verbatim form (Sub463 `tauE460_unscaled` proof, `:932-936`). -/
theorem tauE464_proved : TauE464 (G := G) := by
  intro r γ ρ εu αX δB s hρ0 _hρ2 _hreg _hdpos W X' T hW hX' hT
    _hWsub _hX'sub _hTsub hεu hαX hδB hX'dens hδdens hsout hDevS hInS hlevel
  classical
  have hBne : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hepss : (0 : ℝ) < ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu :=
    mul_pos (div_pos hNpos hBpos) hεu
  have hInS' : ‖inSum448 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := hInS
  have hIn : ‖inSum448 γ W X' T‖ ≤
      (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) / 2 :=
    le_trans hInS' hlevel
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    Sub463LayerCake.tauE460 hρ0 hW hX' hT hαX hδB hepss hX'dens hδdens
      hsout hDevS hIn
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have hexpr : (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) ^ 2 *
        αX * δB *
        ((((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)) ^ 2) / 4 =
      εu ^ 2 * αX * δB / 4 := by
    field_simp [hBpos.ne', hNpos.ne']
  rwa [hexpr] at hbound

/-- **Verbatim unscaled wrapper:** Sub463 `tauE460_unscaled`
(`Sub463LayerCake.lean:889-910`) restated with its own hypotheses
(`hDevU` unscaled deviation, `hIn` unscaled in-span bound) and
conclusion `min(εu²·αX·δB/4, 1/16) ≤ τE²` word for word. -/
theorem tauE464_unscaled_verbatim {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {αX δB εu : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hε : 0 < εu)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevU : εu ≤
      |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 :=
  Sub463LayerCake.tauE460_unscaled hρ0 hW hX' hT hα hδ hε hX'dens
    hδdens hsout hDevU hIn

/-! ## §1b. H1 (updated) `TauE464hyp` = Sub465 assembly hypothesis list verbatim -/

/-- **H1 `TauE464hyp`.**  The hypothesis list of Sub465
`tauE464_of_dev464_InSum460_NuHat464`
(`Sub465LayerCake.lean:689-720`) verbatim, ∀-packaged:
`NuHat464 R W Spec eps_s θ` (Sub465:196-200: `R.Nonempty ∧ 0≤eps_s ∧
0≤θ ∧ (∀χ∈Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧
(∀χ∉Spec, ‖relCoeff264 W χ‖ ≤ θ)`), densities, out-of-span nonempty,
original unscaled deviation `hDev0`, `InSum464 γ W X' T s`
(Sub465:205-207 = Sub463 `InSum460` verbatim, `:696-700`), level
`(2·2^{-s})·(|G|/√(|T||X'|)) ≤ (|G|/|B|)(ε0/8)` and defect choice
`(eps_s+2θ)·(|G|/√(|T||X'|)) ≤ (|G|/|B|)(ε0/8)`.
Conclusion verbatim: active `χ∉spanΓ`, `0<τE≤1/4`, `τE≤‖rel_Wχ‖`,
`min (((ε0/2)^2·αX·δB)/4) (1/16) ≤ τE^2` (smoothed level `ε0/2`).
`SmoothedDeviation464 B W X' T R (ε0/2)` (Sub465:225-227:
`ε0/2 ≤ |discSmooth452 B W X' T R - |B|/|G||`) is *derived* inside
the assembly, not a hypothesis; see
`tauE464hyp_smoothedDev464` below. -/
def TauE464hyp : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ},
    0 < ρ →
    ∀ {W X' T R : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    ∀ {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 αX δB : ℝ},
    Sub465LayerCake.NuHat464 R W Spec eps_s θ →
    0 < αX → 0 < δB → 0 < ε0 →
    αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    ε0 ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)| →
    ∀ (s : ℕ), Sub465LayerCake.InSum464 γ W X' T s →
    (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8) →
    (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8) →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (((ε0 / 2) ^ 2 * αX * δB) / 4) (1 / 16) ≤ τE ^ 2

/-- **H1 discharged:** `TauE464hyp` is exactly Sub465
`tauE464_of_dev464_InSum460_NuHat464` (`:689-720`). -/
theorem tauE464hyp_proved : TauE464hyp (G := G) := by
  intro r γ ρ hρ0 W X' T R hW hX' hT Spec eps_s θ ε0 αX δB hNu hα hδ hε0
    hX'dens hδdens hsout hDev0 s hInSum hlevel hdefchoice
  exact Sub465LayerCake.tauE464_of_dev464_InSum460_NuHat464 hρ0 hW hX' hT
    hNu hα hδ hε0 hX'dens hδdens hsout hDev0 s hInSum hlevel hdefchoice

/-- **Smoothed deviation inside H1:** from the `TauE464hyp`
hypotheses (defect choice at `ε0/8`, hence at `ε0/2`),
`SmoothedDeviation464 B W X' T R (ε0/2)` holds, via Sub465
`smoothedDev464_of_dev464_NuHat464` (`:349-378`).  This is the exact
`SmoothedDeviation464` form (Sub465:225-227) consumed by Sub465
`tauE464` (`:579-598`). -/
theorem tauE464hyp_smoothedDev464 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T R : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 : ℝ}
    (hNu : Sub465LayerCake.NuHat464 R W Spec eps_s θ) (hε0 : 0 < ε0)
    (hDev0 : ε0 ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (hdefchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8)) :
    Sub465LayerCake.SmoothedDeviation464
      (bohrSet (Finset.univ.image γ) ρ) W X' T R (ε0 / 2) := by
  have hBne : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hGBnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  have hchoice2 : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 2) := by
    refine le_trans hdefchoice ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hε0.le]) hGBnn
  exact Sub465LayerCake.smoothedDev464_of_dev464_NuHat464 hBne hW hX' hT
    hNu hε0 hDev0 hchoice2

/-- **Row gain modulo H1 `TauE464hyp`** (Sub438 `inTree_gain438`
finish as in `row_gain464`): endpoint `W` gains
`1 + min(((ε0/2)^2·αX·δB)/4, 1/16)/2` in a regular sub-Bohr
`Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`, rank `+1`.
⚠ This gain is *weaker* than Sub462 `TauE460`
(`min(1/16, c460·ε²·α_{X'}·(|G|/|B|)/γ)`, `c460=1/1024`) by the
factor `δB·γ·(|G|/|B|)/(4·c460·(ε0/ε)²)`-scale; see report
(`row_count464_exp`): H1 alone does not justify H3's floor. -/
theorem row_gain464b (hTauE : @TauE464hyp G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ ε0 αX δB eps_s θ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T R : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {Spec : Finset (AddChar G ℂ)}
    (hNu : Sub465LayerCake.NuHat464 R W Spec eps_s θ)
    (hε : 0 < ε0) (hαX : 0 < αX) (hδB : 0 < δB)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev0 : ε0 ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (s : ℕ) (hInSum : Sub465LayerCake.InSum464 γ W X' T s)
    (hlevel : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8))
    (hdefchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8)) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (((ε0 / 2) ^ 2 * αX * δB) / 4) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (((ε0 / 2) ^ 2 * αX * δB) / 4) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  obtain ⟨χ, τE, _hχout, hact, hτpos, hτ14, hτcoeff, hτbound⟩ :=
    hTauE γ hρ0 hW hX' hT hNu hαX hδB hε hX'dens hδdens hsout hDev0 s
      hInSum hlevel hdefchoice
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hact hτpos hτ14 hτcoeff
  refine ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, ?_⟩
  have hfac : (1 : ℝ) + min (((ε0 / 2) ^ 2 * αX * δB) / 4) (1 / 16) / 2 ≤
      1 + τE ^ 2 / 2 := by linarith [hτbound]
  exact le_trans (mul_le_mul_of_nonneg_left hfac
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

/-! ## §2. Row gain modulo H1 `TauE464` -/

/-- **Row gain modulo H1 `TauE464`** (Sub462 `row_gain460` with
`TauE460` replaced by the weaker `TauE464`; same Sub438
`inTree_gain438` finish): endpoint `W` gains
`1 + min(εu²·αX·δB/4, 1/16)/2` in a regular sub-Bohr
`Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`, rank `+1`. -/
theorem row_gain464 (hTauE : @TauE464 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εu αX δB : ℝ} (s : ℕ)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hε : 0 < εu) (hαX : 0 < αX) (hδB : 0 < δB)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevS : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|)
    (hInS : Sub463LayerCake.InSum460 γ W X' T s)
    (hlevel : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) / 2) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (εu ^ 2 * αX * δB / 4) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  obtain ⟨χ, τE, _hχout, hact, hτpos, hτ14, hτcoeff, hτbound⟩ :=
    hTauE γ s hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub hε hαX
      hδB hX'dens hδdens hsout hDevS hInS hlevel
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hact hτpos hτ14 hτcoeff
  refine ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, ?_⟩
  have hfac : (1 : ℝ) + min (εu ^ 2 * αX * δB / 4) (1 / 16) / 2 ≤
      1 + τE ^ 2 / 2 := by linarith [hτbound]
  exact le_trans (mul_le_mul_of_nonneg_left hfac
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

/-! ## §3. SamplerTransfer464 (discharged) + setup464 + Γ = ∅ / α = 1 cases -/

/-- **SamplerTransfer464:** Sub462 `SamplerTransfer460` verbatim
(centred `Sampler438c448` at `rankBd452`; setup list `0<ρj≤2`,
regular, `0<|Γj|`, `0<δs≤1`, `W,T` nonempty; `K` doubling and `kk`
decay internalised). -/
def SamplerTransfer464 : Prop :=
  Sub462Final.SamplerTransfer460 (G := G)

/-- **SamplerTransfer464 discharged** (Sub462
`samplerTransfer460_proved`, from Sub452 `sampler438c_proof452`
modulo setup + `exists_kk452`): the `|Γj|>0` hypothesis is part of
the setup list (see `setup464_of_nonempty`); the `Γj = ∅` initial
step is handled separately below (`bohrSet_empty464`,
`isRegularBohr_empty464`, `alpha_eq_one_case464`). -/
theorem samplerTransfer464_proved : SamplerTransfer464 (G := G) :=
  Sub462Final.samplerTransfer460_proved

/-- **setup464 (nonempty-Γ form):** at every step datum with
`0<ρj≤2`, `IsRegularBohr Γj ρj`, `0<|Γj|`, `0<δs≤1`, `W,T`
nonempty, the Sub452 `sampler438c_proof452` conclusion holds:
doubling constant `K ≥ 1` with `|W + Bohr(Γj,ρj)| ≤ K·|W|`, decay
`kk` with `2·(1/2)^kk ≤ eps452 δs W · √eta452 T`, and centred
`Sampler438c448` at `rankBd452 δs W T K kk`. -/
theorem setup464_of_nonempty (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs : ℝ)
    (hρj0 : 0 < ρj) (hρj2 : ρj ≤ 2) (hreg : IsRegularBohr Γj ρj)
    (hdpos : 0 < (Γj.card : ℝ)) (hδs : 0 < δs) (hδs1 : δs ≤ 1)
    (hW : W.Nonempty) (hT : T.Nonempty) :
    ∃ (K : ℝ) (kk : ℕ), 1 ≤ K ∧
      ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ) ∧
      2 * (1 / 2 : ℝ) ^ kk ≤
        Sub452Sampler438.eps452 δs W *
          Real.sqrt (Sub452Sampler438.eta452 T) ∧
      Sampler438c448 Γj ρj W T X δs
        (Sub452Sampler438.rankBd452 δs W T K kk) :=
  samplerTransfer464_proved Γj ρj W T X δs hρj0 hρj2 hreg hdpos hδs
    hδs1 hW hT

/-- **Regularity invariant step:** a regular dilate below any
`ρ` exists (`BohrRegular.exists_isRegularBohr_dilate`,
`BohrRegular.lean:807-809`; Sub447 `exists_regular_dilate442`
wrapper).  Initial regularity is at `Γ = ∅` (vacuous, next lemma);
each gain step's `ρ'` from `inTree_gain438` is regular. -/
theorem regular_dilate464 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ' :=
  exists_isRegularBohr_dilate hρ0 hρ2

/-- **Initial `Γ = ∅` step, Bohr set:** `bohrSet ∅ ρ = univ` for
every `ρ` (membership condition vacuous; cf. Sub447 `initial442`
proof `:396-401` at `ρ = 1`, `ρ = 1/2`). -/
theorem bohrSet_empty464 (ρ : ℝ) :
    bohrSet (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- **Initial `Γ = ∅` step, regularity:** `IsRegularBohr ∅ ρ`
holds vacuously: the dilate range `δ ≤ 1/(100·|∅|) = 0` excludes
every `δ > 0` (`BohrSets.lean:98-103`; cf. Sub447 `:415-417`).
Note this is exactly why `|Γj| > 0` in the sampler setup excludes
the initial step; that step is whole-group (`B = univ`) and is
handled by `alpha_eq_one_case464` below when `S = univ`. -/
theorem isRegularBohr_empty464 (ρ : ℝ) :
    IsRegularBohr (∅ : Finset (AddChar G ℂ)) ρ := by
  intro δ hδ0 hδle
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hδle
  exact absurd hδle (not_le.mpr hδ0)

/-- **`α = 1` case (`S = univ`): the Config body directly.**
If `S = Finset.univ` in `ZMod N`, `N` odd, `k ≤ N`, there is an
injective tuple `a : Fin k → ZMod N` in `S` with all pairwise
midpoints in `S` (midpoint condition is `∃ z ∈ S, a i + a j = z + z`;
halving in `ZMod N` for odd `N` via `z = w·(t+1)`, `N = 2t+1`).
In the iteration this is the initial-step case: `Γ_i = ∅`,
`ρ_i = 1` gives `B_i = univ` (`bohrSet_empty464`), so `γ_j = 1`
forces `W_j = B_j = univ` and `S = univ` at `α = 1`; the general
`γ_j = 1 ∀j ⇒ S = univ` implication at non-initial scales is not
formalised here (flagged in the report). -/
theorem alpha_eq_one_case464 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    (hkN : k ≤ N) {S : Finset (ZMod N)} (hS : S = Finset.univ) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j, i < j → ∃ z ∈ S, a i + a j = z + z := by
  classical
  obtain ⟨t, ht⟩ := hNodd
  have hhalf : ∀ w : ZMod N, ∃ z : ZMod N, z + z = w := by
    intro w
    set c : ZMod N := ((t + 1 : ℕ) : ZMod N) with hcdef
    have h2c : c + c = 1 := by
      have heq2 : 2 * (t + 1) = N + 1 := by omega
      have e1 : c + c = ((2 * (t + 1) : ℕ) : ZMod N) := by
        rw [hcdef]; push_cast; ring
      rw [e1, heq2]
      push_cast
      rw [ZMod.natCast_self, zero_add]
    refine ⟨w * c, ?_⟩
    have e2 : w * c + w * c = w * (c + c) := by ring
    rw [e2, h2c, mul_one]
  refine ⟨fun i => ((i.val : ℕ) : ZMod N), ?_, ?_, ?_⟩
  · intro i
    rw [hS]
    exact Finset.mem_univ _
  · intro i j hij
    apply Fin.ext
    have hmod : i.val ≡ j.val [MOD N] :=
      (ZMod.natCast_eq_natCast_iff i.val j.val N).mp hij
    have h2 : i.val % N = j.val % N := hmod
    have hiN : i.val < N := lt_of_lt_of_le i.isLt hkN
    have hjN : j.val < N := lt_of_lt_of_le j.isLt hkN
    rw [Nat.mod_eq_of_lt hiN, Nat.mod_eq_of_lt hjN] at h2
    exact h2
  · intro i j _
    obtain ⟨z, hz⟩ := hhalf (((i.val : ℕ) : ZMod N) + ((j.val : ℕ) : ZMod N))
    exact ⟨z, by rw [hS]; exact Finset.mem_univ z, hz.symm⟩

/-! ## §4. Row step count from the TauE464 gain (weak form; fatal scale) -/

/-- Uniform Row gain constant of `TauE464` at
`ε = eps452 k = 1/(9216k²)` (`Sub454Final.lean:134`),
`αmin = exp(-4000H)`, `δmin = deltac452 k = 1/(92160000k³)`
(`:136`): `δunif464 k = min(ε²·αmin·δmin/4, 1/16)/2`. -/
noncomputable def deltaUnif464 (k : ℕ) : ℝ :=
  min ((eps452 k) ^ 2 * Real.exp (-(4000 * H442 k)) * deltac452 k / 4)
    (1 / 16) / 2

/-- **Row steps from the `TauE464` gain** (uniform form): with
`αmin ≤ αseq s`, `δmin ≤ δBseq s` at every step (in the genuine run
`αmin = exp(-4000H)` from `log_alpha_inv_le442`, `δmin = deltac452 k`
from Sub454 `ledger452`), every step gains
`γseq s · (1 + min(ε²·αseq s·δBseq s/4, 1/16)/2) ≤ γseq (s+1)`, so
`ledger_fin452` (Sub454) gives `n ≤ (2/δunif)·4000H`. -/
theorem row_steps464 {αseq δBseq γseq : ℕ → ℝ} {ε H αmin δmin : ℝ}
    (hH1 : 1 ≤ H) (hε : 0 < ε)
    (hαpos : ∀ n, 0 < αseq n) (hδpos : ∀ n, 0 < δBseq n)
    (hγpos : ∀ n, 0 < γseq n) (hγle1 : ∀ n, γseq n ≤ 1)
    (hαminpos : 0 < αmin) (hδminpos : 0 < δmin)
    (hαlow : ∀ n, αmin ≤ αseq n) (hδlow : ∀ n, δmin ≤ δBseq n)
    (hγ0 : αmin ≤ γseq 0)
    (hlogαmin : Real.log αmin⁻¹ ≤ 4000 * H) {n : ℕ}
    (hgn : ∀ s, s < n → γseq s * (1 +
      min (ε ^ 2 * αseq s * δBseq s / 4) (1 / 16) / 2) ≤ γseq (s + 1)) :
    (n : ℝ) ≤ (2 / (min (ε ^ 2 * αmin * δmin / 4) (1 / 16) / 2)) *
      (4000 * H) := by
  set δ : ℝ := min (ε ^ 2 * αmin * δmin / 4) (1 / 16) / 2 with hδdef
  have hε2pos : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
  have hδpos : (0 : ℝ) < δ := by
    rw [hδdef]
    have h1 : (0 : ℝ) < ε ^ 2 * αmin * δmin / 4 :=
      div_pos (mul_pos (mul_pos hε2pos hαminpos) hδminpos) (by norm_num)
    exact div_pos (lt_min h1 (by norm_num)) (by norm_num)
  have hδle1 : δ ≤ 1 := by
    rw [hδdef]
    have hmin1 : min (ε ^ 2 * αmin * δmin / 4) (1 / 16 : ℝ) ≤ 1 / 16 :=
      min_le_right _ _
    linarith [hmin1]
  have hlen := ledger_fin452 (γseq := fun i (_ : Fin 1) => γseq i)
    (δ := δ) (αmin := αmin) (steps := n)
    hδpos hδle1 hαminpos (by
      simp only [Fin.prod_univ_one]
      exact hγ0) (fun i _ => hγpos i) (fun i _ => hγle1 i)
    (by
      intro i hi
      simp only [Fin.prod_univ_one]
      have hgi := hgn i hi
      have hprod : αmin * δmin ≤ αseq i * δBseq i :=
        mul_le_mul (hαlow i) (hδlow i) hδminpos.le (hαpos i).le
      have hnn : (0 : ℝ) ≤
          ε ^ 2 * (αseq i * δBseq i - αmin * δmin) :=
        mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hprod)
      have hq : ε ^ 2 * αmin * δmin / 4 ≤
          ε ^ 2 * αseq i * δBseq i / 4 := by
        have hexpand : ε ^ 2 * αseq i * δBseq i -
            ε ^ 2 * αmin * δmin =
            ε ^ 2 * (αseq i * δBseq i - αmin * δmin) := by ring
        linarith [hnn, hexpand]
      have hmin : min (ε ^ 2 * αmin * δmin / 4) (1 / 16 : ℝ) ≤
          min (ε ^ 2 * αseq i * δBseq i / 4) (1 / 16) :=
        min_le_min hq le_rfl
      have hfac : (1 : ℝ) + δ ≤
          1 + min (ε ^ 2 * αseq i * δBseq i / 4) (1 / 16) / 2 := by
        rw [hδdef]
        linarith [hmin]
      exact le_trans (mul_le_mul_of_nonneg_left hfac (hγpos i).le) hgi)
  have h2δnn : (0 : ℝ) ≤ 2 / δ := div_nonneg (by norm_num) hδpos.le
  calc (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := hlen
    _ ≤ (2 / δ) * (4000 * H) := mul_le_mul_of_nonneg_left hlogαmin h2δnn

/-- **Row count at `ε = eps452 k`** (Sub454 `ledger452` scales
`αmin = exp(-4000·H442 k)`, `δmin = deltac452 k`):
`nR ≤ (2/δunif464 k)·4000·H442 k`.  Compare Sub462 `row_count460`:
`nR ≤ Csteps460·k⁴·H442 k` from the `TauE460` gain. -/
theorem row_count464 {k : ℕ} (hk : 2 ≤ k)
    {αseq δBseq γseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hδpos : ∀ m, 0 < δBseq m)
    (hγpos : ∀ m, 0 < γseq m) (hγle1 : ∀ m, γseq m ≤ 1)
    (hαlow : ∀ m, Real.exp (-(4000 * H442 k)) ≤ αseq m)
    (hδlow : ∀ m, deltac452 k ≤ δBseq m)
    (hγ0 : Real.exp (-(4000 * H442 k)) ≤ γseq 0)
    (hgn : ∀ s, s < n → γseq s * (1 +
      min ((eps452 k) ^ 2 * αseq s * δBseq s / 4) (1 / 16) / 2) ≤
        γseq (s + 1)) :
    (n : ℝ) ≤ (2 / deltaUnif464 k) * (4000 * H442 k) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδminpos : (0 : ℝ) < deltac452 k := by
    unfold deltac452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 3))
  have hlogαmin : Real.log (Real.exp (-(4000 * H442 k)))⁻¹ ≤
      4000 * H442 k := by
    have heq : Real.log (Real.exp (-(4000 * H442 k)))⁻¹ =
        4000 * H442 k := by
      rw [Real.exp_neg, inv_inv, Real.log_exp]
    exact le_of_eq heq
  exact row_steps464 (H442_ge_one k)
    (by
      unfold eps452
      exact one_div_pos.mpr
        (mul_pos (by norm_num) (pow_pos hkposR 2)))
    hαpos hδpos hγpos hγle1 (Real.exp_pos _) hδminpos hαlow hδlow hγ0
    hlogαmin hgn

/-- **Row count, explicit fatal scale:** the `TauE464` gain at
`αX ≥ exp(-4000H)`, `δB ≥ deltac452 k` gives
`(2/δunif464 k) = 16·9216²·92160000·exp(4000H)·k⁷`, i.e.
`nR ≤ 16·9216²·92160000·exp(4000H)·k⁷·4000H`.
The literal-floor volume cost `Σ_s |ΔΓ_s|·log(10/ρ_s)` with
`log ρ_s⁻¹ ≤ s·(2·log τ⁻¹ + …)`, `log τ⁻¹ ≲ 2500H`, is then
`≳ …·exp(8000H)·k¹⁴H³ ≫ C464·k¹³H⁹` (see report): **H1 (TauE464
form) does not justify H3's floor within budget.**  This is the
formal content of the fatality computation; `config464_final`
below is modulo H3 as a hypothesis, exactly as in Sub462. -/
theorem row_count464_exp {k : ℕ} (hk : 2 ≤ k)
    {αseq δBseq γseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hδpos : ∀ m, 0 < δBseq m)
    (hγpos : ∀ m, 0 < γseq m) (hγle1 : ∀ m, γseq m ≤ 1)
    (hαlow : ∀ m, Real.exp (-(4000 * H442 k)) ≤ αseq m)
    (hδlow : ∀ m, deltac452 k ≤ δBseq m)
    (hγ0 : Real.exp (-(4000 * H442 k)) ≤ γseq 0)
    (hgn : ∀ s, s < n → γseq s * (1 +
      min ((eps452 k) ^ 2 * αseq s * δBseq s / 4) (1 / 16) / 2) ≤
        γseq (s + 1)) :
    (n : ℝ) ≤ (16 * 9216 ^ 2 * 92160000) * Real.exp (4000 * H442 k) *
      (k : ℝ) ^ 7 * (4000 * H442 k) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hεle1 : eps452 k ≤ 1 := by
    unfold eps452
    rw [div_le_one (mul_pos (by norm_num) (pow_pos hkposR 2))]
    have h1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
      linarith [hk2]
    linarith [h1]
  have hexple1 : Real.exp (-(4000 * H442 k)) ≤ 1 := by
    have h := Real.exp_le_exp.mpr
      (show -(4000 * H442 k) ≤ (0 : ℝ) by
        have : (0 : ℝ) ≤ 4000 * H442 k := by positivity
        linarith)
    simpa using h
  have hδcpos : (0 : ℝ) < deltac452 k := by
    unfold deltac452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 3))
  have hδcle14 : deltac452 k ≤ 1 / 4 := by
    unfold deltac452
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hkposR 3))]
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1R
    nlinarith [hk3]
  have hqle : (eps452 k) ^ 2 * Real.exp (-(4000 * H442 k)) *
      deltac452 k / 4 ≤ 1 / 16 := by
    have hε2 : (eps452 k) ^ 2 ≤ 1 := by
      have hnn : (0 : ℝ) ≤ eps452 k := by
        unfold eps452
        exact div_nonneg zero_le_one
          (mul_nonneg (by norm_num) (pow_nonneg hkposR.le 2))
      have hmul := mul_le_mul hεle1 hεle1 hnn zero_le_one
      nlinarith [hmul]
    have hprod : (eps452 k) ^ 2 * Real.exp (-(4000 * H442 k)) ≤ 1 := by
      have h := mul_le_mul hε2 hexple1 (Real.exp_pos _).le (by norm_num)
      simpa using h
    have hprod2 : (eps452 k) ^ 2 * Real.exp (-(4000 * H442 k)) *
        deltac452 k ≤ deltac452 k := by
      calc (eps452 k) ^ 2 * Real.exp (-(4000 * H442 k)) * deltac452 k
          ≤ 1 * deltac452 k :=
            mul_le_mul_of_nonneg_right hprod hδcpos.le
        _ = deltac452 k := one_mul _
    linarith [hprod2, hδcle14]
  have h2δ : (2 : ℝ) / deltaUnif464 k =
      (16 * 9216 ^ 2 * 92160000) * Real.exp (4000 * H442 k) * (k : ℝ) ^ 7 := by
    unfold deltaUnif464
    rw [min_eq_left hqle]
    unfold eps452 deltac452
    rw [Real.exp_neg]
    field_simp [hkposR.ne', (Real.exp_pos (4000 * H442 k)).ne']
    ring
  have h := row_count464 hk hαpos hδpos hγpos hγle1 hαlow hδlow hγ0 hgn
  rw [h2δ] at h
  calc (n : ℝ)
      ≤ ((16 * 9216 ^ 2 * 92160000) * Real.exp (4000 * H442 k) *
          (k : ℝ) ^ 7) * (4000 * H442 k) := h
    _ = (16 * 9216 ^ 2 * 92160000) * Real.exp (4000 * H442 k) *
          (k : ℝ) ^ 7 * (4000 * H442 k) := by ring

/-! ## §5. H2 `VolStep464` (Sub462 VolStep460 verbatim) -/

/-- **H2 `VolStep464`.**  Sub462 `VolStep460` verbatim
(`Sub462Final.lean:347-358`): at a literal `floor265` step
(`ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`), the shrink
`|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/10`. -/
def VolStep464 : Prop :=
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
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10

/-- `VolStep464` is Sub462 `VolStep460` word for word. -/
theorem volStep464_iff460 : VolStep464 (G := G) ↔
    Sub462Final.VolStep460 (G := G) := Iff.rfl

/-- **H2 modulo `CardRatio464` (sibling statement verbatim).**
Sibling `sub464_terminal` (promoted as Sub467Terminal:
`volStep464_of_cardRatio464`, Sub467Terminal.lean:256-269) proves
`VolStep464` (= `VolStep460` verbatim) modulo exactly
`CardRatio464` (Sub467Terminal:156-160:
`∀ {Γ ρ ρ'}, 0<ρ → 0<ρ' → ρ'≤ρ →
|Bohr(Γ,ρ')| ≤ (3ρ'/ρ)^|Γ|·|Bohr(Γ,ρ)|`):
`0<ρ'`, `ρ'≤ρ` from the proved parts, `3ρ'/ρ ≤ 1/10` from
`floor265_le455`, shrink by monotonicity in `Γ`.  ⚠
`CardRatio464` is **false universally**
(Sub467Terminal `not_cardRatio464_universal` `:334`, ZMod 2:
both Bohr sets `{0}`, RHS `3/10<1`); the usable form is its
pointwise version under size/regularity antecedents not in
`VolStep464`.  Kept as H2 in `config464_final`. -/
theorem volStep464_of_cardRatio464_467
    (hCard : Sub467Terminal.CardRatio464 (G := G)) :
    VolStep464 (G := G) :=
  Sub467Terminal.volStep464_of_cardRatio464 hCard

/-- Literal-floor step, proved parts (Sub462
`volStep460_proved_parts`): `0<ρ'≤1/2`, `ρ'≤ρ`, `|B'|≤|B|`,
log-radius increment lower bound. -/
theorem volStep464_proved_parts {r : ℕ} (γ : Fin r → AddChar G ℂ)
    {ρ τ ρ' : ℝ} {χ : AddChar G ℂ} {X : Finset G}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hge : floor265 (Finset.univ.image γ) ρ τ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X) :
    0 < ρ' ∧ ρ' ≤ 1 / 2 ∧ ρ' ≤ ρ ∧
    ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ∧
    Real.log ρ⁻¹ + 2 + 2 * Real.log ((Finset.univ.image γ).card : ℝ) ≤
      Real.log ρ'⁻¹ :=
  Sub462Final.volStep460_proved_parts γ hρ0 hρ2 hdpos hτ hτ4 hX hXB hge hle

/-- Upper one-step log-radius increment at a literal floor265
step (Sub462 `floor_step_log_inv_le460`):
`log ρ'⁻¹ ≤ log ρ⁻¹ + 2·log τ⁻¹ + 2·log|Γ| + log(1+T) + 21` with
`T = T460 Γ ρ X`.  This is the increment entering the cost in §4's
fatality computation: `log τ⁻¹ ≤ (1/2)·log q⁻¹` for
`q = min(1/16, ε²αXδB/4)` (Sub462 `tau_log_le460`). -/
theorem floor_step_log_inv_le464 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ)
    (hge : floor265 Γ ρ τ X ≤ ρ') :
    Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 2 * Real.log τ⁻¹ +
      2 * Real.log (Γ.card : ℝ) +
      Real.log (1 + Sub462Final.T460 Γ ρ X) + 21 :=
  Sub462Final.floor_step_log_inv_le460 hρ hρ'pos hdpos hτ hτ4 hX hXB hge

/-! ## §6. H3 `Terminal464` + gamma464 + dom464 -/

/-- **H3 `Terminal464`.**  Sub457 `Terminal455` fields verbatim
(`Sub457Iter.lean:630-639`: `X'⊆S`, `W` doubled from `S`,
`γ_j ≥ exp(-C442g·H)`, `m≤|X' i|`, `Z438 ≥ 2^{-k}`,
`Nα·exp(-Cinit452·H²) ≤ m`) plus the `vol464` floor
`Nα·exp(-Cvol452·k¹²H⁵) ≤ m` (the `Vol442 Cvol452` form; Sub462
`Terminal460` verbatim). -/
def Terminal464 : Prop :=
  ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}, Odd N →
    1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
    (N : ℝ) * α ≤ (S.card : ℝ) →
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
      (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ) ∧
      (N : ℝ) * α * Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
        (m : ℝ)

/-- `Terminal464 ⇒ Terminal455` (drop the `vol464` floor). -/
theorem terminal455_of_terminal464 (hTerm : Terminal464) :
    Terminal455 := by
  intro k N _ S α hNodd hαlow hα1 hαN
  obtain ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ,
    hmvol, _hmvol464⟩ := hTerm S hNodd hαlow hα1 hαN
  exact ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ, hmvol⟩

/-- **Iter464:** `Terminal464 ⇒ Iter452` (Sub457
`iter452_construction455`, as in Sub462 `iter460_of_terminal460`
and Sub461 `iter460_construction`). -/
theorem iter464_of_terminal464 (hTerm : Terminal464) : Iter452 :=
  iter452_construction455 (terminal455_of_terminal464 hTerm)

/-- **H3 production (sibling statement verbatim).**  Sibling
`sub464_terminal` (promoted as Sub467Terminal: `terminal464`,
`:636-651`) proves bare `Terminal455` (Sub457 fields, including
the `Cinit452·H²` floor) modulo exactly
`(hCD : ∀N [NeZero N], OutSpanDev464)`, `(hInit : Init452)`,
`(hCard : ∀N [NeZero N], CardRatio464)`,
`(hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec464 S α)`
(`OutSpanDev464`/`StepSpec464` := Sub460 `OutSpanDev458`/
`StepSpec458` verbatim + discharged `hDev464`).  The `vol464`
floor in `Terminal464` above is the `Cvol452·k¹²H⁵` strengthening
(Sub462 `Terminal460` shape, needed by `dom464`); bare
`Terminal455`'s `Cinit452·H²` floor is at that scale stronger
(`Cvol452 = huge`, see Sub462 `vol460_fit452`), so this wrapper
plus the floor conjunct gives `Terminal464` modulo the same four
hypotheses once the floor comparison is supplied. -/
theorem terminal455_of_sibling464
    (hCD : ∀ (N : ℕ) [NeZero N], Sub467Terminal.OutSpanDev464 (G := ZMod N))
    (hInit : Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N], Sub467Terminal.CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      Sub467Terminal.StepSpec464 (k := k) (N := N) S α) :
    Terminal455 :=
  Sub467Terminal.terminal464 hCD hInit hCard hStep

/-- **`gamma464` (unconditional crude form):** `γ_j ≥ exp(-C442g·H)`,
`C442g = 5000`, from an initial body via Sub447 `gamma442`
(Sub462 `gamma460_exp`).  The conditional `γ_j ≥ α_j/4` form needs
the half-ratio `|B(ρ)| ≤ 2|B(ρ/2)|`, which does **not** follow from
`IsRegularBohr` (`δ ≤ 1/(100|Γ|)` only; `BohrSets.lean:98-103`);
the unconditional ratio is `10^{|Γ|}` (covering,
`Sub447Scales.card_bohr_le_half442`), whence `exp(-5000H)` via
`log α⁻¹ ≤ 4000H` (`Sub447Scales.log_alpha_inv_le442`). -/
theorem gamma464_exp {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hNodd : Odd N) (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hBody : Sub455Init.Init452Body455 (k := k) (N := N) S α) :
    ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
      Initial442Props442 Γv ρv S α ∧
      ∀ j, Real.exp (-(C442g * H442 k)) ≤
          gammaVal442 S (bohrSet (Γv j) (ρv j)) ∧
        Real.log (gammaVal442 S (bohrSet (Γv j) (ρv j)))⁻¹ ≤
          C442g * H442 k :=
  Sub462Final.gamma460_exp hNodd hk2 hαlow hα1 hBody

/-- **Domination (`dom464`).**  Sub462 `dom460` (Sub447 `dom442`
wrapper at `C442g`): `Dom438` from `Vol442 Cvol` +
`γ_j ≥ exp(-C442g·H)` at threshold `C464 = Cvol + C442g + 10000`
inside `dom442`. -/
theorem dom464 (Cvol : ℝ) (hCvol : 0 ≤ Cvol) :
    ∃ C464 : ℝ, 0 < C464 ∧
    ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
      {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol442 Cvol α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, Real.exp (-C442g * H442 k) ≤ γ j) →
      oneThirteenthThreshold C464 k ≤ (N : ℝ) →
      Dom438 X' γ m :=
  Sub462Final.dom460 Cvol hCvol

/-! ## §7. Main theorem -/

/-- **Main theorem (`config464_final`).**
`∃ C464 > 0, ∃ k0, ∀ k ≥ k0, Config C464 k` modulo exactly
H1 `TauE464hyp` (§1b; Sub465 assembly list verbatim, itself proved
`tauE464hyp_proved` modulo NuHat464/InSum464/level/defect choice),
H2 `VolStep464` (§5; modulo `CardRatio464` via Sub467), H3
`Terminal464` (§6; production modulo OutSpanDev464/Init452/
CardRatio464/StepSpec464 via Sub467 `terminal455_of_sibling464`).
SamplerTransfer464 discharged in §3 (`samplerTransfer464_proved`).

Proof: `Terminal464` datum at `α = |S|/N` ⇒ `dom464`
(`Vol442 Cvol452` floor + `γ ≥ exp(-C442g·H)`) ⇒ `Dom438` ⇒ Sub440
`config438_of_count` ⇒ `Config` (Sub462 `config460_final` proof
replicated).  `hTauE`/`hVolStep` are the step-level inputs consumed
by `row_gain464`/`row_count464_exp` and
`volStep464_proved_parts`/`floor_step_log_inv_le464` (the
genuine-run justification of `Terminal464`'s floors); ⚠ per
`row_count464_exp` the TauE464-form gain does **not** justify the
`Cvol452·k¹²H⁵` floor within budget — see header/report. -/
theorem config464_final (hTauE : TauE464hyp (G := G))
    (hVolStep : VolStep464 (G := G)) (hTerm : Terminal464) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  obtain ⟨C464, hCpos, hDom⟩ := dom464 Cvol452
    (by unfold Cvol452 CL452 Ctot452 Crank452; positivity)
  refine ⟨C464, hCpos, 2, ?_⟩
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
  obtain ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ,
    _hmvol, hmvol464⟩ := hTerm S _hodd hαlow hα1 hαN
  have hexpγ' : ∀ j, Real.exp (-C442g * H442 k) ≤ γ j := by
    intro j
    rw [neg_mul]
    exact hexpγ j
  have hVol442 : Vol442 Cvol452 α k N m := hmvol464
  have hDom438 : Dom438 X' γ m :=
    hDom hk2 hmpos hmcards hVol442 hαlow hα1 hexpγ' hThr
  obtain ⟨a, haS, hinj, hpair⟩ :=
    config438_of_count hmpos hmcards hγpos hXS hWS hZ hDom438
  exact ⟨a, haS, hinj, hpair⟩

#print axioms tauE464_proved
#print axioms tauE464_unscaled_verbatim
#print axioms row_gain464
#print axioms samplerTransfer464_proved
#print axioms setup464_of_nonempty
#print axioms alpha_eq_one_case464
#print axioms row_steps464
#print axioms row_count464_exp
#print axioms volStep464_proved_parts
#print axioms floor_step_log_inv_le464
#print axioms gamma464_exp
#print axioms dom464
#print axioms iter464_of_terminal464
#print axioms config464_final
#print axioms tauE464hyp_proved
#print axioms tauE464hyp_smoothedDev464
#print axioms row_gain464b
#print axioms volStep464_of_cardRatio464_467
#print axioms terminal455_of_sibling464

end

end Erdos787Analytic.Sub470Final

/-! ## §8. Dichotomy464 (namespace `Sub464Dichotomy`) -/

namespace Erdos787Analytic.Sub470Dichotomy

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Coset Bohr piece at representative `c`: the `coordKer γ`-coset
through `c` intersected with `Bohr(univ.image γ, ρ/2)` (rank
unchanged, radius `ρ/2`). -/
noncomputable def cosetBohr464 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (c : G) : Finset G :=
  (Finset.univ.filter (fun x => x - c ∈ coordKer γ)) ∩
    bohrSet (Finset.univ.image γ) (ρ / 2)

/-- **CosetGain464:** `W` has a dens127 gain `1 + gain` (`gain > 0`)
on some `coordKer γ`-coset piece `cosetBohr464 γ ρ c` at centre
`c`, against background density `γd` (rank `+0`, radius `ρ/2`). -/
noncomputable def CosetGain464 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W : Finset G) (γd : ℝ) : Prop :=
  ∃ (c : G) (gain : ℝ), 0 < gain ∧
    γd * (1 + gain) ≤ dens127 W (cosetBohr464 γ ρ c) c

/-- **Extraction hypothesis needed for the coset branch**
(flagged, not in tree): inSum-large at level `epss/2` forces a
coset density gain.  No in-tree lemma proves this: Sub458 §5
(b) ⇏ (c),(d) on `ZMod 2`; Sub463 `not_sharp_transfer460` kills the
layer-cake `L¹`/`ghat` transfer to `rel_T`.  Exact statement needed:
a coset decomposition of `inSum448` as `Σ_c dens_W(c)·A_c` with
`|A_c| ≤ |span|·scale`, hence `max_c dens_W(c) ≥ epss/(2·|span|²·…)`
and gain `≥ epss·exp(5000H)/(2·3^{2|Γ|}·γd)`-form (report). -/
noncomputable def InSumLargeImpliesCoset464 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ epss γd : ℝ} (W X' T : Finset G) : Prop :=
  epss / 2 < ‖inSum448 γ W X' T‖ → CosetGain464 γ ρ W γd

/-- **Dichotomy464.**  Row data with scaled deviation
`hDevS : epss ≤ |scaledDisc455 B W X' T - 1|` (Sub463 verbatim):
either the out-of-span τE branch (`inSum` small ⇒ Sub463 `tauE460`
conclusion `min(epss²·αX·δB·α_B²/4, 1/16) ≤ τE²`, consumed with
`floor265` specs by `Sub464Final.row_gain464`) or the coset branch
(`CosetGain464`, rank `+0`/radius `ρ/2`), modulo exactly the named
extraction hypothesis `hExtract464` above. -/
theorem dichotomy464 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) {αX δB epss γd : ℝ}
    (hα : 0 < αX) (hδ : 0 < δB) (heps : 0 < epss)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevS : epss ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|)
    (hρ0 : 0 < ρ)
    (hExtract464 : InSumLargeImpliesCoset464 γ (ρ := ρ) (epss := epss)
      (γd := γd) W X' T) :
    (∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (epss ^ 2 * αX * δB *
        (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)) ^ 2 / 4) (1 / 16) ≤ τE ^ 2) ∨
    CosetGain464 γ ρ W γd := by
  by_cases hIn : ‖inSum448 γ W X' T‖ ≤ epss / 2
  · refine Or.inl ?_
    exact Sub463LayerCake.tauE460 hρ0 hW hX' hT hα hδ heps hX'dens
      hδdens hsout hDevS hIn
  · exact Or.inr (hExtract464 (not_le.mp hIn))

#print axioms dichotomy464

end Erdos787Analytic.Sub470Dichotomy

/-! ## §9. Dichotomy464b (namespace `Sub464Dichotomy2`): fluctuation Parseval -/

namespace Erdos787Analytic.Sub470Dichotomy

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Fluctuation Parseval identity** (verbatim constants): for
`g = rowMean460 B W X'` (Sub463:226-228, `g(x)=E_{y∈X'}F(x,y)`,
`F = 1_W(x+y)/γ_W`, `γ_W=|W|/|B|`) and `α_B = |B|/|G|`
(`E_G g = α_B` by Sub463 `sum_rowMean460` `:286-314`),
`Σ_{χ≠0} ‖ĝ(χ)‖² = |G|⁻¹ Σ_x (g(x)-α_B)²`, where
`ĝ(χ) = fourierCoeff (rowMeanFun460 B W X') χ
 = α_B·rel_W(χ)·conj(rel_{X'}(χ))` (Sub463 convolution identity
`fourierCoeff_rowMean460` `:348-353`).
Proof: `fourier_parseval` (FiniteFourier:179-181) for the centred
function `g-α_B`; its `χ=0` coefficient vanishes
(`ĝ(0)=α_B`), and for `χ≠0` it equals `ĝ(χ)`
(`fourierCoeff_sub460` + `fourierCoeff_one460`, Sub463:540-563). -/
theorem fluctuation_parseval464 {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) :
    (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
      ‖fourierCoeff (Sub463LayerCake.rowMeanFun460 B W X') χ‖ ^ 2) =
      ((Fintype.card G : ℝ))⁻¹ *
        ∑ x : G, (Sub463LayerCake.rowMean460 B W X' x -
          (B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  set αβ : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hαβdef
  set f : G → ℂ := Sub463LayerCake.rowMeanFun460 B W X' with hfdef
  set fc : G → ℂ := fun x => f x - ((αβ : ℝ) : ℂ) with hfcdef
  have hconst : ∀ χ : AddChar G ℂ,
      fourierCoeff (fun _ : G => ((αβ : ℝ) : ℂ)) χ =
        ((αβ : ℝ) : ℂ) * (if χ = 0 then 1 else 0) := by
    intro χ
    calc fourierCoeff (fun _ : G => ((αβ : ℝ) : ℂ)) χ
        = ((αβ : ℝ) : ℂ) * fourierCoeff (fun _ : G => (1 : ℂ)) χ := by
          unfold fourierCoeff
          rw [← Finset.mul_sum]
          simp only [one_mul]
          ring
      _ = ((αβ : ℝ) : ℂ) * (if χ = 0 then 1 else 0) := by
          rw [Sub463LayerCake.fourierCoeff_one460]
  have hfcχ : ∀ χ : AddChar G ℂ,
      fourierCoeff fc χ =
        fourierCoeff f χ - ((αβ : ℝ) : ℂ) * (if χ = 0 then 1 else 0) := by
    intro χ
    have h1 : fc = f - (fun _ : G => ((αβ : ℝ) : ℂ)) := by
      funext x
      simp [hfcdef, Pi.sub_apply]
    rw [h1, Sub463LayerCake.fourierCoeff_sub460, hconst χ]
  have hg0 : fourierCoeff f 0 = ((αβ : ℝ) : ℂ) := by
    have hsumC : (∑ x : G, f x) = ((B.card : ℝ) : ℂ) := by
      have h := Sub463LayerCake.sum_rowMean460 hB hW hX'
      have hcast : ((∑ x : G, Sub463LayerCake.rowMean460 B W X' x : ℝ) : ℂ) =
          ((B.card : ℝ) : ℂ) := by exact_mod_cast h
      rw [Complex.ofReal_sum] at hcast
      exact hcast
    unfold fourierCoeff
    simp only [AddChar.zero_apply, map_one, mul_one]
    rw [hsumC]
    rw [hαβdef]
    push_cast
    field_simp [hNpos.ne']
  have hfc0 : fourierCoeff fc 0 = 0 := by
    rw [hfcχ 0, if_pos rfl, hg0]
    simp
  have hfcne : ∀ χ : AddChar G ℂ, χ ≠ 0 → fourierCoeff fc χ = fourierCoeff f χ := by
    intro χ hχ
    rw [hfcχ χ, if_neg hχ]
    simp
  have hParseval := fourier_parseval fc
  have hsplit : (∑ χ : AddChar G ℂ, ‖fourierCoeff fc χ‖ ^ 2) =
      ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fourierCoeff f χ‖ ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun χ : AddChar G ℂ => ‖fourierCoeff fc χ‖ ^ 2) (Finset.mem_univ 0)
    rw [hfc0] at h
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at h
    rw [← h]
    refine Finset.sum_congr rfl fun χ hχmem => ?_
    have hχ : χ ≠ 0 := by
      simpa using Finset.mem_erase.mp hχmem
    rw [hfcne χ hχ]
  rw [hsplit] at hParseval
  rw [hParseval]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfx : fc x = (((Sub463LayerCake.rowMean460 B W X' x - αβ) : ℝ) : ℂ) := by
    rw [hfcdef]
    simp only [hfdef, Sub463LayerCake.rowMeanFun460]
    push_cast
    ring
  rw [hfx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Fluctuation lower bound from deviation:** with
`discNorm442 B W X' T = (1/|T|) Σ_{x∈T} g(x)` (Sub446Cor:334-337 vs
Sub463 rowMean460:226-228, same double sum), Jensen/Cauchy-Schwarz
on `T` and `Σ_{x∈G} ≥ Σ_{x∈T}` give
`|T|·Δ² ≤ Σ_x (g(x)-α_B)²` whenever
`Δ ≤ |discNorm442 B W X' T - α_B|`.  Combined with
`fluctuation_parseval464`: `Σ_{χ≠0}‖ĝχ‖² ≥ |T|Δ²/|G|`.
Splitting `Σ_{χ≠0}` into span/out-of-span and bounding each part by
`τ²·α_B²·Σ_{part}‖rel_{X'}χ‖² ≤ τ²·α_B²·(|G|/|X'|)`
(Parseval `sum_relCoeff_sq442`, Sub446Cor:289-292) gives
`max(τ_out², τ_in²) ≥ Δ²|T||X'|/(2|B|²)` (pigeonhole factor `1/2`);
`dichotomy464b` below uses the single-`χ` form
`exists_large_relCoeff_of_deviation442` (Sub446Cor:473-482, no
pigeonhole loss) instead. -/
theorem fluctuation_ge_deviation464 {B W X' T : Finset G}
    (hX' : X'.Nonempty) (hT : T.Nonempty) {Δ : ℝ} (hΔnn : 0 ≤ Δ)
    (hΔ : Δ ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|) :
    (T.card : ℝ) * Δ ^ 2 ≤
      ∑ x : G, (Sub463LayerCake.rowMean460 B W X' x -
        (B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 := by
  classical
  set αβ : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hαβdef
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hsumT : ∑ x ∈ T, Sub463LayerCake.rowMean460 B W X' x =
      (T.card : ℝ) * discNorm442 B W X' T := by
    calc ∑ x ∈ T, Sub463LayerCake.rowMean460 B W X' x
        = (∑ x ∈ T, ∑ y ∈ X',
            if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
            ((X'.card : ℝ)) := by
          rw [Finset.sum_div]
          rfl
      _ = (T.card : ℝ) * discNorm442 B W X' T := by
          unfold discNorm442
          field_simp [hTpos.ne', hX'pos.ne']
  have hmean : (∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ)) =
      (T.card : ℝ) * (discNorm442 B W X' T - αβ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hsumT]
    ring
  have hCS : (∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ)) ^ 2 ≤
      (T.card : ℝ) *
        ∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T
      (fun _ : G => (1 : ℝ))
      (fun x => Sub463LayerCake.rowMean460 B W X' x - αβ)
    simpa using h
  have hsub : ∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 ≤
      ∑ x : G, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun x _ _ => sq_nonneg _)
  have hTbl : (T.card : ℝ) * Δ ^ 2 ≤
      (T.card : ℝ) * (discNorm442 B W X' T - αβ) ^ 2 := by
    have hsq : Δ ^ 2 ≤ (discNorm442 B W X' T - αβ) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hΔnn]
      exact hΔ
    exact mul_le_mul_of_nonneg_left hsq hTpos.le
  refine le_trans hTbl ?_
  calc (T.card : ℝ) * (discNorm442 B W X' T - αβ) ^ 2
      = ((T.card : ℝ) * (discNorm442 B W X' T - αβ)) ^ 2 / (T.card : ℝ) := by
        field_simp [hTpos.ne']
    _ ≤ ∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 := by
        rw [hmean] at hCS
        rw [div_le_iff₀ hTpos]
        calc (((T.card : ℝ) * (discNorm442 B W X' T - αβ)) ^ 2)
            ≤ (T.card : ℝ) *
              ∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 := hCS
          _ = (∑ x ∈ T, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2) *
              (T.card : ℝ) := by ring
    _ ≤ ∑ x : G, (Sub463LayerCake.rowMean460 B W X' x - αβ) ^ 2 := hsub

/-- `0 ∈ spanChars268 γ` (trivial character). -/
theorem zero_mem_span464 {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    (0 : AddChar G ℂ) ∈ spanChars268 γ := by
  rw [mem_spanChars268]
  intro y _
  simp

/-- **Inactivity in span (obstruction to Sub334 adaptation):**
`χ ∈ spanChars268 γ` implies `¬ ∃ y ∈ coordKer γ, χ y ≠ 1`, so the
activity hypothesis `hχact` of Sub334 `iiiV270_proved_c0`
(`Sub334IiivFix:841`) — used essentially for
`disjoint_coset_span272` (`:145-158`, coset-disjointness) in
`span_add_coset_le_weighted272` (`:767-803`) — **fails** for every
in-span `χ`.  §F `coset_weighted_ge_dilate272` (`:546-559`) itself
needs no activity, but adding its coset mass to the span mass
double-counts when `χ ∈ span` (then `coset272 γ χ = spanChars268 γ`
as sets under `θ ↦ χ+θ`), so no `iiiV270`-type dilate gain at
`Bohr(insert χ Γ, ρ')` follows for in-span `χ`.  The correct
in-span gain is a `coordKer`-coset density gain (next def). -/
theorem not_active_of_mem_span464 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : χ ∈ spanChars268 γ) :
    ¬ ∃ y ∈ coordKer γ, χ y ≠ 1 := by
  rintro ⟨y, hy, hyχ⟩
  exact hyχ ((mem_spanChars268.mp hχ) y hy)

/-- **Coset gain at explicit level (in-span branch conclusion):**
`W` has dens127 ≥ `γd·(1+gain0)` on some `coordKer γ`-coset piece
`cosetBohr464 γ ρ c` (rank `+0`, radius `ρ/2`; §8 defs), at the
explicit gain `gain0 = min(Δ²·αX·δB, 1/16)/2`. -/
noncomputable def CosetGain464b {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (W : Finset G) (γd gain0 : ℝ) : Prop :=
  ∃ c : G, γd * (1 + gain0) ≤
    dens127 W (Erdos787Analytic.Sub470Dichotomy.cosetBohr464 γ ρ c) c

/-- **In-span extraction hypothesis (exact remaining input):**
an in-span `χ≠0` with `τin ≤ ‖rel_W χ‖`, `0<τin≤1/4` forces the
coset gain at explicit level.  **Not in tree:** the needed statement
is a `coordKer γ`-coset (quotient `G ⧸ coordKer γ`) Parseval
lower bound `max_c dens_W(c)² ≥ average_c dens_W(c)²` transported
along `Σ_{χ∈spanΓ}‖rel_Wχ‖² = chiSq γ W + 1`
(`spanSum_eq_chiSq_add_one268`, Sub314Iiiv:80-82) plus a
`condMeanSq`-type comparison (`norm_fourierCoeff_sq_le_condMeanSq264`,
Sub296SandersRel:356) in the *lower-bound* direction — in tree only
the upper-bound (Jensen) direction is available.  A pure dilate
gain `dens_{B(Γ,ρ')}(W) ≥ (1+c·τin²)·dens_B(W)` is false in general
(level-set counterexample: `W = {χ = ζ}∩B`, `χ∈spanΓ`,
`‖rel_Wχ‖=1` but density constant across dilates; see report). -/
noncomputable def InSpanCoset464 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (W : Finset G) (γd gain0 : ℝ) : Prop :=
  ∀ {χ : AddChar G ℂ}, χ ∈ spanChars268 γ → χ ≠ 0 →
    ∀ {τin : ℝ}, 0 < τin → τin ≤ 1 / 4 → τin ≤ ‖relCoeff264 W χ‖ →
    min (gain0 * 2) (1 / 16) ≤ τin ^ 2 → CosetGain464b γ (ρ := ρ) W γd gain0

/-- **Dichotomy464b (fluctuation form).**  Row data at
`B = Bohr(univ.image γ, ρ)` with unscaled deviation
`hDev : Δ ≤ |discNorm442 B W X' T - |B|/|G||`
(discNorm442 normalisation, Sub446Cor:334-337; trim carrier gives
`Δ = ε - α_B`-scale deviation, see report), densities
`αX ≤ |X'|/|B|`, `δB ≤ |T|/|B|`: either

* **(out-of-span Row branch)** an active `χ∉spanΓ` and `τE` with
  `min(Δ²·αX·δB, 1/16) ≤ τE²` feeding the Sub334/`inTree_gain438`
  Row successor at `Bohr(insert χ Γ, ρ')`, gain
  `1 + min(Δ²·αX·δB, 1/16)/2`, rank `+1`; or
* **(in-span coset branch)** `CosetGain464b` at gain
  `min(Δ²·αX·δB, 1/16)/2` on a `coordKer`-coset piece, rank `+0`,

modulo exactly `hInSpan : InSpanCoset464`.

Proof of the split: `exists_large_relCoeff_of_deviation442`
(Sub446Cor:473-482; the single-`χ` form of
`fluctuation_parseval464` + `fluctuation_ge_deviation464` above via
`ĝχ = α_B·rel_Wχ·conj(rel_{X'}χ)`): some `χ≠0` with
`Δ²·(|T||X'|) ≤ |B|²·‖rel_Wχ‖²`, hence
`‖rel_Wχ‖² ≥ Δ²·αX·δB` by the density hypotheses, and
`τ := min ‖rel_Wχ‖ (1/4)` satisfies `min(Δ²αXδB,1/16) ≤ τ²`.
`χ∉span` gives activity (contrapositive of `mem_spanChars268`);
`χ∈span` is the coset branch (`not_active_of_mem_span464` blocks
the Sub334 route). -/
theorem dichotomy464b {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {αX δB Δ γd : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hΔpos : 0 < Δ)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : Δ ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (hInSpan : InSpanCoset464 γ (ρ := ρ) W γd
      (min (Δ ^ 2 * αX * δB) (1 / 16) / 2)) :
    (∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (Δ ^ 2 * αX * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (Δ ^ 2 * αX * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x') ∨
    CosetGain464b γ (ρ := ρ) W γd (min (Δ ^ 2 * αX * δB) (1 / 16) / 2) := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hsne : (Finset.univ.erase (0 : AddChar G ℂ)).Nonempty := by
    obtain ⟨χ, hχ⟩ := hsout
    rw [Finset.mem_filter] at hχ
    refine ⟨χ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ χ⟩⟩
    intro hχ0
    rw [hχ0] at hχ
    exact hχ.2 (zero_mem_span464 γ)
  obtain ⟨χ, hχne, hlarge⟩ :=
    exists_large_relCoeff_of_deviation442 (Γ := Finset.univ.image γ) hρ0
      hW hX' hT hsne hΔpos.le hDev
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hαB : αX * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (αX * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδ.le hBpos.le) hX'pos.le
  have hrel : Δ ^ 2 * αX * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hΔ2nn : (0 : ℝ) ≤ Δ ^ 2 := sq_nonneg _
    have hprodΔ : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) := by
      calc (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2
          = Δ ^ 2 * ((αX * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by ring
        _ ≤ Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod hΔ2nn
    have hle : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodΔ ?_
      calc Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ))
          = Δ ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
        _ ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hlarge
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  set τE : ℝ := min ‖relCoeff264 W χ‖ (1 / 4) with hτdef
  have hrelpos : 0 < ‖relCoeff264 W χ‖ := by
    have hpos : (0 : ℝ) < Δ ^ 2 * αX * δB :=
      mul_pos (mul_pos (pow_pos hΔpos 2) hα) hδ
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hrel
    simp at hrel
    linarith
  have hτpos : 0 < τE := lt_min hrelpos (by norm_num)
  have hτbound : min (Δ ^ 2 * αX * δB) (1 / 16) ≤ τE ^ 2 := by
    rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with hle | hle
    · have hτeq : τE = ‖relCoeff264 W χ‖ := min_eq_left hle
      rw [hτeq]
      exact le_trans (min_le_left _ _) hrel
    · have hτeq : τE = 1 / 4 := min_eq_right hle
      rw [hτeq]
      calc min (Δ ^ 2 * αX * δB) (1 / 16 : ℝ) ≤ 1 / 16 := min_le_right _ _
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
  by_cases hχspan : χ ∈ spanChars268 γ
  · refine Or.inr (hInSpan hχspan hχne hτpos (min_le_right _ _) (min_le_left _ _) ?_)
    have h2 : min (Δ ^ 2 * αX * δB) (1 / 16) / 2 * 2 =
        min (Δ ^ 2 * αX * δB) (1 / 16) := by ring
    rw [h2]
    exact le_trans (min_le_left _ _) hτbound
  · refine Or.inl ?_
    have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      exact hχspan (mem_spanChars268.mpr hcon)
    obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
      inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
        hact hτpos (min_le_right _ _) (min_le_left _ _)
    refine ⟨χ, τE, ρ', x', hχspan, hact, hτpos, min_le_right _ _,
      min_le_left _ _, hτbound, hρ'pos, hρ'le, hρ'ge, hρ'le2, hreg',
      hrank, ?_⟩
    have hfac : (1 : ℝ) + min (Δ ^ 2 * αX * δB) (1 / 16) / 2 ≤
        1 + τE ^ 2 / 2 := by linarith [hτbound]
    exact le_trans (mul_le_mul_of_nonneg_left hfac
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

#print axioms fluctuation_parseval464
#print axioms fluctuation_ge_deviation464
#print axioms dichotomy464b

end Erdos787Analytic.Sub470Dichotomy
