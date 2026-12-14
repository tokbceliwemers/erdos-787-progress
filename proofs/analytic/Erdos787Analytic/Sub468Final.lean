import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub465LayerCake
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub461Iter
import Erdos787Analytic.Sub467Terminal

/-!
# Sub464Final2 — `config464_final2` modulo TauE464hyp / VolStep464 / Terminal464

Scratch only: `C:\Temp\opencode\sub464_final2.lean`.
Namespace `Erdos787Analytic.Sub468Final`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_final2.lean`. No `lake build`,
no edits under `proofs/`.

## Verbatim forms read in tree

* Sub462 `TauE460` (`Sub462Final.lean:187-211`), `c460 = 1/1024`
  (`:157-160`): `min (1/16) (c460·εdev²·((|X'|/|B|)·((|G|/|B|)/(|W|/|B|)))) ≤ τE²`
  from unscaled deviation `εdev ≤ |discNorm442 B W X' T - |B|/|G||`,
  `B = Bohr(univ.image γ, ρ)`.
* Sub462 `VolStep460` (`:347-358`): at a literal `floor265` step
  (`ρ' ∈ [floor265 Γ ρ τ X, 2·floor265 Γ ρ τ X]`), shrink
  `|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/10`.
* Sub462 `Terminal460` (`:858-869`): `Terminal455` fields verbatim
  (`X'⊆S`, `W` doubled from `S`, `γ_j ≥ exp(-C442g·H442 k)`, `m≤|X' i|`,
  `Z438 ≥ 2^{-k}`, floor `Nα·exp(-Cinit452·H²) ≤ m`) **plus** the
  `vol460` floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m`.
* Sub462 `config460_final` (`:900-902`): hypotheses are exactly
  `(hTauE : TauE460) (hVolStep : VolStep460) (hTerm : Terminal460)`.
  `SamplerTransfer460` is **not** a hypothesis: it is discharged
  in-file by `samplerTransfer460_proved` (`:315-338`), the *centred*
  form `Sampler438c448` at `rankBd452` from the Sub452 setup
  (`0<ρj≤2`, regular, `0<|Γj|`, `0<δs≤1`, `W,T` nonempty), not the
  centre-0 `SamplerTransfer452` of Sub454 (false in general,
  Sub462 header `:43-53`).
* Sub462 `row_count460` (`:566-603`): Row steps
  `n ≤ Csteps460·k⁴·H442 k` at `ε = eps452 k = 1/(9216k²)` from the
  TauE460 gain under density comparability `γdseq ≤ 2·αseq`.
  `vol460`/`vol460_fit452` (`:697-834`, the `vol452` cost model in
  literal-floor form) and `dom460` (`:839-851`, Sub447 `dom442`
  wrapper) are replayed/cited in §4.
* Sub465 `NuHat464` (`Sub465LayerCake.lean:196-200`):
  `R.Nonempty ∧ 0 ≤ eps_s ∧ 0 ≤ θ ∧ (∀χ∈Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧
  (∀χ∉Spec, ‖relCoeff264 W χ‖ ≤ θ)`.
* Sub465 `InSum464` (`:205-207`) := Sub463 `InSum460` verbatim
  (`Sub463LayerCake.lean:696-700`):
  `‖inSum448 γ W X' T‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`.
* Sub465 `SmoothedDeviation464` (`:225-227`):
  `εs ≤ |discSmooth452 B W X' T R - |B|/|G||`.
* Sub465 `tauE464_of_dev464_InSum460_NuHat464` (`:689-720`): original
  deviation `ε0`, `NuHat464`, `InSum464` at level `s`, level choice
  `(2·2^{-s})·M ≤ (|G|/|B|)(ε0/8)` and defect choice
  `(eps_s+2θ)·M ≤ (|G|/|B|)(ε0/8)` (`M = |G|/√(|T||X'|`) give
  `χ ∉ spanΓ`, active, `0<τE≤1/4`, `τE ≤ ‖rel_W χ‖` and
  `min (((ε0/2)²·αX·δB)/4) (1/16) ≤ τE²`.  Sub465 header (`:124-125`):
  "`TauE460` (Sub462) is **not** proved here".
* Sub467 `CardRatio464` (`Sub467Terminal.lean:156-160`) and
  `volStep464_of_cardRatio464` (`:256-269`): conclusion
  `Sub462Final.VolStep460` verbatim, modulo `CardRatio464`.
  `card_insert_le_div_ten464_of_pointwise` (`:229-247`) is the
  pointwise (non-vacuous) form consumed at a step.
* Sub467 `hDev464` (`:449-454`, scaled-deviation sufficient-condition
  form of Sub463 `scaledDev460_of_trim460`) is **discharged**
  (`hDev464_proved`, `:458-461`); `OutSpanDev464` (`:466-468`) is
  `OutSpanDev458 ∧ hDev464`, hence iff `OutSpanDev458`
  (`:471-480`): parts (c)(d) of `SamplerDefect455` verbatim, `∀s`
  (Sub460Terminal.lean:275-291).
* Sub467 `terminal464` (`:636-651`): conclusion `Terminal455`
  verbatim, modulo `(hCD : ∀N [NeZero N], OutSpanDev464 (ZMod N))`,
  `(hInit : Init452)`, `(hCard : ∀N [NeZero N], CardRatio464 (ZMod N))`,
  `(hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec464 S α)`, where
  `StepSpec464 := StepSpec458` verbatim (`:496-497`).
* Sub460 `terminal455_production458` (`Sub460Terminal.lean:1605-1611`):
  `Terminal455` modulo `OutSpanDev458`, `Init452`, `VolStep458`,
  `StepSpec458`.  `OutSpanDev458` (`:289-291`), `VolStep458`
  (`:232-243`), `StepSpec458` (`:931-934`) as in Sub467 header.
* Sub461 `iter460_construction` (`Sub461Iter.lean:1053-1058`): five
  hypotheses (`OutSpanDev460`, `SamplerTransfer460`, `RowGain460`,
  `VolStep460`, `Terminal460`) ⇒ `Iter452`, proof
  `iter452_construction455 hTerm`.  Note name clash: Sub461
  `SamplerTransfer460` (`:187-188`) is the **centre-0**
  `SamplerTransfer452` alias, *not* Sub462's discharged centred
  `SamplerTransfer460` (different namespace, different def).

## Modulo list of `config464_final2` (exact)

* **H1 `TauE464hypAll`** (§1): Sub465
  `tauE464_of_dev464_InSum460_NuHat464` hypothesis list verbatim
  (`NuHat464` + `InSum464`/`InSum460` + original deviation `ε0` +
  level/defect choices), conclusion
  `min (((ε0/2)²·αX·δB)/4) (1/16) ≤ τE²`.  **Discharged in-file**
  (`tauE464hyp_proved` / `tauE464hypAll_proved`, direct application
  of the Sub465 theorem); kept as a named hypothesis following the
  Sub464Final pattern.  It does **not** imply Sub462 `TauE460` in
  general: with `ε0 = εdev`, `αX = |X'|/|B|`, `δB = |T|/|B|`,
  `α_W = |W|/|G|`, the Sub465 RHS is `ε²αXδB/16` and the TauE460
  RHS is `c460·ε²αX/α_W`; ratio proved/needed
  `= δB·α_W/(16·c460)`, so the implication holds iff
  `δB·α_W ≥ 16·c460 = 1/64` (formalised as
  `tauE460_of_tauE464hyp_ratio`, §1).  That ratio condition is not
  supplied by the Sub465 hypotheses (at produced scales
  `δB ≈ k^{-3}·10^{-4}` at trim scale and `α_W ≤ 1`, so
  `δB·α_W ≪ 1/64` for large `k`): the `α_X'/α_W`-form TauE460 gain
  (`≈ k^{-4}`, polynomial Row steps via `row_count460`) is strictly
  stronger than the Sub465 gain (`≈ ε²αXδB`, exponential-in-`H`
  Row steps once `αX ≥ exp(-5000H)` is the only density floor).
  See report `sub464_final2.md` for the ledger computation.
* **H2 `VolStep464`** (§2): `∀N [NeZero N], Sub462Final.VolStep460
  (ZMod N)` — i.e. Sub467 `volStep464_of_cardRatio464`'s conclusion
  verbatim (`VolStep460` Sub462 def).  Bridge:
  `volStep464_of_cardRatio464_all` (modulo `CardRatio464` `∀N`,
  Sub467:156-160, **false** in universal form by
  `Sub467Terminal.not_cardRatio464_universal`, ZMod 2; the
  pointwise form `card_insert_le_div_ten464_of_pointwise` is the
  non-vacuous step form).
* **H3 `Terminal464`** (§3): `Terminal455` fields verbatim **plus**
  the `vol464` floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m` (identical body
  to Sub462 `Terminal460`).  Production route: Sub467 `terminal464`
  gives `Terminal455` modulo `OutSpanDev464` (= `OutSpanDev458`,
  `hDev464` discharged) + `Init452` + `CardRatio464` +
  `StepSpec464`; the `Cinit452·H²` floor implies the `vol464`
  floor for `k ≥ 1` (`volFloor464_of_volFloor455`, §3; fails at
  `k = 0` since `k^12 = 0` there — `config464_final2` only needs
  `k ≥ k0 = 2`).

`SamplerTransfer460`: **discharged** — not a hypothesis of
`config460_final` (Sub462:900-902 has exactly the three hypotheses
TauE460/VolStep460/Terminal460); the discharged form is the
centred `samplerTransfer460_proved` (Sub462:315), not Sub461's
centre-0 alias.  Cf. `config460_final_three_hyps` (§5).

## Proof route of `config464_final2`

Exactly parallel to Sub462 `config460_final` / Sub464Final
`config464_final`: `Terminal464` datum at `α = |S|/N` (with the
`Vol442 Cvol452` floor) ⇒ `dom460` (Sub462, Sub447 `dom442` at
threshold `C464`, the same constant Sub462 produces as `C460`)
⇒ `Dom438` ⇒ Sub440 `config438_of_count` ⇒ `Config`.
`hTauE`/`hVolStep` are the step-level genuine-run inputs consumed
by `tauE464hyp`/`row_count464_of_tauE460` and
`volStep464_of_cardRatio464_all`/`vol460_fit452464` (§1, §2, §4);
as in Sub462, the packaged `Terminal464` is the genuine-run
output.  **Flag (load-bearing):** closing the genuine run from
H1 alone would need the stronger TauE460 `α_X'/α_W` gain; with
only the Sub465 gain the volume ledger (`U·W ≤ C·k¹²H⁵`,
`vol460_fit452`) does not close at `k¹³H⁹` — see report.

Conclusion: `∃ C464 > 0, ∃ k0, ∀ k ≥ k0, Config C464 k` with
`k0 = 2` and `C464` the `dom460`-at-`Cvol452` constant (Sub462's
`C460`, internally `Cvol452 + C442g + 10000`-scale via `dom442`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub457Iter

namespace Erdos787Analytic.Sub468Final

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. H1 `TauE464hyp`: Sub465 assembly hypotheses verbatim -/

/-- **H1 `TauE464hyp`.**  Sub465
`tauE464_of_dev464_InSum460_NuHat464` (`Sub465LayerCake.lean:689-720`)
hypothesis list verbatim — `NuHat464 R W Spec eps_s θ`
(`:196-200`), `InSum464 γ W X' T s` (`:205-207` := Sub463
`InSum460`), original unscaled deviation `ε0`, level choice and
defect choice at `(|G|/|B|)(ε0/8)` — conclusion verbatim:
`min (((ε0/2)²·αX·δB)/4) (1/16) ≤ τE²`. -/
def TauE464hyp : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ},
    0 < ρ →
    ∀ {W X' T R : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    ∀ {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 αX δB : ℝ},
    Erdos787Analytic.Sub465LayerCake.NuHat464 R W Spec eps_s θ →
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
    ∀ (s : ℕ),
    Erdos787Analytic.Sub465LayerCake.InSum464 γ W X' T s →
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
`tauE464_of_dev464_InSum460_NuHat464`. -/
theorem tauE464hyp_proved : TauE464hyp (G := G) := by
  intro r γ ρ hρ0 W X' T R hW hX' hT Spec eps_s θ ε0 αX δB hNu hα hδ
    hε0 hX'dens hδdens hsout hDev0 s hInSum hlevel hdefchoice
  exact Erdos787Analytic.Sub465LayerCake.tauE464_of_dev464_InSum460_NuHat464
    hρ0 hW hX' hT hNu hα hδ hε0 hX'dens hδdens hsout hDev0 s hInSum
    hlevel hdefchoice

/-- **H1, all groups** (the form consumed in `config464_final2`,
whose `Config` conclusion ranges over `ZMod N` for all `N`). -/
def TauE464hypAll : Prop :=
  ∀ (G' : Type*) [AddCommGroup G'] [Fintype G'] [DecidableEq G'],
    TauE464hyp (G := G')

theorem tauE464hypAll_proved : TauE464hypAll :=
  fun G' _ _ _ => tauE464hyp_proved (G := G')

/-- Smoothed deviation at `ε0/2`, verbatim conclusion of Sub465
`smoothedDev464_of_dev464_NuHat464` (`:349-361`), i.e.
`SmoothedDeviation464 B W X' T R (ε0/2)` (`:225-227`).  Trim is
not used: the input is the original unscaled deviation. -/
theorem smoothedDeviation464_of_dev464 {B W X' T R : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hNu : Erdos787Analytic.Sub465LayerCake.NuHat464 R W Spec eps_s θ)
    (hε0 : 0 < ε0)
    (hDev0 : ε0 ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|)
    (hchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 2)) :
    Erdos787Analytic.Sub465LayerCake.SmoothedDeviation464 B W X' T R (ε0 / 2) :=
  Erdos787Analytic.Sub465LayerCake.smoothedDev464_of_dev464_NuHat464
    hB hW hX' hT hNu hε0 hDev0 hchoice

/-- **TauE460 from TauE464hyp, conditional on the ratio.**
TauE460 conclusion verbatim (Sub462:201-211, `c460` qualified)
plus `χ ∉ spanΓ`, under the Sub465 package at
`ε0 = εdev`, `αX = |X'|/|B|`, `δB = |T|/|B|` **and** the ratio
condition `16·c460 ≤ δB·α_W` (`α_W = |W|/|G|`): proved/needed
RHS ratio is exactly `δB·α_W/(16·c460)` (identity in the proof).
Without the ratio condition the implication is not available
(Sub465 header:124-125). -/
theorem tauE460_of_tauE464hyp_ratio (hTauE : TauE464hyp (G := G))
    {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hε : 0 < εdev)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    {R : Finset G} {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (hNu : Erdos787Analytic.Sub465LayerCake.NuHat464 R W Spec eps_s θ)
    (s : ℕ)
    (hInSum : Erdos787Analytic.Sub465LayerCake.InSum464 γ W X' T s)
    (hlevel : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εdev / 8))
    (hdefchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εdev / 8))
    (hratio : 16 * Erdos787Analytic.Sub462Final.c460 ≤
      (((T.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        ((W.card : ℝ) / (Fintype.card G : ℝ)))) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (Erdos787Analytic.Sub462Final.c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2 ∧
      χ ∉ spanChars268 γ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  have hXpos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hα : (0 : ℝ) < (X'.card : ℝ) / (B.card : ℝ) := div_pos hXpos hBpos
  have hδ : (0 : ℝ) < (T.card : ℝ) / (B.card : ℝ) := div_pos hTpos hBpos
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    hTauE γ hρ0 hW hX' hT hNu hα hδ hε le_rfl le_rfl hsout hDev s
      hInSum hlevel hdefchoice
  -- Ratio identity: TauE460 RHS = (Sub465 RHS) · (16·c460)/(δB·α_W).
  have hδWpos : (0 : ℝ) < (((T.card : ℝ) / (B.card : ℝ)) *
      ((W.card : ℝ) / (Fintype.card G : ℝ))) :=
    mul_pos hδ (div_pos hWpos hGpos)
  have hfac : 16 * Erdos787Analytic.Sub462Final.c460 /
        (((T.card : ℝ) / (B.card : ℝ)) * ((W.card : ℝ) / (Fintype.card G : ℝ))) ≤ 1 := by
    rw [div_le_one hδWpos]
    exact hratio
  have hident : Erdos787Analytic.Sub462Final.c460 * εdev ^ 2 *
        (((X'.card : ℝ) / (B.card : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) /
            ((W.card : ℝ) / (B.card : ℝ)))) =
      ((((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ))) / 4)) *
        (16 * Erdos787Analytic.Sub462Final.c460 /
          (((T.card : ℝ) / (B.card : ℝ)) *
            ((W.card : ℝ) / (Fintype.card G : ℝ)))) := by
    field_simp [hBpos.ne', hGpos.ne', hWpos.ne', hTpos.ne']
    ring
  have hSnn : (0 : ℝ) ≤ (((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
      ((T.card : ℝ) / (B.card : ℝ))) / 4) := by positivity
  have hTS : Erdos787Analytic.Sub462Final.c460 * εdev ^ 2 *
        (((X'.card : ℝ) / (B.card : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) /
            ((W.card : ℝ) / (B.card : ℝ)))) ≤
      (((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ))) / 4) := by
    rw [hident]
    calc ((((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
          ((T.card : ℝ) / (B.card : ℝ))) / 4)) *
          (16 * Erdos787Analytic.Sub462Final.c460 /
            (((T.card : ℝ) / (B.card : ℝ)) *
              ((W.card : ℝ) / (Fintype.card G : ℝ))))
        ≤ ((((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
          ((T.card : ℝ) / (B.card : ℝ))) / 4)) * 1 :=
          mul_le_mul_of_nonneg_left hfac hSnn
      _ = (((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
          ((T.card : ℝ) / (B.card : ℝ))) / 4) := mul_one _
  have hminle : min (1 / 16 : ℝ)
        (Erdos787Analytic.Sub462Final.c460 * εdev ^ 2 *
          (((X'.card : ℝ) / (B.card : ℝ)) *
            (((Fintype.card G : ℝ) / (B.card : ℝ)) /
              ((W.card : ℝ) / (B.card : ℝ))))) ≤
      min ((((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ))) / 4)) (1 / 16) := by
    rw [min_comm ((((εdev / 2) ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
      ((T.card : ℝ) / (B.card : ℝ))) / 4)) (1 / 16 : ℝ)]
    exact min_le_min le_rfl hTS
  exact ⟨χ, τE, hact, hτpos, hτ14, hτle, le_trans hminle hbound, hχout⟩

/-! ## §2. H2 `VolStep464`: Sub467 conclusion verbatim -/

/-- **H2 `VolStep464`.**  Sub467 `volStep464_of_cardRatio464`
conclusion verbatim (`Sub467Terminal.lean:256-258`):
`Sub462Final.VolStep460` (`Sub462Final.lean:347-358`),
`∀N [NeZero N]` at `ZMod N`. -/
def VolStep464 : Prop :=
  ∀ (N : ℕ) [NeZero N], Erdos787Analytic.Sub462Final.VolStep460 (G := ZMod N)

/-- H2 from `CardRatio464` `∀N` (Sub467:156-160) via
`volStep464_of_cardRatio464` (Sub467:256-269).  Flag:
`CardRatio464` is false universally (`not_cardRatio464_universal`,
Sub467:334-341, `ZMod 2`); the pointwise step form is
`card_insert_le_div_ten464_of_pointwise` (Sub467:229-247). -/
theorem volStep464_of_cardRatio464_all
    (hCard : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub467Terminal.CardRatio464 (G := ZMod N)) :
    VolStep464 :=
  fun N _ => Erdos787Analytic.Sub467Terminal.volStep464_of_cardRatio464 (hCard N)

/-- Per-`G` form: `VolStep460` (Sub462) from `CardRatio464 (G)`
(Sub467), at the produced scales the pointwise ratio
`card_insert_le_div_ten464_of_pointwise` (Sub467:229-247) with
floor ratio `3ρ'/ρ ≤ 1/10` (`three_mul_div_le_of_floor464`,
Sub467:183-224) is the consumed form. -/
theorem volStep460_of_cardRatio464
    (hCard : Erdos787Analytic.Sub467Terminal.CardRatio464 (G := G)) :
    Erdos787Analytic.Sub462Final.VolStep460 (G := G) :=
  Erdos787Analytic.Sub467Terminal.volStep464_of_cardRatio464 hCard

/-- `VolStep458` (Sub460:232-243, identical body) from
`VolStep464` at `ZMod N`, feeding `terminal455_production458`. -/
theorem volStep458_of_volStep464 {N : ℕ} [NeZero N] (h : VolStep464) :
    Erdos787Analytic.Sub460Terminal.VolStep458 (G := ZMod N) :=
  Erdos787Analytic.Sub467Terminal.volStep458_of_volStep460464 (h N)

/-! ## §3. H3 `Terminal464` + production route + floor weakening -/

/-- **H3 `Terminal464`.**  Sub457 `Terminal455` fields verbatim
plus the `vol464` floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m`
(identical body to Sub462 `Terminal460`, `Sub462Final.lean:858-869`). -/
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

/-- `Terminal464 ⇒ Terminal460` (Sub462): identical bodies. -/
theorem terminal460_of_terminal464 (hTerm : Terminal464) :
    Erdos787Analytic.Sub462Final.Terminal460 := hTerm

/-- `Terminal464 ⇒ Terminal455` (drop the `vol464` floor). -/
theorem terminal455_of_terminal464 (hTerm : Terminal464) : Terminal455 :=
  Erdos787Analytic.Sub462Final.terminal455_of_terminal460
    (terminal460_of_terminal464 hTerm)

/-- **Production route (Sub467 `terminal464` verbatim):**
`Terminal455` modulo exactly `OutSpanDev464` (`∀N`), `Init452`,
`CardRatio464` (`∀N`), `StepSpec464` (`∀{k N} S {α}`).
`OutSpanDev464` iff `OutSpanDev458` (`hDev464` discharged,
Sub467:458-480); `StepSpec464 := StepSpec458` (Sub467:496-497);
`Init452` is Sub454Final:221 (universal form false,
Sub462 header:75-79). -/
theorem terminal455_of_terminal464_hyps
    (hCD : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub467Terminal.OutSpanDev464 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub467Terminal.CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      Erdos787Analytic.Sub467Terminal.StepSpec464 (k := k) (N := N) S α) :
    Terminal455 :=
  Erdos787Analytic.Sub467Terminal.terminal464 hCD hInit hCard hStep

/-- `OutSpanDev464 ↔ OutSpanDev458` (Sub467:466-480 verbatim
replay): `hDev464_proved` (Sub467:458) carries no content;
parts (c)(d) `∀s` remain (Sub460:289-291). -/
theorem outSpanDev458_of_outSpanDev464
    (h : Erdos787Analytic.Sub467Terminal.OutSpanDev464 (G := G)) :
    Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G) :=
  Erdos787Analytic.Sub467Terminal.outSpanDev458_of_outSpanDev464 h

theorem outSpanDev464_of_outSpanDev458
    (hCD : Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G)) :
    Erdos787Analytic.Sub467Terminal.OutSpanDev464 (G := G) :=
  Erdos787Analytic.Sub467Terminal.outSpanDev464_of_outSpanDev458 hCD

/-- **Floor weakening, `k ≥ 1`:** the `Terminal455` floor
`Nα·exp(-Cinit452·H²) ≤ m` implies the `vol464` floor
`Nα·exp(-Cvol452·k¹²H⁵) ≤ m`
(`Cinit452 ≤ Cvol452`, `1 ≤ k^12`, `H² ≤ H^5` from
`H442_ge_one`).  Fails at `k = 0` (`k^12 = 0`); `config464_final2`
uses `k ≥ 2` only. -/
theorem volFloor464_of_volFloor455 {k N : ℕ} {α : ℝ} {m : ℕ} (hk : 1 ≤ k)
    (hαnn : 0 ≤ α)
    (h : (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ)) :
    (N : ℝ) * α *
      Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤ (m : ℝ) := by
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hCtot1 : (1 : ℝ) ≤ Ctot452 := by
    unfold Ctot452 Crank452; norm_num
  have hCLnn : (0 : ℝ) ≤ CL452 := by
    unfold CL452
    have hlog : (0 : ℝ) ≤ Real.log (100 * Ctot452) :=
      Real.log_nonneg (by linarith)
    linarith
  have hCvolnn : (0 : ℝ) ≤ Cvol452 := by
    unfold Cvol452
    have h1 : (0 : ℝ) ≤ Ctot452 * CL452 * 64 :=
      mul_nonneg (mul_nonneg (by linarith) hCLnn) (by norm_num)
    linarith
  have hCinit_le : Cinit452 ≤ Cvol452 := by
    unfold Cinit452 Cvol452
    have h1 : (0 : ℝ) ≤ Ctot452 * CL452 * 64 :=
      mul_nonneg (mul_nonneg (by linarith) hCLnn) (by norm_num)
    linarith
  have hH2le : (H442 k) ^ 2 ≤ (k : ℝ) ^ 12 * (H442 k) ^ 5 := by
    calc (H442 k) ^ 2 ≤ (H442 k) ^ 5 :=
          pow_le_pow_right₀ hH1 (by norm_num)
      _ ≤ (k : ℝ) ^ 12 * (H442 k) ^ 5 :=
          le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1R)
  have hexp_arg : Cinit452 * (H442 k) ^ 2 ≤
      Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5 := by
    calc Cinit452 * (H442 k) ^ 2 ≤ Cvol452 * (H442 k) ^ 2 :=
          mul_le_mul_of_nonneg_right hCinit_le (pow_nonneg hHnn 2)
      _ ≤ Cvol452 * ((k : ℝ) ^ 12 * (H442 k) ^ 5) :=
          mul_le_mul_of_nonneg_left hH2le hCvolnn
      _ = Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5 := by ring
  have hNαnn : (0 : ℝ) ≤ (N : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hαnn
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [hexp_arg])) hNαnn

/-- **Iter460 (Sub461 five-hyp form, verbatim replay):**
`OutSpanDev460`, `SamplerTransfer460` (Sub461 centre-0 alias —
*not* discharged; cf. Sub462 centred discharge),
`RowGain460`, `VolStep460`, `Terminal460` (Sub461 bare
`Terminal455` alias) ⇒ `Iter452`
(`Sub461Iter.lean:1053-1058`). -/
theorem iter452_of_iter460_hyps
    (hOutSpan : Erdos787Analytic.Sub461Iter.OutSpanDev460 (G := G))
    (hSampler : Erdos787Analytic.Sub461Iter.SamplerTransfer460 (G := G))
    (hRowGain : Erdos787Analytic.Sub461Iter.RowGain460 (G := G))
    (hVolStep : Erdos787Analytic.Sub461Iter.VolStep460 (G := G))
    (hTerm : Erdos787Analytic.Sub461Iter.Terminal460) :
    Iter452 :=
  Erdos787Analytic.Sub461Iter.iter460_construction hOutSpan hSampler
    hRowGain hVolStep hTerm

/-- **Iter464:** `Terminal464 ⇒ Iter452` (Sub462
`iter460_of_terminal460` at the `Terminal460` body). -/
theorem iter452_of_terminal464 (hTerm : Terminal464) : Iter452 :=
  Erdos787Analytic.Sub462Final.iter460_of_terminal460
    (terminal460_of_terminal464 hTerm)

/-! ## §4. Row count (TauE460 gain) + `vol460_fit452`/`dom460` replay -/

/-- **Row count (TauE460 form).**  Sub462 `row_count460`
verbatim replay (`Sub462Final.lean:566-575`): from the TauE460
gain `1 + min(1/16, c460·ε²·(α/V)/γd)/2` with comparability
`γdseq ≤ 2·αseq`, `αseq 0 ≥ exp(-4000H)`, steps
`n ≤ Csteps460·k⁴·H` at `ε = eps452 k`.  (With only the §1
Sub465 gain the uniform factor is `min(ε²αXδB/16,1/16)` —
exponential-in-`H` count; see header flag.) -/
theorem row_count464_of_tauE460 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq γdseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (hVpos : ∀ m, 0 < Vseq m) (hVle1 : ∀ m, Vseq m ≤ 1)
    (hγdpos : ∀ m, 0 < γdseq m) (hγcomp : ∀ m, γdseq m ≤ 2 * αseq m)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min (1 / 16) (Erdos787Analytic.Sub462Final.c460 * (eps452 k) ^ 2 *
        (((αseq s / Vseq s)) / γdseq s)) / 2) ≤ αseq (s + 1)) :
    (n : ℝ) ≤ Erdos787Analytic.Sub462Final.Csteps460 * (k : ℝ) ^ 4 * H442 k :=
  Erdos787Analytic.Sub462Final.row_count460 hk hαpos hαle1 hVpos hVle1
    hγdpos hγcomp hα0 hgn

/-- **C2 count** (Sub454 `c2_count_le452` verbatim replay):
`nC ≤ (128·9216·5000)·k³H` from the `(log2)/(32d)`,
`d = 9216k²`, product gain.  Independent of TauE460. -/
theorem c2_count464 {k : ℕ} (hk : 2 ≤ k) {nC : ℕ}
    (hnC : (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k :=
  c2_count_le452 hk hnC

/-- **G2k count** (Sub454 `g2k_count_le452` verbatim replay):
`nG ≤ (128·5000)·k²H` from the `(log2)/(32k)` product gain.
Independent of TauE460. -/
theorem g2k_count464 {k : ℕ} (hk : 2 ≤ k) {nG : ℕ}
    (hnG : (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k :=
  g2k_count_le452 hk hnG

/-- **`vol460_fit452` replay** (Sub462:775-785 verbatim
statement): literal-floor cost model at `U = Ctot452·k¹⁰H⁷`,
`W = CL452·H`, conclusion `Vol442 Cvol452` floor.  Per-step
increments in a genuine run come from Sub461
`log_inv_succ_le460` (`2log(1/τ) + 2log|Γ| + log(1+T) + 20`,
cf. Sub464Final `log_inv_succ_le464`); the uniform `W` is the
genuine-run input packaged in `Terminal464`. -/
theorem vol460_fit452464 {k N : ℕ} [NeZero N] {α : ℝ}
    (hk2 : 2 ≤ k) (hαpos : 0 < α)
    {msize costseq Δrank : ℕ → ℝ} {steps : ℕ}
    (hInit : (N : ℝ) * α *
      Real.exp (-(Erdos787Analytic.Sub462Final.Cinit460 * (H442 k) ^ 2)) ≤
        msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n) (hΔnn : ∀ n, 0 ≤ Δrank n)
    (hcost : ∀ n, costseq n ≤ Δrank n * (CL452 * H442 k))
    (hSumΔ : ∑ i ∈ Finset.range steps, Δrank i ≤
      Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) :
    (N : ℝ) * α *
        Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
      msize steps :=
  Erdos787Analytic.Sub462Final.vol460_fit452 hk2 hαpos hInit hstep
    hcostnn hΔnn hcost hSumΔ

/-! ## §5. Hypothesis-match check + main theorem -/

/-- **Hypothesis-match check:** Sub462 `config460_final`
(`Sub462Final.lean:900-902`) has exactly three hypotheses
`TauE460`, `VolStep460`, `Terminal460`; `SamplerTransfer460`
is discharged in-file (`samplerTransfer460_proved`, centred
form, Sub462:315-338) and is not among them. -/
theorem config460_final_three_hyps
    (hTauE : Erdos787Analytic.Sub462Final.TauE460 (G := G))
    (hVolStep : Erdos787Analytic.Sub462Final.VolStep460 (G := G))
    (hTerm : Erdos787Analytic.Sub462Final.Terminal460) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k :=
  Erdos787Analytic.Sub462Final.config460_final hTauE hVolStep hTerm

/-- **Main theorem (`config464_final2`).**
`∃ C464 > 0, ∃ k0, ∀ k ≥ k0, Config C464 k` modulo exactly
H1 `TauE464hypAll` (§1, discharged in-file by
`tauE464hypAll_proved` but strictly weaker than TauE460 —
ratio condition `δB·α_W ≥ 16·c460` missing, see
`tauE460_of_tauE464hyp_ratio`), H2 `VolStep464` (§2), H3
`Terminal464` (§3).  SamplerTransfer is discharged
(`Sub462Final.samplerTransfer460_proved`, centred form).

Proof: replicate Sub462 `config460_final` with `Terminal464`
in place of `Terminal460` (identical body): datum at
`α = |S|/N` ⇒ `dom460` at `Cvol452` (threshold `C464`, the
constant Sub462 names `C460`) ⇒ `Dom438` ⇒ Sub440
`config438_of_count` ⇒ `Config`, `k0 = 2`. -/
theorem config464_final2 (hTauE : TauE464hypAll) (hVolStep : VolStep464)
    (hTerm : Terminal464) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  obtain ⟨C464, hCpos, hDom⟩ := Erdos787Analytic.Sub462Final.dom460 Cvol452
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

#print axioms config464_final2
#print axioms tauE464hyp_proved
#print axioms tauE464hypAll_proved
#print axioms tauE460_of_tauE464hyp_ratio
#print axioms smoothedDeviation464_of_dev464
#print axioms volStep464_of_cardRatio464_all
#print axioms volStep460_of_cardRatio464
#print axioms volFloor464_of_volFloor455
#print axioms terminal455_of_terminal464_hyps
#print axioms iter452_of_iter460_hyps
#print axioms iter452_of_terminal464
#print axioms row_count464_of_tauE460
#print axioms c2_count464
#print axioms g2k_count464
#print axioms vol460_fit452464
#print axioms config460_final_three_hyps

end

end Erdos787Analytic.Sub468Final
