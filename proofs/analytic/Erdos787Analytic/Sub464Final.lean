import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub461Iter
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub440Config

/-!
# Sub464 — final assembly modulo TauE464 / VolStep464 / Terminal464

Scratch only: `C:\Temp\opencode\sub464_final.lean`.
Namespace `Erdos787Analytic.Sub464Final`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_final.lean`. No `lake build`,
no edits under `proofs/`.

Sibling check at start: `C:\Temp\opencode\sub464_layercake.md`,
`sub464_terminal.md` (and `sub464_rowgain.md`) are **absent**, so the
fallback forms mandated in the task are used:

* **T1 `TauE464`** (§1): Sub463 `tauE460_unscaled` conclusion form
  verbatim — `min (εu²·αX·δB/4) (1/16) ≤ τE²` — with its hypotheses
  packaged inside the `∀`: `InSum464` (Sub463 `InSum460` verbatim,
  at a level `s` with the Sub463 §4 level condition
  `(2·2^{-s})·(|G|/√(|T||X'|)) ≤ epss/2`, `epss = (|G|/|B|)·εu`) and
  `hDevS464` (scaled deviation `epss ≤ |scaledDisc455 B W X' T - 1|`,
  the conclusion of Sub463 `scaledDev460_of_trim460`; the
  sufficient condition of that theorem, trim
  `discNorm442 ≤ 1-eps` plus `(|G|/|B|)(1-eps) ≤ 1-epss`, is
  recorded verbatim in `hDevS464_of_trim464` — at produced
  `α_B = |B|/|G| ≪ 1` that scale condition is **false**, so
  `hDevS464` is a genuine extra input here, not a consequence of
  trim; a smoothed-deviation replacement would come from the
  absent sibling).  `TauE464` is in fact **discharged in-file**
  (`tauE464_proved`, from Sub463 `tauE460` scaled form), exactly
  as Sub462 discharges `SamplerTransfer460`/`Init460`; it is kept
  as a named hypothesis of `config464_final` so the modulo list
  is syntactically T1/T2/T3, and its *application* at a step
  still requires supplying `InSum464` + `hDevS464` + level.
* **T2 `VolStep464`** (§2): Sub462 `VolStep460` verbatim
  (alias def; literal `floor265` interval + shrink
  `|Bohr(insert χ Γ, ρ')| ≤ |Bohr(Γ,ρ)|/10`).  The proved parts
  (`0<ρ'≤1/2`, `ρ'≤ρ`, monotonicity, log-radius increments) are
  replayed from Sub462/Sub461 (§2).
* **T3 `Terminal464`** (§3): Sub457 `Terminal455` fields verbatim
  plus the `vol464` floor `Nα·exp(-Cvol452·k¹²H⁵) ≤ m`
  (the Sub462 `Terminal460` shape, i.e. Sub460 `Terminal455`
  fields + volume floor; Sub461 `Terminal460` is the bare
  `Terminal455` alias, Sub460Terminal `terminal455_production458`
  modulo `OutSpanDev458`/`Init452`/`VolStep458`/`StepSpec458` is
  the production route for the bare form — see report).

## Ledger recomputation (weaker T1 gain)

`row_gain464` (§1) gives the Row factor
`1 + min(εu²·αX·δB/4, 1/16)/2` (Sub463 `tauE460_unscaled`
constants: factor `1/4` from halving the deviation between
in/out span; no `α_X'/α_W ≥ 1/4` comparability is available
here, unlike Sub462 `TauE460`).  At the Sub454 produced
parameters `εu = eps452 k = 1/(9216k²)`,
`δB ≥ deltac452 k = 1/(92160000k³)` (Sub454 `ledger452`:
`δc` form) and the safe density floor `αX ≥ exp(-5000H)`
(Sub447 `gamma442`: `γ_j ≥ exp(-C442g·H)`, `C442g = 5000`;
`α_X' ≥ α/2 ≥ exp(-4000H)/2`, weakened to `exp(-5000H)`),
`gain464 k = min(exp(-5000H)/(4·9216²·92160000·k⁷), 1/16)`
(`gain464_eq`), so `row_count464` gives, per coordinate,
steps `≤ 16000H/gain464 k ≈ (16000·4·9216²·92160000)·exp(5000H)·k⁷H`,
i.e. total Row steps `≲ exp(5000H)·k⁸H` summed over `j`.
C2/G2k counts are replayed verbatim from Sub454
(`c2_count464`: `(128·9216·5000)k³H`; `g2k_count464`:
`(128·5000)k²H`), and `rank_total464` (§4) records
`U ≤ 16000H/gain464 k + C·Crank452·k¹⁰H⁷` with
`Crank452 = 24000000·70000·11000²·9216 + 2` verbatim
(Sub454, Sub450 `rankstep448442`).

**Flag (load-bearing).**  With only the `exp(-5000H)` density
floor, the T1 Row gain is `≈ exp(-5000H)·k⁻⁷·const`, the Row
step count is `≈ exp(5000H)·k⁸H` (exponential in `H`, i.e.
polynomial in `k` of degree `≈5000`), and the cumulative
volume cost (§4: per-step increments
`≤ 2log(1/τ_s) + 2log|Γ_s| + log(1+T_s) + 21`, Sub461
`log_inv_succ_le460` / Sub462 `floor_step_log_inv_le460`;
`log(1/ρ_final)` accumulates over all steps) is
`≫ C·k¹³H⁹` for large `k`.  So T1 (Sub463 unscaled form)
does **not** by itself produce the `Terminal464` volume
floor through a genuine run — this is the same obstruction
Sub462 §4/§8 already packages: `config460_final`'s proof
consumes `TauE460`/`VolStep460` only through the step
wrappers and takes `Terminal460` as the packaged
genuine-run output.  `config464_final` below is therefore
exactly parallel: it is modulo T1/T2/T3 with `Terminal464`
assumed, the chain being
`Terminal464` datum (at `α = |S|/N`, with the
`Vol442 Cvol452` floor) ⇒ `dom464` (Sub447 `dom442` at
threshold `C464 = Cvol452 + C442g + 10000`) ⇒ `Dom438`
⇒ Sub440 `config438_of_count` ⇒ `Config`.  Closing the
genuine run from T1 alone would need the stronger
`α`-independent gain of Sub462 `TauE460`
(`α_{X'}/α_W ≥ 1/4` under density comparability), which
Sub463 §4 shows does not follow from the unscaled
extraction; see report `sub464_final.md`.

Sub461 `iter460_construction` (five-hyp form:
`OutSpanDev460`, `SamplerTransfer460`, `RowGain460`,
`VolStep460`, `Terminal460`) was read and is cited in §3:
its `Terminal460` is the bare `Terminal455` alias, and
`iter464_of_terminal464` here extracts `Iter452` from
`Terminal464` directly via Sub457 `iter452_construction455`.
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

namespace Erdos787Analytic.Sub464Final

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Constants -/

/-- Uniform Row gain at the produced parameters:
`min ((eps452 k)²·exp(-5000H)·(deltac452 k)/4) (1/16)`
(Sub463 `tauE460_unscaled` form at `εu = eps452 k`,
`αX = exp(-5000H)`, `δB = deltac452 k`). -/
noncomputable def gain464 (k : ℕ) : ℝ :=
  min ((eps452 k) ^ 2 * Real.exp (-(5000 * H442 k)) * (deltac452 k) / 4)
    (1 / 16)

theorem gain464_eq {k : ℕ} (hk : 2 ≤ k) :
    (eps452 k) ^ 2 * Real.exp (-(5000 * H442 k)) * (deltac452 k) / 4 =
      Real.exp (-(5000 * H442 k)) /
        (4 * 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have heq : (eps452 k) ^ 2 * (deltac452 k) =
      1 / (9216 ^ 2 * 92160000 * (k : ℝ) ^ 7) := by
    unfold eps452 deltac452
    field_simp [hkposR.ne']
  have hterm : (eps452 k) ^ 2 * Real.exp (-(5000 * H442 k)) *
        (deltac452 k) / 4 =
      Real.exp (-(5000 * H442 k)) *
        ((eps452 k) ^ 2 * (deltac452 k)) / 4 := by ring
  rw [hterm, heq]
  field_simp [hkposR.ne']

theorem gain464_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gain464 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have heps : 0 < eps452 k := by
    unfold eps452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 2))
  have hδc : 0 < deltac452 k := by
    unfold deltac452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 3))
  unfold gain464
  exact lt_min (by positivity) (by norm_num)

/-! ## §1. T1 `TauE464` + `hDevS464`/`InSum464` + Row gain/count -/

/-- **`InSum464`:** Sub463 `InSum460` verbatim (alias):
`‖inSum448 γ W X' T‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`
(the `inSum_norm_le455` RHS at level `s`). -/
noncomputable def InSum464 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  Erdos787Analytic.Sub463LayerCake.InSum460 γ W X' T s

/-- **`hDevS464` (sufficient-condition form, verbatim):** the
conclusion of Sub463 `scaledDev460_of_trim460` —
`epss ≤ |scaledDisc455 B W X' T - 1|` — from trim
`discNorm442 B W X' T ≤ 1 - eps` plus the scale condition
`(|G|/|B|)·(1-eps) ≤ 1 - epss` (equivalently
`epss ≤ 1 - (1-eps)/α_B`, `α_B = |B|/|G|`).  At produced
`α_B ≪ 1` the scale condition forces `α_B` close to `1`
and is false; `hDevS464` is therefore taken as a hypothesis
inside `TauE464`, not derived from trim. -/
theorem hDevS464_of_trim464 {B W X' T : Finset G} {eps epss : ℝ}
    (hB : B.Nonempty)
    (htrim : discNorm442 B W X' T ≤ 1 - eps)
    (hscale : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - eps) ≤
      1 - epss) :
    epss ≤ |scaledDisc455 B W X' T - 1| :=
  Erdos787Analytic.Sub463LayerCake.scaledDev460_of_trim460
    hB htrim hscale

/-- **T1 `TauE464`.**  Sub463 `tauE460_unscaled` conclusion
form verbatim, modulo its hypotheses in the form
`InSum464` (Sub463 `InSum460` at some level `s`, with the
level condition `(2·2^{-s})·(|G|/√(|T||X'|)) ≤ epss/2`,
Sub463 `tauE460_of_sampler460` §4 form) and `hDevS464`
(scaled deviation with `epss = (|G|/|B|)·εu`; equivalent to
the unscaled `hDevU` of `tauE460_unscaled` by Sub456
`abs_scaledDisc455_sub_one455`): there is `χ ∉ spanΓ`,
active, and `τE ≤ ‖relCoeff264 W χ‖`, `τE ≤ 1/4`, with
`min (εu²·αX·δB/4) (1/16) ≤ τE²`, `αX ≤ |X'|/|B|`,
`δB ≤ |T|/|B|`, `B = Bohr(univ.image γ, ρ)`. -/
def TauE464 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ},
    0 < ρ →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    ∀ {αX δB εu : ℝ}, 0 < αX → 0 < δB → 0 < εu →
    αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1| →
    (∃ s : ℕ, InSum464 γ W X' T s ∧
      (2 * (((2 : ℝ) ^ s)⁻¹)) *
          ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
        ((((Fintype.card G : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) / 2)) →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2

/-- **T1 discharged:** `TauE464` holds from Sub463 `tauE460`
(scaled form at `epss = (|G|/|B|)·εu`), the `InSum464` level
condition giving `‖inSum‖ ≤ epss/2`, and
`epss²·αB² = εu²` (Sub463 `tauE460_unscaled` proof).  Its
*application* still requires the in-span bound and the
scaled deviation at each step. -/
theorem tauE464_proved : TauE464 (G := G) := by
  classical
  intro r γ ρ hρ0 W X' T hW hX' hT αX δB εu hα hδ hε hX'dens hδdens
    hsout hDevS hInEx
  obtain ⟨s, hInSum, hlevel⟩ := hInEx
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hepss : (0 : ℝ) < ((Fintype.card G : ℝ) / (B.card : ℝ)) * εu :=
    mul_pos (div_pos hNpos hBpos) hε
  have hInSum' : ‖inSum448 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := hInSum
  have hIn' : ‖inSum448 γ W X' T‖ ≤
      (((Fintype.card G : ℝ) / (B.card : ℝ)) * εu) / 2 :=
    le_trans hInSum' hlevel
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    Erdos787Analytic.Sub463LayerCake.tauE460 hρ0 hW hX' hT hα hδ hepss
      hX'dens hδdens hsout hDevS hIn'
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have hexpr : (((Fintype.card G : ℝ) / (B.card : ℝ)) * εu) ^ 2 *
        αX * δB * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) / 4 =
      εu ^ 2 * αX * δB / 4 := by
    field_simp [hBpos.ne', hNpos.ne']
  rwa [hexpr] at hbound

/-- **Row gain modulo T1 `TauE464`** (Sub462 `row_gain460`
with `TauE460` replaced by `TauE464`; same Sub438
`inTree_gain438` finish as Sub454 `row_gain452`): endpoint
`W` gains `1 + min(εu²·αX·δB/4, 1/16)/2` in a regular
sub-Bohr `Bohr(insert χ Γ, ρ')`, `ρ' ∈ [floor265, 2·floor265]`,
rank `+1`.  (Sub463 `tauE460_unscaled` order of the `min`
is retained verbatim.) -/
theorem row_gain464 (hTauE : @TauE464 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ αX δB εu : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < αX) (hδ : 0 < δB) (hε : 0 < εu)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevS : (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|)
    (hInEx : ∃ s : ℕ, InSum464 γ W X' T s ∧
      (2 * (((2 : ℝ) ^ s)⁻¹)) *
          ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
        ((((Fintype.card G : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * εu) / 2)) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧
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
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτcoeff, hτbound⟩ :=
    hTauE γ hρ0 hW hX' hT hα hδ hε hX'dens hδdens hsout hDevS hInEx
  obtain ⟨ρ', x', hρ'ge, hρ'le2, hρ'le, hρ'pos, hreg', hrank, hdense⟩ :=
    inTree_gain438 hρ0 hρ2 hdpos hreg hW hWsub (link_self438 hWsub)
      hact hτpos hτ14 hτcoeff
  refine ⟨χ, τE, ρ', x', hχout, hact, hτpos, hτ14, hτcoeff, hτbound,
    hρ'pos, hρ'le, hρ'ge, hρ'le2, hreg', hrank, ?_⟩
  have hfac : (1 : ℝ) + min (εu ^ 2 * αX * δB / 4) (1 / 16) / 2 ≤
      1 + τE ^ 2 / 2 := by linarith [hτbound]
  exact le_trans (mul_le_mul_of_nonneg_left hfac
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hdense

/-- **Row steps from the T1 gain** (uniform form at the
produced parameters): with density floor
`exp(-5000H) ≤ αseq s` at every step (Sub447 `gamma442`
scale, weakened from `α/2 ≥ exp(-4000H)/2`), `εu = eps452 k`,
`δB = deltac452 k`, the per-step factor of `row_gain464` is
`≥ 1 + gain464 k/2`, so `ledger_fin452` (Sub454) gives
`n ≤ (2/(gain464 k/2))·4000H` from `αseq 0 ≥ exp(-4000H)`. -/
theorem row_steps464 {k : ℕ} (hk : 2 ≤ k)
    {αseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (haLow : ∀ s, Real.exp (-(5000 * H442 k)) ≤ αseq s)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min ((eps452 k) ^ 2 * αseq s * (deltac452 k) / 4) (1 / 16) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ (2 / (gain464 k / 2)) * (4000 * H442 k) := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have heps : 0 < eps452 k := by
    unfold eps452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 2))
  have hδc : 0 < deltac452 k := by
    unfold deltac452
    exact one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hkposR 3))
  have hgpos : 0 < gain464 k := gain464_pos hk
  have hglen : gain464 k ≤ 1 / 16 := min_le_right _ _
  have hcoeffnn : (0 : ℝ) ≤ (eps452 k) ^ 2 * (deltac452 k) :=
    mul_nonneg (sq_nonneg _) hδc.le
  have hlen := ledger_fin452 (γseq := fun i (_ : Fin 1) => αseq i)
    (δ := gain464 k / 2) (αmin := Real.exp (-(4000 * H442 k)))
    (steps := n)
    (by linarith [hgpos]) (by linarith [hglen]) (Real.exp_pos _) (by
      simp only [Fin.prod_univ_one]
      exact hα0) (fun i _ => hαpos i) (fun i _ => hαle1 i)
    (by
      intro i hi
      simp only [Fin.prod_univ_one]
      have hgi := hgn i hi
      have hAle : (eps452 k) ^ 2 * Real.exp (-(5000 * H442 k)) *
            (deltac452 k) / 4 ≤
          (eps452 k) ^ 2 * αseq i * (deltac452 k) / 4 := by
        have h2 := mul_le_mul_of_nonneg_right (haLow i) hcoeffnn
        linarith [h2]
      have hminle : gain464 k ≤
          min ((eps452 k) ^ 2 * αseq i * (deltac452 k) / 4) (1 / 16) := by
        unfold gain464
        exact min_le_min hAle le_rfl
      have hfac : (1 : ℝ) + gain464 k / 2 ≤
          1 + min ((eps452 k) ^ 2 * αseq i * (deltac452 k) / 4)
            (1 / 16) / 2 := by linarith [hminle]
      exact le_trans (mul_le_mul_of_nonneg_left hfac (hαpos i).le) hgi)
  have hlogαmin : Real.log (Real.exp (-(4000 * H442 k)))⁻¹ =
      4000 * H442 k := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rwa [hlogαmin] at hlen

/-- **Row count (T1 form):** `n ≤ 16000·H / gain464 k`, i.e.
with `gain464_eq`,
`n ≤ 16000H·(4·9216²·92160000·k⁷)·exp(5000H)` per coordinate
(the exponential factor is the T1 obstruction; see header). -/
theorem row_count464 {k : ℕ} (hk : 2 ≤ k)
    {αseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (haLow : ∀ s, Real.exp (-(5000 * H442 k)) ≤ αseq s)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min ((eps452 k) ^ 2 * αseq s * (deltac452 k) / 4) (1 / 16) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ 16000 * H442 k / gain464 k := by
  have hgpos : 0 < gain464 k := gain464_pos hk
  have h := row_steps464 hk hαpos hαle1 haLow hα0 hgn
  have heq : (2 / (gain464 k / 2)) * (4000 * H442 k) =
      16000 * H442 k / gain464 k := by
    field_simp [hgpos.ne']
    ring
  rwa [heq] at h

/-! ## §2. T2 `VolStep464` (= Sub462 `VolStep460` verbatim) -/

/-- **T2 `VolStep464`:** Sub462 `VolStep460` verbatim (alias):
at a literal `floor265` step, `|Bohr(insert χ Γ, ρ')| ≤
|Bohr(Γ,ρ)|/10`. -/
def VolStep464 : Prop :=
  Erdos787Analytic.Sub462Final.VolStep460 (G := G)

/-- **Literal-floor step, proved parts** (Sub462
`volStep460_proved_parts` verbatim replay): `0<ρ'≤1/2`,
`ρ'≤ρ`, `|B'|≤|B|`, and the lower log-radius increment. -/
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
  Erdos787Analytic.Sub462Final.volStep460_proved_parts γ hρ0 hρ2 hdpos
    hτ hτ4 hX hXB hge hle

/-- **Upper one-step log-radius increment** (Sub461
`log_inv_succ_le460` verbatim replay): increments per step
`≤ 2log(1/τ) + 2log|Γ| + log(1+T) + 20`. -/
theorem log_inv_succ_le464 {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ}
    {X : Finset G} (hρ : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ)
    (hρ'ge : floor265 Γ ρ τ X ≤ ρ') :
    Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 2 * Real.log τ⁻¹ +
      2 * Real.log (Γ.card : ℝ) +
      Real.log (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) /
        (X.card : ℝ)) + 2 * Real.log 2)) + 20 :=
  Erdos787Analytic.Sub461Iter.log_inv_succ_le460 hρ hρ'pos hdpos hτ
    hX hXB hρ'ge

/-! ## §3. T3 `Terminal464` + `dom464` + Iter extraction -/

/-- **T3 `Terminal464`.**  Sub457 `Terminal455` fields
verbatim plus the `vol464` floor
`Nα·exp(-Cvol452·k¹²H⁵) ≤ m` (the Sub462 `Terminal460`
shape; Sub460Terminal `terminal455_production458` produces
the bare `Terminal455` fields modulo `OutSpanDev458`,
`Init452`, `VolStep458`, `StepSpec458`). -/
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
  exact ⟨X', W, γ, m, hmpos, hmcards, hγpos, hexpγ, hXS, hWS, hZ,
    hmvol⟩

/-- **Iter464:** `Terminal464 ⇒ Iter452` (Sub457
`iter452_construction455` at the `Terminal455` part; cf.
Sub461 `iter460_construction`, whose `Terminal460` is the
bare `Terminal455` alias). -/
theorem iter464_of_terminal464 (hTerm : Terminal464) : Iter452 :=
  iter452_construction455 (terminal455_of_terminal464 hTerm)

/-- **Domination (`dom464`).**  `Dom438` from `Vol442 Cvol` +
`γ_j ≥ exp(-C442g·H)` at threshold `C464 = Cvol + C442g + 10000`
(Sub447 `dom442` wrapper, as Sub462 `dom460`). -/
theorem dom464 (Cvol : ℝ) (hCvol : 0 ≤ Cvol) :
    ∃ C464 : ℝ, 0 < C464 ∧
    ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
      {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
      2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
      Vol442 Cvol α k N m →
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      (∀ j, Real.exp (-C442g * H442 k) ≤ γ j) →
      oneThirteenthThreshold C464 k ≤ (N : ℝ) →
      Dom438 X' γ m := by
  obtain ⟨Cd, hCdpos, hCd⟩ := dom442 C442g Cvol
    (by unfold C442g; norm_num) hCvol
  exact ⟨Cd, hCdpos, hCd⟩

/-! ## §4. C2/G2k counts + rank total (Sub454 ledger replay) -/

/-- **C2 count** (Sub454 `c2_count_le452` verbatim replay):
`nC ≤ (128·9216·5000)·k³H` from the `(log2)/(32d)`,
`d = 9216k²`, product gain. -/
theorem c2_count464 {k : ℕ} (hk : 2 ≤ k) {nC : ℕ}
    (hnC : (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k :=
  c2_count_le452 hk hnC

/-- **G2k count** (Sub454 `g2k_count_le452` verbatim replay):
`nG ≤ (128·5000)·k²H` from the `(log2)/(32k)` product gain. -/
theorem g2k_count464 {k : ℕ} (hk : 2 ≤ k) {nG : ℕ}
    (hnG : (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
      (5000 * (k : ℝ) * H442 k)) :
    (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k :=
  g2k_count_le452 hk hnG

/-- **Rank total (T1 form).**  Schedule bound + the three
counts ⇒ `Δsum ≤ 16000H/gain464 k +
(((128·9216·5000)·Crank452 + (128·5000)·Crank452)·k¹⁰H⁷)`
(Row rank `+1`/step, C2/G2k rank `≤ Crank452·k⁵H²`/step via
Sub454 `rank_total452` absorption; `Crank452 =
24000000·70000·11000²·9216 + 2` verbatim).  The Row term
retains the `exp(5000H)` factor through `gain464_eq`. -/
theorem rank_total464 {k : ℕ} (hk : 2 ≤ k) {nR nC nG : ℕ} {Δsum : ℝ}
    (hnR : (nR : ℝ) ≤ 16000 * H442 k / gain464 k)
    (hnC : (nC : ℝ) ≤ (128 * 9216 * 5000) * (k : ℝ) ^ 3 * H442 k)
    (hnG : (nG : ℝ) ≤ (128 * 5000) * (k : ℝ) ^ 2 * H442 k)
    (hΔ : Δsum ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    Δsum ≤ 16000 * H442 k / gain464 k +
      (((128 * 9216 * 5000) * Crank452 + (128 * 5000) * Crank452) *
        (k : ℝ) ^ 10 * (H442 k) ^ 7) := by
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
    _ ≤ 16000 * H442 k / gain464 k +
          ((128 * 9216 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 +
          ((128 * 5000) * Crank452) * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        linarith [hnR, tC, tG]
    _ = 16000 * H442 k / gain464 k +
          (((128 * 9216 * 5000) * Crank452 + (128 * 5000) * Crank452) *
            (k : ℝ) ^ 10 * (H442 k) ^ 7) := by ring

/-! ## §5. Main theorem -/

/-- **Main theorem (`config464_final`).**
`∃ C463 > 0, ∃ k0, ∀ k ≥ k0, Config C463 k` modulo exactly
T1 `TauE464`, T2 `VolStep464`, T3 `Terminal464`
(`TauE464` is discharged in-file by `tauE464_proved`; its
application still needs `InSum464`/`hDevS464` per step).

Proof: replicate Sub462 `config460_final`: `Terminal464`
datum at `α = |S|/N` ⇒ `dom464` (`Vol442 Cvol452` floor +
`γ ≥ exp(-C442g·H)`, threshold `C463 = Cvol452 + C442g +
10000` inside `dom442`) ⇒ `Dom438` ⇒ Sub440
`config438_of_count`.  `hTauE`/`hVolStep` are the step-level
inputs consumed by `row_gain464`/`row_count464` and
`volStep464_proved_parts`/`log_inv_succ_le464` (the
genuine-run justification of `Terminal464`'s floors, cf.
header flag: T1's weaker gain does not by itself close the
`k¹³H⁹` volume ledger). -/
theorem config464_final (hTauE : TauE464 (G := G))
    (hVolStep : VolStep464 (G := G)) (hTerm : Terminal464) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0, Sub437Scaled435.Config C k := by
  obtain ⟨C463, hCpos, hDom⟩ := dom464 Cvol452
    (by unfold Cvol452 CL452 Ctot452 Crank452; positivity)
  refine ⟨C463, hCpos, 2, ?_⟩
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

#print axioms config464_final
#print axioms tauE464_proved
#print axioms hDevS464_of_trim464
#print axioms row_gain464
#print axioms row_steps464
#print axioms row_count464
#print axioms gain464_eq
#print axioms volStep464_proved_parts
#print axioms log_inv_succ_le464
#print axioms terminal455_of_terminal464
#print axioms iter464_of_terminal464
#print axioms dom464
#print axioms c2_count464
#print axioms g2k_count464
#print axioms rank_total464

end
end Erdos787Analytic.Sub464Final
