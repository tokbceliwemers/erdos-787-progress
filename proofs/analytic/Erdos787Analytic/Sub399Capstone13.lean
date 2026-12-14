import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub326DblEta
import Erdos787Analytic.Sub318Ss51Forall
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub331Prop810V3
import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub321M45
import Erdos787Analytic.Sub316B3
import Erdos787Analytic.Sub324PrimeSmall
import Erdos787Analytic.Sub315SmoothAlign
import Erdos787Analytic.Sub310FibreLemma2
import Erdos787Analytic.Sub332Iiiw
import Erdos787Analytic.Sub319SuccMinC
import Erdos787Analytic.Sub323H77Weak
import Erdos787Analytic.Sub304Ex73Exact
import Erdos787Analytic.Sub301Ex73
import Erdos787Analytic.Sub313B2
import Erdos787Analytic.Sub320M1a
import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.Sub333Rank1Succ
import Erdos787Analytic.Sub337PrimeEff
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub341D12
import Erdos787Analytic.Sub343D12Uncond
import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub348Red273
import Erdos787Analytic.Sub349Ex73Adj
import Erdos787Analytic.Sub340Rank1High
import Erdos787Analytic.Sub351Rank1Form
import Erdos787Analytic.Sub344EtaFit
import Erdos787Analytic.Sub350DblEta
import Erdos787Analytic.Sub362W270Norm
import Erdos787Analytic.Sub371Stage2Preserved
import Erdos787Analytic.Sub360RepairAdj
import Erdos787Analytic.Sub364Roth277
import Erdos787Analytic.Sub345Rank1Realize
import Erdos787Analytic.Sub374Realize278
import Erdos787Analytic.Sub376RothDichotomy
import Erdos787Analytic.Sub369Rank2Red
import Erdos787Analytic.Sub363DblEta3
import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.Sub377DomInput
import Erdos787Analytic.Sub378Rank1Term
import Erdos787Analytic.Sub380Packaging
import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub382SmallRoth
import Erdos787Analytic.Sub383Repair278
import Erdos787Analytic.Sub384Hfit
import Erdos787Analytic.Sub391DomPackaging
import Erdos787Analytic.Sub392Repair283

/-!
# Sub286: capstone13 -- Sub390Capstone11 copy (namespace renamed to
# `Erdos787Analytic.Sub399Capstone13`) with new record `KmInputs283`
# (§8 at end of file): sharp DomPackaging284 deleted (amended
# DomPackaging286 growth discharge, Sub391/Sub286DomPackaging);
# hSmallRoth283 deleted via sibling discharge286 (growth successor
# `StepProps285` (Sub391) ∨ StepProps275, consumed by step286_rank1 +
# seqCfg286_exists); hRepair283 discharged modulo field hRatio283
# (sibling Ratio286 restricted-average form, not discharged);
# hfit283/hpof283 deleted via §8.4 discharges modulo fields
# hFloc283 (Eta form) / hRho283 (bundled Sub384 logs); packaging/
# Roth remainder field hRoth283.  step286_rank1, growth hcount
# (seq_midCount_le_rpow form), final_arith286 (growth-adjusted
# KM coefficient) and kmInput230le283 assembly in §8.  Old
# KmInputs281/KmInputs280/KmInputs279 chains retained for provenance.
#
# Sub284: capstone11 -- Sub385Capstone10 copy (namespace renamed to
# `Erdos787Analytic.Sub399Capstone13`) with new record `KmInputs281`
# (\u00a77 at end of file): hDomConv283 discharged by `domConv284`
# (Sub381 genuine conversion modulo hPackaging284 :=
# Sub381 DomPackaging283); hSmallRoth283 replaced by the
# Sub284SmallRoth283 amended discharge (`hSmallRoth283_discharge284`
# modulo RothInput271284) with unconditional branches consumed in
# `step281_rank1` (`smallRoth284_uncond`); hRepair283 discharged by
# `repair283_discharge284` modulo hzero, ratio retained as field
# hRatio284 (discharged under hlarge3+hrd by `ratio284_of_bounds`);
# hfit283/hpof283 discharged by Sub284Hfit283 field forms
# (`hfit283_discharge284` modulo B\u03b4-smallness,
# `hpof283_discharge284` modulo log/floor/rank bundle) plus Sub384
# local/fields forms modulo fields h\u03c1log284/hRlog284 (Sub384 rho/R
# log threshold forms); hRank1Realize278 replaced by Sub374 amended
# pack (`rank1Realize284`, StepProps275 successor feeding the Sub378
# Rank1State282 iteration `seqCfg281_exists`); `step281_rank1`
# (dom/small/mu>1/2 cases rewired), `final_arith281` and
# `kmInput230le281` (rank-1 terminal assembly) in \u00a77. Old
# KmInputs280/KmInputs279 chains retained for provenance.
#
# Sub283: capstone10 -- Sub379Capstone9 copy (namespace renamed to
# `Erdos787Analytic.Sub399Capstone13`) with new record `KmInputs280`
# (\u00a76 at end of file): hRothInputs279 conjunction replaced by
# hDomConv283 + hSmallRoth283 (absorb-or-large dichotomy, \u2113=d0);
# hW270Norm278 absent (Sub362 Q-form discharged inline, \u00a76);
# hRepair283 restated in bounded RepairAdjusted278 form;
# hDblEta split into hfit283+hpof283; hKM278 absent (unconsumed);
# hRank1FormStrong279 replaced by SmallRoth283 dichotomy;
# step280_rank1 (prime route large / absorb-small via Sub378) and
# final_arith280 (ManyPropsKM282 form) in \u00a76. Old KmInputs279 chain
# retained for provenance (its PackagingInput281 field is refuted
# by Sub380). Historical patch text retained below.
#
# Sub282: capstone9 -- previous-capstone copy (namespace renamed to
# `Erdos787Analytic.Sub399Capstone13`) with record `KmInputs279`:
# W270 Q-discharged (Sub362, unchanged); Roth field replaced by the
# Sub376 Packaging/Dom/Small conjunction field (prime supply
# discharged); genuine-pack field replaced by its `Rank1High273`
# conclusion field (Sub374 amended pack proved, beta-mismatch
# flagged); repair field unchanged with Sub360/Sub349 clause
# theorems under site bounds; refuted shape-only DblEta field
# replaced by preserved-witness field + budget field with
# preserved stage-3 rewiring; endpoint KM field deleted
# (unconsumed); `final_arith279` at kappa=2^-62 added and used.
# Historical patch text retained below for provenance.
#
# Sub280: capstone8 -- Sub361Capstone6 copy (namespace renamed to
# `Erdos787Analytic.Sub399Capstone13`) with the repaired record
# `KmInputs279` (audit `sub279_consistency.md` §7 + handoff
# `Erdos787Handoff364.md` §1): explicit constants (no constant fields),
# Q-augmented W270 discharged by Sub362 (field deleted), preserved
# stage-2 DblEta form (Sub371), bounds-added repair form with the
# niceness-(3) clause discharged by Sub360
# (`niceness3_at_m'_discharge278` below), amended Roth/rank-1 fields
# (Sub364 `RothInput278`, Sub345 weak-successor-shaped
# `Rank1Realize278`, Sub351 `StepProps275` consumption), `hTboundS270`
# and `hRed273` fields deleted (discharged in-copy, applied inline),
# Ex73 via Sub349 discharge (no `hEx73_270`/`hWidth270` fields), and
# separate endpoint field `hKM278 : KMInput230le265 CKM278` with
# `CKM278 = 57`. DRAFT ONLY: sites that could not be discharged at the
# `step277` context are marked `RISK278-*` (with `sorry`); see
# `C:\Temp\opencode\sub280_capstone8.md`. Historical Sub276 patch text
# retained below for provenance.
#
# Sub276: capstone4 -- Sub352Capstone3 (Sub275) copy with the
# Sub348Red273 variant `hRed273` field (variant constants
# `Cp272_512 R r'`/`Cs272_512 R r'`) in place of `hRed272`, and the
# Sub331 factor lemmas generalised to those variant constants.
# The `d0`-dependent strong constants `Cprog274`/`Csize274` (Sub343)
# patch of Sub275 is otherwise retained verbatim.

Scratch only: `C:\Temp\opencode\sub277_capstone6.lean` (+ report
`C:\Temp\opencode\sub277_capstone6.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub277_capstone6.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Namespace `Erdos787Analytic.Sub399Capstone13`. This file is a copy of
`Sub352Capstone3.lean` (namespace renamed) with the 276 patch applied
on top of the Sub275 patch list below:

* Record `KmInputs279` (= Sub343 `KmInputs274` text, renamed): the
  unsatisfiable fixed-constant fields `hCpDom270`/`hCsDom270`
  (Sub335 `cp271_unbounded272`) are deleted and replaced by the single
  field `hTboundS270 : ∀ r ≥ 2, log (T271Strong273 r) ≤ 40·log (r+2)`
  (Sub338 `log_T271Strong273_le273`, all `r`, `C_T = 40`; discharged by
  `hTboundS270_discharged277` below), and `hRank1Form272` is restated
  at the strong threshold (`Rank1FormStrong274`, Sub343).
* `hProp810_277_of_record`: Prop 8.10 outcome at the `d0`-dependent
  `Cprog274 K63 d0`/`Csize274 K63 d0` (Sub343), domination at instance
  rank from the record's own `hTboundS270` field via Sub341 generic
  domination (`Cp271S274_le_Cprog274_of_KmInputs279` below).
* `step277` (= `step270` rerun): outcome restated with
  `Cprog274 K63 d0`/`Csize274 K63 d0` in place of record
  `Cprog`/`Csize` (`ManyProps277`/`StepProps270` instantiations).
  Rank-1 branches: at rank 1 the `Csize` term of `loss270` vanishes
  (`logb 2 1 = 0`), so the record-`Csize` rank-1 step converts to the
  `Csize274` step (`stepProps270_rank1_Csize_irrel`); the rank-`r'=0`
  nice subcase uses `Csize274 ≤ Cprog274`
  (`Csize274_le_Cprog274_277`). The greedy chain
  (`nextCfg277`/`seqCfg277`/`TerminalAt277`) is likewise instantiated
  at `Cprog274`/`Csize274`.
* `loss_bound277`/`csizeterm_le_loss277`: per-step loss at
  `Csize274 K63 d0`, bounded by `Closs278 · (d0+2)^11` with
  `Closs278 = CsCoefS272 K63 40 · Acoef272 K63 · Lb272 K63
  + (stage-3 record terms)`.
* `final_arith277` (= `final_arith270` rerun): many term bounded via
  Sub335 `prop810Term_le272` at `Cprog274 ≤ CpCoefS272 · D` (Sub343
  `Cprog274_le_coef274`, the per-rank conjunct of Sub343
  `kmExponent12_uncond274`); total coefficient
  `C0total278 = CpCoefS272·Acoef·Lb + 2 + 2·Cstep265·Closs278`
  `= CtotalS272 K63 40 + 2·Cstep265·(stage-3 terms)` (lemma
  `C0total278_eq_278`), and
  `Cexpl278 = C0total278 · 531441 / (log 2)^11`.
  NOTE (deviation from a pure `CtotalS272` coefficient): `totalLossS272`
  contains only the Prop-8.10 `cpUB`/`csUB` terms; the stage-3 record
  losses (`C10`/`Cd2`/`Cr` terms of `loss270`, bounded in
  `loss_bound277`) are not in `totalLossS272`, hence the additive
  `2·Cstep265·(stage-3)` term. `CtotalS272 K63 40 ≤ C0total278`
  (`CtotalS272_le_C0total278_278`) and
  `totalLossS272 K63 40 d0 ≤ C0total278 · (d0+2)^12`
  (`exponent12_277`, from Sub343 `final_arith274_inst`).
* (276 patch) Record field `hRed272 : Reduced810Form272` replaced by
  `hRed273 : Reduced810Form273` (Sub348Red273, imported verbatim:
  bounded-`p` premises at `δ = delta269 R`, outcome at the variant
  constants `Cp272_512 R r'`/`Cs272_512 R r'`). The field is
  discharged by Sub348 `hRed273_of_variant`
  (`hRed273_discharged276` below). Consumption: the local
  drop-coordinate dischargers are rerun at the variant constants
  (`hProp810_272` weak form and the new `hProp810_strong276`, a copy
  of Sub343 `hProp810_strong274` with the variant outcome), using
  the generalised factor lemmas `factor_many_gen276`/
  `factor_size_gen276` (Sub331 `factor_many271`/`factor_size271`
  with `Cp810 (1/512)`/`Cs810 (1/512)` replaced by an arbitrary
  `Cprog ≤ Cp272_512 r r'` resp. `Csize ≤ Cs272_512 r r'`; monotone
  direction is `≤` variant — see the factor lemma docstrings), and
  `hProp810_277_of_record` then applies Sub313 `outcome_mono` with
  the existing `Cp271S274`/`Cs271S274 ≤ Cprog274`/`Csize274`
  domination. Sub348 `hRed273_consumption` (reduced-rank
  `Outcome270` at `Cprog274`/`Csize274` via
  `Cp272_512 ≤ Cprog274` domination) is recorded as
  `hRed273_outcome270_276` below.
* `kmInput230le279`: assembly modulo exactly the
  remaining `KmInputs279` fields (see report).

Remaining record fields of `KmInputs279` (277 patch): the
nonnegativity/lower-bound fields (`hCprog`..`hCss`, strengthened
`hK63ge : 8·525^4·Css + 16 ≤ K63`, `hCss271ge`, `hCsize_le_Cprog`,
`hC10ge`, `hCd2ge`, `hCprog_ge`, `hCsize_ge`, all at record choice)
and the genuinely-open interfaces `hRank1FormStrong277`
(`Rank1FormStrong274`, Sub343), `hRothInput277` (`RothInput271`,
Sub329), `hW270Norm277` (`W270Span271`, Sub329), `hRank1Realize277`
(`Rank1RealizePack273`, Sub340), `hRepairAdjusted275` (Sub349) and
`hDblEta277` (`DblEtaRepaired278`, the Sub350
`hDblEta270_discharge275_repaired` conclusion form at `^4`).
Discharged in-copy and kept as fields: `hTboundS270` (Sub338) and
`hRed273` (Sub348). Deleted: `hEx73_270`/`hWidth270` (Ex73 discharged
in `step277` by Sub349 `hEx73_273_discharge_full275`),
`hRank1Needed270`, `hRank1High270` (replaced by the strong-route
fields above; `Rank1High273` and Sub351 `Rank1Form275` are theorems
applied in-copy), `hRepair` (→ `hRepairAdjusted275`), `hDblEta270`
(→ repaired `^4` form). Terminal predicate is now uniform
`κ = 1/18` (`ManyProps277`); `final_arith277` uses `D + 5 ≤ 2·D^12`.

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
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub318Ss51Forall
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub315SmoothAlign
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub319SuccMinC
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub304Ex73Exact
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub334IiivFix
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub337PrimeEff
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub343D12Uncond
open Erdos787Analytic.Sub348Red273
open Erdos787Analytic.Sub349Ex73Adj
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub344EtaFit

namespace Erdos787Analytic.Sub399Capstone13

/-- Terminal rank bound (Sub322 `Rbound269` formula, `K63`-explicit):
`r ≤ Rbound270 K63 D` for `D = d0 + 2`. -/
noncomputable def Rbound270 (K63 : ℕ) (D : ℝ) : ℝ :=
  (1 + Cstep265 * (K63 : ℝ)) * D ^ 9

/-- Sub304 width hypothesis (pairwise slice-interval width), general `m`:
`((100r+1)/(100r-1)) · sliceLo i < sliceHi j` for all `i, j`. -/
def Width270 {r' : ℕ} (Ns' : Fin r' → ℕ) (m : Fin r' → ℕ) : Prop :=
  ∀ i j, ((100 * (r' : ℝ) + 1) / (100 * (r' : ℝ) - 1))
      * sliceLo266 Ns' m i < sliceHi266 Ns' m j


/-- Per-step `log₂`-size loss (Lemma 6.6 three-term form), constants-explicit
version of Sub302 `loss265` (which took the whole record). -/
noncomputable def loss270 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) : ℝ :=
  Csize * (r : ℝ) * Real.logb 2 (r : ℝ)
    + (C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r : ℝ) + 1)
      + Cr * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) + 1



/-- Terminal many-progressions bound with the uniform `κ = 1/2` weakening
(Sub302 `ManyProps265` at coefficient `1`; the `1/2` is what the rank-1
branch of Sub313 `Rank1Needed` supplies, and it is absorbed in
`C0total278` by the `+2` density coefficient). -/
def ManyProps277 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)



/-- One Lemma 6.6 step, constants-explicit version of Sub302 `StepProps265`:
subset, density increment `(1+1/1024)`, rank step `≤ K63·(d0+2)^8`,
multiplicative size loss `2^{-loss270}`, midpoint monotonicity. -/
def StepProps270 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (d0 : ℝ) (c c' : Cfg265) :
    Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(loss270 Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ) ≤ ((midCount261 c.2.2 : ℕ) : ℝ)



/-- At rank 1, `ManyProps277` is exactly Sub313 `ManyPropsWeak (1/2)`
(the factor `(1:ℝ)^(-(Cprog·1)) = 1`). -/
theorem manyProps277_rank1_iff277 {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps277 (Cprog := Cprog) ⟨1, Ns, A⟩ ↔ ManyPropsWeak (1 / 18) ⟨1, Ns, A⟩ := by
  constructor
  · intro hh
    simpa [ManyProps277, ManyPropsWeak, density265] using hh
  · intro hh
    simpa [ManyProps277, ManyPropsWeak, density265] using hh

/-- **Terminal many predicate at `κ = 2⁻⁶²`** (Sub369 `ManyProps279`
at the local constants: coefficient `(1/64)·2⁻⁵⁶ = 2⁻⁶²`,
Sub369 `many279_coeff_eq279`). The `step277` chain still terminates
at the stronger `ManyProps277` (`κ = 1/18`); `ManyProps279` is the
form consumed by `final_arith279` (patch 7) by weakening. -/
def ManyProps279 {Cprog : ℝ} (c : Cfg265) : Prop :=
  (2 : ℝ) ^ (-(62 : ℝ)) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

/-- `ManyProps277` (`κ = 1/18`) implies `ManyProps279` (`κ = 2⁻⁶²`):
coefficient weakening `2⁻⁶² ≤ 2⁻⁵ ≤ 1/18`. -/
theorem many279_of_many277279 {Cprog : ℝ} {c : Cfg265}
    (h : ManyProps277 (Cprog := Cprog) c) :
    ManyProps279 (Cprog := Cprog) c := by
  have hcoeff : (2 : ℝ) ^ (-(62 : ℝ)) ≤ 1 / 18 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      two_rpow_neg_five_le273
  have hnn : (0 : ℝ) ≤ (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
      * (c.2.2.card : ℝ) ^ 2 := by
    have hdnn : (0 : ℝ) ≤ density265 c := by
      unfold density265
      exact density261_nonneg _ _
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdnn)
      (sq_nonneg _)
  unfold ManyProps277 at h
  unfold ManyProps279
  calc (2 : ℝ) ^ (-(62 : ℝ)) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ)))
        * density265 c * (c.2.2.card : ℝ) ^ 2
      = (2 : ℝ) ^ (-(62 : ℝ)) * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ)))
          * density265 c * (c.2.2.card : ℝ) ^ 2) := by ring
    _ ≤ (1 / 18 : ℝ) * ((c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hnn
    _ = (1 / 18 : ℝ) * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ))) * density265 c
          * (c.2.2.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 c.2.2 : ℕ) : ℝ) := h



/-- **Per-step RelTransfer (269)**: the setup of Sub310
`rel_dichotomy267_of_transfer267` (lines 695-727) verbatim — base data
`(γ, ρ, S, X)`, active `χ` with `τ₀`, the fibre link, `(iii-Q)` at
`c₁ = 1/32` and `(iii-V)` at `c₀ = 1/64` — with conclusion
`domination ∨ RelTransfer267-conclusion` (the domination disjunct is the
terminal branch of the Sanders iteration). No `c₀ c₁` existentials: the
constants are Sub310's `relTransfer267_one_div_64` constants. -/
def RelPerStep270 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    (hVrel : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2),
    compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ) ∨
    ∃ (χ : AddChar G ℂ) (ρ' : ℝ) (x' : G) (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      ((ρ * (1 / 2) * τ ^ 2) /
        (1000000 * ((Finset.univ.image γ).card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ' ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 64 : ℝ)) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      (1 / 32 : ℝ) ≤ condMeanSq264 γ
        (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2



/-- `RelPerStep270` is **proved** (not an extra assumption): Sub310
`rel_dichotomy267_of_transfer267` at `relTransfer267_one_div_64`. -/
theorem relPerStep270_proved {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] : RelPerStep270 (G := G) := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  exact rel_dichotomy267_of_transfer267 relTransfer267_one_div_64 γ hρ0 hρ2
    hreg hdpos hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink hc1le hVrel



/-- B4 corrected packaging is exactly Sub312 `nextPack267` (with the
missing `A' ⊆ A`): the amended `hNextPack269` field shape. -/
theorem nextPack269_of_267 {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
    {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
    {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ}
    (hA'sub : A' ⊆ A)
    (hA2eq : A2 = ((A'.image φ810).image (modMap262 Ns')))
    (hprog : IsProperProg262 P R)
    (hfreeG : Freiman2HomG262 ((A'.image φ810).filter
      (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns'))
    (hfreeφ : Freiman2Hom261 A' φ810)
    (hinjMod : Set.InjOn (modMap262 Ns') ↑(A'.image φ810)) :
    ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
      Anext ⊆ box261 Nsnext ∧
      (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
        = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
      ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ) :=
  nextPack267 (Ns := Ns) hA'sub hA2eq hprog hfreeG hfreeφ hinjMod



/-- N1 in C-form is **proved** by Sub308 `exists_succMinData264C266`
(`SuccMinData264C266`: Sub297 `SuccMinData264` with `hprod` weakened by
`2^(d-1)`). -/
theorem hSuccMinC269_of_308 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} (hΓne : Γ.Nonempty)
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinData264C266 Γ.card Γ) :=
  exists_succMinData264C266 hΓne hprim





/-! ## §0. Explicit constants (278 patch: no constant fields) -/

/-- Explicit record `Css` (= Sub330 `Css271 = 78643200·C0268 + 1`,
`C0268 = 4096001`, Sub317): `78643200·4096001 + 1 = 322122625843201`
(python-verified, `sub280_arith.txt`). NOTE: Sub330's docstring prints
`322122547200001` (off by `78643200`); the definition is authoritative. -/
def Css278 : ℝ := 322122625843201

/-- Explicit record `K63 := 8·525^4·Css271 + 16`
(`525^4 = 75969140625`; python-verified equality). -/
def K63_278 : ℕ := 195771032489411167753125016

/-- Explicit record `Cprog`: dominates `Cp810 (1/512) = 28` (Sub313). -/
def Cprog278 : ℝ := 38

/-- Explicit record `Csize`: dominates `Cs810 (1/512) = 33 + log₂24 ≤ 38`
since `24 ≤ 32 = 2^5` (Sub313 `Cs810_512`, Sub347 `logb2_24_le5`). -/
def Csize278 : ℝ := 38

/-- Explicit record `C10 := 269·K63` (audit §7 amended lower bound
`269·K63 ≤ C10` for the Sub355/Sub363 `pof` route; this implies the
§4 witness bound `2·K63 ≤ C10` — see report for the discrepancy note
against the assignment parenthetical `C10 = 2·K63`). -/
def C10_278 : ℝ := 269 * (K63_278 : ℝ)

/-- Explicit record `Cd2 := 269` (audit §7 amended bound `269 ≤ Cd2`;
implies the §4 witness bound `2 ≤ Cd2`). -/
def Cd2_278 : ℝ := 269

/-- Explicit record `Cr := 0` (audit §4 witness). -/
def Cr_278 : ℝ := 0

/-- The former separate endpoint constant `CKM278 = 57` and its
record field are DELETED (279 patch): no consumption site exists
(grep: the field projection occurs nowhere); the assembly proves
`KMInput230le265 Cexpl278` modulo the remaining fields. The
necessary-constant audit retained in the previous capstone's header
(`C ≥ (ln2)⁻¹¹`, `M=2, T={0,2}`) is not reclaimed here. -/

theorem Css278_eq_Css271 : Css278 = Css271 := by
  norm_num [Css278, Css271, C0268]

theorem Css271_le_Css278 : Css271 ≤ Css278 := Css278_eq_Css271.ge

/-- `8·525^4·Css278 + 16 ≤ K63_278` (equality, python-verified). -/
theorem K63_278_ge_Css278 : 8 * (525 : ℝ) ^ 4 * Css278 + 16 ≤ (K63_278 : ℝ) := by
  norm_num [Css278, K63_278]

/-- `8·525^4·Css271 + 16 ≤ K63_278` (Sub344 `rank_allowance274` /
Sub371 `budget_fit_preserved279` input at `M = 525^4`). -/
theorem K63_278_ge525 : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63_278 : ℝ) := by
  rw [← Css278_eq_Css271]
  exact K63_278_ge_Css278

theorem C10_278_nonneg : (0 : ℝ) ≤ C10_278 := by
  unfold C10_278
  positivity

theorem Cd2_278_nonneg : (0 : ℝ) ≤ Cd2_278 := by norm_num [Cd2_278]

theorem Cr_278_nonneg : (0 : ℝ) ≤ Cr_278 := by norm_num [Cr_278]

theorem Cprog278_ge_Cp810 : Cp810 (1 / 512) ≤ Cprog278 := by
  rw [Cp810_512]
  norm_num [Cprog278]

theorem Csize278_ge_Cs810 : Cs810 (1 / 512) ≤ Csize278 := by
  rw [Cs810_512]
  have h24 := Erdos787Analytic.Sub347Red810.logb2_24_le5
  norm_num [Csize278]
  linarith

/-! ## §1. The amended record `KmInputs279` -/

/-- **Repaired DblEta field form `DblEtaRepaired278`** (278 patch):
the `DblEtaRepaired277` conclusion shape (Sub361) over a
*preserved* stage-2 witness `hh : Stage2Preserved279 A2 (1/4) X Y`
(Sub371 `Stage2Preserved279`, imported verbatim — NOT pasted, so that
Sub371's `eta_fit_preserved279` / `DparNat_pow4_le_preserved279` /
`budget_fit_preserved279` apply to the same structure), with the
explicit exponent bound `hexp` (and nonnegativity `hexp0`) that
Sub371's `525^4` budget needs, and the record constants replaced by
their explicit 278 values. The trigger is the actual pair clause
(`hh.hpair` clause 5 / `hh.hcor413_trigger`, the raw `hw2`); the
η-fit and `^4` budget conjuncts below are *theorems* at `Dpar =
hh.DparNat` (`dblEta_eta_fit_budget278` below, from
`eta_fit_preserved279` + `DparNat_pow4_le_preserved279`, the latter
via Sub344 `budget_fit274` at `M = 525^4`); the remaining field
content is the doubling witness `K` and the ∀`Δ` progression (pof)
clause. Refuted `Stage2Shape269`-only form (Sub365 `not_dblEta`) must
not be reinstated (audit §5.1, handoff §1). -/
def DblEtaRepaired278 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
          A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → 0 < hh.η → hh.η * ρ ≤ 2 →
        0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
        2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
          ≤ 522 * (d0 + 2) ^ 2 →
        ∃ (Dpar : ℕ) (K : ℝ),
          ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
          1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
                    + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))

/-- **η-fit and `525^4` budget at a preserved witness are theorems**
(Sub371 `eta_fit_preserved279` + `DparNat_pow4_le_preserved279`;
the budget is Sub344 `budget_fit274` at `M = 525^4` via Sub371
`budget_fit_preserved279`). Not field content. -/
theorem dblEta_eta_fit_budget278 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)] {A2 X Y : Finset (∀ i, ZMod (Ns' i))}
    {d0 : ℝ} (hA2 : A2.Nonempty)
    (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
      A2 (1 / 4) X Y)
    (hρpos : 0 < hh.ρ) (hηpos : 0 < hh.η) (hηρ2 : hh.η * hh.ρ ≤ 2)
    (hd0 : 0 ≤ d0)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ))
        ≤ 522 * (d0 + 2) ^ 2) :
    ((hh.DparNat : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
    (1 : ℝ) / (2 : ℝ) ^ hh.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
  ⟨Erdos787Analytic.Sub371Stage2Preserved.DparNat_pow4_le_preserved279
      hh hd0 hexp0 hexp,
    Erdos787Analytic.Sub371Stage2Preserved.eta_fit_preserved279
      hA2 hh hρpos hηpos hηρ2⟩

/-- **Strong (shape) DblEta form `DblEtaStrong278`** (REFUTED —
retained only as the refuted shape for provenance; NOT a field in
KmInputs279): Sub365 `not_dblEta` refutes the shape-only form at
`d0 = 0`, `Γ = {0}`, `A` a half-set in `ZMod p` with `p` large, and
the singleton shape pair `X = Y = {0}` (Sub365 `singleton_shape`):
the `525^4` budget forces `Dpar ≤ 2100` while η-fit needs
`2^Dpar ≥ |negSublevel|`, unbounded in `p`. The 279 record instead
uses the preserved form `DblEtaRepaired278` above (witnesses `hh`
with `k' ≥ 257` and the Cor. 4.13 ratios, for which η-fit is a
theorem — Sub371 `eta_fit_preserved279`), consumed through
`hB3stage3_279` / `lemma84_of_stage2_preserved279` at actual stage
outputs. -/
def DblEtaStrong278 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ),
          ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
          1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
                    + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))

/-- **Preserved stage-3 input** (278 replacement for the
`Stage3InputSpecific269` conclusion of `hB3stage3_277`): the same
per-pair conclusion, quantified only over pairs equipped with a
preserved witness `hh` and the explicit exponent bound. The
shape-only `Stage3InputSpecific269` (∀ pairs with
`Stage2Shape269`) is NOT claimed: it is exactly what the preserved
`hDblEta279` cannot supply (audit §5.1). -/
def Stage3InputPreserved279 {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} (rbound sbound : ℝ) : Prop :=
  ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
    (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
      A2 (1 / 4) X Y),
    hh.Γ = Γ → hh.ρ = ρ →
    0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
    2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2 →
    innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 →
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      IsProperProg262 P r'' ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
      (r'' : ℝ) ≤ rbound ∧ sbound ≤ (P.card : ℝ) ∧
      ∃ (P' : Finset (∀ i, ZMod (Ns' i))) (t : ∀ i, ZMod (Ns' i)),
        P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
        innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64

/-- **Rank-1 realisation field form `Rank1Realize278`** (278 patch):
Sub345 corrected pack consequences at the β-scale — the
`rank1_weak_successor274` conclusion data (prime `p ∈ (2N, 4N]`,
successor box `tt`, density `(μ/8)(1 + (1/64 − 1/160000))`, size
retention `2^{-loss270 · 1}·|A|`, midpoint monotonicity; β ∈
`[μ/8, μ/4]` by Sub345 `beta_bounds274`, so `β = μ` is NOT asserted)
— conjoined with the Sub351 `StepProps275` successor
(`exists_step275_of_config275` consumption shape: density `(1/4)μ`,
full `2^{-loss}` retention, rank step, midpoint monotonicity) in
the `1/2 < μ ≤ 3/4`, `μ|A| > 2` regime (the case-(b) regime of
Sub340 `Rank1RealizePack273`). REMAINING field: the weak successor
does not give the genuine `StepProps270` density clause (see
RISK278-R2 in `step277`). -/
def Rank1Realize278 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    1 / 2 < density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 3 / 4 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    (∃ (p : ℕ), p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧
      ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
        A' ⊆ box261 tt ∧
        (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
          ≤ density261 A' (box261 tt) ∧
        (2 : ℝ) ^ (-(loss270 Csize278 C10_278 Cd2_278 Cr_278 d0 1))
          * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        midCount261 A' ≤ midCount261 A ∧
        ((box261 tt).card : ℝ) ≤ 4 * ((box261 Ns).card : ℝ)) ∧
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c')

/-- **Repaired repair field form `RepairAdjusted278`** (278 patch):
Sub349 `hRepairAdjusted275` conclusions verbatim, with the site
bounds that the refutation of the literal form forced (audit §5.3):
`0 ≤ δ ≤ 1/2`, `∀ i, 3 ≤ δ·N i`, `(r:ℝ)·δ ≤ 3/8` (audit §7
`hRepair279`). REMAINING field (the bounds are not dischargeable at
every `step277` site — RISK278-R3); the niceness-(3) clause alone
is discharged under exactly these bounds by
`niceness3_at_m'_discharge278` below (Sub360). -/
def RepairAdjusted278 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    {m' : Fin r → ℕ},
    0 ≤ δ → δ ≤ 1 / 2 → (∀ i, 3 ≤ δ * (N i : ℝ)) →
    (r : ℝ) * δ ≤ 3 / 8 →
    IsNice810 δ N A₀ → (∀ i, m' i ≤ shrunkM265 δ N i) →
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2

/-- **Niceness-(3) clause at the prescribed cube `m'`, discharged**
(Sub360 `hRepairAdjusted275_discharge277`, which internally applies
`exists_v_niceness3_general277` at `p := auxP277 δ N`, with
`alignment_aux277` (alignment `2mm ≤ v810 ∧ v810 + 2mm ≤ p + 1` at
`mm ≤ shrunkM265`, under only `0 ≤ δ ≤ 1/2`; coordinates with
`mm i = 0` are singleton coordinates) and `ratio_aux277`
(`|box| / |transBox| ≥ 1/2`, i.e. `density/2 ≤ |A₀| / |transBox|`,
under `3 ≤ δ·N i` and `r·δ ≤ 3/8`)). Hypotheses are exactly the
278 site bounds. At the `step277` site `δ = (1/512)/(2r)` gives
`r·δ = 1/1024 ≤ 3/8` and `δ ≤ 1/2` (discharged in `step277`), but
`∀ i, 3 ≤ δ·Ns' i` is NOT generally available there (RISK278-R3);
the centre `v` is the averaging centre `a + v810 δ (auxP277 δ N)`,
not `paperV265` (Sub360 `niceness3_at_paperV277`). -/
theorem niceness3_at_m'_discharge278 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    ∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  Erdos787Analytic.Sub360RepairAdj.hRepairAdjusted275_discharge277
    hNice hm'le hδ0 hδle hlarge3 hrδ

/-- **Clause (7) `hvmid` at the paper centre, discharged under the
site bounds** (Sub349 `hvmid_at_adjusted275`). Centre-mismatch
flag: Sub360's niceness-(3) centre is the averaging centre
`a + v810 δ (auxP277 δ N)` with `a ∈ transBox810 N p`,
`p i = ⌊δ·N i⌋₊`, hence `v810 δ p ≈ p/2 ≪ N/2` in general and the
centre need not lie in `midBox265 δ N`; clause (7) with
`M = midBox265 δ N` is therefore proved here at `paperV265`, not
at the Sub360 centre (alignment at the averaging centre would give
`v ± 2m'` bounds only against the `p`-box, `v810 + 2m' ≤ p + 1` —
Sub360 `alignment_aux277` — not against `midBox`). Clause (8)
`hR` at `midBox` remains Sub349 downstream's hypothesis. -/
theorem hvmid_at_adjusted279 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ)) :
    ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 δ N + b - b' ∈ midBox265 δ N :=
  Erdos787Analytic.Sub349Ex73Adj.hvmid_at_adjusted275 hm'le hδ0 hlarge3

/-- **Clause (5) `hinj` at the adjusted cube, discharged modulo
`hinj` at the shrunk cube** (Sub349 `hinj_at_adjusted275`,
`cubeBox263` monotonicity). -/
theorem hinj_at_adjusted279 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hinj_shrunk : Set.InjOn (doubledPt264 N) ↑(cubeBox263 (shrunkM265 δ N))) :
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') :=
  Erdos787Analytic.Sub349Ex73Adj.hinj_at_adjusted275 hm'le hinj_shrunk

/-- **(iii-Q)-augmented W270, discharged inline** (278 patch; the
`hW270Norm277` field is DELETED): Sub362
`hW270Norm277_of_334278` proves `∀ {G} […], W270Span271Q278 (G := G)`
(`W270Span271Q278` = Sub329 `W270Span271` verbatim plus the
`(iii-Q)` hypothesis `hc1le`, Sub362W270Norm:410-430, imported
verbatim). The un-augmented `W270Span271` field is refuted
(audit §5.2) and is not claimed anywhere below; in particular
Sub340 `hRank1High273` (which takes the un-augmented form and
discards `hQ`) is no longer invoked by `step277`. Threading
`hc1le` through a genuine-density successor remains open
(RISK278-W270). -/
theorem w270Span271Q278_discharged :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub362W270Norm.W270Span271Q278 (G := G) :=
  Erdos787Analytic.Sub362W270Norm.hW270Norm277_of_334278


/-- **PNT threshold for the Roth discharge** (Sub376
`prime_large281`): some `N0` (Mathlib PNT `ε = 1/4` small gaps,
maximised with Sub369's `4*B279*(B279+1)`) such that every
`N ≥ N0` has a prime `p ∈ (2N, (5/2)N]`. Noncomputable choice; the
prime-supply part of Sub376's conditional Roth discharge is
discharged by `hprime279`, leaving only the small-range
disjunction as record content (component of `hRothInputs279`). -/
noncomputable def N0_279 : ℕ :=
  Classical.choose Erdos787Analytic.Sub376RothDichotomy.prime_large281

theorem hprime279 : ∀ N : ℕ, N0_279 ≤ N →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 3 * N ∧
      (p : ℝ) ≤ 5 * (N : ℝ) / 2 ∧
        4 * Erdos787Analytic.Sub369Rank2Red.B279
          * (Erdos787Analytic.Sub369Rank2Red.B279 + 1) ≤ N :=
  Classical.choose_spec Erdos787Analytic.Sub376RothDichotomy.prime_large281

/-- **Small-range Roth input** (Sub376 conditional-discharge
`hsmall` hypothesis verbatim at the 278 constants, threshold
`N0_279`): below the PNT threshold, `ManyPropsWeak (1/4)` or a
Sub361 `StepProps270` successor. Sub376 `small281_of_roth271`
shows it follows from Sub329 `RothInput271`; no unconditional
proof is known. REMAINING (component of `hRothInputs279`). -/
def SmallRoth279 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    Ns 0 < N0_279 →
    Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
    ∃ c', Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c'

/-- Sub361 `StepProps270` successor is a local `StepProps270`
successor: identical fields, `loss270` formulas identical after
unfolding (Sub376 `loss361_eq_loss269281` route). -/
theorem stepProps270_local_of_361279 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (hc' : Erdos787Analytic.Sub361Capstone6.StepProps270 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') :
    StepProps270 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc'
  refine ⟨h1, h2, h3, ?_, h5⟩
  show (2 : ℝ) ^ (-(loss270 Csize278 C10_278 Cd2_278 Cr_278 d0 1))
      * (A.card : ℝ) ≤ (c'.2.2.card : ℝ)
  have hloss : loss270 Csize278 C10_278 Cd2_278 Cr_278 d0 1
      = Erdos787Analytic.Sub361Capstone6.loss270 Csize278 C10_278 Cd2_278
        Cr_278 d0 1 := by
    simp only [loss270, Erdos787Analytic.Sub361Capstone6.loss270]
  rw [hloss]
  exact h4

/-- **Record `KmInputs279`** (279 patch): NO constant parameters and
NO constant fields — `K63_278`, `Cprog278`, `Csize278`, `C10_278`
(`= 269·K63_278`), `Cd2_278` (`= 269`), `Cr_278` (`= 0`), `Css278`
are the explicit definitions of §0, and every proved constant
inequality is a theorem there, not a field. Deleted fields:
endpoint KM field (unconsumed — no projection site anywhere; the
assembly proves `KMInput230le265 Cexpl278` modulo the remaining
fields); shape-only DblEta field (refuted, Sub365 — see
`DblEtaStrong278` docstring); genuine-realisation-pack field
(replaced by its `Rank1High273` conclusion field `hRank1High279`;
`rank1High273_of_pack279` records the pack route via Sub362
`dens_gain_of_Q278` at the pack's (iii-Q) clause, and
`realize278_discharge279` the Sub374 amended pack, whose
β-identification mismatch is documented there). (iii-W270) is
discharged in Q-augmented form (Sub362,
`w270Span271Q278_discharged`) — no W270 field. Remaining fields
(6 fields, 8 atomic inputs): `hRank1FormStrong279`,
`hRothInputs279` (3-conjunct Sub376 package, consumed via
`rothInput281_of_279`), `hRank1High279`, `hRepair279`,
`hDblEta279` (preserved-witness form), `hBudget279` (522-exponent
bound at preserved witnesses). -/
structure KmInputs279 where
  /-- Strong threshold, `#{large} = 1`: Sub343 `Rank1FormStrong274`
  verbatim. REMAINING. -/
  hRank1FormStrong279 : Rank1FormStrong274
  /-- Rank-1 `μ ≤ 1/2` genuine-successor package (Sub376 conditional
  Roth discharge inputs at the 278 constants): prime packaging +
  Bohr size (`PackagingInput281`; no sibling packaging deliverable
  exists in-tree or in scratch as of this patch), dom
  spectrum/Many dichotomy (`DomInput281`:
  `specFourth ≥ 3589/512 ∨ Many(1/4)` — Sub377 proves only the
  amended StepProps275-scale dom input, not this genuine-scale
  form), and the small-range disjunction below `N0_279`
  (`SmallRoth279`; prime supply itself is discharged, `hprime279`).
  REMAINING (3 atomic inputs). -/
  hRothInputs279 :
    Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
        (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      ∧ Erdos787Analytic.Sub376RothDichotomy.DomInput281 ∧ SmallRoth279
  /-- Genuine high-density rank-1 outcome (`μ > 1/2`): Sub340
  `Rank1High273` verbatim at the explicit constants (`κ = 1/18`
  many or genuine `StepProps269` successor). Restated at the
  consumption level: from the genuine pack this is
  `rank1High273_of_pack279` (Sub362 `dens_gain_of_Q278` at (iii-Q));
  Sub374's amended pack (β ∈ [μ/8, μ/4]) cannot give the genuine
  density — see `realize278_discharge279`. REMAINING. -/
  hRank1High279 : Rank1High273 (K63 := K63_278) (Csize := Csize278)
    (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
  /-- Prescribed-cube repair: Sub349 `hRepairAdjusted275` verbatim
  (no site bounds, as consumed at the `step277` site
  `δ = (1/512)/(2r)` where `3 ≤ δ·N i` is unavailable). Under the
  bounds `0 ≤ δ ≤ 1/2`, `3 ≤ δ·N i`, `r·δ ≤ 3/8`: clause (10)
  niceness-(3) is `niceness3_at_m'_discharge278` (Sub360, at the
  averaging centre `a + v810 δ (auxP277 δ N)`, not `paperV265`),
  clause (7) at `paperV265` is `hvmid_at_adjusted279` (Sub349),
  clause (5) modulo shrunk-cube `hinj` is `hinj_at_adjusted279`;
  clause (8) `hR` and the centre mismatch remain inside this
  field. REMAINING. -/
  hRepair279 : Erdos787Analytic.Sub349Ex73Adj.hRepairAdjusted275
  /-- Preserved-witness DblEta: `DblEtaRepaired278` above (Sub371
  `Stage2Preserved279` witnesses, exponent hypotheses, `525^4`
  budget, doubling, η-fit, ∀`Δ` Pof at the explicit constants).
  Consumed via `hB3stage3_279` + `lemma84_of_stage2_preserved279`
  at actual stage outputs (Sub371
  `actual_stage_outputs_preserved279`). REMAINING. -/
  hDblEta279 : DblEtaRepaired278
  /-- Exponent budget at preserved witnesses: the `522·(d0+2)^2`
  bound hypothesised in `DblEtaRepaired278` /
  `Stage3InputPreserved279` (Sub371 `budget_fit_preserved279`
  conditional form), for every preserved witness at every setup.
  REMAINING. -/
  hBudget279 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
      {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
        A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ → 0 ≤ d0 →
      0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
        + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
      2 * hh.d * (hh.k' : ℝ) + 1
        + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
        ≤ 522 * (d0 + 2) ^ 2


/-- **Roth outcome from the record** (Sub376 conditional discharge
at the 278 constants; prime supply `hprime279` discharged by Sub376
`prime_large281`): genuine `ManyPropsWeak (1/4)` or Sub361
`StepProps270` successor in the `μ ≤ 1/2` non-diagonal regime.
¬dom case: Sub293 off-spectrum gain + packaging successor
(`not_dom_step270_of_packaging281`); dom case: spectrum gain at
`specFourth ≥ 3589/512` + packaging, or Many (`DomInput281`). -/
theorem rothInput281_of_279 (h : KmInputs279) :
    Erdos787Analytic.Sub376RothDichotomy.RothInput281 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) :=
  Erdos787Analytic.Sub376RothDichotomy.hRothInput278_discharge281
    h.hRothInputs279.1 h.hRothInputs279.2.1 N0_279 hprime279
    h.hRothInputs279.2.2

noncomputable def Closs278 : ℝ :=
  CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278
    + C10_278 + Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))
    + Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) + 1



/-- Total exponent coefficient in `2^{-(C0total278·D^12)}` (278:
explicit-constant formula — `CtotalS272 K63_278 40` plus the stage-3
terms at `C10_278, Cd2_278, Cr_278`; NOT a rational numeral, since
`CtotalS272` involves `Real.log 2` and `Cstep265` — see
`C0total278_eq_278` and the report §4).
terminal many-progressions loss + density term `D` + twice the
total size loss `2·n·Closs·D^11`. -/
noncomputable def C0total278 : ℝ :=
  CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 + 2
    + 2 * Cstep265 * Closs278

/-- **The assembled KM constant**:
`Cexpl278 = C0total278 · 3^12 / (log 2)^11`
(`531441 = 3^12`; the `4096·C₀·(ln 2)⁻¹¹` shape of the task, with
`4096 = 2^12` replaced by the cruder `3^12` from
`d0+2 ≤ 3·log(2M/|T|)/log 2`). -/
noncomputable def Cexpl278 : ℝ :=
  C0total278 * 531441 / (Real.log 2) ^ 11

set_option maxHeartbeats 1600000 in
/-- **Sub351 `Rank1Form275` discharged in-copy** (weak route, modulo
record signs): Sub351 `hRank1Form275`. NOT used in `step277`: its
successor is `StepProps275` (density `(1/4)μ`), which does not fit
the `StepProps270` chain (`seqCfg277`); `step277` uses the strong
route (`hRothInput278` / `rank1High273_of_pack279`, genuine
`StepProps269` successors). Recorded as the discharged form of the
assignment's `hRank1Form275`-field. -/
theorem hRank1Form275_discharged278
    (h : KmInputs279) :
    Erdos787Analytic.Sub351Rank1Form.Rank1Form275 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) :=
  Erdos787Analytic.Sub351Rank1Form.hRank1Form275 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg

/-- **`Rank1High273` from a genuine realisation pack** (Sub340
`hRank1High273` proof with the `(iii-W270)` input replaced by the
discharged Sub362 `dens_gain_of_Q278` at the pack's `(iii-Q)`
clause `hQ`): `κ = 1/18` many or genuine `StepProps269` successor
for `μ > 1/2`. This is the (iii-Q) consumption route: the
hypothesis `(1/32) ≤ (|X|/|S|)·τ₀²/2` is the pack's `hQ`, supplied
to `dens_gain_of_Q278` — no (unaugmented, refuted) `W270Span271`
field is needed (Sub362 audit). The record keeps this theorem's
conclusion as the field `hRank1High279`. -/
theorem rank1High273_of_pack279
    (hpack : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)) :
    Rank1High273 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) := by
  intro d0 hd0 Ns A hsub hdens hμgt
  by_cases hμ3q : (3 / 4 : ℝ) ≤ density261 A (box261 Ns)
  · exact Or.inl (many18_of_density_ge_3q273 hsub hμ3q)
  · have hμle34 : density261 A (box261 Ns) ≤ 3 / 4 := (not_le.mp hμ3q).le
    have _hβ64 : density261 A (box261 Ns) ≤ 64 / 65 :=
      beta_le_64_65_of_le_3q273 hμle34
    by_cases hsmall : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (many18_of_small273 hsmall)
    · obtain ⟨𝔊, k, γ, ρ, hρ0, hρ2, hreg, hdpos, S, X, hS, hX, hXB, χ, hχact,
          τ0, hτ0pos, hτ014, hτ0coeff, hlink, ρ', hρ'pos, hρ'ge, hρ'le, hreg',
          hβid, hQ, hBsize, hpack⟩ :=
        hpack hd0 hsub hdens hμgt hμle34 (not_le.mp hsmall)
      obtain ⟨x', hx'gain⟩ :=
        Erdos787Analytic.Sub362W270Norm.dens_gain_of_Q278 γ hρ0 hρ2 hreg hdpos
          hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink hQ hρ'pos hρ'ge hρ'le
          hreg'
      rw [hβid] at hx'gain
      obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ := hpack x'
      have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
      have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
        by_contra hc
        push_neg at hc
        have h0 : ((box261 Ns).card : ℝ) = 0 :=
          le_antisymm hc (Nat.cast_nonneg _)
        have hμ0 : density261 A (box261 Ns) = 0 := by
          unfold density261
          rw [h0, div_zero]
        linarith [hμpos, hμ0.le]
      have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
        rw [hboxcard]
        exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ'pos.le⟩
      exact Or.inr (exists_step_of_abstract_gain272 hd0 hx'gain hAsub hAcard
        hboxcard hboxNs hboxTt hBsize hmid)

/-- **Amended realisation pack discharged** (Sub374
`hRank1Realize278_discharge281` at the 278 constants): β-bounds
`μ/8 ≤ β ≤ μ/4` with `τ0 = 1/4`, weak β-scale successor and Sub351
`StepProps275` successor. MISMATCH (Sub374 `mismatch281`): the
genuine pack clause `β = μ` is false for the prime realisation
(`β ≤ μ/4 < μ`), the (iii-Q) clause is tight (`τ0 = 1/4`,
`|X|/|S| = 1`), and the β-scale gain `β(1+1/64)` cannot reach the
genuine `(1+1/1024)μ` density of `StepProps269/270` (the
`StepProps275` successor has density `(1/4)μ`). Hence the amended
pack does NOT discharge the genuine field nor feed `step277`'s
`StepProps270` chain; the record field is the genuine conclusion
`Rank1High273` (proved from the genuine pack by
`rank1High273_of_pack279` above). -/
theorem realize278_discharge279 :
    Erdos787Analytic.Sub374Realize278.Rank1Realize278Amended281
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) :=
  Erdos787Analytic.Sub374Realize278.hRank1Realize278_discharge281

/-- Strengthened `hK63ge` at `Css271` (Sub344 `rank_allowance274`
input at `M = 525^4`): from the record's `hK63ge` (at `Css278`) and
`Css271 ≤ Css278`. -/
theorem hK63ge525_of_KmInputs279
    (h : KmInputs279) :
    8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63_278 : ℝ) := by
  have hh1 : (8 : ℝ) * (525 : ℝ) ^ 4 * Css271
      ≤ 8 * (525 : ℝ) ^ 4 * Css278 :=
    mul_le_mul_of_nonneg_left Css271_le_Css278 (by positivity)
  linarith [K63_278_ge_Css278, hh1]




/-! ## §1.5. Strong-threshold bridges (Sub343/Sub338/Sub341 consumption) -/

/-- Local `Rbound270` is Sub335's `Rmax272` (same formula). -/
theorem Rbound277_eq_Rmax272 (K63 : ℕ) (D : ℝ) :
    Rbound270 K63 D = Rmax272 K63 D := by
  unfold Rbound270 Rmax272 Acoef272
  ring

/-- Local `Rbound270` is Sub342's `Rbound270` (used in Sub343's
`Cprog274`/`Csize274` definitions). -/
theorem Rbound277_eq_Rbound342 (K63 : ℕ) (D : ℝ) :
    Rbound270 K63 D
      = Erdos787Analytic.Sub342Capstone2.Rbound270 K63 D := by
  unfold Rbound270
  unfold Erdos787Analytic.Sub342Capstone2.Rbound270
  ring

theorem Rbound277_ge_one {K63 : ℕ} {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    (1 : ℝ) ≤ Rbound270 K63 D := by
  unfold Rbound270
  have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63 : ℝ) := by
    have hh := mul_nonneg Cstep265_nonneg (Nat.cast_nonneg K63)
    linarith
  have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (1 + Cstep265 * (K63 : ℝ)) * D ^ 9 :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)

/-- **Patched field discharged**: `hTboundS270` holds unconditionally
by Sub338 `log_T271Strong273_le273` (all `r`, hence `r ≥ 2`). -/
theorem hTboundS270_discharged277 :
    ∀ r : ℕ, 2 ≤ r →
      Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) :=
  fun r _ => log_T271Strong273_le273 r

theorem Cprog274_nonneg277 {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (0 : ℝ) ≤ Cprog274 K63 d0 := by
  have hR1 : (1 : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) := by
    rw [Rbound270_eq_Rmax272_274]
    exact Rmax272_ge_one K63 (by linarith)
  exact cpUBS272_nonneg (by norm_num) hR1

theorem Csize274_nonneg277 {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (0 : ℝ) ≤ Csize274 K63 d0 := by
  have hR1 : (1 : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) := by
    rw [Rbound270_eq_Rmax272_274]
    exact Rmax272_ge_one K63 (by linarith)
  exact csUBS272_nonneg (by norm_num) hR1

/-- `Csize274 ≤ Cprog274` (used in the rank-`r' = 0` nice-branch case
of `step277`): `csUBS272 40 R - cpUBS272 40 R
= -5 + logb2 24 - logb2 R - (40/log2)·log(R+2) ≤ 0` for `R ≥ 1`,
using `logb2 24 ≤ logb2 32 = 5`. -/
theorem Csize274_le_Cprog274_277 {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    Csize274 K63 d0 ≤ Cprog274 K63 d0 := by
  unfold Csize274 Cprog274 cpUBS272 csUBS272
  have hR1 : (1 : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) := by
    rw [Rbound270_eq_Rmax272_274]
    exact Rmax272_ge_one K63 (by linarith)
  have hlogbR : (0 : ℝ) ≤ Real.logb 2
      (Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2)) :=
    Real.logb_nonneg (by norm_num) hR1
  have hlogb24 : Real.logb 2 (24 : ℝ) ≤ 5 := by
    have hmono : Real.logb 2 (24 : ℝ) ≤ Real.logb 2 (32 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have h32 : Real.logb 2 (32 : ℝ) = 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hlognn : (0 : ℝ) ≤ Real.log
      (Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) + 2) :=
    Real.log_nonneg (by linarith)
  have hcoef : (0 : ℝ) ≤ (40 : ℝ) / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hterm : (0 : ℝ) ≤ ((40 : ℝ) / Real.log 2)
      * Real.log (Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) + 2) :=
    mul_nonneg hcoef hlognn
  have heq : (2 * (40 : ℝ) / Real.log 2)
        * Real.log (Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) + 2)
      = 2 * (((40 : ℝ) / Real.log 2)
        * Real.log (Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) + 2)) := by
    ring
  rw [heq]
  linarith [hlogbR, hlogb24, hterm]

/-- The patched field alone supplies the `d0`-dependent progression
domination (Sub341 generic domination at the instance rank). -/
theorem Cp271S274_le_Cprog274_of_KmInputs279
    
    (h : KmInputs279)
    {d0 : ℝ} {r : ℕ} (hr2 : 2 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63_278 (d0 + 2)) :
    Cp271S274 r ≤ Cprog274 K63_278 d0 := by
  have hrbound342 : (r : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63_278 (d0 + 2) := by
    rw [← Rbound277_eq_Rbound342]
    exact hrbound
  exact Erdos787Analytic.Sub341D12.cp271T_le_cpUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (hTboundS270_discharged277 r hr2) (by omega) hrbound342

/-- Size version from the patched field. -/
theorem Cs271S274_le_Csize274_of_KmInputs279
    
    (h : KmInputs279)
    {d0 : ℝ} {r : ℕ} (hr2 : 2 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63_278 (d0 + 2)) :
    Cs271S274 r ≤ Csize274 K63_278 d0 := by
  have hrbound342 : (r : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63_278 (d0 + 2) := by
    rw [← Rbound277_eq_Rbound342]
    exact hrbound
  exact Erdos787Analytic.Sub341D12.cs271T_le_csUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (hTboundS270_discharged277 r hr2) (by omega) hrbound342

/-- **(276) `hRed273` discharged**: Sub348 `hRed273_of_variant`
(Sub347 `reduced810Form272_variant`, signature match verbatim).
The record field `hRed273` above can be supplied by this theorem;
the local `reduced810Form272_277_to_342` converter of Sub275 is
deleted (the variant form does not imply Sub342's fixed-constant
`Reduced810Form272`). -/
theorem hRed273_discharged276 : Reduced810Form273 :=
  Erdos787Analytic.Sub348Red273.hRed273_of_variant

/-- At rank 1 the `Csize` coefficient of `loss270` is irrelevant
(`logb 2 1 = 0`), so a record-`Csize` rank-1 step is a
`Csize274`-step and vice versa. -/
theorem stepProps270_rank1_Csize_irrel {K63 : ℕ} {C10 Cd2 Cr C1 C2 d0 : ℝ}
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (hh : StepProps270 (K63 := K63) (Csize := C1) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 ⟨1, Ns, A⟩ c') :
    StepProps270 (K63 := K63) (Csize := C2) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  refine ⟨h1, h2, h3, ?_, h5⟩
  have heq : loss270 C2 C10 Cd2 Cr d0 1 = loss270 C1 C10 Cd2 Cr d0 1 := by
    simp [loss270]
  show (2 : ℝ) ^ (-(loss270 C2 C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (c'.2.2.card : ℝ)
  rw [heq]
  exact h4

theorem CtotalS272_ge_two277 (K63 : ℕ) : (2 : ℝ) ≤ CtotalS272 K63 40 := by
  unfold CtotalS272
  have t1 : (0 : ℝ) ≤ CpCoefS272 K63 40 * Acoef272 K63 * Lb272 K63 :=
    mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
      (Acoef272_nonneg K63)) (Lb272_nonneg K63)
  have t2 : (0 : ℝ) ≤ 2 * Cstep265 * CsCoefS272 K63 40 * Acoef272 K63
      * Lb272 K63 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      Cstep265_nonneg) (CsCoefS272_nonneg (by norm_num)))
      (Acoef272_nonneg K63)) (Lb272_nonneg K63)
  linarith

/-- `C0total278` expanded against `CtotalS272`: the difference is
exactly twice the step bound times the stage-3 record terms (the
terms of `loss270` absent from `totalLossS272`). -/
theorem C0total278_eq_278 
    (h : KmInputs279) :
    C0total278 = CtotalS272 K63_278 40 + 2 * Cstep265
      * (C10_278 + Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))
        + Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
          (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) + 1) := by
  unfold C0total278 CtotalS272 Closs278
  ring

theorem CtotalS272_le_C0total278_278 
    (h : KmInputs279) :
    CtotalS272 K63_278 40 ≤ C0total278 := by
  rw [C0total278_eq_278 h]
  have hlog2nn : (0 : ℝ) ≤ Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by
      have hh := mul_nonneg Cstep265_nonneg (Nat.cast_nonneg K63_278)
      linarith)
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg (Nat.cast_nonneg _)
  have ht1 : (0 : ℝ) ≤ Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ)) :=
    mul_nonneg Cd2_278_nonneg (by linarith)
  have ht2 : (0 : ℝ) ≤ Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
      (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) :=
    mul_nonneg (mul_nonneg Cr_278_nonneg (by linarith)) (add_nonneg hlog2nn h9)
  have ht3 : (0 : ℝ) ≤ 2 * Cstep265
      * (C10_278 + Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))
        + Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
          (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      (by linarith [ht1, ht2, C10_278_nonneg])
  linarith [ht3]

/-- **Exponent-12 existential (Sub343 form)**: `∃ C, ∀ d0 ≥ 0,
totalLossS272 K63_278 40 d0 ≤ C·(d0+2)^12`, from Sub343
`kmExponent12_uncond274`. -/
theorem exponent12_277 {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLossS272 K63 40 d0 ≤ C * (d0 + 2) ^ 12 := by
  obtain ⟨C, hC⟩ := kmExponent12_uncond274 (K63 := K63)
  exact ⟨C, fun d0 hd0 => (hC d0 hd0).1⟩

/-- Total-loss bound at the record coefficient `C0total278`
(Sub343 `final_arith274_inst` at `CtotalS272`, weakened by
`CtotalS272_le_C0total278_278`). -/
theorem totalLossS272_le_C0total278_277
    (h : KmInputs279)
    {d0 : ℝ} (hd0 : 0 ≤ d0) :
    totalLossS272 K63_278 40 d0 ≤ C0total278 * (d0 + 2) ^ 12 :=
  le_trans (final_arith274_inst hd0)
    (mul_le_mul_of_nonneg_right (CtotalS272_le_C0total278_278 h)
      (pow_nonneg (by linarith) 12))


/-! ## §2. Dischargers for the proved fields -/

/-- `Css269 = 12·C0268 + 1 ≤ Css271 = 78643200·C0268 + 1`
(`C0268 = 4096001 ≥ 0`, Sub317). -/
theorem Css269_le_Css271 : Css269 ≤ Css271 := by
  rw [Css269_eq269]
  unfold Css271
  have hC0 : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have h1 : (12 : ℝ) * C0268 ≤ 78643200 * C0268 :=
    mul_le_mul_of_nonneg_right (by norm_num) hC0
  linarith

/-- **N3′ discharged**: `RelTransfer267 (1/64) (1/32)` verbatim,
Sub310 `relTransfer267_one_div_64`. -/
theorem relTransfer270_proved {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ) :=
  relTransfer267_one_div_64

/-- Dichotomy form from the `hRel270` field (Sub310
`rel_dichotomy267_of_transfer267` at the field). -/
theorem relPerStep270_of_relTransfer270
    (hRel : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ))
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    RelPerStep270 (G := G) := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  exact rel_dichotomy267_of_transfer267 (hRel (G := G)) γ hρ0 hρ2
    hreg hdpos hS hX hXB χ hχact hτ0pos hτ014 hτ0coeff hlink hc1le hVrel

/-- **B1 discharged at record `Css`**: Sub326
`hB1ss51_discharge269` (at `Css269`, via Sub317 `ss51_unconditional268`
at `C0268 = 4096001`) weakened to any `Css ≥ Css269`. -/
theorem hB1ss51_270_of_326 {Css : ℝ} (hCss : Css269 ≤ Css) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
        ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      (M.card : ℝ) ≤ (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp := by
  intro G _ _ _ Γ₀ ρ0 A M L k ε Dpar hρ0 hρ2 hreg hdpos hA hM hL hε0
    hkle hεge hKex hηfit hEta
  obtain ⟨Dexp, hle, hSS⟩ := hB1ss51_discharge269 hρ0 hρ2 hreg hdpos hA hM
    hL hε0 hkle hεge hKex hηfit hEta
  exact ⟨Dexp, le_trans hle
    (mul_le_mul_of_nonneg_right hCss (pow_nonneg (by positivity) 6)), hSS⟩

/-- Alternative budget route (Sub318 `budget_threshold269`, `C0268 = 4096001`):
at `d0 ≥ 142` the `ε = 1/2`-scale allowance fits `(d0+2)^8` even at unit
coefficient. Not needed for the `Css271`/`K63` form of `step277`
(`rank_allowance271` absorbs it), recorded for the patch. -/
theorem budget_threshold270 {d0 : ℝ} (hd0 : 142 ≤ d0) :
    2 * (48 * C0268 * (d0 + 2) ^ 4 + 1) + 4 * Real.log 2 ≤ (d0 + 2) ^ 8 :=
  budget_threshold269 hd0

/-- **Prime supply discharged**: Sub324 `hPrimeSupply270_of_309`
verbatim (the `hPrime270` field form). -/
theorem hPrime270_proved (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
      A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
      (∀ i, X₀ ≤ δ * (Ns i : ℝ) → OddPrimeInInterval δ (Ns i)) ∧
      (∀ i, δ * (Ns i : ℝ) < X₀ → SliceFixedAt Ns A i) ∧
      ((∀ i, X₀ ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns) :=
  hPrimeSupply270_of_309 r

/-- **Smoothing, bounded-`p` form discharged** (Sub315
`smoothing810_268`): at `2r'δ ≤ 1/512` the `ε' = 2r'δ` form with
factor `(1 - ε'/2)` implies the `(1 - (1/512)/2)` bound by density
monotonicity. Extra hypotheses vs Sub331's ∀-form: `3 ≤ pᵢ`,
`(pᵢ+1) ≤ δ·Ns'ᵢ`, `δ ≤ 1/40`, `r'δ ≤ 1/1024` (exactly the
`prop810810268_discharged` bounded range). -/
theorem hSmooth270_bounded_proved {r' : ℕ} {Ns' : Fin r' → ℕ}
    {A' : Finset (Fin r' → ℤ)} {δ : ℝ} {p : Fin r' → ℕ}
    (hA' : A' ⊆ box261 Ns') (hN : ∀ i, 0 < Ns' i) (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i)
    (hpsucc : ∀ i, (p i : ℝ) + 1 ≤ δ * (Ns' i : ℝ))
    (hεrel : (r' : ℝ) * δ ≤ 1 / 1024) :
    SmoothingInput810 δ (1 / 512) Ns' A' p := by
  have hsm := (smoothing810_268 (δ := δ) (ε := 2 * (r' : ℝ) * δ)
    (Ns := Ns') (p := p) (A := A') hA' hN hδ0 hδle hp3 hpsucc
    (by ring)).1
  intro A'' hA''
  obtain ⟨h1, h2⟩ := hsm A'' hA''
  have hε'le : (1 - (1 / 512 : ℝ) / 2) ≤ 1 - (2 * (r' : ℝ) * δ) / 2 := by
    linarith
  have hdnn : (0 : ℝ) ≤ density261 A'' (box261 Ns') := density261_nonneg _ _
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hε'le hdnn) h1,
    le_trans (mul_le_mul_of_nonneg_right hε'le hdnn) h2⟩

/-- **Alignment, bounded-`p` form discharged** (Sub315
`alignment810_268`): `0 ≤ δ ≤ 1/40`, `3 ≤ pᵢ`. -/
theorem hAlign270_bounded_proved {r' : ℕ} {δ : ℝ} {p : Fin r' → ℕ}
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    AlignmentInput810 δ p :=
  alignment810_268 hδ0 hδle hp3

/-- **Ex73 shrunk-cube width case discharged** (Sub304
`exists_regular_bohr_eq_doubledCube_shrunk266` verbatim): exact
Bohr equality for `shrunkM265 δ Ns'` under the pairwise width
hypothesis and `12 ≤ δ·Ns'ᵢ`. -/
theorem hEx73_shrunk_of_width270 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)] (hr' : 0 < r')
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (Ns' i : ℝ))
    (hwidth : ∀ i j,
      ((100 * (r' : ℝ) + 1) / (100 * (r' : ℝ) - 1)) *
          sliceLo266 Ns' (shrunkM265 δ Ns') i <
        sliceHi266 Ns' (shrunkM265 δ Ns') j) :
    ∃ ρ' : ℝ, doubledCube263 Ns' (shrunkM265 δ Ns')
        = bohrSet (gamma265 Ns') ρ' ∧
      IsRegularBohr (gamma265 Ns') ρ' ∧
      inSliceInterval266 Ns' (shrunkM265 δ Ns') ρ' ∧
      (gamma265 Ns').card = r' :=
  exists_regular_bohr_eq_doubledCube_shrunk266 hr' hprime hδ0 hδle hlarge hwidth

/-- **Ex73 sandwich discharged unconditionally** (Sub301
`exists_regular_bohr_sandwich265` verbatim): regular radius with
inclusions `doubledCube(shrunkM) ⊆ Bohr(γ,ρ') ⊆ doubledCube(upperM)`.
The unconditional replacement for the exact form (report §5). -/
theorem hEx73_sandwich270_proved {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) :
    ∃ ρ' : ℝ, Real.pi * δ / 6 ≤ ρ' ∧ ρ' ≤ Real.pi * δ / 3 ∧
      IsRegularBohr (gamma265 Ns') ρ' ∧
      doubledCube263 Ns' (shrunkM265 δ Ns') ⊆ bohrSet (gamma265 Ns') ρ' ∧
      bohrSet (gamma265 Ns') ρ' ⊆
        doubledCube263 Ns' (bohrUpperM265 ρ' Ns') ∧
      (∀ i, ((bohrUpperM265 ρ' Ns' i : ℕ) : ℝ) ≤
        Real.pi * δ * (Ns' i : ℝ) / 12 + 1) ∧
      (gamma265 Ns').card = r' :=
  exists_regular_bohr_sandwich265 hprime hδ0 hδle

/-- The ∀-`p` alignment form of the old `hAlign270`/`hRed270` fields is
false (Sub315 `not_forall_alignment810_268`, `p ≡ 0`): the old
`KmInputs279` record is therefore empty. Recorded here as evidence
for the bounded-`p` amendment `KmInputs279`. -/
theorem not_hAlign270_forall272 :
    ¬ ∀ {r' : ℕ} {δ : ℝ}, ∀ p : Fin r' → ℕ, AlignmentInput810 δ p := by
  intro hh
  exact not_forall_alignment810_268 (r := 1) (by norm_num) 0
    (fun p => hh (r' := 1) (δ := 0) p)

/-- **Sub331 `Reduced810Form270` discharged (vacuously)**: its ∀-`p`
alignment premise is false (`not_forall_alignment810_268` at
`r' ≥ 2`), so the implication holds by `absurd`. This discharges
the old `hRed270` field literally, but is useless downstream
(feeding it still consumes the false ∀-`p` alignment); the usable
amended form is `Reduced810Form273` (Sub348, above). -/
theorem reduced810Form270_proved272 : Reduced810Form270 := by
  intro r' r Ns' A' _hr'2 _hrle _hsub _hprime _hsmooth halign
  exact absurd halign (not_forall_alignment810_268 (by omega) _)

/-! ## §1.6. Generalised factor lemmas at the variant constants (276) -/

/-- Excess of variant constant over fixed constant, absorbed by margin. -/
theorem variant_excess_le276 {r r' : ℕ} {C : ℝ}
    (hr2 : 2 ≤ r) (hr'2 : 2 ≤ r') (hr'le : r' ≤ r) (hC : 14 ≤ C) :
    2 * Real.logb 2 ((r : ℝ) / (r' : ℝ)) * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
      ≤ C * ((r : ℝ) * Real.logb 2 (r : ℝ)
          - (r' : ℝ) * Real.logb 2 (r' : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
  have hr'leR : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
  have ha1 : (1 : ℝ) ≤ Real.logb 2 (r' : ℝ) := logb2_ge_one271 hr'2
  have hab : Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    logb2_mono271 hr'pos hr'leR
  have ha0 : (0 : ℝ) ≤ Real.logb 2 (r' : ℝ) := by linarith
  have hΔnn : (0 : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ)
      - (r' : ℝ) * Real.logb 2 (r' : ℝ) := by
    have h := mul_le_mul hr'leR hab ha0 hrpos.le
    linarith
  have hlog2d9 := Real.log_two_gt_d9
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  have hdivle : Real.logb 2 ((r : ℝ) / (r' : ℝ))
      ≤ ((r : ℝ) / (r' : ℝ) - 1) / Real.log 2 := by
    unfold Real.logb
    exact div_le_div_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos hrpos hr'pos)) hlog2pos.le
  have hmul : 2 * Real.logb 2 ((r : ℝ) / (r' : ℝ))
        * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
      ≤ 2 * (((r : ℝ) / (r' : ℝ) - 1) / Real.log 2)
        * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) := by
    have hXnn : (0 : ℝ) ≤ (r' : ℝ) * Real.logb 2 (r' : ℝ) :=
      mul_nonneg hr'pos.le ha0
    have h2le : 2 * Real.logb 2 ((r : ℝ) / (r' : ℝ))
        ≤ 2 * (((r : ℝ) / (r' : ℝ) - 1) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hdivle (by norm_num)
    exact mul_le_mul_of_nonneg_right h2le hXnn
  have heq : 2 * (((r : ℝ) / (r' : ℝ) - 1) / Real.log 2)
        * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
      = (2 / Real.log 2) * (((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ)) := by
    field_simp
  have hsuba : ((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ)
      ≤ (r : ℝ) * Real.logb 2 (r : ℝ) - (r' : ℝ) * Real.logb 2 (r' : ℝ) := by
    have h1 : ((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ)
        ≤ ((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r : ℝ) :=
      mul_le_mul_of_nonneg_left hab (by linarith)
    have h3 : (0 : ℝ) ≤ (r' : ℝ)
        * (Real.logb 2 (r : ℝ) - Real.logb 2 (r' : ℝ)) :=
      mul_nonneg hr'pos.le (by linarith)
    linarith [h1, h3]
  have hcoeff : 2 / Real.log 2 ≤ 14 := by
    rw [div_le_iff₀ hlog2pos]
    linarith
  have hXnn : (0 : ℝ) ≤ ((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ) :=
    mul_nonneg (by linarith) ha0
  calc 2 * Real.logb 2 ((r : ℝ) / (r' : ℝ))
        * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
      ≤ (2 / Real.log 2)
          * (((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ)) := by
        rw [← heq]; exact hmul
    _ ≤ 14 * (((r : ℝ) - (r' : ℝ)) * Real.logb 2 (r' : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff hXnn
    _ ≤ 14 * ((r : ℝ) * Real.logb 2 (r : ℝ)
          - (r' : ℝ) * Real.logb 2 (r' : ℝ)) :=
        mul_le_mul_of_nonneg_left hsuba (by norm_num)
    _ ≤ C * ((r : ℝ) * Real.logb 2 (r : ℝ)
          - (r' : ℝ) * Real.logb 2 (r' : ℝ)) :=
        mul_le_mul_of_nonneg_right hC hΔnn

theorem factor_many_gen276 {r r' : ℕ} {T P Cprog : ℝ}
    (hr2 : 2 ≤ r) (hr'2 : 2 ≤ r') (hr'le : r' ≤ r)
    (hPpos : 0 < P)
    (hPlog : Real.logb 2 P ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T))
    (hT1 : 1 ≤ 1024 * (r : ℝ) * T)
    (hCprog_le : Cprog ≤ Erdos787Analytic.Sub347Red810.Cp272_512 r r') :
    (r : ℝ) ^ (-(Cp271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Cprog * (r' : ℝ))) / P ^ 2 := by
  have hvar : (r : ℝ) ^ (-(Cp271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ)))
        / P ^ 2 := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
      Real.logb_nonneg (by norm_num) hT1
    have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
    have haL : Real.logb 2 (1024 * (r : ℝ) * T) ≤
        Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ) :=
      le_mul_of_one_le_right ha0 hL1
    have h2 : 2 * Real.logb 2 P ≤
        (2 * (r : ℝ)) * (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left haL
        (show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity)
      linarith [hPlog, hmul]
    have hexcess := variant_excess_le276 hr2 hr'2 hr'le
      (C := Cp810 (1 / 512)) (by rw [Cp810_512]; norm_num)
    have hΔexpand : Cp810 (1 / 512)
          * ((r : ℝ) * Real.logb 2 (r : ℝ)
            - (r' : ℝ) * Real.logb 2 (r' : ℝ))
        = Cp810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ))
          - Cp810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) := by ring
    have hCp272expand : Erdos787Analytic.Sub347Red810.Cp272_512 r r'
          * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
        = Cp810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
          + 2 * Real.logb 2 ((r : ℝ) / (r' : ℝ))
            * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) := by
      unfold Erdos787Analytic.Sub347Red810.Cp272_512
      ring
    have hexp : Erdos787Analytic.Sub347Red810.Cp272_512 r r'
          * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) + 2 * Real.logb 2 P ≤
        Cp271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by
      have h3 : Cp271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) =
          Cp810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) +
            (2 * (r : ℝ)) *
              (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (r : ℝ) := by
        unfold Cp271; ring
      have hrbnn : (0 : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ) :=
        mul_nonneg hrpos.le (le_trans zero_le_one hL1)
      rw [h3, hCp272expand]
      linarith [hexcess, hΔexpand, h2, hrbnn]
    have eP : (P : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 * Real.logb 2 P) := by
      rw [show (2 : ℝ) * Real.logb 2 P = Real.logb 2 P * ((2 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hPpos, Real.rpow_natCast]
    rw [rpow_eq265 hrpos, rpow_eq265 hr'pos, eP,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [hexp]
  refine le_trans hvar ?_
  have hr'1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (show 1 ≤ r' by omega)
  have hnum : (r' : ℝ)
        ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ)))
      ≤ (r' : ℝ) ^ (-(Cprog * (r' : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hr'1
    have hmul : Cprog * (r' : ℝ)
        ≤ Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ) :=
      mul_le_mul_of_nonneg_right hCprog_le (Nat.cast_nonneg _)
    linarith
  exact div_le_div_of_nonneg_right hnum (pow_pos hPpos 2).le

theorem factor_size_gen276 {r r' : ℕ} {T P Csize : ℝ}
    (hr2 : 2 ≤ r) (hr'2 : 2 ≤ r') (hr'le : r' ≤ r)
    (hPpos : 0 < P)
    (hPlog : Real.logb 2 P ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T))
    (hT1 : 1 ≤ 1024 * (r : ℝ) * T)
    (hCsize_le : Csize ≤ Erdos787Analytic.Sub347Red810.Cs272_512 r r') :
    (r : ℝ) ^ (-(Cs271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Csize * (r' : ℝ))) / P := by
  have hvar : (r : ℝ) ^ (-(Cs271 r T * (r : ℝ))) ≤
      (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ)))
        / P := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (show 0 < r' by omega)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T) :=
      Real.logb_nonneg (by norm_num) hT1
    have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
    have haL : Real.logb 2 (1024 * (r : ℝ) * T) ≤
        Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ) :=
      le_mul_of_one_le_right ha0 hL1
    have h2 : Real.logb 2 P ≤
        (r : ℝ) * (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left haL hrpos.le
      linarith [hPlog, hmul]
    have hCs14 : (14 : ℝ) ≤ Cs810 (1 / 512) := by
      rw [Cs810_512]
      have h24 : (0 : ℝ) ≤ Real.logb 2 24 :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      linarith
    have hexcess := variant_excess_le276 hr2 hr'2 hr'le
      (C := Cs810 (1 / 512)) hCs14
    have hΔexpand : Cs810 (1 / 512)
          * ((r : ℝ) * Real.logb 2 (r : ℝ)
            - (r' : ℝ) * Real.logb 2 (r' : ℝ))
        = Cs810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ))
          - Cs810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) := by ring
    have hCs272expand : Erdos787Analytic.Sub347Red810.Cs272_512 r r'
          * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
        = Cs810 (1 / 512) * ((r' : ℝ) * Real.logb 2 (r' : ℝ))
          + 2 * Real.logb 2 ((r : ℝ) / (r' : ℝ))
            * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) := by
      unfold Erdos787Analytic.Sub347Red810.Cs272_512
      ring
    have hexp : Erdos787Analytic.Sub347Red810.Cs272_512 r r'
          * ((r' : ℝ) * Real.logb 2 (r' : ℝ)) + Real.logb 2 P ≤
        Cs271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by
      have h3 : Cs271 r T * ((r : ℝ) * Real.logb 2 (r : ℝ)) =
          Cs810 (1 / 512) * ((r : ℝ) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) *
              (Real.logb 2 (1024 * (r : ℝ) * T) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (r : ℝ) := by
        unfold Cs271; ring
      have hrbnn : (0 : ℝ) ≤ (r : ℝ) * Real.logb 2 (r : ℝ) :=
        mul_nonneg hrpos.le (le_trans zero_le_one hL1)
      rw [h3, hCs272expand]
      linarith [hexcess, hΔexpand, h2, hrbnn]
    have eP : (P : ℝ) = (2 : ℝ) ^ (Real.logb 2 P) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hPpos).symm
    rw [rpow_eq265 hrpos, rpow_eq265 hr'pos, eP,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [hexp]
  refine le_trans hvar ?_
  have hr'1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast (show 1 ≤ r' by omega)
  have hnum : (r' : ℝ)
        ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ)))
      ≤ (r' : ℝ) ^ (-(Csize * (r' : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hr'1
    have hmul : Csize * (r' : ℝ)
        ≤ Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ) :=
      mul_le_mul_of_nonneg_right hCsize_le (Nat.cast_nonneg _)
    linarith
  exact div_le_div_of_nonneg_right hnum hPpos.le

/-- **Small-branch discharger, amended bounded-`p` form**: for
every configuration at rank `r ≥ 2`, `Prop810Outcome810` at
ε = 1/512 with the enlarged explicit constants
`Cp271 r (T271 r)`, `Cs271 r (T271 r)`, modulo exactly
`Reduced810Form273` (Sub348; bounded-`p` smoothing/alignment
premises, proved inline below from the Sub315 wrappers
`hSmooth270_bounded_proved`/`hAlign270_bounded_proved` at
the application site: `δ = delta269 r ≤ 1/40`, `r'·δ ≤ 1/1024`
from `r' ≤ r`) and `Rank1Form270` (only when `#{large} = 1`).
Proof is Sub331 `hProp810_272` verbatim with the ∀-`p`
smoothing/alignment hypotheses replaced by those wrappers and
the factor transfer at the variant constants
(`factor_many_gen276`/`factor_size_gen276` at
`Cp272_512 r r'`/`Cs272_512 r r'`).
No prime-supply hypothesis at the original configuration:
the partition at the monotone threshold `T271 r` supplies it
at the reduced rank. -/
theorem hProp810_272 (hRed : Reduced810Form273)
    (hRank1 : Rank1Form270 (fun r => Cp271 r (T271 r))
      (fun r => Cs271 r (T271 r))) :
    ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271 r (T271 r)) (Cs271 r (T271 r)) := by
  intro r Ns A hr2 hAsub
  classical
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hAsub
    have hrpos : 0 < r := by omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271 r := one_le_1024_mul_T271 hrpos
    -- partition + simultaneous slice fixing of the small coordinates
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hAsub hNpos
        (smallCoords271 (delta269 r) (T271 r) Ns)
    -- reduced data
    set r' := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271 r) Ns} with hr'def
    set Ared := slice.image (dropCoord271 (delta269 r) (T271 r) Ns) with hAreddef
    have hr'le : r' ≤ r := by
      rw [hr'def]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i => i ∉ smallCoords271 (delta269 r) (T271 r) Ns)
    have hfreeDrop : Freiman2Hom261 slice (dropCoord271 (delta269 r) (T271 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn (dropCoord271 (delta269 r) (T271 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    have hcardAredR : ((Ared).card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared ⊆ box261 (Nsred271 (delta269 r) (T271 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hAsub (hslice_sub ha)
    -- the small product and its positivity / log bound
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < ∏ i, (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
        then (Ns i : ℝ) else 1) :=
      Finset.prod_pos (fun i _ => hfacpos i)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T271 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP : Real.logb 2 (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
          then (Ns i : ℝ) else 1) ≤
        (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
      rw [logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2 (if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
              then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small271 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- density does not decrease under fixing+dropping (factor 1)
    have hlargepos : (0 : ℝ) < ∏ j, (Nsred271 (delta269 r) (T271 r) Ns j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns) ≤
        density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns, box_card_cast271 (Nsred271 (delta269 r) (T271 r) Ns),
        prod_split271 (delta269 r) (T271 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤
        (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns then (Ns i : ℝ) else 1) *
          (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    rcases (show r' = 0 ∨ r' = 1 ∨ 2 ≤ r' by omega) with h0 | h1 | h2r'
    · -- r' = 0: every coordinate is small; direct many-progressions.
      have hallS : ∀ i, i ∈ smallCoords271 (delta269 r) (T271 r) Ns := by
        intro i
        by_contra hi
        have hpos : 0 < r' := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      have hNsle : ∀ i, (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T271 r := fun i =>
        ns_le_of_small271 hrpos (mem_smallCoords271.mp (hallS i))
      have hprodle : (∏ i, (Ns i : ℝ)) ≤ (1024 * (r : ℝ) * T271 r) ^ r := by
        calc (∏ i, (Ns i : ℝ)) ≤ ∏ _i : Fin r, (1024 * (r : ℝ) * T271 r) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hNsle i)
          _ = (1024 * (r : ℝ) * T271 r) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hAcardle : (A.card : ℝ) ≤ (1024 * (r : ℝ) * T271 r) ^ r := by
        have h1 : (A.card : ℝ) ≤ ((box261 Ns).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAsub
        rw [box_card_cast271 Ns] at h1
        exact le_trans h1 hprodle
      have hBTpos : (0 : ℝ) < 1024 * (r : ℝ) * T271 r := lt_of_lt_of_le one_pos hT1
      have hkey : (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
          ((1024 * (r : ℝ) * T271 r) ^ r) ≤ 1 := by
        have eB : ((1024 * (r : ℝ) * T271 r) ^ r) =
            (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r)) := by
          rw [mul_comm ((r : ℝ)) (Real.logb 2 (1024 * (r : ℝ) * T271 r)),
            Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hBTpos, Real.rpow_natCast]
        have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
        have hCpnn : (0 : ℝ) ≤ Cp271 r (T271 r) := Cp271_nonneg271 hT1
        have hAge : Real.logb 2 (1024 * (r : ℝ) * T271 r) ≤ Cp271 r (T271 r) := by
          unfold Cp271
          linarith [Cp810_512_nonneg, ha0]
        have hexp : -((Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) ≤ 0 := by
          have hmul1 : Real.logb 2 (1024 * (r : ℝ) * T271 r) * (r : ℝ) ≤
              Cp271 r (T271 r) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hAge hrR.le
          have hmul2 : Cp271 r (T271 r) * (r : ℝ) ≤
              (Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hCpnn hrR.le) hL1
          have hcomm : (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r) =
              Real.logb 2 (1024 * (r : ℝ) * T271 r) * (r : ℝ) := mul_comm _ _
          linarith [hmul1, hmul2, hcomm.le]
        rw [rpow_eq265 hrR, eB, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ^ (-((Cp271 r (T271 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
              (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271 r))
            ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 := Real.rpow_zero 2
      have hμA : density261 A (box261 Ns) * (A.card : ℝ) ≤
          (1024 * (r : ℝ) * T271 r) ^ r := by
        have h := mul_le_mul (density261_le_one hAsub) hAcardle
          (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      unfold Prop810Outcome810
      left
      calc (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
            density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          = ((r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ)))) *
              (density261 A (box261 Ns) * (A.card : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ ((r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ)))) *
              ((1024 * (r : ℝ) * T271 r) ^ r) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμA (Real.rpow_nonneg hrR.le _))
              (Nat.cast_nonneg _)
        _ ≤ 1 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _)
        _ ≤ ((midCount261 A : ℕ) : ℝ) := by
            have hdiag : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast card_le_midCount271 A
            simpa using hdiag
    · -- r' = 1: the isolated rank-1 interface.
      have h1' : Fintype.card
          {i // i ∉ smallCoords271 (delta269 r) (T271 r) Ns} = 1 := by
        rw [← hr'def]; exact h1
      exact hRank1 hr2 hAsub hNpos h1'
    · -- r' ≥ 2: reduced outcome + transfer back.
      have hPrimeRed : PrimeSupply810 (delta269 r)
          (Nsred271 (delta269 r) (T271 r) Ns) := by
        refine (X0fam271_spec r').2 (delta269 r) _ fun j => ?_
        have hiS := (largeEquiv271 (delta269 r) (T271 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact le_trans (X0fam271_le_T271 hr'le) hTle
      have hδnn : (0 : ℝ) ≤ delta269 r := by
        unfold delta269
        positivity
      have hδle40 : delta269 r ≤ 1 / 40 := by
        have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        unfold delta269
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hrR) (by norm_num)]
        linarith
      have hNsredpos : ∀ j, 0 < Nsred271 (delta269 r) (T271 r) Ns j :=
        fun j => hNpos _
      have hεrel272 : (r' : ℝ) * delta269 r ≤ 1 / 1024 := by
        have hr'leR : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
        have hrne' : (r : ℝ) ≠ 0 := hrR.ne'
        have heq : (r' : ℝ) * delta269 r = (r' : ℝ) / (1024 * (r : ℝ)) := by
          unfold delta269
          rw [mul_div_assoc', mul_one_div, div_div]
          congr 1
          ring
        rw [heq, div_le_iff₀ (mul_pos (by norm_num) hrR)]
        linarith
      have hRedOut := hRed (r' := r') (R := r) h2r' hr'le hAredsub hPrimeRed
        (fun p _hbounds hpsucc hp3 =>
          hSmooth270_bounded_proved hAredsub hNsredpos hδnn hδle40 hp3 hpsucc
            hεrel272)
        (fun p _hbounds hp3 =>
          hAlign270_bounded_proved hδnn hδle40 hp3)
      unfold Outcome270 at hRedOut
      rcases hRedOut with hmany | hsecond
      · -- many progressions transfer (subset monotonicity of midCount)
        have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
          exact_mod_cast midCount_image_eq271 hfreeDrop
            (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
        have hfac := factor_many_gen276 hr2 h2r' hr'le hPpos hlogP hT1 (le_refl _)
        unfold Prop810Outcome810
        left
        calc (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
              density261 A (box261 Ns) * (A.card : ℝ) ^ 2
            = (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
                (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) ^ (-(Cp271 r (T271 r) * (r : ℝ))) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hrR.le _)
              have hsq : (A.card : ℝ) ^ 2 ≤
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hAleP 2
              calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                      ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                        then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                    mul_le_mul hμred hsq (pow_nonneg (Nat.cast_nonneg _) _)
                      (density261_nonneg _ _)
                _ = (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                      then (Ns i : ℝ) else 1) ^ 2 *
                      (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                        (Ared.card : ℝ) ^ 2) := by ring
          _ ≤ (((r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ)))) /
                (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hfac
                (mul_nonneg (pow_nonneg hPpos.le _)
                  (mul_nonneg (density261_nonneg _ _)
                    (pow_nonneg (Nat.cast_nonneg _) _)))
          _ = (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ))) *
                density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) *
                (Ared.card : ℝ) ^ 2 := by
              have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                  then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
              field_simp
          _ ≤ ((midCount261 Ared : ℕ) : ℝ) := hmany
          _ = ((midCount261 slice : ℕ) : ℝ) := hmidEq
          _ ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast midCount261_mono hslice_sub
      · obtain ⟨r'', Ns'', Ared'', φred, hAred''sub, hφredbox, hφredfree,
            hr''le, hsizeRed, hbranchRed⟩ := hsecond
        -- pull the reduced subset back to the slice
        set A'orig := slice.filter
          (fun a => dropCoord271 (delta269 r) (T271 r) Ns a ∈ Ared'') with hA'origdef
        have hA'orig_sub_slice : A'orig ⊆ slice := Finset.filter_subset _ _
        have himageDrop : A'orig.image (dropCoord271 (delta269 r) (T271 r) Ns) =
            Ared'' := by
          apply Finset.Subset.antisymm
          · intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact (Finset.mem_filter.mp ha).2
          · intro b hb
            have hbAred := hAred''sub hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbAred
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩
        have hcardOrigR : ((A'orig).card : ℝ) = ((Ared'').card : ℝ) := by
          have himg := Finset.card_image_of_injOn
            (s := A'orig) (f := dropCoord271 (delta269 r) (T271 r) Ns)
            (hinjDrop.mono (Finset.coe_subset.mpr hA'orig_sub_slice))
          rw [himageDrop] at himg
          exact_mod_cast himg.symm
        have hφorigfree : Freiman2Hom261 A'orig
            (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns) :=
          Freiman2Hom261.comp261 (hfreeDrop.restrict261 hA'orig_sub_slice)
            (by rw [himageDrop]; exact hφredfree)
        have hsizeOrig : (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) * (A.card : ℝ) ≤
            ((A'orig).card : ℝ) := by
          have hfac := factor_size_gen276 hr2 h2r' hr'le hPpos hlogP hT1 (le_refl _)
          calc (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) * (A.card : ℝ)
              ≤ (r : ℝ) ^ (-(Cs271 r (T271 r) * (r : ℝ))) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hAleP (Real.rpow_nonneg hrR.le _)
            _ ≤ (((r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ)))) /
                  (∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1)) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac (mul_nonneg hPpos.le (Nat.cast_nonneg _))
            _ = (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ))) * (Ared.card : ℝ) := by
                have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271 r) Ns
                    then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
                field_simp
            _ ≤ ((Ared'').card : ℝ) := hsizeRed
            _ = ((A'orig).card : ℝ) := hcardOrigR.symm
        have himageφ : A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns) =
            Ared''.image φred := by
          rw [← Finset.image_image, himageDrop]
        have hbranchOrig :
            (((1 - 5 * (1 / 512)) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns''
                (A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271 r) Ns)))
            ∨ ((1 + (1 / 512) / 2) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ))) := by
          rcases hbranchRed with ⟨hdensret, hNice⟩ | hdensinc
          · refine Or.inl ⟨?_, ?_⟩
            · calc (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                  ≤ (1 - 5 * (1 / 512 : ℝ)) *
                      density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) :=
                    mul_le_mul_of_nonneg_left hμred (by norm_num)
                _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensret
                _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                    rw [hcardOrigR]
            · rw [himageφ]
              exact hNice
          · refine Or.inr ?_
            calc (1 + (1 / 512 : ℝ) / 2) * density261 A (box261 Ns)
                ≤ (1 + (1 / 512 : ℝ) / 2) *
                    density261 Ared (box261 (Nsred271 (delta269 r) (T271 r) Ns)) :=
                  mul_le_mul_of_nonneg_left hμred (by norm_num)
              _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensinc
              _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                  rw [hcardOrigR]
        unfold Prop810Outcome810
        refine Or.inr ⟨r'', Ns'', A'orig, φred ∘ dropCoord271 (delta269 r) (T271 r) Ns,
          hA'orig_sub_slice.trans hslice_sub, ?_, hφorigfree, le_trans hr''le hr'le,
          hsizeOrig, hbranchOrig⟩
        intro a ha
        show φred (dropCoord271 (delta269 r) (T271 r) Ns a) ∈ box261 Ns''
        exact hφredbox _ (Finset.mem_filter.mp ha).2

/-- **(276) Small-branch discharger at the strong threshold, variant
constants**: Sub343 `hProp810_strong274` verbatim with
`T271 r ↦ T271Strong273 r` (partition, drop, reduced sides), prime
supply at the reduced rank from Sub338 `X0S273_spec273` +
`X0S273_le_T271Strong273_274`, modulo Sub348 `Reduced810Form273`
and `Rank1FormStrong274`; the drop-coordinate transfer uses
`factor_many_gen276`/`factor_size_gen276` at `Cp272_512 r r'`/
`Cs272_512 r r'` in place of Sub331 `factor_many271`/`factor_size271`. -/
theorem hProp810_strong276 (hRed : Reduced810Form273)
    (hRank1 : Rank1FormStrong274) :
    ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271S274 r) (Cs271S274 r) := by
  show ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271 r (T271Strong273 r))
        (Cs271 r (T271Strong273 r))
  intro r Ns A hr2 hAsub
  classical
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hAsub
    have hrpos : 0 < r := by omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r := one_le_1024_mul_T271Strong274 hrpos
    -- partition + simultaneous slice fixing of the small coordinates
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hAsub hNpos
        (smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    -- reduced data
    set r' := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} with hr'def
    set Ared := slice.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) with hAreddef
    have hr'le : r' ≤ r := by
      rw [hr'def]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i => i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    have hfreeDrop : Freiman2Hom261 slice (dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn (dropCoord271 (delta269 r) (T271Strong273 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    have hcardAredR : ((Ared).card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared ⊆ box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hAsub (hslice_sub ha)
    -- the small product and its positivity / log bound
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < ∏ i, (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
        then (Ns i : ℝ) else 1) :=
      Finset.prod_pos (fun i _ => hfacpos i)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP : Real.logb 2 (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
          then (Ns i : ℝ) else 1) ≤
        (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
      rw [logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2 (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
              then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- density does not decrease under fixing+dropping (factor 1)
    have hlargepos : (0 : ℝ) < ∏ j, (Nsred271 (delta269 r) (T271Strong273 r) Ns j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns) ≤
        density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns, box_card_cast271 (Nsred271 (delta269 r) (T271Strong273 r) Ns),
        prod_split271 (delta269 r) (T271Strong273 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤
        (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns then (Ns i : ℝ) else 1) *
          (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    rcases (show r' = 0 ∨ r' = 1 ∨ 2 ≤ r' by omega) with h0 | h1 | h2r'
    · -- r' = 0: every coordinate is small; direct many-progressions.
      have hallS : ∀ i, i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns := by
        intro i
        by_contra hi
        have hpos : 0 < r' := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      have hNsle : ∀ i, (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r := fun i =>
        ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp (hallS i))
      have hprodle : (∏ i, (Ns i : ℝ)) ≤ (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        calc (∏ i, (Ns i : ℝ)) ≤ ∏ _i : Fin r, (1024 * (r : ℝ) * T271Strong273 r) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hNsle i)
          _ = (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hAcardle : (A.card : ℝ) ≤ (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        have h1 : (A.card : ℝ) ≤ ((box261 Ns).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAsub
        rw [box_card_cast271 Ns] at h1
        exact le_trans h1 hprodle
      have hBTpos : (0 : ℝ) < 1024 * (r : ℝ) * T271Strong273 r := lt_of_lt_of_le one_pos hT1
      have hkey : (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
          ((1024 * (r : ℝ) * T271Strong273 r) ^ r) ≤ 1 := by
        have eB : ((1024 * (r : ℝ) * T271Strong273 r) ^ r) =
            (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)) := by
          rw [mul_comm ((r : ℝ)) (Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)),
            Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hBTpos, Real.rpow_natCast]
        have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
        have hCpnn : (0 : ℝ) ≤ Cp271 r (T271Strong273 r) := Cp271_nonneg271 hT1
        have hAge : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) ≤ Cp271 r (T271Strong273 r) := by
          unfold Cp271
          linarith [Cp810_512_nonneg, ha0]
        have hexp : -((Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) ≤ 0 := by
          have hmul1 : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) * (r : ℝ) ≤
              Cp271 r (T271Strong273 r) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hAge hrR.le
          have hmul2 : Cp271 r (T271Strong273 r) * (r : ℝ) ≤
              (Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hCpnn hrR.le) hL1
          have hcomm : (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) =
              Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) * (r : ℝ) := mul_comm _ _
          linarith [hmul1, hmul2, hcomm.le]
        rw [rpow_eq265 hrR, eB, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ^ (-((Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
              (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r))
            ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 := Real.rpow_zero 2
      have hμA : density261 A (box261 Ns) * (A.card : ℝ) ≤
          (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        have h := mul_le_mul (density261_le_one hAsub) hAcardle
          (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      unfold Prop810Outcome810
      left
      calc (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
            density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          = ((r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ)))) *
              (density261 A (box261 Ns) * (A.card : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ ((r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ)))) *
              ((1024 * (r : ℝ) * T271Strong273 r) ^ r) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμA (Real.rpow_nonneg hrR.le _))
              (Nat.cast_nonneg _)
        _ ≤ 1 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _)
        _ ≤ ((midCount261 A : ℕ) : ℝ) := by
            have hdiag : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast card_le_midCount271 A
            simpa using hdiag
    · -- r' = 1: the isolated rank-1 interface.
      have h1' : Fintype.card
          {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} = 1 := by
        rw [← hr'def]; exact h1
      exact hRank1 hr2 hAsub hNpos h1'
    · -- r' ≥ 2: reduced outcome + transfer back.
      have hPrimeRed : PrimeSupply810 (delta269 r)
          (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
        refine (X0S273_spec273 r').2 (delta269 r) _ fun j => ?_
        have hiS := (largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact le_trans (X0S273_le_T271Strong273_274 hr'le) hTle
      have hδnn : (0 : ℝ) ≤ delta269 r := by
        unfold delta269
        positivity
      have hδle40 : delta269 r ≤ 1 / 40 := by
        have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        unfold delta269
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hrR) (by norm_num)]
        linarith
      have hNsredpos : ∀ j, 0 < Nsred271 (delta269 r) (T271Strong273 r) Ns j :=
        fun j => hNpos _
      have hεrel272 : (r' : ℝ) * delta269 r ≤ 1 / 1024 := by
        have hr'leR : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
        have hrne' : (r : ℝ) ≠ 0 := hrR.ne'
        have heq : (r' : ℝ) * delta269 r = (r' : ℝ) / (1024 * (r : ℝ)) := by
          unfold delta269
          rw [mul_div_assoc', mul_one_div, div_div]
          congr 1
          ring
        rw [heq, div_le_iff₀ (mul_pos (by norm_num) hrR)]
        linarith
      have hRedOut := hRed (r' := r') (R := r) h2r' hr'le hAredsub hPrimeRed
        (fun p _hbounds hpsucc hp3 =>
          hSmooth270_bounded_proved hAredsub hNsredpos hδnn hδle40 hp3 hpsucc
            hεrel272)
        (fun p _hbounds hp3 =>
          hAlign270_bounded_proved hδnn hδle40 hp3)
      unfold Outcome270 at hRedOut
      rcases hRedOut with hmany | hsecond
      · -- many progressions transfer (subset monotonicity of midCount)
        have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
          exact_mod_cast midCount_image_eq271 hfreeDrop
            (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
        have hfac := factor_many_gen276 hr2 h2r' hr'le hPpos hlogP hT1 (le_refl _)
        unfold Prop810Outcome810
        left
        calc (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
              density261 A (box261 Ns) * (A.card : ℝ) ^ 2
            = (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
                (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hrR.le _)
              have hsq : (A.card : ℝ) ^ 2 ≤
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hAleP 2
              calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                      ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                        then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                    mul_le_mul hμred hsq (pow_nonneg (Nat.cast_nonneg _) _)
                      (density261_nonneg _ _)
                _ = (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                      then (Ns i : ℝ) else 1) ^ 2 *
                      (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                        (Ared.card : ℝ) ^ 2) := by ring
          _ ≤ (((r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ)))) /
                (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hfac
                (mul_nonneg (pow_nonneg hPpos.le _)
                  (mul_nonneg (density261_nonneg _ _)
                    (pow_nonneg (Nat.cast_nonneg _) _)))
          _ = (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cp272_512 r r' * (r' : ℝ))) *
                density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                (Ared.card : ℝ) ^ 2 := by
              have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
              field_simp
          _ ≤ ((midCount261 Ared : ℕ) : ℝ) := hmany
          _ = ((midCount261 slice : ℕ) : ℝ) := hmidEq
          _ ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast midCount261_mono hslice_sub
      · obtain ⟨r'', Ns'', Ared'', φred, hAred''sub, hφredbox, hφredfree,
            hr''le, hsizeRed, hbranchRed⟩ := hsecond
        -- pull the reduced subset back to the slice
        set A'orig := slice.filter
          (fun a => dropCoord271 (delta269 r) (T271Strong273 r) Ns a ∈ Ared'') with hA'origdef
        have hA'orig_sub_slice : A'orig ⊆ slice := Finset.filter_subset _ _
        have himageDrop : A'orig.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) =
            Ared'' := by
          apply Finset.Subset.antisymm
          · intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact (Finset.mem_filter.mp ha).2
          · intro b hb
            have hbAred := hAred''sub hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbAred
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩
        have hcardOrigR : ((A'orig).card : ℝ) = ((Ared'').card : ℝ) := by
          have himg := Finset.card_image_of_injOn
            (s := A'orig) (f := dropCoord271 (delta269 r) (T271Strong273 r) Ns)
            (hinjDrop.mono (Finset.coe_subset.mpr hA'orig_sub_slice))
          rw [himageDrop] at himg
          exact_mod_cast himg.symm
        have hφorigfree : Freiman2Hom261 A'orig
            (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
          Freiman2Hom261.comp261 (hfreeDrop.restrict261 hA'orig_sub_slice)
            (by rw [himageDrop]; exact hφredfree)
        have hsizeOrig : (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) * (A.card : ℝ) ≤
            ((A'orig).card : ℝ) := by
          have hfac := factor_size_gen276 hr2 h2r' hr'le hPpos hlogP hT1 (le_refl _)
          calc (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) * (A.card : ℝ)
              ≤ (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hAleP (Real.rpow_nonneg hrR.le _)
            _ ≤ (((r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ)))) /
                  (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1)) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac (mul_nonneg hPpos.le (Nat.cast_nonneg _))
            _ = (r' : ℝ) ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 r r' * (r' : ℝ))) * (Ared.card : ℝ) := by
                have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
                field_simp
            _ ≤ ((Ared'').card : ℝ) := hsizeRed
            _ = ((A'orig).card : ℝ) := hcardOrigR.symm
        have himageφ : A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns) =
            Ared''.image φred := by
          rw [← Finset.image_image, himageDrop]
        have hbranchOrig :
            (((1 - 5 * (1 / 512)) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns''
                (A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns)))
            ∨ ((1 + (1 / 512) / 2) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ))) := by
          rcases hbranchRed with ⟨hdensret, hNice⟩ | hdensinc
          · refine Or.inl ⟨?_, ?_⟩
            · calc (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                  ≤ (1 - 5 * (1 / 512 : ℝ)) *
                      density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
                    mul_le_mul_of_nonneg_left hμred (by norm_num)
                _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensret
                _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                    rw [hcardOrigR]
            · rw [himageφ]
              exact hNice
          · refine Or.inr ?_
            calc (1 + (1 / 512 : ℝ) / 2) * density261 A (box261 Ns)
                ≤ (1 + (1 / 512 : ℝ) / 2) *
                    density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
                  mul_le_mul_of_nonneg_left hμred (by norm_num)
              _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensinc
              _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                  rw [hcardOrigR]
        unfold Prop810Outcome810
        refine Or.inr ⟨r'', Ns'', A'orig, φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns,
          hA'orig_sub_slice.trans hslice_sub, ?_, hφorigfree, le_trans hr''le hr'le,
          hsizeOrig, hbranchOrig⟩
        intro a ha
        show φred (dropCoord271 (delta269 r) (T271Strong273 r) Ns a) ∈ box261 Ns''
        exact hφredbox _ (Finset.mem_filter.mp ha).2


/-- **(276) `hRed273` consumption, Sub348 form**: the record field
`h.hRed273` at bounded-`p` premises with `R ≤ Rbound270 K63 (d0+2)`
gives `Outcome270` at `Cprog274 K63 d0`/`Csize274 K63 d0` — Sub348
`hRed273_consumption` (variant outcome ⇒ `Cprog274` outcome via
`outcome270_mono273` and the `Cp272_512 ≤ Cprog274` domination
corollaries there). This is the reduced-rank consumption; the
original-rank `Prop810Outcome810` form consumed by `step277` is
`hProp810_277_of_record` above (transfer at variant constants,
then monotonicity at the original rank). -/
theorem hRed273_outcome270_276 
    (h : KmInputs279)
    {d0 : ℝ} {r' R : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
    (hr'2 : 2 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63_278 (d0 + 2))
    (hsub : A' ⊆ box261 Ns')
    (hprime : PrimeSupply810 (delta269 R) Ns')
    (hsmooth : ∀ p : Fin r' → ℕ,
      (∀ i, delta269 R * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, (p i : ℝ) + 1 ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      SmoothingInput810 (delta269 R) (1 / 512) Ns' A' p)
    (halign : ∀ p : Fin r' → ℕ,
      (∀ i, delta269 R * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      AlignmentInput810 (delta269 R) p) :
    Outcome270 Ns' A' (1 / 512) (delta269 R)
      (Cprog274 K63_278 d0) (Csize274 K63_278 d0) := by
  have hRbound342 : (R : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63_278 (d0 + 2) := by
    rw [← Rbound277_eq_Rbound342]
    exact hRbound
  exact Erdos787Analytic.Sub348Red273.hRed273_consumption hr'2 hrR hRbound342
    (hRed273_discharged276 hr'2 hrR hsub hprime hsmooth halign)

/-- **(276) Discharged consumption form**: same conclusion with no
record hypothesis — Sub348 `hRed273_consumption_of_premises`
(its proof applies `hRed273_of_variant`, i.e. Sub347
`reduced810Form272_variant`, then `hRed273_consumption`). -/
theorem hRed273_consumption_discharged276 {K63 : ℕ} {d0 : ℝ}
    {r' R : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
    (hr'2 : 2 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hsub : A' ⊆ box261 Ns')
    (hprime : PrimeSupply810 (delta269 R) Ns')
    (hsmooth : ∀ p : Fin r' → ℕ,
      (∀ i, delta269 R * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, (p i : ℝ) + 1 ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      SmoothingInput810 (delta269 R) (1 / 512) Ns' A' p)
    (halign : ∀ p : Fin r' → ℕ,
      (∀ i, delta269 R * (Ns' i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      AlignmentInput810 (delta269 R) p) :
    Outcome270 Ns' A' (1 / 512) (delta269 R)
      (Cprog274 K63 d0) (Csize274 K63 d0) := by
  have hRbound342 : (R : ℝ)
      ≤ Erdos787Analytic.Sub342Capstone2.Rbound270 K63 (d0 + 2) := by
    rw [← Rbound277_eq_Rbound342]
    exact hRbound
  exact Erdos787Analytic.Sub348Red273.hRed273_consumption_of_premises
    hr'2 hrR hRbound342 hsub hprime hsmooth halign

/-- **B2′ consumption at the `d0`-dependent constants (276)**:
the local strong discharger `hProp810_strong276` (copy of Sub343
`hProp810_strong274` with the variant `Reduced810Form273` outcome
and `factor_many_gen276`/`factor_size_gen276` transfer, modulo
`hRed273`/`Rank1FormStrong274`) at the enlarged strong constants
`Cp271S274`/`Cs271S274`, then Sub313 `outcome_mono` with domination
at the instance rank by `Cprog274`/`Csize274` from the record's
`hTboundS270` field (Sub341 generic domination, as in Sub275).
The reduced-rank form of this consumption (variant outcome ⇒
`Outcome270` at `Cprog274`/`Csize274` directly, Sub348
`hRed273_consumption`) is `hRed273_outcome270_276` below. -/
theorem hProp810_277_of_record 
    (h : KmInputs279)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hrbound : (r : ℝ) ≤ Rbound270 K63_278 (d0 + 2))
    (hr2 : 2 ≤ r) (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) (Cprog274 K63_278 d0) (Csize274 K63_278 d0) :=
  outcome_mono (by omega)
    (Cp271S274_le_Cprog274_of_KmInputs279 h hr2 hrbound)
    (Cs271S274_le_Csize274_of_KmInputs279 h hr2 hrbound)
    (hProp810_strong276 hRed273_discharged276 h.hRank1FormStrong279 hr2 hsub)

/-- **B3 stage-3 assembly discharged** (old `hB3stage3_270` field):
statement verbatim from the Sub336 field, plus the record
inequalities `Css271 ≤ Css278`, `512·Css278+16 ≤ K63_278` (giving
`512·Css271+16 ≤ K63_278`). Proof: per stage-2 pair, the strong-Pof
component of the (remaining) `hDblEta` argument supplies
`Dpar,K` (doubling for `X`, (Eta), η-fit) and a proper
progression `P` inside every produced Bohr set with rank/size
bounds; Sub330 `h85_package271` at `(X,Y,-F)`, `ε85 = 1/512`,
`Css271` (via Sub317 Ss51 directly, no `Dpar ≥ 510`) produces
`Δ,ρ'` and the `4·(1/512)`-scale invariance; Sub320
`stage3_translate_of_h85_16` with trigger `≤ 1/128` gives the
translate `P'` with inner `≤ 1/64`. The `h85`/`hSS51`/`Prop77`/
M1a ∀-arguments are therefore unused (kept for signature
compatibility with the Sub336 call site). Remaining inputs are
exactly the `hDblEta` conjunction (η-fit, doubling for `X`,
strong Pof with `hlog` size bound). -/
theorem hB3stage3_272 {K63 : ℕ} {Css C10 Cd2 Cr : ℝ}
    (hCss271ge : Css271 ≤ Css) (hK63ge : 512 * Css + 16 ≤ (K63 : ℝ)) :
∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {k' : ℕ} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      1 ≤ k' →
            (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
        {ε ν η Dexp D263 : ℝ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
        η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
        2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp →
        2 * Dexp + 4 * Real.log 2 ≤ D263 →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
          (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
          ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
          (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
              (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
          (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
            ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
          (∀ γ ∈ Finset.univ.filter
              (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                ‖fourierCoeff (densityOfSubset X) ψ‖),
            ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
          (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              4 * ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (∀ x,
            ‖convExp (iterConv (densityOfSubset X) k)
                (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
            2 * Real.log 2 ≤ D263)) →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
        (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
        (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
        (M.card : ℝ) ≤ (L.card : ℝ) →
        ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
          Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
            k ε Dexp) →
      Prop77Field4π810 →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
        X.Nonempty → Y.Nonempty →
        (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
          (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
        ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
        (Dpar : ℝ) ≤ d0 →
        innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 (1 / 16)) ≤ 1 / 128 →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          ∃ P : Finset (∀ i, ZMod (Ns' i)),
            P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
          (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
          (z t : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
            + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
          (((ρ * ν * (1 / 2 : ℝ) ^ 2)
              / (1000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
          (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
          (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 X) (indFun263 Y))
                (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
              - convExp (convExp (indFun263 X) (indFun263 Y))
                  (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
              4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((Y.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
          0 < ν ∧ ν ≤ 1
            ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
          P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64) →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), (Dpar : ℝ) ≤ d0 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))) →
      ∃ rbound sbound : ℝ,
        Stage3InputSpecific269 A2 (bohrSet Γ ρ) k' (1 / 4) rbound sbound ∧
        rbound ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ sbound := by
  classical
  intro r' Ns' instNs Γ ρ A2 k' d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdensA2 hk'1 _h85 _hSS51 _h77 _hM1a hDblEtaArg
  haveI : ∀ i, NeZero (Ns' i) := instNs
  have hK63ge271 : 512 * Css271 + 16 ≤ (K63 : ℝ) := by
    have hh1 : (512 : ℝ) * Css271 ≤ 512 * Css :=
      mul_le_mul_of_nonneg_left hCss271ge (by norm_num)
    linarith [hK63ge, hh1]
  refine ⟨(Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8,
    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
        (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))),
    ?_, le_rfl, le_rfl⟩
  intro X Y hshape htrig
  have hshape' := hshape
  obtain ⟨d, k'', Bδ, C, hpair, hBC⟩ := hshape'
  obtain ⟨_hXC, _hYBδ, hX, hY, _htrigPair, _hrY, _hrX⟩ := hpair
  have htrig128 : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := by linarith [htrig]
  obtain ⟨Dpar, K, hDparle, hK1, hKle, hdbl, hEta, hηfit, hPofStrong⟩ :=
    hDblEtaArg (X := X) (Y := Y) hshape
  have hd0 : 0 ≤ d0 := le_trans (Nat.cast_nonneg Dpar) hDparle
  have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℕ) < 1 by norm_num) hΓ1)
  obtain ⟨Δ, ρ', ν, T, X', z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    _hrank, _hfloor, _hfloorU, _hsizeB', _hclose, hinv, _hν0, _hν1, _hνle,
    _hνlow, _hrankK63⟩ :=
    h85_package271 hρpos (le_trans hρle1 (by norm_num)) hreg hdpos hX hY
      hA2ne hEta hηfit hK1 hKle hdbl hd0 hDparle hK63ge271
  obtain ⟨P, r'', θ', hproper, hPne, hPsubB', hPsubIm, hrankP, hsizeP⟩ :=
    hPofStrong Δ ρ' hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_of_h85_16 (P := P) (X := X) (Y := Y)
      (B' := bohrSet (Γ ∪ Δ) ρ') (A := A2) (ε85 := 1 / 512)
      hPne hX hY hPsubB' htrig128 hinv le_rfl
  refine ⟨P, r'', θ', hproper, hPsubIm, hrankP, hsizeP, P', t, hP'eq, hP'ne,
    by linarith [ht]⟩

/-- **Repaired M1a package at `^4`** (277 patch): Sub330
`M1aPackage271` with `D263 = 2·Css271·(Dpar+2)^4 + 4·log 2` in place
of the `^6` budget, so the rank allowance is Sub344
`rank_allowance274` at `M = 525^4` from the repaired DblEta bound
`((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`. -/
def M1aPackage277 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ} : Prop :=
  ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' : Finset G) (z : G),
    T ⊆ bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
    0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
    ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
      + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
    (((ρ * ν * (1 / 2 : ℝ) ^ 2)
        / (1000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
    (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ') ∧
    (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
      ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
    (∀ γ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
          ‖fourierCoeff (densityOfSubset X') ψ‖),
      ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
    (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
        4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
    0 < ν ∧ ν ≤ 1
      ∧ ν ≤ (1 / 512 : ℝ)
          * Real.sqrt ((Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
    ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8

/-- **h85 package at the repaired `^4` budget** (277 patch of
Sub330 `h85_package271`): same proof with `dexp_bound274`
(Sub344, `Dexp ≤ Css271·(Dpar+2)^4`) and `rank_allowance274`
(Sub344, at `M = 525^4`) in place of `dexp_bound271`/`rank_allowance271`;
hypotheses `hpow4 : ((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8` and
`8·525^4·Css271 + 16 ≤ K63n` replace `(Dpar:ℝ) ≤ d0` and
`512·Css271 + 16 ≤ K63n`. -/
theorem h85_package277_repaired {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ}
    (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ)) :
    M1aPackage277 (Γ₀ := Γ₀) (ρ := ρ) (X := X) (Y := Y) (A2 := A2)
      (Dpar := Dpar) (d0 := d0) (K63n := K63n) := by
  classical
  have hLne : (negSublevel269 A2 (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA2 (by norm_num)
  have hLpos : (0 : ℝ) < ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hY
  have hηpos : (0 : ℝ) < (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    div_pos hYpos hLpos
  have hη1 : (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hEta
  obtain ⟨ν, k, hν0, hν1, hνle, hνlow, hdecay, hkEq⟩ :=
    exists_params271 hηpos hηfit
  subst hkEq
  have hSS := ss51_negF271 (Γ₀ := Γ₀) (ρ := ρ) (K := K) (Dpar := Dpar)
    hρpos.le hX hY hA2 hEta hK1 hdbl
  have hdexp := dexp_bound274 (Dpar := Dpar)
    (η := (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ)) (K := K)
    hηpos hη1 hηfit hK1 hKle
  have hD263bd : 2 * (C0268 * (3 * Real.log (2 / ((Y.card : ℝ)
          / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
        * (((Dpar + 10 : ℕ)) : ℝ) ^ 2 * Real.log (2 * K)
        / (((1 / 512 : ℝ)) / 2) ^ 2 + 1) + 4 * Real.log 2
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2 := by
    linarith [hdexp]
  obtain ⟨Δ, ρ', T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hsize, hclose, hinv, _hcs, _hD263T⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γ₀) (ρ := ρ) (A := X) (M := Y)
      (L := negSublevel269 A2 (1 / 16)) (ε := 1 / 512) (ν := ν)
      (η := (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
      (D263 := 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)
      (Dexp := C0268 * (3 * Real.log (2 / ((Y.card : ℝ)
          / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
        * (((Dpar + 10 : ℕ)) : ℝ) ^ 2 * Real.log (2 * K)
        / (((1 / 512 : ℝ)) / 2) ^ 2 + 1)
      (k := Dpar + 10)
      hρpos hρ2 hreg hdpos hY hLne (by norm_num) hν0 hν1 rfl hνle hdecay hSS hD263bd
  have hD263nn : (0 : ℝ)
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2 := by
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 := by
      have hc := Css271_nonneg271
      positivity
    linarith
  have hden : (0 : ℝ) < 8000000 * (Γ₀.card : ℝ) ^ 2
      * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hdpos 2)) (by linarith [hD263nn])
  have hfloorU : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ' :=
    rho'_floor_uniform271 hρpos.le hνlow hden hfloor
  have hallo := rank_allowance274 Css271_nonneg271 (by positivity : (0 : ℝ) ≤ (525 : ℝ) ^ 4)
    hK63ge hd0 hpow4
  have hrankK63 : ((Γ₀ ∪ Δ).card : ℝ)
      ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 := by
    linarith [hrank, hallo]
  exact ⟨Δ, ρ', ν, T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hfloorU, hsize, hclose, hinv, hν0, hν1, hνle, hνlow,
    hrankK63⟩

/-- **M1a closure at the repaired `^4` budget** (277 patch of
Sub330 `m1a_closed271`): `h85_package277_repaired` + trigger +
progression, via Sub320 `stage3_translate_of_h85_16`. -/
theorem m1a_closed277_repaired {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ}
    (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128)
    (hPof : ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ →
      IsRegularBohr (Γ₀ ∪ Δ) ρ' →
      ∃ P : Finset G, P.Nonempty ∧ P ⊆ bohrSet (Γ₀ ∪ Δ) ρ') :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' P P' : Finset G)
      (z : G) (t : G),
      T ⊆ bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2)
          / (1000000 * (Γ₀.card : ℝ) ^ 2
            * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
      (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
          / (8000000 * (Γ₀.card : ℝ) ^ 2
            * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ') ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
          - convExp (convExp (indFun263 X) (indFun263 Y))
              (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
          4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 ∧
      0 < ν ∧ ν ≤ 1
        ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
      P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
        innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64 := by
  classical
  obtain ⟨Δ, ρ', ν, T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hfloorU, _hsize, _hclose, hinv, hν0, hν1, _hνle,
    hνlow, hrankK63⟩ :=
    h85_package277_repaired hρpos hρ2 hreg hdpos hX hY hA2 hEta hηfit hK1 hKle
      hdbl hd0 hpow4 hK63ge
  obtain ⟨P, hPne, hPsub⟩ := hPof Δ ρ' hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    Sub320M1a.stage3_translate_of_h85_16 (P := P) (X := X) (Y := Y)
      (B' := bohrSet (Γ₀ ∪ Δ) ρ') (A := A2) (ε85 := 1 / 512)
      hPne hX hY hPsub htrig hinv le_rfl
  exact ⟨Δ, ρ', ν, T, X', P, P', z, t, hTsub, hXeq, hzT, hρ'pos, hρ'le,
    hreg', hrank, hfloor, hfloorU, hinv, hrankK63, hν0, hν1, hνlow,
    hP'eq, hP'ne, ht⟩

/-- **B3 stage-3 assembly discharged** (old `hB3stage3_270` field):
statement verbatim from the Sub336 field, plus the record
inequalities `Css271 ≤ Css`, `512·Css+16 ≤ K63` (giving
`512·Css271+16 ≤ K63`). Proof: per stage-2 pair, the strong-Pof
component of the (remaining) `hDblEta` argument supplies
`Dpar,K` (doubling for `X`, (Eta), η-fit) and a proper
progression `P` inside every produced Bohr set with rank/size
bounds; Sub330 `h85_package271` at `(X,Y,-F)`, `ε85 = 1/512`,
`Css271` (via Sub317 Ss51 directly, no `Dpar ≥ 510`) produces
`Δ,ρ'` and the `4·(1/512)`-scale invariance; Sub320
`stage3_translate_of_h85_16` with trigger `≤ 1/128` gives the
translate `P'` with inner `≤ 1/64`. The `h85`/`hSS51`/`Prop77`/
M1a ∀-arguments are therefore unused (kept for signature
compatibility with the Sub336 call site). Remaining inputs are
exactly the `hDblEta` conjunction (η-fit, doubling for `X`,
strong Pof with `hlog` size bound). -/
theorem hB3stage3_277 {K63 : ℕ} {Css C10 Cd2 Cr : ℝ}
    (hCss271ge : Css271 ≤ Css) (hK63ge : 8 * (525 : ℝ) ^ 4 * Css + 16 ≤ (K63 : ℝ)) :
∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {k' : ℕ} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      1 ≤ k' → 0 ≤ d0 →
            (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
        {ε ν η Dexp D263 : ℝ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
        η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
        2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp →
        2 * Dexp + 4 * Real.log 2 ≤ D263 →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
          (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
          ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
          (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
              (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
          (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
            ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
          (∀ γ ∈ Finset.univ.filter
              (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                ‖fourierCoeff (densityOfSubset X) ψ‖),
            ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
          (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              4 * ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (∀ x,
            ‖convExp (iterConv (densityOfSubset X) k)
                (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
            2 * Real.log 2 ≤ D263)) →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
        (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
        (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
        (M.card : ℝ) ≤ (L.card : ℝ) →
        ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
          Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
            k ε Dexp) →
      Prop77Field4π810 →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
        X.Nonempty → Y.Nonempty →
        (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
          (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
        ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
        ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 →
        innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 (1 / 16)) ≤ 1 / 128 →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          ∃ P : Finset (∀ i, ZMod (Ns' i)),
            P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
          (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
          (z t : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
            + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
          (((ρ * ν * (1 / 2 : ℝ) ^ 2)
              / (1000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
          (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ') ∧
          (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 X) (indFun263 Y))
                (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
              - convExp (convExp (indFun263 X) (indFun263 Y))
                  (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
              4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((Y.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
          0 < ν ∧ ν ≤ 1
            ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
          P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64) →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))) →
      ∃ rbound sbound : ℝ,
        Stage3InputSpecific269 A2 (bohrSet Γ ρ) k' (1 / 4) rbound sbound ∧
        rbound ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ sbound := by
  classical
  intro r' Ns' instNs Γ ρ A2 k' d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdensA2 hk'1 hd0 _h85 _hSS51 _h77 _hM1a hDblEtaArg
  haveI : ∀ i, NeZero (Ns' i) := instNs
  have hK63ge525 : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63 : ℝ) := by
    have hh1 : (8 : ℝ) * (525 : ℝ) ^ 4 * Css271 ≤ 8 * (525 : ℝ) ^ 4 * Css :=
      mul_le_mul_of_nonneg_left hCss271ge (by positivity)
    linarith [hK63ge, hh1]
  refine ⟨(Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8,
    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
        (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))),
    ?_, le_rfl, le_rfl⟩
  intro X Y hshape htrig
  have hshape' := hshape
  obtain ⟨d, k'', Bδ, C, hpair, hBC⟩ := hshape'
  obtain ⟨_hXC, _hYBδ, hX, hY, _htrigPair, _hrY, _hrX⟩ := hpair
  have htrig128 : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := by linarith [htrig]
  obtain ⟨Dpar, K, hpow4, hK1, hKle, hdbl, hEta, hηfit, hPofStrong⟩ :=
    hDblEtaArg (X := X) (Y := Y) hshape
  have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℕ) < 1 by norm_num) hΓ1)
  obtain ⟨Δ, ρ', ν, T, X', z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    _hrank, _hfloor, _hfloorU, _hsizeB', _hclose, hinv, _hν0, _hν1, _hνle,
    _hνlow, _hrankK63⟩ :=
    h85_package277_repaired hρpos (le_trans hρle1 (by norm_num)) hreg hdpos hX hY
      hA2ne hEta hηfit hK1 hKle hdbl hd0 hpow4 hK63ge525
  obtain ⟨P, r'', θ', hproper, hPne, hPsubB', hPsubIm, hrankP, hsizeP⟩ :=
    hPofStrong Δ ρ' hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_of_h85_16 (P := P) (X := X) (Y := Y)
      (B' := bohrSet (Γ ∪ Δ) ρ') (A := A2) (ε85 := 1 / 512)
      hPne hX hY hPsubB' htrig128 hinv le_rfl
  refine ⟨P, r'', θ', hproper, hPsubIm, hrankP, hsizeP, P', t, hP'eq, hP'ne,
    by linarith [ht]⟩

/-- **Lemma 8.4 at preserved stage-2 outputs** (preserved form of
Sub321 `lemma84_of_stage2_specific269`): the shape-only stage-3
input application is replaced by `Stage3InputPreserved279` at the
actual outputs of Sub371 `actual_stage_outputs_preserved279`
(stage-1 knorm at `k` gives a preserved `X Y hh` with
`hh.Γ = Γ`, `hh.ρ = ρ`); the exponent bound is the explicit input
`hexp_of` (record field `hBudget279` at the `step277` site),
`hexp0` is proved from `hh.hd_logb` (`d ≥ 0`) and `ηρ ≤ 1`, and
the trigger `≤ 1/128` is Sub355 `trigger_of_stage2Pair276` at
`hh.hpair` (pair clause 5). Remainder is Sub321's proof at
`ε0 = 1/4` verbatim. -/
theorem lemma84_of_stage2_preserved279 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} {k : ℕ}
    {rbound sbound : ℝ}
    (hA : A2.Nonempty) (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1) (hΓ1 : 1 ≤ Γ.card) (hd0 : 0 ≤ d0)
    (hnorm : 1 + (1 / 4 : ℝ) ≤ Erdos787Analytic.Sub282Km58.knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k)
    (hspec : Stage3InputPreserved279 (Γ := Γ) (ρ := ρ) (A2 := A2) (d0 := d0)
      rbound sbound)
    (hexp_of : ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
        A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
        + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
      2 * hh.d * (hh.k' : ℝ) + 1
        + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
        ≤ 522 * (d0 + 2) ^ 2) :
    ∃ P : Finset (∀ i, ZMod (Ns' i)), ∃ rprog : ℕ,
      ∃ θ : ∀ i, ZMod (Ns' i), IsProperProg262 P rprog
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ) ∧ (rprog : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + (1 / 4 : ℝ) / 8) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
        ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  obtain ⟨X, Y, hh, hΓeq, hρeq, _hk_eq⟩ :=
    Erdos787Analytic.Sub371Stage2Preserved.actual_stage_outputs_preserved279
      hA hρpos.le hΓ1 (by norm_num) (by norm_num) hk hreg hnorm
  have hΓposR : (0 : ℝ) < (hh.Γ.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (hh.Γ.card : ℝ) := by exact_mod_cast hh.hΓ
    linarith
  have hηpos : 0 < hh.η := by
    rw [hh.hη_eq]
    exact div_pos (by norm_num) (mul_pos (by norm_num) hΓposR)
  have hηle1 : hh.η ≤ 1 := by
    rw [hh.hη_eq, div_le_one (mul_pos (by norm_num) hΓposR)]
    have h1 : (1 : ℝ) ≤ (hh.Γ.card : ℝ) := by exact_mod_cast hh.hΓ
    linarith
  have hηρpos : 0 < hh.η * ρ := mul_pos hηpos hρpos
  have hηρle : hh.η * ρ ≤ 1 := by
    calc hh.η * ρ ≤ 1 * 1 :=
          mul_le_mul hηle1 hρle1 hρpos.le (by norm_num)
      _ = 1 := one_mul 1
  have hdnn : 0 ≤ hh.d := by
    rw [hh.hd_logb]
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ (show (0 : ℝ) < (A2.card : ℝ) from by
      exact_mod_cast Finset.card_pos.mpr hA)]
    simp only [one_mul]
    exact_mod_cast Finset.card_le_univ A2
  have hlognn : 0 ≤ Real.logb 2 (10 / (hh.η * ρ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hηρpos]
    linarith [hηρle]
  have hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) := by
    have h1 : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ (hh.Γ.card : ℝ)
        * Real.logb 2 (10 / (hh.η * ρ)) :=
      mul_nonneg (Nat.cast_nonneg _) hlognn
    linarith
  have hexp := hexp_of hh hΓeq hρeq hexp0
  have htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 :=
    Erdos787Analytic.Sub355DblEta2.trigger_of_stage2Pair276 hh.hpair
  obtain ⟨P, rprog, θ', hprog, hPsub, hrank, hsize, P', t, hP'eq, hP'ne,
    hP'inner⟩ := hspec hh hΓeq hρeq hexp0 hexp htrig
  have hε0' : (0 : ℝ) ≤ (1 / 4 : ℝ) / 4 := by norm_num
  have hε1' : (1 / 4 : ℝ) / 4 ≤ 1 := by norm_num
  have hP'inner' : innerExp259 (densR259 P') (subInd262 A2 ((1 / 4 : ℝ) / 4))
      ≤ (1 / 4 : ℝ) / 4 / 4 := by
    have e1 : ((1 / 4 : ℝ) / 4) = 1 / 16 := by norm_num
    have e2 : ((1 / 4 : ℝ) / 4 / 4) = 1 / 64 := by norm_num
    rw [e2, e1]
    exact hP'inner
  have hstar := inner_star_ge_of_inner_ind_le262 hA hP'ne hε0' hε1' hP'inner'
  have heq8 : ((1 / 4 : ℝ) / 4) / 2 = (1 / 4 : ℝ) / 8 := by norm_num
  obtain ⟨b, _hbA, hb⟩ := exists_translate_density_ge262 hA hP'ne
    (η := (1 / 4 : ℝ) / 8) (by rw [← heq8]; exact hstar)
  have hprog' : IsProperProg262 P' rprog := by
    rw [hP'eq]
    exact hprog.translate262 t
  have hcP' : (P'.card : ℝ) = (P.card : ℝ) := by
    rw [hP'eq]
    exact_mod_cast card_image_add262 P t
  have hcP'' : ((P'.image (fun p => p + b)).card : ℝ) = (P'.card : ℝ) := by
    exact_mod_cast card_image_add262 P' b
  have hP''ne : (P'.image (fun p => p + b)).Nonempty := hP'ne.image _
  have hP''pos : (0 : ℝ) < ((P'.image (fun p => p + b)).card : ℝ) :=
    cardA_posR259 hP''ne
  have hGpos : (0 : ℝ) < (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) :=
    cardG_posR259 (G := ∀ i, ZMod (Ns' i))
  refine ⟨P'.image (fun p => p + b), rprog, θ' + (t + b),
    hprog'.translate262 b, ?_, hrank, ?_, ?_⟩
  · rw [hP'eq]
    exact prog_subset_translate262 hPsub
  · rw [hcP'', hcP']
    exact hsize
  · rw [← mul_div_assoc, div_le_div_iff₀ hGpos hP''pos, hcP'']
    exact hb

/-- **B3 stage-3 assembly, preserved form** (279 rewiring of
`hB3stage3_277`): identical signature except the last ∀-argument
is the preserved-witness DblEta form (`Stage2Preserved279`
witnesses with `hh.Γ = Γ`, `hh.ρ = ρ`, `0 < η`, `ηρ ≤ 2` and the
exponent hypotheses) and the conclusion is
`Stage3InputPreserved279` instead of the shape-only
`Stage3InputSpecific269`. Proof: the preserved witness forgets to
a shape (`hh.toStage2Shape269`) supplying the stage-2 pair data;
`η`-positivity/`ηρ ≤ 2` come from `hh.hη_eq`
(`η = (1/4)/(400·#Γ) ≤ 1`) and `ρ ≤ 1`; the rest is
`hB3stage3_277`'s proof verbatim (`h85_package277_repaired`,
Sub320 `stage3_translate_of_h85_16` at the trigger). -/
theorem hB3stage3_279 {K63 : ℕ} {Css C10 Cd2 Cr : ℝ}
    (hCss271ge : Css271 ≤ Css) (hK63ge : 8 * (525 : ℝ) ^ 4 * Css + 16 ≤ (K63 : ℝ)) :
∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {k' : ℕ} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      1 ≤ k' → 0 ≤ d0 →
            (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
        {ε ν η Dexp D263 : ℝ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
        η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
        2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp →
        2 * Dexp + 4 * Real.log 2 ≤ D263 →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
          (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
          ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
          (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
              (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
          (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
            ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
          (∀ γ ∈ Finset.univ.filter
              (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                ‖fourierCoeff (densityOfSubset X) ψ‖),
            ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
          (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              4 * ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (∀ x,
            ‖convExp (iterConv (densityOfSubset X) k)
                (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
              ε * (((A.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((M.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
            2 * Real.log 2 ≤ D263)) →
      (∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
        {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
        0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
        A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
        (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
        (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
        (M.card : ℝ) ≤ (L.card : ℝ) →
        ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
          Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
            k ε Dexp) →
      Prop77Field4π810 →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
        X.Nonempty → Y.Nonempty →
        (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
          (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) →
        1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
        ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
        ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 →
        innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 (1 / 16)) ≤ 1 / 128 →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          ∃ P : Finset (∀ i, ZMod (Ns' i)),
            P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
        ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
          (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
          (z t : ∀ i, ZMod (Ns' i)),
          T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
          0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
            + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
          (((ρ * ν * (1 / 2 : ℝ) ^ 2)
              / (1000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
          (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ') ∧
          (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
            ‖convExp (convExp (indFun263 X) (indFun263 Y))
                (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
              - convExp (convExp (indFun263 X) (indFun263 Y))
                  (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
              4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                ((Y.card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
          ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
          0 < ν ∧ ν ≤ 1
            ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
          P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
            innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64) →
      (∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
          A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → 0 < hh.η → hh.η * ρ ≤ 2 →
        0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
        2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
          ≤ 522 * (d0 + 2) ^ 2 →
        ∃ (Dpar : ℕ) (K : ℝ), ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))) →
      ∃ rbound sbound : ℝ,
        Stage3InputPreserved279 (Γ := Γ) (ρ := ρ) (A2 := A2) (d0 := d0)
          rbound sbound ∧
        rbound ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ sbound := by
  classical
  intro r' Ns' instNs Γ ρ A2 k' d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdensA2 hk'1 hd0 _h85 _hSS51 _h77 _hM1a hDblEtaArg
  haveI : ∀ i, NeZero (Ns' i) := instNs
  have hK63ge525 : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63 : ℝ) := by
    have hh1 : (8 : ℝ) * (525 : ℝ) ^ 4 * Css271 ≤ 8 * (525 : ℝ) ^ 4 * Css :=
      mul_le_mul_of_nonneg_left hCss271ge (by positivity)
    linarith [hK63ge, hh1]
  refine ⟨(Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8,
    ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
        (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1))),
    ?_, le_rfl, le_rfl⟩
  intro X Y hh hΓeq hρeq hexp0 hexp htrig
  obtain ⟨d, k'', Bδ, C, hpair, hBC⟩ := hh.toStage2Shape269
  obtain ⟨_hXC, _hYBδ, hX, hY, _htrigPair, _hrY, _hrX⟩ := hpair
  have htrig128 : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := htrig
  have hΓposR : (0 : ℝ) < (hh.Γ.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (hh.Γ.card : ℝ) := by exact_mod_cast hh.hΓ
    linarith
  have hηpos : 0 < hh.η := by
    rw [hh.hη_eq]
    exact div_pos (by norm_num) (mul_pos (by norm_num) hΓposR)
  have hηρ2 : hh.η * ρ ≤ 2 := by
    have hηle1 : hh.η ≤ 1 := by
      rw [hh.hη_eq, div_le_one (mul_pos (by norm_num) hΓposR)]
      have h1 : (1 : ℝ) ≤ (hh.Γ.card : ℝ) := by exact_mod_cast hh.hΓ
      linarith
    calc hh.η * ρ ≤ 1 * 1 :=
          mul_le_mul hηle1 hρle1 hρpos.le (by norm_num)
      _ ≤ 2 := by norm_num
  obtain ⟨Dpar, K, hpow4, hK1, hKle, hdbl, hEta, hηfit, hPofStrong⟩ :=
    hDblEtaArg hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℕ) < 1 by norm_num) hΓ1)
  obtain ⟨Δ, ρ', ν, T, X', z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    _hrank, _hfloor, _hfloorU, _hsizeB', _hclose, hinv, _hν0, _hν1, _hνle,
    _hνlow, _hrankK63⟩ :=
    h85_package277_repaired hρpos (le_trans hρle1 (by norm_num)) hreg hdpos hX hY
      hA2ne hEta hηfit hK1 hKle hdbl hd0 hpow4 hK63ge525
  obtain ⟨P, r'', θ', hproper, hPne, hPsubB', hPsubIm, hrankP, hsizeP⟩ :=
    hPofStrong Δ ρ' hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_of_h85_16 (P := P) (X := X) (Y := Y)
      (B' := bohrSet (Γ ∪ Δ) ρ') (A := A2) (ε85 := 1 / 512)
      hPne hX hY hPsubB' htrig128 hinv le_rfl
  refine ⟨P, r'', θ', hproper, hPsubIm, hrankP, hsizeP, P', t, hP'eq, hP'ne,
    by linarith [ht]⟩

/-- **RothInput271 discharged modulo normalised (iii-W270) +
realisation/packaging**: Sub333 `hRank1Needed272` (diagonal by
Sub329 `many14_of_small271`; non-diagonal by Sub329
`dens_gain_of_W270271` at `c₀ = 1/64` + Sub333 packaging)
restricted to the non-diagonal regime is `RothInput271` verbatim.
Optional route: `KmInputs279` keeps `hRank1Needed270 : RothInput271`
as a field. -/
theorem rothInput271_of_W270_realize272 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      W270Span271 (G := G))
    (hRealize : Rank1RealizePack272 (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)) :
    RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) := by
  intro d0 hd0 Ns A hsub hdens hμle _hdiag
  exact hRank1Needed272 hW270 hRealize hd0 hsub hdens hμle

/-- **(iii-V) density gain at `1 + 1/1024`, `c₀ = τ₀²/2` form**:
Sub334 `dens_gain_of_iiiV272` weakened to the StepProps factor
`1 + 1/1024` under `τ₀² ≥ 1/512` (i.e. `c₀ = τ₀²/2 ≥ 1/1024`,
matching the increment `1 + 1/1024`). -/
theorem dens_gain1024_of_iiiV272 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hτsq : (1 / 512 : ℝ) ≤ τ0 ^ 2) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ∃ x' : G,
        ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 1024 : ℝ)) ≤
          dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  intro ρ' hρ'ge hρ'le hreg'
  obtain ⟨x', hx'⟩ := dens_gain_of_iiiV272 hρ0 hρ2 hdpos hregB hX hXB hlink
    hχact hτ0pos hτ014 hτ0coeff ρ' hρ'ge hρ'le hreg'
  refine ⟨x', le_trans ?_ hx'⟩
  have hβnn : (0 : ℝ) ≤ (X.card : ℝ)
      / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hβnn
  linarith [hτsq]

/-- Sub337 explicit threshold growth (evidence for the `hTboundS`
sibling survivor; not consumed by `step277`): for the explicit
`T271272`, `log₂(1024·r·T271272 r) ≤ 10000(r+2)log(r+2)`. -/
theorem logb2_1024_mul_T272 {r : ℕ} (hr : 0 < r) :
    Real.logb 2 (1024 * (r : ℝ) * T271272 r)
      ≤ 10000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) :=
  logb2_1024_mul_T271272_le272 hr




theorem logb2_one_add_nonneg270 
    (h : KmInputs279) :
    0 ≤ Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ))
      ∧ 0 ≤ Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) := by
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  constructor
  · exact Real.logb_nonneg (by norm_num) (by linarith)
  · exact Real.logb_nonneg (by norm_num) (by linarith)



theorem Closs278_nonneg 
    (h : KmInputs279) :
    0 ≤ Closs278 := by
  have hlog2 := (logb2_one_add_nonneg270 h).2
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg (Nat.cast_nonneg _)
  have t1 : (0 : ℝ) ≤ CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg (CsCoefS272_nonneg (by norm_num))
      (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
  have t3 : (0 : ℝ) ≤ Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ)) :=
    mul_nonneg Cd2_278_nonneg (by linarith)
  have t4 : (0 : ℝ) ≤ Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
      (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) :=
    mul_nonneg (mul_nonneg Cr_278_nonneg (by linarith)) (add_nonneg hlog2 h9)
  unfold Closs278
  linarith [t1, t3, t4, C10_278_nonneg]



theorem C0total278_ge_two 
    (h : KmInputs279) :
    2 ≤ C0total278 := by
  have t1 : (0 : ℝ) ≤ CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
      (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
  have t3 : (0 : ℝ) ≤ 2 * Cstep265 * Closs278 :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      (Closs278_nonneg h)
  unfold C0total278
  linarith [t1, t3]



theorem Cexpl278_pos 
    (h : KmInputs279) :
    0 < Cexpl278 := by
  have hC0 : (0 : ℝ) < C0total278 :=
    lt_of_lt_of_le (by norm_num) (C0total278_ge_two h)
  unfold Cexpl278
  exact div_pos (mul_pos hC0 (by norm_num))
    (pow_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) 11)



theorem loss_bound277 
    (h : KmInputs279)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {r : ℕ}
    (hr : (r : ℝ) ≤ Rbound270 K63_278 (d0 + 2)) :
    loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r
      ≤ Closs278 * (d0 + 2) ^ 11 := by
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hprod : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hLc2 : (0 : ℝ) ≤ Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) :=
    (logb2_one_add_nonneg270 h).2
  have h9log : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num) (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270
    positivity
  have hlogD : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hr1_le : (r : ℝ) + 1 ≤ (2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 := by
    have hD9ge1 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    have hr' : (r : ℝ) ≤ Rbound270 K63_278 D := hr
    have hRb : Rbound270 K63_278 D = (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 := rfl
    rw [hRb] at hr'
    have hstep : (r : ℝ) + 1 ≤ (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 + D ^ 9 := by
      linarith [hr', hD9ge1]
    have heq : (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 + D ^ 9
        = (2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 := by ring
    rwa [heq] at hstep
  have hR2pos : (0 : ℝ) < (2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 :=
    mul_pos (by linarith) (pow_pos hDpos 9)
  have hlogR2 : Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9)
      ≤ (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D := by
    rw [Real.logb_mul (by linarith : (2 + Cstep265 * (K63_278 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLc2D : Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ))
        ≤ Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hLc2
      simpa using h1
    push_cast
    linarith [hLc2D, h9D]
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
    Real.logb_nonneg (by norm_num) (Rbound277_ge_one hD1)
  have hlogRb : Real.logb 2 (Rbound270 K63_278 D) ≤ Lb272 K63_278 * D := by
    rw [Rbound277_eq_Rmax272]
    exact logb2_Rmax272_le K63_278 hD1
  have hCsnn : (0 : ℝ) ≤ Csize274 K63_278 d0 := Csize274_nonneg277 hd0
  have hCsleD : Csize274 K63_278 d0 ≤ CsCoefS272 K63_278 40 * D := by
    have hh := Csize274_le_coef274 (K63 := K63_278) hd0
    rwa [← hDdef] at hh
  have hcomp1 : Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)
      ≤ (CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 11 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.cast_zero, mul_zero, Real.logb_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (CsCoefS272_nonneg (by norm_num)) (Acoef272_nonneg K63_278))
        (Lb272_nonneg K63_278)) (pow_nonneg hDpos.le 11)
    · have hrpos : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr0
      have hr1 : (1 : ℝ) ≤ (r : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hr' : (r : ℝ) ≤ Rbound270 K63_278 D := hr
      have hlogr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
        logb2_mono265 hrpos hr'
      have hlogrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
        Real.logb_nonneg (by norm_num) hr1
      have hstep1 : Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)
          ≤ Csize274 K63_278 d0 * (Rbound270 K63_278 D)
            * Real.logb 2 (Rbound270 K63_278 D) := by
        have h1 : (r : ℝ) * Real.logb 2 (r : ℝ)
            ≤ (Rbound270 K63_278 D) * Real.logb 2 (Rbound270 K63_278 D) :=
          mul_le_mul hr' hlogr hlogrnn hRbnn
        have h2 := mul_le_mul_of_nonneg_left h1 hCsnn
        calc Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)
            = Csize274 K63_278 d0 * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
          _ ≤ Csize274 K63_278 d0
              * ((Rbound270 K63_278 D) * Real.logb 2 (Rbound270 K63_278 D)) := h2
          _ = Csize274 K63_278 d0 * (Rbound270 K63_278 D)
              * Real.logb 2 (Rbound270 K63_278 D) := by ring
      have hRbEq : Rbound270 K63_278 D = Acoef272 K63_278 * D ^ 9 :=
        Rbound277_eq_Rmax272 K63_278 D
      have hstep2 : Csize274 K63_278 d0 * (Rbound270 K63_278 D)
            * Real.logb 2 (Rbound270 K63_278 D)
          ≤ (CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 11 := by
        have hCDnn : (0 : ℝ) ≤ CsCoefS272 K63_278 40 * D :=
          mul_nonneg (CsCoefS272_nonneg (by norm_num)) hDpos.le
        have h1 : Csize274 K63_278 d0 * Rbound270 K63_278 D
            ≤ (CsCoefS272 K63_278 40 * D) * (Acoef272 K63_278 * D ^ 9) :=
          mul_le_mul hCsleD (le_of_eq hRbEq) hRbnn hCDnn
        have hnn2 : (0 : ℝ) ≤ (CsCoefS272 K63_278 40 * D) * (Acoef272 K63_278 * D ^ 9) :=
          mul_nonneg hCDnn (mul_nonneg (Acoef272_nonneg K63_278)
            (pow_nonneg hDpos.le 9))
        have hstep2a : Csize274 K63_278 d0 * (Rbound270 K63_278 D)
              * Real.logb 2 (Rbound270 K63_278 D)
            ≤ ((CsCoefS272 K63_278 40 * D) * (Acoef272 K63_278 * D ^ 9))
              * (Lb272 K63_278 * D) :=
          mul_le_mul h1 hlogRb hlogRbnn hnn2
        refine le_trans hstep2a (le_of_eq ?_)
        have hpow : D * D ^ 9 * D = D ^ 11 := by
          calc D * D ^ 9 * D = D ^ 1 * D ^ 9 * D ^ 1 := by
                rw [pow_one]
            _ = D ^ (1 + 9 + 1) := by rw [← pow_add, ← pow_add]
            _ = D ^ 11 := by norm_num
        calc ((CsCoefS272 K63_278 40 * D) * (Acoef272 K63_278 * D ^ 9))
              * (Lb272 K63_278 * D)
            = (CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278)
              * (D * D ^ 9 * D) := by ring
          _ = (CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 11 := by
              rw [hpow]
      exact le_trans hstep1 hstep2
  have hcomp2 : C10_278 * D ^ 10 ≤ C10_278 * D ^ 11 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) C10_278_nonneg
  have hcomp3 : Cd2_278 * D ^ 2 * ((r : ℝ) + 1)
      ≤ (Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))) * D ^ 11 := by
    have h1 : Cd2_278 * D ^ 2 * ((r : ℝ) + 1)
        ≤ Cd2_278 * D ^ 2 * ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) :=
      mul_le_mul_of_nonneg_left hr1_le (mul_nonneg Cd2_278_nonneg (pow_nonneg hDpos.le 2))
    refine le_trans h1 (le_of_eq ?_)
    have hpow : D ^ 2 * D ^ 9 = D ^ 11 := by rw [← pow_add]
    calc Cd2_278 * D ^ 2 * ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9)
        = (Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))) * (D ^ 2 * D ^ 9) := by ring
      _ = (Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ))) * D ^ 11 := by rw [hpow]
  have hcomp4 : Cr_278 * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
      ≤ (Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
          (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2)) * D ^ 11 := by
    have hlogr1 : Real.logb 2 ((r : ℝ) + 1)
        ≤ Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) :=
      logb2_mono265 (by positivity) hr1_le
    have hlogr1nn : (0 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by
        have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith)
    have hstep1 : ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
        ≤ ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) :=
      mul_le_mul hr1_le hlogr1 hlogr1nn hR2pos.le
    have hstep2 : Cr_278 * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1))
        ≤ Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
            Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9)) :=
      mul_le_mul_of_nonneg_left hstep1 Cr_278_nonneg
    have hstep3 : Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
          Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9))
        ≤ Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlogR2 hR2pos.le) Cr_278_nonneg
    refine le_trans (by
      calc Cr_278 * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)
          = Cr_278 * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) := by ring
        _ ≤ Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
              Real.logb 2 ((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9)) := hstep2) ?_
    have heq4 : Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D))
        = (Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
            (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2)) * D ^ 10 := by
      have hpow : D ^ 9 * D = D ^ 10 := by rw [← pow_succ]
      calc Cr_278 * (((2 + Cstep265 * (K63_278 : ℝ)) * D ^ 9) *
            ((Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D))
          = (Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2))
              * (D ^ 9 * D) := by ring
        _ = (Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
              (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2))
              * D ^ 10 := by rw [hpow]
    have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
    have hnn4 : (0 : ℝ) ≤ Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
        (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) := by
      apply mul_nonneg _ (add_nonneg hLc2 h9log)
      exact mul_nonneg Cr_278_nonneg (by linarith)
    refine le_trans hstep3 (le_trans heq4.le ?_)
    exact mul_le_mul_of_nonneg_left hD10le11 hnn4
  have hcomp5 : (1 : ℝ) ≤ D ^ 11 := one_le_pow₀ hD1
  unfold loss270 Closs278
  rw [← hDdef]
  linarith [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5]

/-- The `Csize274` component of `loss270` is dominated by the full loss. -/
theorem csizeterm_le_loss277 
    (h : KmInputs279) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (r : ℕ) :
    Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)
      ≤ loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r := by
  unfold loss270
  have hC10nn : (0 : ℝ) ≤ C10_278 * (d0 + 2) ^ 10 :=
    mul_nonneg C10_278_nonneg (pow_nonneg (by linarith) 10)
  have hCd2nn : (0 : ℝ) ≤ Cd2_278 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg Cd2_278_nonneg (pow_nonneg (by linarith) 2))
    positivity
  have hCrnn : (0 : ℝ) ≤ Cr_278 * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg Cr_278_nonneg (by positivity))
    apply Real.logb_nonneg (by norm_num)
    have hcast : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith
  linarith [hC10nn, hCd2nn, hCrnn]

/-! ## §3. `step277` (Sub322 `step269` skeleton + amendments) -/


set_option maxHeartbeats 1600000 in
theorem step277 
    (h : KmInputs279)
    {d0 : ℝ} (hd0 : 0 ≤ d0) (c : Cfg265)
    (hsub : c.2.2 ⊆ box261 c.2.1)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density265 c)
    (hrbound : (c.1 : ℝ) ≤ Rbound270 K63_278 (d0 + 2)) :
    ManyProps277 (Cprog := Cprog274 K63_278 d0) c ∨
      ∃ c' : Cfg265, StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c c' := by
  classical
  obtain ⟨r, Ns, A⟩ := c
  have hμd0 : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := hdens
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg A _
  have hAne : A.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hμ0 : density261 A (box261 Ns) = 0 := by
      unfold density261
      rw [hcon]
      simp
    linarith [hμpos, hμ0.le]
  by_cases hr0 : r = 0
  · -- Rank 0: `A` is a singleton in the one-point space.
    subst hr0
    left
    have hboxcard : (box261 Ns).card = 1 := by
      rw [card_box261]
      simp
    have hAcard : A.card = 1 := by
      have hle : A.card ≤ 1 := by
        have h1 := Finset.card_le_card hsub
        rw [hboxcard] at h1
        exact h1
      have hge : 1 ≤ A.card := Finset.card_pos.mpr hAne
      omega
    obtain ⟨a, haA⟩ := Finset.card_eq_one.mp hAcard
    have hmid : midCount261 A = 1 := by
      rw [haA]
      unfold midCount261 midTripleSet261
      rw [Finset.filter_true_of_mem]
      · simp
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_singleton] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        rw [h1, h2, h3]
    have hμeq : density261 A (box261 Ns) = 1 := by
      unfold density261
      rw [hAcard, hboxcard]
      norm_num
    show (1 / 18 : ℝ) * (((0 : ℕ) : ℝ)) ^ (-(Cprog274 K63_278 d0 * ((0 : ℕ) : ℝ)))
      * density261 A (box261 Ns)
      * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
    rw [hmid, hμeq]
    simp [hAcard]
    norm_num
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    by_cases hr1eq : r = 1
    · subst hr1eq
      by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · -- Roth route (μ ≤ 1/2): diagonal case unconditional
        -- (`many14_of_small271`); non-diagonal via `rothInput281_of_279`
        -- (Sub376 discharge: ¬dom packaging successor at the genuine
        -- `StepProps270` scale; dom via spectrum/Many), converted to
        -- the local chain by `stepProps270_local_of_361279`.
        by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
        · exact Or.inl (manyProps277_rank1_iff277.mpr
            (manyPropsWeak_mono271 (by norm_num) _
              (many14_of_small271 hdiag)))
        · rcases rothInput281_of_279 h hd0 hsub hdens hμle
            (not_le.mp hdiag) with hm | hstep
          · exact Or.inl (manyProps277_rank1_iff277.mpr
              (manyPropsWeak_mono271 (by norm_num) _ hm))
          · obtain ⟨c', hc'⟩ := hstep
            have hc'270 : StepProps270 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
                (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c' :=
              stepProps270_local_of_361279 hc'
            exact Or.inr ⟨c', stepProps270_rank1_Csize_irrel hc'270⟩
      · -- Strong route (μ > 1/2): Rank1High273 in-copy from
        -- hW270Norm277 + hRank1Realize277 (Sub340 hRank1High273):
        -- ManyPropsWeak (1/18) or genuine StepProps269 successor.
        rcases h.hRank1High279 hd0 hsub hdens (not_le.mp hμle) with hm | hstep
        · exact Or.inl (manyProps277_rank1_iff277.mpr hm)
        · obtain ⟨c', hc'⟩ := hstep
          have hc'270 : StepProps270 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
              (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c' := hc'
          exact Or.inr ⟨c', stepProps270_rank1_Csize_irrel hc'270⟩
    · have hr2 : 2 ≤ r := by omega
      have h810 := hProp810_277_of_record h hd0 hrbound hr2 hsub
      unfold Prop810Outcome810 at h810
      rcases h810 with h810 | h810
      · left
        show (1 / 18 : ℝ) * ((r : ℝ)) ^ (-(Cprog274 K63_278 d0 * (r : ℝ))) * density261 A (box261 Ns)
          * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
        have hnn : (0 : ℝ) ≤ ((r : ℝ)) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
            * density261 A (box261 Ns) * (A.card : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (density261_nonneg _ _)) (by positivity)
        linarith [h810, hnn]
      · obtain ⟨r', Ns', A', φ810, hA'sub, hφbox, hφfree, hr'le, hsize310,
          hbranch⟩ := h810
        have hinj810 : Set.InjOn φ810 ↑A' :=
          fun x hx y hy hxy => hφfree.injOn261 x hx y hy hxy
        have hcardIm810 : (A'.image φ810).card = A'.card :=
          Finset.card_image_of_injOn hinj810
        have hsize2 : (r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ))) * (A.card : ℝ)
            ≤ ((A'.image φ810).card : ℝ) := by
          rw [hcardIm810]
          exact hsize310
        have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hsize2pow : (2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)))
              * (A.card : ℝ)
            ≤ ((A'.image φ810).card : ℝ) := by
          have heq : (r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ)))
              = (2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ))) :=
            rpow_eq265 hrposR
          rw [heq] at hsize2
          exact hsize2
        rcases hbranch with ⟨hdensret, hNice⟩ | hdensinc
        · -- Nice branch: Prop. 8.9 (Sub295) + Lem. 8.4 (Sub294) + B4.
          by_cases hr'0 : r' = 0
          · subst hr'0
            have hbox1 : (box261 Ns').card = 1 := by
              rw [card_box261]
              simp
            have hA'ne : A'.Nonempty := by
              by_contra hcon
              rw [Finset.not_nonempty_iff_eq_empty] at hcon
              have h0 : (A'.card : ℝ) = 0 := by rw [hcon]; simp
              have hpos : (0 : ℝ) < (1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns) :=
                mul_pos (by norm_num)
                  (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0)
              rw [h0, zero_div] at hdensret
              linarith [hpos, hdensret]
            have hImcard1 : (A'.image φ810).card = 1 := by
              have hsubbox : A'.image φ810 ⊆ box261 Ns' := by
                intro x hx
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact hφbox a ha
              have hle1 : (A'.image φ810).card ≤ 1 := by
                have h1 := Finset.card_le_card hsubbox
                rw [hbox1] at h1
                exact h1
              have hge1 : 1 ≤ (A'.image φ810).card :=
                Finset.card_pos.mpr (hA'ne.image _)
              omega
            have hmidIm : midCount261 (A'.image φ810) = 1 := by
              obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hImcard1
              rw [ha0]
              unfold midCount261 midTripleSet261
              rw [Finset.filter_true_of_mem]
              · simp
              · intro x hx
                simp only [Finset.mem_product, Finset.mem_singleton] at hx
                obtain ⟨h1, h2, h3⟩ := hx
                rw [h1, h2, h3]
            by_cases hμsmall : (1 + 1 / 1024) * density261 A (box261 Ns) ≤ 1
            · right
              refine ⟨⟨0, Ns', A'.image φ810⟩, ?_, ?_, ?_, ?_, ?_⟩
              · intro x hx
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact hφbox a ha
              · show (1 + 1 / 1024) * density261 A (box261 Ns)
                  ≤ density261 (A'.image φ810) (box261 Ns')
                have hdens1 : density261 (A'.image φ810) (box261 Ns') = 1 := by
                  unfold density261
                  rw [hImcard1, hbox1]
                  norm_num
                rw [hdens1]
                exact hμsmall
              · show ((0 : ℕ) : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
                have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
                  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 8)
                have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
                simp only [Nat.cast_zero]
                exact add_nonneg hrnn hKnn
              · show (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
                  ≤ ((A'.image φ810).card : ℝ)
                rw [hImcard1]
                simp only [Nat.cast_one]
                have hle := csizeterm_le_loss277 h hd0 r
                have hmul : (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
                    ≤ (2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)))
                      * (A.card : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by linarith [hle])
                have h2 := hsize2pow
                rw [hImcard1] at h2
                simp only [Nat.cast_one] at h2
                exact le_trans hmul h2
              · show ((midCount261 (A'.image φ810) : ℕ) : ℝ)
                  ≤ ((midCount261 A : ℕ) : ℝ)
                rw [hmidIm]
                simp only [Nat.cast_one]
                have hh1 : A.card ≤ midCount261 A := card_le_midCount271 A
                have hh2 : 1 ≤ A.card := Finset.card_pos.mpr hAne
                exact_mod_cast le_trans hh2 hh1
            · left
              show (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ))) * density261 A (box261 Ns)
                * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ)
              have hA'card1 : A'.card = 1 := by
                rw [← hcardIm810]
                exact hImcard1
              have hsizeA : (r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ))) * (A.card : ℝ) ≤ 1 := by
                have hh := hsize310
                rw [hA'card1] at hh
                simpa using hh
              have hAle : (A.card : ℝ) ≤ (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ)) := by
                have hpos : (0 : ℝ) < (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ)) :=
                  Real.rpow_pos_of_pos hrposR _
                have he : (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ))
                    * (r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ))) = 1 := by
                  rw [← Real.rpow_add hrposR, add_neg_cancel, Real.rpow_zero]
                calc (A.card : ℝ)
                    = ((r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ))
                        * (r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ)))) * (A.card : ℝ) := by
                      rw [he, one_mul]
                  _ = (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ))
                        * ((r : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ))) * (A.card : ℝ)) := by ring
                  _ ≤ (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ)) * 1 :=
                      mul_le_mul_of_nonneg_left hsizeA hpos.le
                  _ = (r : ℝ) ^ (Csize274 K63_278 d0 * (r : ℝ)) := mul_one _
              have hAle2 : (A.card : ℝ) ≤ (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ)) :=
                le_trans hAle (Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))
                  (mul_le_mul_of_nonneg_right (Csize274_le_Cprog274_277 hd0) (Nat.cast_nonneg _)))
              have hPQ : (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                  * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ)) = 1 := by
                rw [← Real.rpow_add hrposR, neg_add_cancel, Real.rpow_zero]
              have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
              have hfacnn : (0 : ℝ) ≤ (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ))) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              have hμle1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
              have hstep1 : (A.card : ℝ) ^ 2
                  ≤ (A.card : ℝ) * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ)) := by
                rw [sq]
                exact mul_le_mul_of_nonneg_left hAle2 hAnn
              have hstep2 : (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                    * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ))) * (A.card : ℝ) ^ 2 := by
                have hnn : (0 : ℝ) ≤ (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                    * (A.card : ℝ) ^ 2 :=
                  mul_nonneg (mul_nonneg (by norm_num) hfacnn) (sq_nonneg _)
                calc (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                      * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                    = ((1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                        * (A.card : ℝ) ^ 2) * density261 A (box261 Ns) := by ring
                  _ ≤ ((1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                        * (A.card : ℝ) ^ 2) * 1 :=
                      mul_le_mul_of_nonneg_left hμle1 hnn
                  _ = (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                        * (A.card : ℝ) ^ 2 := by ring
              have hstep3 : (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                    * (A.card : ℝ) ^ 2
                  ≤ (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                    * ((A.card : ℝ) * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (by norm_num) hfacnn)
              have hstep4 : (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                    * ((A.card : ℝ) * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ)))
                  = (1 / 18 : ℝ) * (A.card : ℝ) := by
                calc (1 / 18 : ℝ) * (r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                      * ((A.card : ℝ) * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ)))
                    = (1 / 18 : ℝ)
                        * ((r : ℝ) ^ (-(Cprog274 K63_278 d0 * (r : ℝ)))
                          * (r : ℝ) ^ (Cprog274 K63_278 d0 * (r : ℝ))) * (A.card : ℝ) := by ring
                  _ = (1 / 18 : ℝ) * (A.card : ℝ) := by rw [hPQ]; ring
              have hcardleR : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
                exact_mod_cast card_le_midCount271 A
              exact le_trans hstep2 (le_trans hstep3 (le_trans (le_of_eq hstep4)
                (le_trans (by linarith [hAnn] : (1 / 18 : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ))
                  hcardleR)))
          · right
            have hr'pos : 0 < r' := Nat.pos_of_ne_zero hr'0
            unfold IsNice810 at hNice
            obtain ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩ := hNice
            set A₀ : Finset (Fin r' → ℤ) := A'.image φ810 with hA₀def
            have hNice' : IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns' A₀ := by
              refine ⟨hprime, hinjNs, hA0subbox, hupper, h3nice, h4nice⟩
            have hNpos : ∀ i, 0 < Ns' i := fun i => (hprime i).1.pos
            haveI : ∀ i, NeZero (Ns' i) := fun i => ⟨(hNpos i).ne'⟩
            -- Ex73 discharge FIRST (Sub349 hEx73_273_discharge_full275
            -- at δ_nice = (1/512)/(2r)): no width/scale hypothesis.
            have hδnice_pos : (0 : ℝ) < (1 / 512) / (2 * (r : ℝ)) :=
              div_pos (by norm_num) (mul_pos (by norm_num) hrposR)
            have hδnice_le : (1 / 512) / (2 * (r : ℝ)) ≤ 1 / 2 := by
              rw [div_le_iff₀ (mul_pos (by norm_num) hrposR)]
              have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              linarith
            have hex73 : ∃ (Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ))
                (ρ : ℝ) (m' : Fin r' → ℕ),
                doubledCube263 Ns' m' = bohrSet Γ ρ ∧ IsRegularBohr Γ ρ ∧
                (∀ i, m' i ≤ shrunkM265 ((1 / 512) / (2 * (r : ℝ))) Ns' i) ∧
                Γ.card = r' ∧ 0 < ρ ∧ ρ ≤ 1 := by
              obtain ⟨m', ρ', hm'le, -, hEq, hreg, -, hcard, hρpos, hρle1, -⟩ :=
                hEx73_273_discharge_full275 hr'pos hprime hδnice_pos hδnice_le
              exact ⟨gamma265 Ns', ρ', m', hEq, hreg, hm'le, hcard, hρpos, hρle1⟩
            obtain ⟨Γ, ρ, m', hB_eq, hreg, hm'le, hΓcard, hρpos, hρle1⟩ := hex73
            have hΓ1 : 1 ≤ Γ.card := by rw [hΓcard]; omega
            have hΓle : (Γ.card : ℝ) ≤ (r' : ℝ) := by
              have hlenat : Γ.card ≤ r' := hΓcard.le
              exact_mod_cast hlenat
            -- Repair at the prescribed adjusted cube m'.
            obtain ⟨v, Mmid, δ', hδ'pos, hδ'le, hmrep, hA₀U, hinjCube,
              hinjMod, hvmid, hR, hcardIm, h3rep⟩ :=
              h.hRepair279 hNice' hm'le
            have hdensA₀ : density261 A₀ (box261 Ns')
                = (A'.card : ℝ) / ((box261 Ns').card : ℝ) := by
              unfold density261
              rw [hcardIm810]
            have hdensA₀ge : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                ≤ density261 A₀ (box261 Ns') := by
              rw [hdensA₀]
              exact hdensret
            have hdensA₀half : (2 : ℝ) ^ (-(d0 + 1))
                ≤ density261 A₀ (box261 Ns') := by
              have hstep : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A₀ (box261 Ns') := by
                have hf : (1 : ℝ) / 2 ≤ 1 - 5 * (1 / 512) := by norm_num
                have hmul := mul_le_mul_of_nonneg_right hf hμnn
                have hmul2 : (2 : ℝ) ^ (-d0) / 2 ≤ density261 A (box261 Ns) / 2 :=
                  div_le_div_of_nonneg_right hμd0 (by norm_num)
                have h1 : (2 : ℝ) ^ (-d0) / 2
                    ≤ (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns) := by
                  linarith [hmul, hmul2]
                exact le_trans h1 hdensA₀ge
              rw [rpow_neg_add_one265]
              exact hstep
            have h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
                ≤ ((A₀.card : ℝ) / ((box261 Ns').card : ℝ)) / 4 * (A₀.card : ℝ) := by
              intro z hz
              have h4z := h4nice z hz
              unfold density261 at h4z
              exact h4z
            have hBoxpos : (0 : ℝ) < ((box261 Ns').card : ℝ) := by
              have hpos : 0 < (box261 Ns').card := by
                rw [card_box261]
                exact Finset.prod_pos (fun i _ => hNpos i)
              exact_mod_cast hpos
            have hA'ne : A'.Nonempty := by
              by_contra hcon
              rw [Finset.not_nonempty_iff_eq_empty] at hcon
              have h0 : (A'.card : ℝ) = 0 := by rw [hcon]; simp
              have hpos : (0 : ℝ) < (1 - 5 * (1 / 512 : ℝ))
                  * density261 A (box261 Ns) :=
                mul_pos (by norm_num)
                  (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμd0)
              rw [h0, zero_div] at hdensret
              linarith [hpos, hdensret]
            have hA₀ne : A₀.Nonempty := hA'ne.image _
            set dℕ : ℕ := ⌈d0 + 1⌉₊ with hdℕdef
            have hμd : ((2 : ℝ) ^ dℕ)⁻¹ ≤ density261 A₀ (box261 Ns') := by
              have h1 : ((2 : ℝ) ^ dℕ)⁻¹ = (2 : ℝ) ^ (-(dℕ : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              rw [h1]
              refine le_trans ?_ hdensA₀half
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              have hceil : d0 + 1 ≤ (dℕ : ℝ) := Nat.le_ceil _
              linarith
            have hkchoice : (2 : ℝ) ^ (dℕ + 1) ≤ (3 / 2) ^ (4 * (dℕ + 1)) := by
              calc (2 : ℝ) ^ (dℕ + 1) ≤ ((3 / 2) ^ 4) ^ (dℕ + 1) :=
                    pow_le_pow_left₀ (by norm_num) (by norm_num) _
                _ = (3 / 2) ^ (4 * (dℕ + 1)) := by rw [← pow_mul]
            have hkE : Even (4 * (dℕ + 1)) := ⟨2 * (dℕ + 1), by ring⟩
            have hk2 : 2 ≤ 4 * (dℕ + 1) := by omega
            obtain ⟨k2, hk2pos, -, hnorm⟩ :=
              prop89_of_hRepairAdjusted275 hA₀ne hBoxpos hinjCube hvmid hR
                hcardIm cardK265 h4 hkE hk2 hkchoice h3rep hμd hρpos.le hB_eq hreg
            have hsafe : IsSafe262 A₀ (modMap262 Ns') (bohrSet Γ ρ) :=
              bohr_isSafe_of_doubledCube_eq264 hNpos hδ'pos hδ'le hmrep hA₀U hB_eq
            have hφadd : ∀ a b, modMap262 Ns' (a + b)
                = modMap262 Ns' a + modMap262 Ns' b :=
              fun a b => modMap_add264 a b
            have h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
                {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
                {ε ν η Dexp D263 : ℝ},
                0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
                M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
                η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
                2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
                Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
                  k ε Dexp →
                2 * Dexp + 4 * Real.log 2 ≤ D263 →
                ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
                  (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
                  T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
                  0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
                  ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
                  (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
                      (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
                  (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
                    ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
                  (∀ γ ∈ Finset.univ.filter
                      (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
                        ‖fourierCoeff (densityOfSubset X) ψ‖),
                    ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
                  (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
                    ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
                      convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
                      4 * ε * (((A.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((M.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  (∀ x,
                    ‖convExp (iterConv (densityOfSubset X) k)
                        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
                      convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
                      ε * (((A.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((M.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
                    2 * Real.log 2 ≤ D263) := by
              intro Γ0 ρ0 A M L k ε ν η Dexp D263 hρ0 hρ2 hreg0 hdpos hM hL
                hε0 hν0 hν1 hηdef hνle hdecay hSS hD263bd
              exact Sub298CrootSisask.exists_km85_of_ss51_output264
                hρ0 hρ2 hreg0 hdpos hM hL hε0 hν0 hν1 hηdef hνle hdecay
                hSS hD263bd
            have h77 : Prop77Field4π810 := prop77Field4π810_proved
            have hdensA2 : (2 : ℝ) ^ (-(d0 + 1))
                ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
                  ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
              rw [hcardIm, cardK265]
              exact hdensA₀half
            have hSS51_270 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
                {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
                0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
                A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
                (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
                (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
                  ((sumset265 A (bohrSet Γ0 ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
                (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
                (M.card : ℝ) ≤ (L.card : ℝ) →
                ∃ Dexp : ℝ, Dexp ≤ Css278 * ((Dpar : ℝ) + 2) ^ 6 ∧
                  Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
                    k ε Dexp := by
              intro Γ0 ρ0 A M L k ε Dpar hρ0 hρ2 hreg0 hdpos hA hM hL hε0 hkle hεge hKex hηfit hEta
              exact hB1ss51_270_of_326 (le_trans Css269_le_Css271 Css271_le_Css278) hρ0 hρ2 hreg0 hdpos hA hM hL hε0 hkle hεge hKex hηfit hEta
            have hK63ge525 : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63_278 : ℝ) :=
              hK63ge525_of_KmInputs279 h
            have hM1a_277 : ∀ {X Y : Finset (∀ i, ZMod (Ns' i))} {Dpar : ℕ} {K : ℝ},
                X.Nonempty → Y.Nonempty →
                (Y.card : ℝ) ≤ ((negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16)).card : ℝ) →
                (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
                  (Y.card : ℝ) / ((negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16)).card : ℝ) →
                1 ≤ K → K ≤ (2 : ℝ) ^ Dpar →
                ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) →
                ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 →
                innerExp259 (convR260 (densR259 X) (densR259 Y))
                  (subInd262 (A₀.image (modMap262 Ns')) (1 / 16)) ≤ 1 / 128 →
                (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
                  0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
                  ∃ P : Finset (∀ i, ZMod (Ns' i)),
                    P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') →
                ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ν : ℝ)
                  (T X' P P' : Finset (∀ i, ZMod (Ns' i)))
                  (z t : ∀ i, ZMod (Ns' i)),
                  T ⊆ bohrSet Γ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
                  0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
                  ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
                    + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
                  (((ρ * ν * (1 / 2 : ℝ) ^ 2)
                      / (1000000 * (Γ.card : ℝ) ^ 2
                        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
                  (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
                      / (8000000 * (Γ.card : ℝ) ^ 2
                        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ') ∧
                  (∀ t ∈ bohrSet (Γ ∪ Δ) ρ', ∀ x,
                    ‖convExp (convExp (indFun263 X) (indFun263 Y))
                        (indFun263 (negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16))) (x + t)
                      - convExp (convExp (indFun263 X) (indFun263 Y))
                          (indFun263 (negSublevel269 (A₀.image (modMap262 Ns')) (1 / 16))) x‖ ≤
                      4 * (1 / 512 : ℝ) * (((X.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                        ((Y.card : ℝ) /
                          ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
                  ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
                  0 < ν ∧ ν ≤ 1
                    ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
                  P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
                    innerExp259 (densR259 P') (subInd262 (A₀.image (modMap262 Ns')) (1 / 16)) ≤ 1 / 64 := by
              intro X Y Dpar K hX hY hEta hηfit hK1 hKle hdbl hpow4 htrig hPof
              exact m1a_closed277_repaired hρpos (le_trans hρle1 (by norm_num)) hreg
                (by exact_mod_cast (lt_of_lt_of_le (show (0 : ℕ) < 1 by norm_num) hΓ1) :
                  (0 : ℝ) < (Γ.card : ℝ))
                hX hY (hA₀ne.image _) hEta hηfit hK1 hKle hdbl hd0 hpow4 hK63ge525 htrig hPof
            obtain ⟨rbound, sbound, hspec, hrbound2, hsbound⟩ :=
              hB3stage3_279 Css271_le_Css278 K63_278_ge_Css278 hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle
                (hA₀ne.image _) hdensA2 hk2pos hd0 h85 hSS51_270 h77 hM1a_277
                (fun hh hΓeq hρeq hηpos hηρ2 hexp0 hexp =>
                  h.hDblEta279 hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle
                    (hA₀ne.image _) hdensA2 hd0 hh hΓeq hρeq hηpos hηρ2 hexp0 hexp)
            -- Lem. 8.4 nice branch. The Sub294/Sub291 wrappers
            -- (`nice_then_increment810`, `prop89_then_lemma84_of_stage12_263`)
            -- carry an explicit `[Fintype H]` hypothesis, unavailable at
            -- `H = Fin r' → ℤ`; reproved here from Sub291 stages 1+2 and
            -- Sub288 `lemma84_of_inputs262` at the finite group, plus the
            -- safety pullback directly from `IsSafe262`.
            obtain ⟨P, Rprog, θ, hprog, hPsub, hrankP, hsboundP, hdensP⟩ :=
              lemma84_of_stage2_preserved279 (hA₀ne.image _) hk2pos hreg hρpos hρle1
                hΓ1 hd0 hnorm hspec
                (fun hh hΓeq hρeq hexp0 => h.hBudget279 hh hΓeq hρeq hd0 hexp0)
            have h32 : (1 : ℝ) + 1 / 4 / 8 = 1 + 1 / 32 := by norm_num
            rw [h32] at hdensP
            have hfreePull : Freiman2HomG262
                (A₀.filter (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') := by
              intro x hx y hy u hu v hv hsum
              have hs := hsafe θ
              rw [Finset.mem_filter] at hx hy hu hv
              exact hs x (Finset.mem_filter.mpr ⟨hx.1, hPsub hx.2⟩)
                y (Finset.mem_filter.mpr ⟨hy.1, hPsub hy.2⟩)
                u (Finset.mem_filter.mpr ⟨hu.1, hPsub hu.2⟩)
                v (Finset.mem_filter.mpr ⟨hv.1, hPsub hv.2⟩) hsum
            obtain ⟨Nsnext, Anext, hAnextsub, hdensNextEq, hcountNext,
              hcardNext⟩ :=
              nextPack269_of_267 (Ns := Ns) (A := A) (A' := A') (φ810 := φ810) (P := P)
                (A2 := A₀.image (modMap262 Ns')) hA'sub rfl hprog hfreePull hφfree
                hinjMod
            refine ⟨⟨Rprog, Nsnext, Anext⟩, hAnextsub, ?_, ?_, ?_, hcountNext⟩
            · -- Density increment `(1+1/1024)·μ ≤ μ_next`.
              show (1 + 1 / 1024) * density261 A (box261 Ns)
                ≤ density261 Anext (box261 Nsnext)
              have hdensNextEq' : density261 Anext (box261 Nsnext)
                  = ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) :=
                hdensNextEq
              rw [hdensNextEq']
              have hGcyc : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
                  = ((box261 Ns').card : ℝ) := cardK265
              have hA2card : ((A₀.image (modMap262 Ns')).card : ℝ)
                  = (A₀.card : ℝ) := by exact_mod_cast hcardIm
              have hstep1 : (1 + 1 / 1024) * density261 A (box261 Ns)
                  ≤ (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)) := by
                have hfac := (factor_unified810).1
                have hmul := mul_le_mul_of_nonneg_right hfac hμnn
                have heq : (1 + 1 / 32) * (1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)
                    = (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                      * density261 A (box261 Ns)) := by ring
                rw [heq] at hmul
                exact hmul
              have hstep2 : (1 + 1 / 32) * ((1 - 5 * (1 / 512 : ℝ))
                    * density261 A (box261 Ns))
                  ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) / (P.card : ℝ) := by
                have h1 : (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                    ≤ ((A₀.image (modMap262 Ns')).card : ℝ) /
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
                  rw [hA2card, hGcyc]
                  exact hdensA₀ge
                have hmul := mul_le_mul_of_nonneg_left h1
                  (show (0 : ℝ) ≤ 1 + 1 / 32 by norm_num)
                exact le_trans hmul hdensP
              exact le_trans hstep1 hstep2
            · -- Rank step.
              show (Rprog : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
              have hΓle' : (Γ.card : ℝ) ≤ (r : ℝ) := by
                refine le_trans hΓle ?_
                exact_mod_cast hr'le
              linarith [hrankP, hrbound, hΓle']
            · -- Size step.
              show (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
                ≤ (Anext.card : ℝ)
              have hGcycpos : (0 : ℝ)
                  < ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
                exact_mod_cast Fintype.card_pos
              have hPpos : (0 : ℝ) < (P.card : ℝ) := by
                have hsbpos : (0 : ℝ) < sbound :=
                  lt_of_lt_of_le (mul_pos hGcycpos
                    (Real.rpow_pos_of_pos (by norm_num) _)) hsbound
                exact lt_of_lt_of_le hsbpos hsboundP
              have hPge : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                    (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
                      + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                      + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                  ≤ (P.card : ℝ) :=
                le_trans hsbound hsboundP
              set loss3' : ℝ := C10_278 * (d0 + 2) ^ 10
                + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) with hloss3'def
              have hstep1 : (2 : ℝ) ^ (-loss3')
                    * ((A₀.image (modMap262 Ns')).card : ℝ)
                  ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := by
                have hmul1 : (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ)
                    ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) :=
                  (le_div_iff₀ hPpos).mp hdensP
                have hnn1 : (0 : ℝ) ≤ (1 + 1 / 32) *
                    (((A₀.image (modMap262 Ns')).card : ℝ) /
                      ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) := by
                  apply mul_nonneg (by norm_num)
                  positivity
                have hmul2 := mul_le_mul_of_nonneg_left hPge hnn1
                have hGne : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≠ 0 :=
                  hGcycpos.ne'
                have heq2 : (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) *
                        (2 : ℝ) ^ (-loss3'))
                    = (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                      (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                        (2 : ℝ) ^ (-loss3')) := by
                  field_simp
                have hge1 : (1 : ℝ) ≤ 1 + 1 / 32 := by norm_num
                have hnn2 : (0 : ℝ) ≤ ((A₀.image (modMap262 Ns')).card : ℝ) *
                    (2 : ℝ) ^ (-loss3') :=
                  mul_nonneg (Nat.cast_nonneg _)
                    (Real.rpow_pos_of_pos (by norm_num) _).le
                calc (2 : ℝ) ^ (-loss3')
                      * ((A₀.image (modMap262 Ns')).card : ℝ)
                    = ((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3') := by ring
                  _ = 1 * (((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3')) := by ring
                  _ ≤ (1 + 1 / 32) * (((A₀.image (modMap262 Ns')).card : ℝ)
                      * (2 : ℝ) ^ (-loss3')) :=
                      mul_le_mul_of_nonneg_right hge1 hnn2
                  _ = (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
                      (((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                        (2 : ℝ) ^ (-loss3')) := heq2
                  _ ≤ (1 + 1 / 32) *
                      (((A₀.image (modMap262 Ns')).card : ℝ) /
                        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) * (P.card : ℝ) :=
                      mul_le_mul_of_nonneg_left hPge hnn1
                  _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hmul1
              have hloss3le : loss3'
                  ≤ loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r
                    - Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ) := by
                have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
                have hCd2le : Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    ≤ Cd2_278 * (d0 + 2) ^ 2 * ((r : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith)
                    (mul_nonneg Cd2_278_nonneg (pow_nonneg (by linarith) 2))
                have hCrle : Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                    ≤ Cr_278 * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by
                  have hlogmono : Real.logb 2 ((r' : ℝ) + 1)
                      ≤ Real.logb 2 ((r : ℝ) + 1) :=
                    logb2_mono265 (by positivity) (by linarith)
                  have hlognn : (0 : ℝ) ≤ Real.logb 2 ((r' : ℝ) + 1) :=
                    Real.logb_nonneg (by norm_num) (by
                      have hcc : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg _
                      linarith)
                  have hstep : ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                      ≤ ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) :=
                    mul_le_mul (by linarith) hlogmono hlognn (by positivity)
                  calc Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
                      = Cr_278 * (((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)) := by ring
                    _ ≤ Cr_278 * (((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1)) :=
                        mul_le_mul_of_nonneg_left hstep Cr_278_nonneg
                    _ = Cr_278 * ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 1) := by ring
                unfold loss270
                rw [hloss3'def]
                linarith [hCd2le, hCrle]
              have hA2cardR : ((A₀.image (modMap262 Ns')).card : ℝ)
                  = ((A'.image φ810).card : ℝ) := by
                rw [hcardIm, hcardIm810]
              rw [hcardNext]
              have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
              calc (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
                  ≤ (2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)))
                    * (2 : ℝ) ^ (-loss3') * (A.card : ℝ) := by
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    apply mul_le_mul_of_nonneg_right _ hAcardnn
                    apply Real.rpow_le_rpow_of_exponent_le
                      (by norm_num : (1 : ℝ) ≤ 2)
                    linarith [hloss3le]
                _ = ((2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)))
                    * (A.card : ℝ)) * (2 : ℝ) ^ (-loss3') := by ring
                _ ≤ ((A₀.image (modMap262 Ns')).card : ℝ) * (2 : ℝ) ^ (-loss3') := by
                    rw [hA2cardR]
                    exact mul_le_mul_of_nonneg_right hsize2pow
                      (Real.rpow_pos_of_pos (by norm_num) _).le
                _ = (2 : ℝ) ^ (-loss3')
                    * ((A₀.image (modMap262 Ns')).card : ℝ) := by ring
                _ ≤ ((A₀.image (modMap262 Ns') ∩ P).card : ℝ) := hstep1
        · -- Direct branch: density factor `1+ε/2 = 1+1/1024`.
          right
          refine ⟨⟨r', Ns', A'.image φ810⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            exact hφbox a ha
          · show (1 + 1 / 1024) * density261 A (box261 Ns)
              ≤ density261 (A'.image φ810) (box261 Ns')
            have hfac : (1 + (1 / 512 : ℝ) / 2) = 1 + 1 / 1024 := by norm_num
            unfold density261
            rw [hcardIm810, ← hfac]
            exact hdensinc
          · show (r' : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
            have hr'cast : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
            have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 8)
            linarith [hr'cast, hKnn]
          · show (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
              ≤ ((A'.image φ810).card : ℝ)
            have hle := csizeterm_le_loss277 h hd0 r
            have hmul : (2 : ℝ) ^ (-(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 r)) * (A.card : ℝ)
                ≤ (2 : ℝ) ^ (-(Csize274 K63_278 d0 * (r : ℝ) * Real.logb 2 (r : ℝ)))
                  * (A.card : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [hle])
            exact le_trans hmul hsize2pow
          · show ((midCount261 (A'.image φ810) : ℕ) : ℝ)
              ≤ ((midCount261 A : ℕ) : ℝ)
            have h1 : midCount261 (A'.image φ810) ≤ midCount261 A' :=
              midCount_image_le261 hφfree
            have h2 : midCount261 A' ≤ midCount261 A :=
              midCount261_mono hA'sub
            exact_mod_cast le_trans h1 h2



noncomputable def nextCfg277 
    (h : KmInputs279) (d0 : ℝ) (c : Cfg265) :
    Cfg265 :=
  @dite Cfg265 ((∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c c')
      ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) c) (Classical.propDecidable _)
    (fun hex => Classical.choose hex.1) (fun _ => c)

theorem nextCfg277_of_not 
    (h : KmInputs279) (d0 : ℝ) (c : Cfg265)
    (hcond : ¬ ((∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c c')
      ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) c)) :
    nextCfg277 h d0 c = c := by
  unfold nextCfg277
  rw [dif_neg hcond]

theorem nextCfg277_step 
    (h : KmInputs279) (d0 : ℝ) (c : Cfg265)
    (hcond : (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c c')
      ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) c) :
    StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c (nextCfg277 h d0 c) := by
  unfold nextCfg277
  rw [dif_pos hcond]
  exact Classical.choose_spec hcond.1

/-- Iterated greedy chain from an initial configuration. -/
noncomputable def seqCfg277 
    (h : KmInputs279) (d0 : ℝ)
    (c0 : Cfg265) (n : ℕ) : Cfg265 :=
  Nat.rec c0 (fun _ c => nextCfg277 h d0 c) n

theorem seqCfg277_zero 
    (h : KmInputs279) (d0 : ℝ) (c0 : Cfg265) :
    seqCfg277 h d0 c0 0 = c0 := rfl

theorem seqCfg277_succ 
    (h : KmInputs279) (d0 : ℝ) (c0 : Cfg265)
    (n : ℕ) :
    seqCfg277 h d0 c0 (n + 1) = nextCfg277 h d0 (seqCfg277 h d0 c0 n) := rfl

/-- Terminal predicate for the chain: many-progressions already, or
no Lemma 6.6 step exists (spread; many then follows from `step277`). -/
def TerminalAt277 
    (h : KmInputs279) (d0 : ℝ) (c : Cfg265) :
    Prop :=
  ManyProps277 (Cprog := Cprog274 K63_278 d0) c ∨ ¬∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 c c'




/-! ## §4. Final arithmetic at `κ = 1/4` -/


theorem final_arith277 
    (h : KmInputs279)
    {M cardT rn n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (1 / 18 : ℝ) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hrn : (rn : ℝ) ≤ Rbound270 K63_278 (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl278
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC0nn : (0 : ℝ) ≤ C0total278 :=
    by have hh := C0total278_ge_two h; linarith
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total278 * D ^ 12 * Real.log 2
      ≤ Cexpl278 * ℓ ^ 12 := by
    unfold Cexpl278
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC0nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total278 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total278 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total278 * D ^ 12 * Real.log 2
        = (C0total278 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total278 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270; positivity
  have hlogDle : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogDle (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hlogRb : Real.logb 2 (Rbound270 K63_278 D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D := by
    unfold Rbound270
    rw [Real.logb_mul (by linarith : (1 + Cstep265 * (K63_278 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hlog1
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hRbge1 : (1 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270
    have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63_278 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
    Real.logb_nonneg (by norm_num) hRbge1
  have hr' : (rn : ℝ) ≤ Rbound270 K63_278 D := hrn
  have hrankfactor : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)))
      ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) := by
    by_cases hrn0 : rn = 0
    · subst hrn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      have hnn : (0 : ℝ) ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D
          * Real.logb 2 (Rbound270 K63_278 D) :=
        mul_nonneg (mul_nonneg (Cprog274_nonneg277 hd0) hRbnn) hlogRbnn
      calc (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)))
          ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    · have hrnpos : (0 : ℝ) < (rn : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hrn0
      have hrn1 : (1 : ℝ) ≤ (rn : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrn0
      have heq : (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ)))
          = (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ))) :=
        rpow_eq265 hrnpos
      rw [heq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlogmono : Real.logb 2 (rn : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
        logb2_mono265 hrnpos hr'
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (rn : ℝ) :=
        Real.logb_nonneg (by norm_num) hrn1
      have hmul : Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
          ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by
        have h1 : (rn : ℝ) * Real.logb 2 (rn : ℝ)
            ≤ Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) :=
          mul_le_mul hr' hlogmono hlognn hRbnn
        calc Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
            = Cprog274 K63_278 d0 * ((rn : ℝ) * Real.logb 2 (rn : ℝ)) := by ring
          _ ≤ Cprog274 K63_278 d0 * (Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)) :=
              mul_le_mul_of_nonneg_left h1 (Cprog274_nonneg277 hd0)
          _ = Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by ring
      linarith [hmul]
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have hterm1 : Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)
      ≤ (CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 12 := by
    have hcle : Cprog274 K63_278 d0 ≤ CpCoefS272 K63_278 40 * D ^ 1 := by
      have hh := Cprog274_le_coef274 (K63 := K63_278) hd0
      rw [← hDdef] at hh
      simpa using hh
    have h1 := prop810Term_le272 K63_278 (CpCoefS272_nonneg (by norm_num))
      (Cprog274_nonneg277 hd0) hD1 hcle
    rw [Rbound277_eq_Rmax272]
    refine le_trans h1 ?_
    have hnn1 : (0 : ℝ) ≤ CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
      mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
        (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
    have hpowle : D ^ (1 + 10) ≤ D ^ 12 :=
      pow_le_pow_right₀ hD1 (by norm_num)
    exact mul_le_mul_of_nonneg_left hpowle hnn1

  have hterm2 : D + 5 ≤ 2 * D ^ 12 := D_add_five_le273 hD2
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg h
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) + D + 5
        + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total278 * D ^ 12 := by
    unfold C0total278
    linarith [hterm1, hterm2, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total278 * D ^ 12)) ≤ midn := by
    have hfac1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul1 : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
        ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_le_mul hrankfactor hμn
        (Real.rpow_pos_of_pos (by norm_num) _).le hfac1
    have hnn1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_nonneg hfac1 hμnn
    have h2 : ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_le_mul hmul1 hAn2 (by positivity) hnn1
    have hprodnn : (0 : ℝ) ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_nonneg (mul_nonneg hfac1 hμnn) (sq_nonneg _)
    have hE' : (2 : ℝ) ^ (-(C0total278 * D ^ 12))
        ≤ (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(5 : ℝ))
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total278 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(5 : ℝ))
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-(5 : ℝ))
            * (((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
                * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-(5 : ℝ))
            * (((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ ≤ (1 / 18 : ℝ) * (((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2) :=
          mul_le_mul_of_nonneg_right two_rpow_neg_five_le273 hprodnn
      _ = (1 / 18 : ℝ) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 := by ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total278 * D ^ 12))
      = Real.exp (-(C0total278 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])



/-- **Final arithmetic at `κ = 2⁻⁶²`** (279 patch: copy of
`final_arith277` with `hmany` at the Sub369 `ManyProps279`
coefficient `(1/64)·2⁻⁵⁶ = 2⁻⁶²` and `D + 62 ≤ 2·D^12` by Sub369
`D_add_sixtytwo_le279`; same `C0total278`/`Cexpl278`, the `+2`
coefficient absorbing `D + 62`). -/
theorem final_arith279 
    (h : KmInputs279)
    {M cardT rn n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-(62 : ℝ)) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hrn : (rn : ℝ) ≤ Rbound270 K63_278 (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl278
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC0nn : (0 : ℝ) ≤ C0total278 :=
    by have hh := C0total278_ge_two h; linarith
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total278 * D ^ 12 * Real.log 2
      ≤ Cexpl278 * ℓ ^ 12 := by
    unfold Cexpl278
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC0nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total278 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total278 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total278 * D ^ 12 * Real.log 2
        = (C0total278 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total278 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270; positivity
  have hlogDle : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogDle (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hlogRb : Real.logb 2 (Rbound270 K63_278 D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D := by
    unfold Rbound270
    rw [Real.logb_mul (by linarith : (1 + Cstep265 * (K63_278 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hlog1
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hRbge1 : (1 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270
    have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63_278 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
    Real.logb_nonneg (by norm_num) hRbge1
  have hr' : (rn : ℝ) ≤ Rbound270 K63_278 D := hrn
  have hrankfactor : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)))
      ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) := by
    by_cases hrn0 : rn = 0
    · subst hrn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      have hnn : (0 : ℝ) ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D
          * Real.logb 2 (Rbound270 K63_278 D) :=
        mul_nonneg (mul_nonneg (Cprog274_nonneg277 hd0) hRbnn) hlogRbnn
      calc (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)))
          ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    · have hrnpos : (0 : ℝ) < (rn : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hrn0
      have hrn1 : (1 : ℝ) ≤ (rn : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrn0
      have heq : (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ)))
          = (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ))) :=
        rpow_eq265 hrnpos
      rw [heq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlogmono : Real.logb 2 (rn : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
        logb2_mono265 hrnpos hr'
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (rn : ℝ) :=
        Real.logb_nonneg (by norm_num) hrn1
      have hmul : Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
          ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by
        have h1 : (rn : ℝ) * Real.logb 2 (rn : ℝ)
            ≤ Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) :=
          mul_le_mul hr' hlogmono hlognn hRbnn
        calc Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
            = Cprog274 K63_278 d0 * ((rn : ℝ) * Real.logb 2 (rn : ℝ)) := by ring
          _ ≤ Cprog274 K63_278 d0 * (Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)) :=
              mul_le_mul_of_nonneg_left h1 (Cprog274_nonneg277 hd0)
          _ = Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by ring
      linarith [hmul]
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have hterm1 : Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)
      ≤ (CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 12 := by
    have hcle : Cprog274 K63_278 d0 ≤ CpCoefS272 K63_278 40 * D ^ 1 := by
      have hh := Cprog274_le_coef274 (K63 := K63_278) hd0
      rw [← hDdef] at hh
      simpa using hh
    have h1 := prop810Term_le272 K63_278 (CpCoefS272_nonneg (by norm_num))
      (Cprog274_nonneg277 hd0) hD1 hcle
    rw [Rbound277_eq_Rmax272]
    refine le_trans h1 ?_
    have hnn1 : (0 : ℝ) ≤ CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
      mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
        (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
    have hpowle : D ^ (1 + 10) ≤ D ^ 12 :=
      pow_le_pow_right₀ hD1 (by norm_num)
    exact mul_le_mul_of_nonneg_left hpowle hnn1

  have hterm2 : D + 62 ≤ 2 * D ^ 12 :=
      Erdos787Analytic.Sub369Rank2Red.D_add_sixtytwo_le279 hD2
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg h
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) + D + 62
        + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total278 * D ^ 12 := by
    unfold C0total278
    linarith [hterm1, hterm2, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total278 * D ^ 12)) ≤ midn := by
    have hfac1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul1 : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
        ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_le_mul hrankfactor hμn
        (Real.rpow_pos_of_pos (by norm_num) _).le hfac1
    have hnn1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_nonneg hfac1 hμnn
    have h2 : ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_le_mul hmul1 hAn2 (by positivity) hnn1
    have hprodnn : (0 : ℝ) ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_nonneg (mul_nonneg hfac1 hμnn) (sq_nonneg _)
    have hE' : (2 : ℝ) ^ (-(C0total278 * D ^ 12))
        ≤ (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(62 : ℝ))
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total278 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(62 : ℝ))
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-(62 : ℝ))
            * (((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
                * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-(62 : ℝ))
            * (((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 : ℝ) ^ (-(62 : ℝ)) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 := by ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total278 * D ^ 12))
      = Real.exp (-(C0total278 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])




/-! ## §5. Main assembly -/


/-- **KMInput230 assembled from the five named inputs** (corrected
range `T.card ≤ M`; see §0 for the literal form's falsity).
`Cexpl278` is explicit in the record constants. -/
theorem kmInput230_of_inputs279
    
    (h : KmInputs279) :
    KMInput230le265 (Cexpl278) ∧ 0 < Cexpl278 := by
  classical
  refine ⟨?_, Cexpl278_pos h⟩
  intro M T hTsub hTpos hTcardle
  have hM1 : 1 ≤ M := by omega
  have hcardTle : T.card ≤ M + 1 := by
    have h1 := Finset.card_le_card hTsub
    rw [Int.card_Icc] at h1
    simp at h1
    exact h1
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hcardTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [le_div_iff₀ hcardTposR]
    have hcast : (T.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcardTle
    linarith
  have hd0nn : 0 ≤ d0 := by
    rw [hd0def]
    exact Real.logb_nonneg (by norm_num) hratio1
  set c0 : Cfg265 := ⟨1, fun _ => M + 1, initA0265 T⟩ with hc0def
  have hc0sub : c0.2.2 ⊆ box261 c0.2.1 := initA0265_subset hTsub
  have hc0card : c0.2.2.card = T.card := initA0265_card T
  have hc0boxcard : (box261 c0.2.1).card = M + 1 := box261_one_card M
  have hμ0eq : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    rw [hd0def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num)
        (div_pos (by positivity) hcardTposR), inv_div]
  have hdens0 : density265 c0 = (2 : ℝ) ^ (-d0) := by
    unfold density265 density261
    rw [hc0card, hc0boxcard, hμ0eq]
    push_cast
    ring
  set seq : ℕ → Cfg265 := seqCfg277 h d0 c0 with hseqdef
  have hseq0 : seq 0 = c0 := seqCfg277_zero h d0 c0
  have hseqsucc : ∀ i, seq (i + 1) = nextCfg277 h d0 (seq i) :=
    fun i => seqCfg277_succ h d0 c0 i
  have hinvar : ∀ i, (seq i).2.2 ⊆ box261 (seq i).2.1
      ∧ (2 : ℝ) ^ (-d0) ≤ density265 (seq i) := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact ⟨hc0sub, hdens0.ge⟩
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 (seq i) c')
          ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) (seq i)
      · have hstep := nextCfg277_step h d0 (seq i) hcond
        refine ⟨hstep.1, ?_⟩
        have hμnn : (0 : ℝ) ≤ density265 (seq i) := by
          unfold density265
          exact density261_nonneg _ _
        have hge : density265 (seq i)
            ≤ (1 + 1 / 1024) * density265 (seq i) := by
          have h1 : (1 : ℝ) ≤ 1 + 1 / 1024 := by norm_num
          calc density265 (seq i) = 1 * density265 (seq i) := by ring
            _ ≤ (1 + 1 / 1024) * density265 (seq i) :=
                mul_le_mul_of_nonneg_right h1 hμnn
        exact le_trans ih.2 (le_trans hge hstep.2.1)
      · rw [nextCfg277_of_not h d0 _ hcond]
        exact ih
  have hcardpos_seq : ∀ i, 0 < (seq i).2.2.card := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hcard0 : (seq i).2.2.card = 0 := by omega
    have hμ0 : density265 (seq i) = 0 := by
      unfold density265 density261
      rw [hcard0]
      simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hle := (hinvar i).2
    rw [hμ0] at hle
    linarith
  have hstep_at : ∀ i, ¬TerminalAt277 h d0 (seq i) →
      StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 (seq i) (seq (i + 1)) := by
    intro i hterm
    have hcond : (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 (seq i) c')
        ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) (seq i) := by
      unfold TerminalAt277 at hterm
      push_neg at hterm
      exact ⟨hterm.2, hterm.1⟩
    rw [hseqsucc i]
    exact nextCfg277_step h d0 _ hcond
  have hfreeze : ∀ i, TerminalAt277 h d0 (seq i) → seq (i + 1) = seq i := by
    intro i hterm
    rw [hseqsucc i]
    apply nextCfg277_of_not
    rintro ⟨hex, hnmany⟩
    unfold TerminalAt277 at hterm
    rcases hterm with hm | hno
    · exact hnmany hm
    · exact hno hex
  have hfreeze_all : ∀ {j : ℕ}, TerminalAt277 h d0 (seq j) →
      ∀ n, seq (j + n) = seq j := by
    intro j hj n
    induction n with
    | zero => simp
    | succ n ih =>
      have hterm_n : TerminalAt277 h d0 (seq (j + n)) := by
        unfold TerminalAt277 at hj ⊢
        rw [ih]
        exact hj
      have h1 : seq (j + n + 1) = seq (j + n) := hfreeze _ hterm_n
      have h2 : j + (n + 1) = j + n + 1 := by ring
      rw [h2, h1, ih]
  have hnotterm_prefix : ∀ {i : ℕ}, ¬TerminalAt277 h d0 (seq i) →
      ∀ j, j < i → ¬TerminalAt277 h d0 (seq j) := by
    intro i hi j hj htermj
    apply hi
    have h1 : seq i = seq j := by
      have h2 := hfreeze_all htermj (i - j)
      rwa [Nat.add_sub_cancel' hj.le] at h2
    unfold TerminalAt277 at htermj ⊢
    rw [h1]
    exact htermj
  set Dchain : ℝ := d0 + 2 with hDchaindef
  have hDchain1 : (1 : ℝ) ≤ Dchain := by rw [hDchaindef]; linarith [hd0nn]
  have hDchainpos : (0 : ℝ) < Dchain := by linarith
  have hμle : ∀ i, density265 (seq i) ≤ 1 := by
    intro i
    unfold density265
    exact density261_le_one (hinvar i).1
  have hμ0D : (2 : ℝ) ^ (-Dchain) ≤ density265 (seq 0) := by
    rw [hseq0, hdens0]
    show (2 : ℝ) ^ (-(d0 + 2)) ≤ (2 : ℝ) ^ (-d0)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hpre_n : ∀ i, (∀ j, j < i → ¬TerminalAt277 h d0 (seq j)) →
      (i : ℝ) ≤ Cstep265 * Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        (1 + 1 / 1024) * density265 (seq j) ≤ density265 (seq (j + 1)) :=
      fun j hj => (hstep_at j (hi j hj)).2.1
    have hdens := density_iter_prefix810 (μ := fun i => density265 (seq i))
      (γ := 1 / 1024) (by norm_num) i hsteps
    have hle1 : density265 (seq 0) * (1 + 1 / 1024) ^ i ≤ 1 := by
      have h1 : (1 + 1 / 1024) ^ i * density265 (seq 0)
          ≤ density265 (seq i) := hdens
      rw [mul_comm] at h1
      exact le_trans h1 (hμle i)
    have hlog := log_steps_bound261 (ε := 1 / 1024) (d := Dchain)
      (a := density265 (seq 0)) (n := i) (by norm_num) hμ0D hle1
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * Dchain
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hlog
  have hpre_r : ∀ i, (∀ j, j < i → ¬TerminalAt277 h d0 (seq j)) →
      ((seq i).1 : ℝ) ≤ Rbound270 K63_278 Dchain := by
    intro i hi
    have hsteps : ∀ j, j < i →
        ((seq (j + 1)).1 : ℝ) ≤ ((seq j).1 : ℝ)
          + (K63_278 : ℝ) * Dchain ^ 8 :=
      fun j hj => (hstep_at j (hi j hj)).2.2.1
    have hdim := dim_iter_prefix810 (rseq := fun i => (seq i).1)
      (K := K63_278) (c := 8) (d := Dchain) i hsteps
    have hi_le := hpre_n i hi
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hdim
    have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hmul : (i : ℝ) * ((K63_278 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hi_le hKnn
    have heq : (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63_278 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    unfold Rbound270
    linarith [hdim, hmul, hD9ge1]
  obtain ⟨n, hnterm, hnlog, hrn_n, hsn⟩ :=
    exists_terminal810 (TerminalAt := fun i => TerminalAt277 h d0 (seq i))
      (μ := fun i => density265 (seq i)) (rseq := fun i => (seq i).1)
      (s := fun i => Real.logb 2 ((seq i).2.2.card : ℝ))
      (γ := 1 / 1024) (d := Dchain)
      (L := Closs278 * Dchain ^ 11) (K := K63_278) (c := 8)
      (by norm_num)
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hμ0D)
      hμ0D hμle
      (by
        intro i
        by_cases hterm : TerminalAt277 h d0 (seq i)
        · exact Or.inl hterm
        · exact Or.inr (hstep_at i hterm).2.1)
      (by
        intro i hterm
        exact (hstep_at i hterm).2.2.1)
      (by
        intro i hterm
        show Real.logb 2 ((seq i).2.2.card : ℝ)
            - Closs278 * Dchain ^ 11
          ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ)
        have hstep := hstep_at i hterm
        have hr_i : ((seq i).1 : ℝ) ≤ Rbound270 K63_278 (d0 + 2) :=
          hpre_r i (hnotterm_prefix hterm)
        have hloss := loss_bound277 h hd0nn hr_i
        have hsize_mul := hstep.2.2.2.1
        have hcardpos_i : (0 : ℝ) < ((seq i).2.2.card : ℝ) := by
          exact_mod_cast hcardpos_seq i
        have hexple : -(Closs278 * (d0 + 2) ^ 11)
            ≤ -(loss270 (Csize274 K63_278 d0) C10_278 Cd2_278 Cr_278 d0 (seq i).1) := by linarith [hloss]
        have hge : (2 : ℝ) ^ (-(Closs278 * Dchain ^ 11))
              * ((seq i).2.2.card : ℝ)
            ≤ ((seq (i + 1)).2.2.card : ℝ) := by
          refine le_trans ?_ hsize_mul
          apply mul_le_mul_of_nonneg_right _ hcardpos_i.le
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexple
        calc Real.logb 2 ((seq i).2.2.card : ℝ) - Closs278 * Dchain ^ 11
            = Real.logb 2 ((2 : ℝ) ^ (-(Closs278 * Dchain ^ 11))
                * ((seq i).2.2.card : ℝ)) := by
              rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
                hcardpos_i.ne', logb2_rpow_neg265]
              ring
          _ ≤ Real.logb 2 ((seq (i + 1)).2.2.card : ℝ) :=
              logb2_mono265
                (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcardpos_i) hge)
  have hmany_n : ManyProps277 (Cprog := Cprog274 K63_278 d0) (seq n) := by
    rcases hnterm with hm | hno
    · exact hm
    · have hn_le_n : (n : ℝ) ≤ Cstep265 * (d0 + 2) := by
        have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
          Real.log_pos (by norm_num)
        have hstep_eq : Cstep265 * (d0 + 2)
            = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
          rw [hDchaindef]
          unfold Cstep265
          ring
        rw [hstep_eq, le_div_iff₀ hlogpos]
        exact hnlog
      have hrbound_n : ((seq n).1 : ℝ) ≤ Rbound270 K63_278 (d0 + 2) := by
        have hr0 : ((seq 0).1 : ℝ) = 1 := by
          rw [hseq0]
          rfl
        rw [hr0] at hrn_n
        have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) * Dchain ^ 8 :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
        have hn_le' : (n : ℝ) ≤ Cstep265 * Dchain := hn_le_n
        have hmul : (n : ℝ) * ((K63_278 : ℝ) * Dchain ^ 8)
            ≤ (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8) :=
          mul_le_mul_of_nonneg_right hn_le' hKnn
        have heq : (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
            = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
          calc (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
              = (Cstep265 * (K63_278 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
            _ = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
                rw [← pow_succ']
        rw [heq] at hmul
        have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
        have htarget : ((seq n).1 : ℝ) ≤ Rbound270 K63_278 Dchain := by
          unfold Rbound270
          linarith [hrn_n, hmul, hD9ge1]
        exact htarget
      have hstep := step277 h hd0nn (seq n) (hinvar n).1 (hinvar n).2 hrbound_n
      rcases hstep with hm | ⟨c', hc'⟩
      · exact hm
      · exact absurd ⟨c', hc'⟩ hno
  have hcount : ∀ i, ((midCount261 (seq i).2.2 : ℕ) : ℝ) ≤ midRepInt T := by
    intro i
    induction i with
    | zero =>
      rw [hseq0]
      exact (initA0265_midCount T).le
    | succ i ih =>
      rw [hseqsucc i]
      by_cases hcond : (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 (seq i) c')
          ∧ ¬ManyProps277 (Cprog := Cprog274 K63_278 d0) (seq i)
      · exact le_trans (nextCfg277_step h d0 _ hcond).2.2.2.2 ih
      · rw [nextCfg277_of_not h d0 _ hcond]
        exact ih
  have hn_le : (n : ℝ) ≤ Cstep265 * (d0 + 2) := by
    have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
      Real.log_pos (by norm_num)
    have hstep_eq : Cstep265 * (d0 + 2)
        = (Dchain * Real.log 2) / Real.log (1 + 1 / 1024) := by
      rw [hDchaindef]
      unfold Cstep265
      ring
    rw [hstep_eq, le_div_iff₀ hlogpos]
    exact hnlog
  have hrn_n' : ((seq n).1 : ℝ) ≤ Rbound270 K63_278 (d0 + 2) := by
    have hr0 : ((seq 0).1 : ℝ) = 1 := by
      rw [hseq0]
      rfl
    rw [hr0] at hrn_n
    have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) * Dchain ^ 8 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDchainpos.le 8)
    have hn_le' : (n : ℝ) ≤ Cstep265 * Dchain := hn_le
    have hmul : (n : ℝ) * ((K63_278 : ℝ) * Dchain ^ 8)
        ≤ (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8) :=
      mul_le_mul_of_nonneg_right hn_le' hKnn
    have heq : (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
        = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
      calc (Cstep265 * Dchain) * ((K63_278 : ℝ) * Dchain ^ 8)
          = (Cstep265 * (K63_278 : ℝ)) * (Dchain * Dchain ^ 8) := by ring
        _ = (Cstep265 * (K63_278 : ℝ)) * Dchain ^ 9 := by
            rw [← pow_succ']
    rw [heq] at hmul
    have hD9ge1 : (1 : ℝ) ≤ Dchain ^ 9 := one_le_pow₀ hDchain1
    have htarget : ((seq n).1 : ℝ) ≤ Rbound270 K63_278 Dchain := by
      unfold Rbound270
      linarith [hrn_n, hmul, hD9ge1]
    exact htarget
  have hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
      * (T.card : ℝ) ≤ ((seq n).2.2.card : ℝ) := by
    have hcardpos_n : (0 : ℝ) < ((seq n).2.2.card : ℝ) := by
      exact_mod_cast hcardpos_seq n
    have hs0eq : Real.logb 2 ((seq 0).2.2.card : ℝ)
        = Real.logb 2 (T.card : ℝ) := by
      rw [hseq0]
      show Real.logb 2 (c0.2.2.card : ℝ) = Real.logb 2 (T.card : ℝ)
      rw [hc0card]
    rw [hs0eq] at hsn
    have hLHS : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * Dchain ^ 11)))
          * (T.card : ℝ)
        = (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)
            - (n : ℝ) * (Closs278 * Dchain ^ 11)) := by
      have e1 : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * Dchain ^ 11)))
            * (T.card : ℝ)
          = (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * Dchain ^ 11)))
            * (2 : ℝ) ^ (Real.logb 2 (T.card : ℝ)) := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1) hcardTposR]
      rw [e1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have htarget : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * Dchain ^ 11)))
          * (T.card : ℝ)
        ≤ ((seq n).2.2.card : ℝ) := by
      rw [hLHS, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) hcardpos_n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsn
    exact htarget
  have hμn' : (2 : ℝ) ^ (-(d0 + 2)) ≤ density265 (seq n) := by
    refine le_trans ?_ (hinvar n).2
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hd0nn]
  have hμnn' : (0 : ℝ) ≤ density265 (seq n) := by
    unfold density265
    exact density261_nonneg _ _
  have hm : (1 / 18 : ℝ) * ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
      * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
      ≤ midRepInt T := by
    have hm1 : (1 / 18 : ℝ) * ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
        * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
        ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ) := hmany_n
    exact le_trans hm1 (hcount n)
  have hm279 : (2 : ℝ) ^ (-(62 : ℝ)) * ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
      * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
      ≤ midRepInt T := by
    have hcoeff : (2 : ℝ) ^ (-(62 : ℝ)) ≤ 1 / 18 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        two_rpow_neg_five_le273
    have hnn : (0 : ℝ) ≤ ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
        * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2 := by
      have hdnn : (0 : ℝ) ≤ density265 (seq n) := by
        unfold density265
        exact density261_nonneg _ _
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdnn)
        (sq_nonneg _)
    calc (2 : ℝ) ^ (-(62 : ℝ)) * ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
          * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2
        = (2 : ℝ) ^ (-(62 : ℝ)) * (((seq n).1 : ℝ)
            ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ))) * density265 (seq n)
            * (((seq n).2.2.card : ℝ)) ^ 2) := by ring
      _ ≤ (1 / 18 : ℝ) * (((seq n).1 : ℝ)
            ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ))) * density265 (seq n)
            * (((seq n).2.2.card : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
      _ = (1 / 18 : ℝ) * ((seq n).1 : ℝ) ^ (-(Cprog274 K63_278 d0 * ((seq n).1 : ℝ)))
          * density265 (seq n) * (((seq n).2.2.card : ℝ)) ^ 2 := by ring
      _ ≤ midRepInt T := hm
  exact final_arith279 h hM1 hTpos hTcardle hd0nn hd0def hm279 hμn' hAn
    hn_le hrn_n' hμnn'


/-- The literal `KMInput230 (Cexpl278)` modulo the edge case
`T.card > M` (which includes the unsatisfiable `M = 1, T = {0,1}`
case; see `not_kmInput230265`). -/
theorem kmInput230_full_of_inputs279
    
    (h : KmInputs279)
    (hedge : ∀ (M : ℕ) (T : Finset ℤ),
      T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card → M < T.card →
      (T.card : ℝ) ^ 2
        * Real.exp (-(Cexpl278
            * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T) :
    KMInput230 (Cexpl278) := by
  intro M T hsub hpos
  by_cases hle : T.card ≤ M
  · exact (kmInput230_of_inputs279 h).1 M T hsub hpos hle
  · exact hedge M T hsub hpos (lt_of_not_ge hle)




/-- **Final assembly (275)**: `KMInput230le265` modulo exactly the
remaining `KmInputs279` fields (discharge table in report
`sub275_capstone3.md`). -/
theorem kmInput230le279
    
    (h : KmInputs279) :
    KMInput230le265 (Cexpl278) ∧ 0 < Cexpl278 :=
  kmInput230_of_inputs279 h


/-! ## §6. Round-28/29 merge: `KmInputs280` (Sub283 capstone10)

New record replacing the `KmInputs279` Roth/Rank1FormStrong/DblEta
fields (the old record and chain above are retained for provenance;
its `hRothInputs279.1 : PackagingInput281` is refuted in-tree by
Sub380 `not_packagingInput281_zero282`, so `KmInputs279` is not
inhabitable). No `sub283_*.lean` sibling deliverables existed in
`C:\Temp\opencode\` at the start of this patch, so the sibling
theorems are restated here as record fields with statements copied
from the task forms / in-tree Sub376/Sub377/Sub378 sources:

* `hDomConv283` (patch 1): dom + `specFourth ≥ 3589/512` +
  `p ≤ (5/2)N` ⇒ `StepProps270` successor ∨ `Many(1/4)` ∨
  `StepProps275` successor (Sub283DomConv deliverable form; the
  `StepProps275` disjunct is discharged by Sub377
  `DomInput281_amended281_uncond282`, the rest is the field).
* `hSmallRoth283` (patches 1, 6): small-range absorb-or-large
  dichotomy at `C = C0total278`, `ℓ = d0` (exponent
  `C·(d0+2)^12`), replacing both `SmallRoth279` and the
  `hRank1FormStrong279` field.
* `hRepair283` (patch 3): bounded `RepairAdjusted278` form
  (Sub283Repair278 remaining-input form; sibling absent).
* `hfit283` + `hpof283` (patch 4): the `DblEtaRepaired278`
  conclusion split into the fit part and the ∀`Δ` progression part
  (Sub283Hfit remaining form; sibling absent; the η-fit/`525^4`
  budget conjuncts inside `hfit283` are already theorems,
  `dblEta_eta_fit_budget278`).
* Patch 2: no W270 field — Sub362 Q-augmented form discharged
  inline (`w270Norm280_dischargedQ` below; cf.
  `w270Span271Q278_discharged` above, consumed at
  `rank1High273_of_pack279`).
* Patch 5: no KM field — `hKM278` has no projection site in
  `KmInputs279` (only a historical docstring mention), deleted. -/

theorem Closs278_nonneg280 : (0 : ℝ) ≤ Closs278 := by
  have hlog2 : (0 : ℝ)
      ≤ Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) := by
    have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
      mul_nonneg Cstep265_nonneg (Nat.cast_nonneg _)
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have h9 : (0 : ℝ) ≤ 9 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg (Nat.cast_nonneg _)
  have t1 : (0 : ℝ) ≤ CsCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg (CsCoefS272_nonneg (by norm_num))
      (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
  have t3 : (0 : ℝ) ≤ Cd2_278 * (2 + Cstep265 * (K63_278 : ℝ)) :=
    mul_nonneg Cd2_278_nonneg (by linarith)
  have t4 : (0 : ℝ) ≤ Cr_278 * (2 + Cstep265 * (K63_278 : ℝ)) *
      (Real.logb 2 (2 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) :=
    mul_nonneg (mul_nonneg Cr_278_nonneg (by linarith)) (add_nonneg hlog2 h9)
  unfold Closs278
  linarith [t1, t3, t4, C10_278_nonneg]

theorem C0total278_ge_two280 : (2 : ℝ) ≤ C0total278 := by
  have t1 : (0 : ℝ) ≤ CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
      (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
  have t3 : (0 : ℝ) ≤ 2 * Cstep265 * Closs278 :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      Closs278_nonneg280
  unfold C0total278
  linarith [t1, t3]

/-- **280 total-loss coefficient**: `C0total278 + 2 + 2·Cstep·Closs`,
the coefficient that absorbs the KM-form exponent of
`final_arith280` (the `C0total278·D^12` from `ManyPropsKM282`,
`D` from `μn`, and `2·Cstep·Closs·D^12` from `An²`). -/
noncomputable def C0total280 : ℝ :=
  C0total278 + 2 + 2 * Cstep265 * Closs278

theorem C0total280_ge_two280 : (2 : ℝ) ≤ C0total280 := by
  have t3 : (0 : ℝ) ≤ 2 * Cstep265 * Closs278 :=
    mul_nonneg (mul_nonneg (by norm_num) Cstep265_nonneg)
      Closs278_nonneg280
  unfold C0total280
  linarith [C0total278_ge_two280, t3]

noncomputable def Cexpl280 : ℝ :=
  C0total280 * 531441 / (Real.log 2) ^ 11

theorem Cexpl280_pos280 : 0 < Cexpl280 := by
  have hC0 : (0 : ℝ) < C0total280 :=
    lt_of_lt_of_le (by norm_num) C0total280_ge_two280
  unfold Cexpl280
  exact div_pos (mul_pos hC0 (by norm_num))
    (pow_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) 11)

/-- KM coefficient bound: `2^{-C0total278·(d0+2)^12} ≤ 1/4`
(`C0total278 ≥ 2`, `(d0+2)^12 ≥ 1`). -/
theorem two_rpow_neg_C0total280_le_quarter280 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) ≤ 1 / 4 := by
  have hC : (2 : ℝ) ≤ C0total278 := C0total278_ge_two280
  have hpow1 : (1 : ℝ) ≤ (d0 + 2) ^ 12 := one_le_pow₀ (by linarith)
  have hge : (2 : ℝ) ≤ C0total278 * (d0 + 2) ^ 12 := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ C0total278 * (d0 + 2) ^ 12 :=
          mul_le_mul hC hpow1 (by norm_num) (by linarith)
  calc (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        norm_num

/-- `ManyPropsWeak κ` at rank 1 ⇒ Sub378 `ManyPropsKM282` whenever
the KM coefficient `2^{-C0total278·(d0+2)^12}` is `≤ κ`
(Sub378 `manyKM282_of_many275282` form, at `C = C0total278`,
`ℓ = d0`). -/
theorem manyKM280_of_manyWeak280 {d0 : ℝ} (_hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)} {κ : ℝ}
    (hκ : (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) ≤ κ)
    (hm : ManyPropsWeak κ ⟨1, Ns, A⟩) :
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A := by
  have hm' : κ * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      ≤ ((midCount261 A : ℕ) : ℝ) := hm
  have hnn : (0 : ℝ) ≤ density261 A (box261 Ns) * (A.card : ℝ) ^ 2 :=
    mul_nonneg (density261_nonneg A _) (sq_nonneg _)
  unfold Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282
    Erdos787Analytic.Sub359Rank1Iter.mu277
  calc (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) * density261 A (box261 Ns)
        * (A.card : ℝ) ^ 2
      = (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12))
          * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
    _ ≤ κ * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hκ hnn
    _ = κ * density261 A (box261 Ns) * (A.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := hm'

/-- **Dom conversion field form `DomConv283`** (patch 1; task form,
sibling `sub283_domconv.lean` absent at this patch): at a dom prime
`p ∈ (2N, (5/2)N]` with `specFourth ≥ 3589/512`, a genuine local
`StepProps270` successor, or `ManyPropsWeak (1/4)`, or a Sub351
`StepProps275` successor. Hypotheses verbatim from Sub376
`DomInput281` plus the explicit `(p:ℝ) ≤ 5N/2` and
`3589/512 ≤ specFourth` clauses. REMAINING (field `hDomConv283`):
the `StepProps270` disjunct at the genuine scale is exactly the
Sub376 packaging conversion (`dom_step270_of_packaging281`), whose
`PackagingInput281` hypothesis is refuted verbatim by Sub380; the
`StepProps275` disjunct alone is a theorem (Sub377
`DomInput281_amended281_uncond282` / Sub376 `step275_successor281`). -/
def DomConv283 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    density261 A (box261 Ns) ≤ 1 / 2 →
    2 < density261 A (box261 Ns) * (A.card : ℝ) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p → (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      compFourth (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
          (1 / 4 : ℝ)
        < (1 / 2 : ℝ) * specFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ) →
      (3589 / 512 : ℝ) ≤ specFourth
          (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ) →
      (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
          (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
          d0 ⟨1, Ns, A⟩ c') ∨
        Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
        ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
          (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
          (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c'

/-- **Small-range absorb-or-large dichotomy `SmallRoth283`**
(patches 1, 6; sibling `sub283_smallroth.lean` absent at this
patch): below the PNT threshold `N0_279`, at `C = C0total278`,
`ℓ = d0`, either the Sub378 absorption bound
`Absorb282 C0total278 d0 Ns A` (`μ·|A| ≤ 2^{C·(d0+2)^12}`, which
converts to `ManyPropsKM282` by the diagonal triples,
Sub378 `manyKM282_of_absorb282`) or the large branch:
`ManyPropsKM282` at this config or a genuine `StepProps270`
successor. No `μ ≤ 1/2` restriction: the large branch is Sub378's
`Large282` at this `C, ℓ`. REMAINING (field `hSmallRoth283`);
this replaces the old `hRank1FormStrong279` +
`SmallRoth279` components. -/
def SmallRoth283 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Ns 0 < N0_279 →
    Erdos787Analytic.Sub378Rank1Term.Absorb282 C0total278 d0 Ns A ∨
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A ∨
    ∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c'

/-- **DblEta fit part `DblEtaFit283`** (patch 4): the first six
conjuncts of `DblEtaRepaired278`'s conclusion (the `525^4` budget,
`K` bounds, doubling, `Y` bound, η-fit), at a preserved witness
with the explicit exponent hypotheses. The budget/η-fit conjuncts
are theorems at `hh.DparNat` (`dblEta_eta_fit_budget278`); the
doubling witness `K`/`Dpar` remains. REMAINING (field `hfit283`). -/
def DblEtaFit283 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
          A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → 0 < hh.η → hh.η * ρ ≤ 2 →
        0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
        2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
          ≤ 522 * (d0 + 2) ^ 2 →
        ∃ (Dpar : ℕ) (K : ℝ),
          ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
          1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ)

/-- **DblEta progression part `DblEtaPof283`** (patch 4): the
∀`Δ` progression clause of `DblEtaRepaired278`, quantified over
`Dpar, K` satisfying the fit conjuncts. REMAINING (field
`hpof283`). -/
def DblEtaPof283 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}
        (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
          A2 (1 / 4) X Y),
        hh.Γ = Γ → hh.ρ = ρ → 0 < hh.η → hh.η * ρ ≤ 2 →
        0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)) →
        2 * hh.d * (hh.k' : ℝ) + 1
          + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
          ≤ 522 * (d0 + 2) ^ 2 →
        ∀ (Dpar : ℕ) (K : ℝ),
          (((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
          1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ)) →
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
                    + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))

/-- The fit/progression split is faithful: `hfit283` + `hpof283`
reconstruct the old `DblEtaRepaired278` field type. -/
theorem dblEtaRepaired278_of_280 (hfit : DblEtaFit283)
    (hpof : DblEtaPof283) : DblEtaRepaired278 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinjNs hreg hρpos hρle1
    hΓ1 hΓle hA2ne hdensA2 hd0nn X Y hh hΓeq hρeq hηpos hηρ2
    hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  obtain ⟨Dpar, K, h1, h2, h3, h4, h5, h6⟩ :=
    hfit hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle hA2ne hdensA2 hd0nn
      hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  exact ⟨Dpar, K, h1, h2, h3, h4, h5, h6,
    hpof hprime hinjNs hreg hρpos hρle1 hΓ1 hΓle hA2ne hdensA2 hd0nn
      hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- **Patch 2 evidence**: the Q-augmented W270 form is discharged
inline by Sub362; there is no W270 field in `KmInputs280`
(cf. `w270Span271Q278_discharged` in §1). -/
theorem w270Norm280_dischargedQ :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub362W270Norm.W270Span271Q278 (G := G) :=
  Erdos787Analytic.Sub362W270Norm.hW270Norm277_of_334278

/-- **Record `KmInputs280`** (280 patch): five fields in four
genuinely-open groups. Deleted/replaced relative to
`KmInputs279`: `hRothInputs279` (Packaging/Dom/Small conjunction;
`PackagingInput281` refuted by Sub380) → `hDomConv283` +
`hSmallRoth283`; `hRank1FormStrong279` → the `SmallRoth283`
absorb-or-large dichotomy; `hRank1High279` → the large branch of
`SmallRoth283` (μ > 1/2 small case) and the unconditional
`StepProps275` successor (μ > 1/2 large case, `step280_rank1`);
`hRepair279` (Sub349 verbatim) → bounded `hRepair283`;
`hDblEta279` + `hBudget279` → `hfit283` + `hpof283` (the
`522`-exponent bound remains a hypothesis of both, as in
`DblEtaRepaired278`); no W270 field (patch 2), no KM field
(patch 5, unconsumed). -/
structure KmInputs280 where
  /-- Dom conversion (patch 1): see `DomConv283`. REMAINING. -/
  hDomConv283 : DomConv283
  /-- Small-range absorb-or-large dichotomy (patches 1, 6):
  see `SmallRoth283`. REMAINING. -/
  hSmallRoth283 : SmallRoth283
  /-- Prescribed-cube repair in bounded form (patch 3):
  `RepairAdjusted278` (site bounds `0 ≤ δ ≤ 1/2`, `3 ≤ δ·N i`,
  `r·δ ≤ 3/8`); niceness-(3)/`hvmid`/`hinj` clauses are theorems
  under exactly these bounds (`niceness3_at_m'_discharge278`,
  `hvmid_at_adjusted279`, `hinj_at_adjusted279` above), the rest
  is this field. REMAINING. -/
  hRepair283 : RepairAdjusted278
  /-- DblEta fit part (patch 4): see `DblEtaFit283`. REMAINING. -/
  hfit283 : DblEtaFit283
  /-- DblEta progression part (patch 4): see `DblEtaPof283`.
  REMAINING. -/
  hpof283 : DblEtaPof283

/-- **`step280` rank-1 branch, rewired** (patch 1): at a rank-1
config, either the Sub378 KM terminal
`ManyPropsKM282 C0total278 d0 Ns A`, or a genuine local
`StepProps270` successor, or a Sub351 `StepProps275` successor.
Cases: absorb (`Absorb282`, ⇒ KM by diagonal triples,
Sub378 `manyKM282_of_absorb282`); large `N ≥ N0_279`, `μ ≤ 1/2`,
non-diagonal: prime route (Sub376 `prime_large281` via
`hprime279` + `DomConv283` in the dom/spec-large case; the
`StepProps275` successor, unconditional by Sub376
`step275_successor281`, in all other large cases); small
`N < N0_279` non-absorb: `SmallRoth283` dichotomy. (Large
`N ≥ max(N0_279, 2^{C0total278·(d0+2)^12})` is subsumed:
non-absorption gives `μ|A| > 2^{C·(d0+2)^12}` with `|A| ≤ Ns 0`,
and the absorb case terminates directly.) -/
theorem step280_rank1 (h : KmInputs280) {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') := by
  have h275 : ∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c' :=
    Erdos787Analytic.Sub376RothDichotomy.step275_successor281
      C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens
  by_cases hAbs : Erdos787Analytic.Sub378Rank1Term.Absorb282
      C0total278 d0 Ns A
  · exact Or.inl
      (Erdos787Analytic.Sub378Rank1Term.manyKM282_of_absorb282 hAbs
        (Erdos787Analytic.Sub378Rank1Term.card_le_midCount282 A))
  · by_cases hNlarge : N0_279 ≤ Ns 0
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
        · exact Or.inl (manyKM280_of_manyWeak280 hd0
            (two_rpow_neg_C0total280_le_quarter280 hd0)
            (many14_of_small271 hdiag))
        · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ :=
            hprime279 (Ns 0) hNlarge
          haveI : NeZero p := ⟨hpprime.pos.ne'⟩
          by_cases hdom : compFourth
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
              (1 / 4 : ℝ)
            < (1 / 2 : ℝ) * specFourth
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
              (1 / 4 : ℝ)
          · by_cases hspec : (3589 / 512 : ℝ) ≤ specFourth
                (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
                (1 / 4 : ℝ)
            · rcases h.hDomConv283 hd0 hsub hdens hμle
                (not_le.mp hdiag) hpgt hp25 hdom hspec with
                hs | hm | hs275
              · exact Or.inr (Or.inl hs)
              · exact Or.inl (manyKM280_of_manyWeak280 hd0
                  (two_rpow_neg_C0total280_le_quarter280 hd0) hm)
              · exact Or.inr (Or.inr hs275)
            · exact Or.inr (Or.inr h275)
          · exact Or.inr (Or.inr h275)
      · exact Or.inr (Or.inr h275)
    · rcases h.hSmallRoth283 hd0 hsub hdens (not_le.mp hNlarge) with
        ha | hm | hs
      · exact absurd ha hAbs
      · exact Or.inl hm
      · exact Or.inr (Or.inl hs)

/-- **`final_arith280`**: `final_arith279` with `hmany` in Sub378
`ManyPropsKM282` coefficient form
`2^{-C0total278·(d0+2)^12}·μn·An² ≤ midn` (κ_eff conversion in
the form of Sub378 `kmInput_rank1_of_many275282`: the KM
coefficient is absorbed directly, the `μn ≥ 2^{-(d0+2)}` and
`An²` losses by the `+2 + 2·Cstep·Closs` slack in `C0total280`),
conclusion at `Cexpl280`. No rank factor (rank-1 KM form). -/
theorem final_arith280
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl280
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC280nn : (0 : ℝ) ≤ C0total280 := by
    have hh := C0total280_ge_two280; linarith
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total280 * D ^ 12 * Real.log 2
      ≤ Cexpl280 * ℓ ^ 12 := by
    unfold Cexpl280
    have h2ne : Real.log 2 ≠ 0 :=
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC280nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total280 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total280 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total280 * D ^ 12 * Real.log 2
        = (C0total280 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total280 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have htermD : D ≤ 2 * D ^ 12 := by
    have hh := D_add_five_le273 hD2
    linarith
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg280
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : C0total278 * D ^ 12 + D + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total280 * D ^ 12 := by
    have hEeq : C0total280 * D ^ 12
        = C0total278 * D ^ 12 + 2 * D ^ 12
          + (2 * Cstep265 * Closs278) * D ^ 12 := by
      unfold C0total280; ring
    rw [hEeq]
    linarith [htermD, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total280 * D ^ 12)) ≤ midn := by
    have h2 : (2 : ℝ) ^ (-D)
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ μn * An ^ 2 :=
      mul_le_mul hμn hAn2 (by positivity) hμnn
    have hE' : (2 : ℝ) ^ (-(C0total280 * D ^ 12))
        ≤ (2 : ℝ) ^ (-(C0total278 * D ^ 12)) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total280 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(C0total278 * D ^ 12)) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-(C0total278 * D ^ 12))
            * ((2 : ℝ) ^ (-D)
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-(C0total278 * D ^ 12)) * (μn * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) * μn * An ^ 2 := by
          rw [hDdef]; ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total280 * D ^ 12))
      = Real.exp (-(C0total280 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])



open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub378Rank1Term
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub371Stage2Preserved

/-! ## §7. Round-29 merge: `KmInputs281` (Sub284 capstone11)

New record replacing the five `KmInputs280` fields (§6 above) by
the round-29 discharger theorems, consumed inline below:
`hDomConv283` → `domConv284` (Sub284DomConv283 sibling route:
Sub381 `dom_conversion283_genuine` modulo `DomPackaging283`);
`hSmallRoth283` → `hSmallRoth283_discharge284` /
`smallRoth284_uncond` (Sub284SmallRoth283 sibling: amended
four-disjunct field modulo `RothInput271284`; the unconditional
branches — absorb/diagonal/`StepProps275` — are consumed by
`step281_rank1`'s small case); `hRepair283` →
`repair283_discharge284` (Sub284Repair283 sibling: Sub383 split
at `(paperV265, midBox265)` + Sub360 `niceness3_at_paperV277`,
modulo the theorem-level hypothesis `hzero` there) +
`ratio284_of_bounds` (sibling `density_div_trans_auxP284`: the
ratio is *discharged* under `hlarge3`+`hrδ`; the field
`hRatio284` retains the ratio at sites without `hlarge3`, where
the sibling's site counterexample shows it can fail);
`hfit283`/`hpof283` → `hfit283_discharge284` /
`hpof283_discharge284` (Sub284Hfit283 sibling field forms over
Sub384Hfit: fit modulo Eta-smallness `|Bδ|≤|G|/17`, progression
modulo `30≤d0` + ρ/Γ/R logs + uniform floor + h85 rank; plus
the Sub384 local form `hfit283_local_discharge284`): local
`2·hh.d·hh.k'+1 ≤ 522·(d0+2)²` exponent
(global log form is refuted, Sub384 `global_hfit_not_from_dk283`)
and the ∀`Δ` progression clause modulo the ρ/R log thresholds
(retained as fields `hρlog284`/`hRlog284`, exact Sub384
`hpof279_discharge283` hypothesis forms, with the `Lb272`
threshold as their antecedent) plus Sub384's `hfloor`/`hrank85`
theorem-level inputs; `hRank1Realize278` (genuine pack field of
the old chain) → `rank1Realize284` (Sub374 amended pack theorem
`realize278_discharge279` above: β-scale weak successor at
density `(μ/8)(1+1/64-1/160000)` and the Sub351 `StepProps275`
successor at `(1/4)μ`, consumed in `step281_rank1`'s `μ>1/2`
branch and feeding the Sub378 `Rank1State282` iteration
(`seqCfg281_exists`, `d_j = d0+2j`), not `seqCfg277`).

The remaining record fields are exactly four, in three genuine
groups: `hPackaging284` (Sub381 `DomPackaging283` verbatim:
`Packaging281` with the `midCount261` clause, restricted to
Sanders dom pieces — the sole missing field of the genuine
dom conversion, `step270361_iff_noMid_and_mid283`),
`hRatio284` (the verbatim ratio of Sub383
`niceness3_at_m'_of_ratio283`, retained without the
`hlarge3`/`hrδ` antecedents under which the sibling discharges
it), and the thresholds `hρlog284`/`hRlog284` (Sub384 forms).
`RothInput271284` (sibling input (iii) for the informative
small-case `StepProps270`) and `hzero` (sibling repair) remain
*theorem-level* hypotheses, not fields: `step281_rank1`'s small
case takes the unconditional `StepProps275` branch instead of
the Roth branch. -/

theorem C10_278_ge_1000_284 : (1000 : ℝ) ≤ C10_278 := by
  have hK : (4 : ℝ) ≤ (K63_278 : ℝ) := by
    norm_num [K63_278]
  unfold C10_278
  linarith

/-- **Remaining packaging input `DomPackaging284`** (exact Sub381
statement, `Sub381DomConv.DomPackaging283`, Sub381DomConv.lean
§4): Sub376 `Packaging281` — `tt, A'` with `A' ⊆ box261 tt`,
`|A'| = |translateBack272 S (bohrSet D' ρ') x|`,
`|box261 tt| = |bohrSet D' ρ'|`, and `midCount261 A' ≤ midCount261 A`
— restricted to Sanders dom pieces (`D'` dissociated in the
`1/4`-large spectrum of `S = castP276(A)`,
`ρ' = 1/(4(|D'|+1))`) at primes `p ∈ (2N, (5/2)N]`.  The
`Bsize281` conjunct of the refuted `PackagingInput281` is not
assumed: it is proved for these pieces by Sub380
`bsize282_sanders`.  The midCount clause is the only unproved
content. REMAINING (field `hPackaging284`). -/
def DomPackaging284 : Prop :=
  Erdos787Analytic.Sub381DomConv.DomPackaging283

/-- **Remaining ratio input `Ratio284`** (exact form: the
`hratio` hypothesis of Sub383 `niceness3_at_m'_of_ratio283` /
the conclusion of Sub284Repair283 `density_div_trans_auxP284`):
`density261 A₀ (box261 N)/2 ≤ |A₀| / |transBox810 N (auxP277 δ N)|`
at every nice adjusted site.  Under `hlarge3`+`hrδ` it is a
theorem (`ratio284_of_bounds` below, Sub360 `ratio_aux277`);
retained as a field at sites without `hlarge3` (the `step277`
site `δ = (1/512)/(2r)`, where the sibling site counterexample
`ratio_auxP_site284` shows the ratio bound can fail).
REMAINING (field `hRatio284`). -/
def Ratio284 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    {m' : Fin r → ℕ},
    IsNice810 δ N A₀ → (∀ i, m' i ≤ shrunkM265 δ N i) →
    0 ≤ δ → δ ≤ 1 / 2 →
    density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)

/-- **Remaining ρ-floor threshold `RhoLog284`** (exact form:
Sub384 `hpof279_discharge283` hypothesis `hρlog`), with the
`Lb272` threshold (`Lb272 K63_278 ≤ d0+2`, cf. Sub384
`hrlog283`) and the floor-site bound `30 ≤ d0` as antecedents:
`logb₂(1/ρ) ≤ (d0+2)²`.  Not discharged at the Sub379 Ex73 site
(`ρ` fresh from Ex73, `0 < ρ ≤ 1` only — Sub384 header).
REMAINING (field `hρlog284`). -/
def RhoLog284 : Prop :=
  ∀ {d0 ρ : ℝ}, 30 ≤ d0 → Lb272 K63_278 ≤ d0 + 2 → 0 < ρ → ρ ≤ 1 →
    Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2

/-- **Remaining R/Γ-log threshold `RLog284`** (exact forms:
Sub384 `hpof279_discharge283` hypotheses `hRlog` (∀`Δ` form)
and `hrΓlog`), with the same `30 ≤ d0` / `Lb272` antecedents.
The `hrΓlog` conjunct is the one Sub384 `hrlog283` derives from
`#Γ ≤ Rbound270 K63 (d0+2)` modulo the `Lb272 K63 ≤ d0+2`
threshold (`hrGammaLog_of_Lb284` below).  REMAINING (field
`hRlog284`). -/
def RLog284 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ d0 : ℝ},
    30 ≤ d0 → Lb272 K63_278 ≤ d0 + 2 → 0 < ρ → ρ ≤ 1 →
    (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
        ≤ (d0 + 2) ^ 2)
    ∧ Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2

/-- **Record `KmInputs281`** (281 patch): four fields in three
genuinely-open groups.  Deleted relative to `KmInputs280`:
`hDomConv283` → `domConv284` below (modulo `hPackaging284`);
`hSmallRoth283` → `hSmallRoth283_discharge284` /
`smallRoth284_uncond` below (modulo theorem-level
`RothInput271284` for the informative branch, unconditional
`StepProps275` branch consumed by `step281_rank1`);
`hRepair283` → `repair283_discharge284` below (modulo
theorem-level `hzero` there) + `hRatio284`;
`hfit283`/`hpof283` → `hfit283_discharge284` /
`hpof283_discharge284` below (Sub284Hfit283 sibling field forms,
modulo Bδ-smallness / log+floor+rank bundles; the log inputs are
supplied by `hρlog284`/`hRlog284` here via
`hpof283_fields_discharge284`, Sub384 form).  No W270 field
(patch 2, Sub362 inline), no KM field (patch 5, unconsumed),
no Rank1Realize field (Sub374 amended pack, `rank1Realize284`). -/
structure KmInputs281 where
  /-- Genuine dom packaging (Sub381 `DomPackaging283`): see
  `DomPackaging284`. REMAINING. -/
  hPackaging284 : DomPackaging284
  /-- Ratio at nice adjusted sites: see `Ratio284`. REMAINING. -/
  hRatio284 : Ratio284
  /-- ρ-floor log threshold: see `RhoLog284`. REMAINING. -/
  hρlog284 : RhoLog284
  /-- R/Γ log threshold: see `RLog284`. REMAINING. -/
  hRlog284 : RLog284

/-! ## §7.1. Dom conversion discharged modulo `hPackaging284` -/

/-- **Dom conversion, genuine-or-many form** (Sub284DomConv283
sibling route): at every dom setup with `sf ≥ 3589/512` and
`p ≤ (5/2)N`, a genuine local `StepProps270` successor (Sub381
`dom_conversion283_genuine` via `dom_dens_gain283` +
`bsize282_sanders`, converted by `stepProps270_local_of_361279`)
modulo `DomPackaging284`.  Domination/`μ ≤ 1/2`/non-diagonality
are unused. -/
theorem domConv283_genuine_or_many284 (hpack283 : DomPackaging284) :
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
        (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
          (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
          d0 ⟨1, Ns, A⟩ c') ∨
        Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ := by
  intro d0 hd0 Ns A hsub hdens _hμle _hndiag p hpNez hpgt hp25
    _hdom hspec
  haveI : NeZero p := hpNez
  refine Or.inl ?_
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub381DomConv.dom_conversion283_genuine
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278)
      C10_278_ge_1000_284 Cd2_278_nonneg Cr_278_nonneg
      hpack283 hd0 hsub hdens hpgt hp25 hspec
  exact ⟨c', stepProps270_local_of_361279 hc'⟩

/-- **`domConv284`: the `hDomConv283` field discharged** modulo
`hPackaging284`, via the genuine first disjunct above.  This
replaces the `KmInputs280.hDomConv283` field application in
`step280_rank1`'s dom/spec-large case. -/
theorem domConv284 (h : KmInputs281) : DomConv283 := by
  unfold DomConv283
  intro d0 hd0 Ns A hsub hdens hμle hndiag p hpNez hpgt hp25 hdom
    hspec
  haveI : NeZero p := hpNez
  rcases domConv283_genuine_or_many284 h.hPackaging284 hd0 hsub hdens
      hμle hndiag hpgt hp25 hdom hspec with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

/-! ## §7.2. SmallRoth discharged (amended field; Roth branch) -/

/-- **Input (i) `PackagingInput281Amended284`**: Sub380
`amended281` conclusion at the 278 constants (Sanders/Chang
antecedents): `Packaging282` (no midCount clause) ∧ `Bsize281`
for dissociated `1/4`-large-spectrum pieces.  (Sub284SmallRoth283
sibling statement verbatim.) -/
def PackagingInput281Amended284 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ {D' : Finset (AddChar (ZMod p) ℂ)}, DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))) γ‖) →
        ∀ {ρ' : ℝ}, ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        ∀ (x : ZMod p),
          Packaging282 (A := A) D' ρ' x ∧
            Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- Input (i) is a theorem (Sub380 `amended281`). -/
theorem packagingInput281Amended284_of_sub380 :
    PackagingInput281Amended284 := by
  intro d0 hd0 Ns A hsub hdens p _inst hpgt hp25 D' hDdis hDspec ρ'
    hρeq x
  exact amended281 C10_278_ge_1000_284 Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq x

/-- **Input (ii) `DomInput281Amended284`**: Sub377
`DomInput281Amended282` verbatim at the 278 constants. -/
abbrev DomInput281Amended284 : Prop :=
  DomInput281Amended282 (K63 := K63_278) (Csize := Csize278)
    (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)

/-- Input (ii) is a theorem modulo record signs (Sub377). -/
theorem domInput281Amended284_of_sub377 : DomInput281Amended284 :=
  DomInput281_amended281_uncond282 C10_278_nonneg Cd2_278_nonneg
    Cr_278_nonneg

/-- **Input (iii) `RothInput271284`**: Sub329 `RothInput271`
verbatim at the 278 constants.  Genuine remaining Roth content;
kept as a theorem-level hypothesis (not a `KmInputs281` field —
see `smallRoth284_uncond`). -/
abbrev RothInput271284 : Prop :=
  RothInput271 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
    (Cd2 := Cd2_278) (Cr := Cr_278)

/-- **Amended field `SmallRoth284`** (Sub284SmallRoth283 sibling
verbatim): `SmallRoth283` (§6) plus the fourth disjunct
`∃ c', StepProps275 …`, absorbing the `μ > 1/2` regime. -/
def SmallRoth284 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Ns 0 < N0_279 →
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c')

/-- Absorb ⇒ KM terminal at the field constants (Sub378). -/
theorem manyKM284_of_absorb284 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hAbs : Absorb282 C0total278 d0 Ns A) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM282_of_absorb282 hAbs (card_le_midCount282 A)

/-- `ManyPropsWeak (1/4)` ⇒ KM terminal (§6 coefficient lemma). -/
theorem manyKM284_of_many14 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hm : ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM280_of_manyWeak280 hd0
    (two_rpow_neg_C0total280_le_quarter280 hd0) hm

/-- Diagonal regime ⇒ KM terminal (Sub329 `many14_of_small271`). -/
theorem manyKM284_of_smallDiag {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (h : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM284_of_many14 hd0 (many14_of_small271 h)

/-- `StepProps269 ⇒ StepProps270` (local) conversion (Sub376 +
`stepProps270_local_of_361279`). -/
theorem step270284_of_step269284 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') :
    StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  stepProps270_local_of_361279 (step270361_of_step269281 h)

/-- Unconditional `StepProps275` successor at the 278 constants
(Sub376 `step275_successor281`). -/
theorem step275succ284 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  step275_successor281 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens

/-- **`hSmallRoth283_discharge284`**: the amended field
`SmallRoth284` modulo (i) `PackagingInput281Amended284`,
(ii) `DomInput281Amended284`, (iii) `RothInput271284`
(Sub284SmallRoth283 sibling verbatim; (i)/(ii) unused in the
field regime, (iii) consumed in the `μ ≤ 1/2` non-diagonal
branch).  This replaces the `KmInputs280.hSmallRoth283` field
where the informative branch is wanted; `step281_rank1` below
instead consumes the unconditional branches
(`smallRoth284_uncond`), so (iii) is not a record field. -/
theorem hSmallRoth283_discharge284
    (_hPack284 : PackagingInput281Amended284)
    (_hDom284 : DomInput281Amended284)
    (hRoth284 : RothInput271284) :
    SmallRoth284 := by
  intro d0 hd0 Ns A hsub hdens _hNlt
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM284_of_smallDiag hd0 hdiag))
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · rcases hRoth284 hd0 hsub hdens hμle (not_le.mp hdiag) with
          hm | ⟨c', hc'⟩
        · exact Or.inr (Or.inl (manyKM284_of_many14 hd0 hm))
        · exact Or.inr (Or.inr (Or.inl
            ⟨c', step270284_of_step269284 hc'⟩))
      · exact Or.inr (Or.inr (Or.inr (step275succ284 hd0 hsub hdens)))

/-- **Unconditional small-case routing** (the branches of
`hSmallRoth283_discharge284` not needing (iii)): absorb ∨ KM
terminal ∨ `StepProps275` successor, at every config.  Consumed
by `step281_rank1`'s small-`N` case in place of the
`hSmallRoth283` field application. -/
theorem smallRoth284_uncond {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM284_of_smallDiag hd0 hdiag))
    · exact Or.inr (Or.inr (step275succ284 hd0 hsub hdens))

/-- **Large-prime routing** (Sub284SmallRoth283 sibling):
`Ns 0 ≥ N0_279`, Roth setup, modulo (i)/(ii): `¬dom` ⇒
`StepProps275`; `dom`+`specFourth ≥ 3589/512` ⇒ genuine fields
except midCount (`StepProps270NoMid282` via (i) on the Sanders
dom piece); `dom`+low ⇒ KM terminal or `StepProps275` via (ii).
The genuine `StepProps270` upgrade in the dom-high case is
`domConv284` above (modulo `hPackaging284`). -/
theorem large_prime_routing284
    (hPack284 : PackagingInput281Amended284)
    (hDom284 : DomInput281Amended284)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0_279 ≤ Ns 0) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270NoMid282 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hlarge
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  by_cases hdom : compFourth (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ)
  · by_cases hspec : (3589 / 512 : ℝ)
        ≤ specFourth (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ)
    · obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
        dom_dens_gain283 hsub hdens hpgt hp25 hspec
      obtain ⟨hpack282, hBsize⟩ :=
        hPack284 hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq x
      exact Or.inr (Or.inl (step270NoMid_of_packaging282
        hd0 hsub hdens hg hpack282 hBsize))
    · rcases hDom284 hd0 hsub hdens hμle hndiag hpgt hdom with
        hm | hs275
      · exact Or.inl (manyKM284_of_many14 hd0 hm)
      · exact Or.inr (Or.inr hs275)
  · exact Or.inr (Or.inr (step275succ284 hd0 hsub hdens))

/-- Large-prime routing, unconditional form ((i)/(ii) are
theorems above). -/
theorem large_prime_routing284_uncond
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0_279 ≤ Ns 0) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270NoMid282 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') :=
  large_prime_routing284 packagingInput281Amended284_of_sub380
    domInput281Amended284_of_sub377 hd0 hsub hdens hμle hndiag hlarge

/-! ## §7.3. Repair discharged modulo `hzero`; ratio field -/

/-- **Ratio under the site bounds** (Sub284Repair283 sibling
`density_div_trans_auxP284`, Sub360 `ratio_aux277`): the
`Ratio284` conclusion at `p := auxP277 δ N` under
`hlarge3`+`hrδ`.  Hence `hRatio284` is only needed at sites
without `hlarge3`. -/
theorem ratio284_of_bounds {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hNpos : ∀ i, 0 < N i) (hδ0 : 0 ≤ δ)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ) := by
  have hratio_prod :=
    Erdos787Analytic.Sub360RepairAdj.ratio_aux277 hNpos hδ0 hlarge3 hrδ
  have hboxpos : (0 : ℝ) < ((box261 N).card : ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
  have hdensnn : (0 : ℝ) ≤ density261 A₀ (box261 N) :=
    density261_nonneg _ _
  have hident : (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)
      = density261 A₀ (box261 N)
        * (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)) := by
    unfold density261
    rw [div_mul_div_comm,
      mul_comm ((A₀.card : ℝ)) (((box261 N).card : ℝ)),
      mul_div_mul_left _ _ (ne_of_gt hboxpos)]
  rw [hident]
  calc density261 A₀ (box261 N) / 2
      = (1 / 2) * density261 A₀ (box261 N) := by ring
    _ ≤ (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ))
        * density261 A₀ (box261 N) :=
        mul_le_mul_of_nonneg_right hratio_prod hdensnn
    _ = density261 A₀ (box261 N)
        * (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)) :=
        mul_comm _ _

/-- **Niceness-(3) at `m'` from the field** `hRatio284`
(Sub383 `niceness3_at_m'_of_ratio283` at the field's ratio). -/
theorem niceness3_284 (h : KmInputs281) {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2) :
    ∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  Erdos787Analytic.Sub383Repair278.niceness3_at_m'_of_ratio283
    hNice hm'le hδ0 hδle (h.hRatio284 hNice hm'le hδ0 hδle)

/-- **`repair283_discharge284`**: the `hRepair283` field body
(`RepairAdjusted278` conclusions, 10 clauses verbatim) at the
single centre `v := paperV265 δ N`, `M := midBox265 δ N`, under
the repaired site bounds, modulo exactly the theorem-level
hypothesis `hzero` (Sub360 `niceness3_at_paperV277` hypothesis
verbatim: μ₂-expectation `≥ μ/2` at the paper centre over
`cubeBox263 m'`).  Clauses (1)-(9): Sub383
`repair278_split_discharge283`; clause (10): Sub360 at `hzero`.
(Sub284Repair283 sibling verbatim.) -/
theorem repair283_discharge284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hzero : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, h7paper, h8, h9, _⟩ :=
    Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
      hNice hm'le hδ0 hδle hlarge3 hrδ
  exact ⟨paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    h7paper, h8, h9,
    Erdos787Analytic.Sub360RepairAdj.niceness3_at_paperV277 hzero⟩

/-! ## §7.4. DblEta fit/progression discharged (Sub384 forms) -/

/-- **Sibling `hfit283_pointwise284`** (Sub284Hfit283): fit conjuncts at
one preserved witness modulo Eta-smallness `|B\u03b4|\u2264|G|/17`
(Sub371 budget/\u03b7-fit at `DparNat`, Sub326 `Dbl269` doubling fed by
Sub355 `X_density_of_stage2_276`, Sub355 `eta_le_of_Bsmall276`). -/
theorem hfit283_pointwise284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ d0 : ℝ}
    {A2 X Y : Finset G}
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ)) (hd0 : 0 ≤ d0)
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2) (hρpos : 0 < ρ)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (hBsmall : (hh.Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17) :
    ∃ (Dpar : ℕ) (K : ℝ),
      ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  -- Field exponent hypotheses in `hh` form (rewrite `ρ` to `hh.ρ`).
  rw [← hρeq] at hexp0 hexp
  have hρposhh : 0 < hh.ρ := by rw [hρeq]; exact hρpos
  have hηρ2hh : hh.η * hh.ρ ≤ 2 := by rw [hρeq]; exact hηρ2
  -- Budget and global η-fit at `DparNat` (Sub371).
  have hpow4 : ((hh.DparNat : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    DparNat_pow4_le_preserved279 hh hd0 hexp0 hexp
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ hh.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_fit_preserved279 hA2 hh hρposhh hηpos hηρ2hh
  -- Bohr density exponent at `t = ηρ` for `Bδ` (Sub355).
  have htpos : (0 : ℝ) < hh.η * hh.ρ := mul_pos hηpos hρposhh
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    Erdos787Analytic.Sub355DblEta2.exists_density_exponent_bohr276
      (Γ := hh.Γ) (t := hh.η * hh.ρ) htpos hηρ2hh
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (hh.Bδ.card : ℝ) / (Fintype.card G : ℝ) := by
    rw [hh.hBδ_eq]
    exact hdensB0
  -- X-density (Sub355) and `0 ≤ d` (Sub384 `d_bounds283`).
  have hXdens : (2 : ℝ) ^ (-(2 * hh.d * (hh.k' : ℝ) + 1 + aB))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) :=
    Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
      hh.hpair hh.hBC hdensB
  have hdnn : 0 ≤ hh.d :=
    (Erdos787Analytic.Sub384Hfit.d_bounds283 hA2 hh hd0 hdens).1
  have hd0dbl : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) + aB := by
    have h1 : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg _)
    linarith
  have hdensX' : (2 : ℝ) ^ (-((2 * hh.d * (hh.k' : ℝ) + aB) + 1))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
    have e : -((2 * hh.d * (hh.k' : ℝ) + aB) + 1)
        = -(2 * hh.d * (hh.k' : ℝ) + 1 + aB) := by ring
    rw [e]
    exact hXdens
  have hDparge : (2 * hh.d * (hh.k' : ℝ) + aB) + 1
      ≤ (hh.DparNat : ℝ) := by
    have hDp : ((hh.DparNat : ℕ) : ℝ)
        = ((Nat.ceil (2 * hh.d * (hh.k' : ℝ)
            + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1) : ℕ) : ℝ) :=
      rfl
    rw [hDp, haBeq]
    have h := Nat.le_ceil (2 * hh.d * (hh.k' : ℝ)
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1)
    linarith [h]
  have hXne : X.Nonempty := hh.hpair.2.2.1
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ :=
    Erdos787Analytic.Sub326DblEta.Dbl269 (A := X) (B := bohrSet Γ ρ)
      (d0 := 2 * hh.d * (hh.k' : ℝ) + aB) (Dpar := hh.DparNat)
      hd0dbl hXne hdensX' hDparge
  -- Eta from the smallness input (Sub355).
  have hEta : (Y.card : ℝ)
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276 hA2 hh.hpair hBsmall
  exact ⟨hh.DparNat, K, hpow4, hK1, hKle, hdbl, hEta, hηfit⟩

/-- **`hfit283_discharge284`** — the Sub385 field `DblEtaFit283`
verbatim, modulo exactly the Eta-smallness input
`hBsmall_all : ∀ hh (at `Γ,ρ`), |hh.Bδ| ≤ |G|/17`. (No `|Bδ|≤|G|/17`
is entailed by `Stage2Preserved279`: Sub355
`bohr_card_div17_counterexample276`.) -/
theorem hfit283_discharge284
    (hBsmall_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      (hh.Bδ.card : ℝ)
        ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17) :
    DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  exact hfit283_pointwise284 hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (hBsmall_all hh hΓeq hρeq)

/-- **Pointwise `hpof283` core**: the `DblEtaPof283` conclusion at
one instance (`Dpar, K` satisfying the fit conjuncts), modulo
exactly: `30 ≤ d0`, `logb₂(1/ρ) ≤ (d0+2)²`, `logb₂(#Γ) ≤ (d0+2)²`,
the ∀`Δ,ρ'` bound `logb₂(2π(#(Γ∪Δ)+1)) ≤ (d0+2)²`, the ∀`Δ,ρ'`
uniform floor at this `Dpar`, and the ∀`Δ,ρ'` h85 rank clause at
this `Dpar`. Proof: Sub384 `hpof279_discharge283` at
`K63_278, C10_278 = 269·K63_278, Cd2_278 = 269, Cr_278 = 0`
(`K63_278_ge525` is Sub385). -/
theorem hpof283_pointwise284 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hreg : IsRegularBohr Γ ρ) (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
    (hd0 : 0 ≤ d0)
    {X Y : Finset (∀ i, ZMod (Ns' i))}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (Dpar : ℕ) (K : ℝ)
    (hfit : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hd030 : 30 ≤ d0)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hrΓlog : Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2)
    (hRlog : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
        ≤ (d0 + 2) ^ 2)
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
        P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
        (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
            (2 : ℝ) ^ (-(C10_278 * (d0 + 2) ^ 10
              + Cd2_278 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr_278 * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  have hΓpos : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  have hC10 : ((268 : ℝ) + 1) * (K63_278 : ℝ) ≤ C10_278 := by
    show ((268 : ℝ) + 1) * (K63_278 : ℝ) ≤ 269 * (K63_278 : ℝ)
    norm_num
  have hCd2 : (268 : ℝ) + 1 ≤ Cd2_278 := by
    show (268 : ℝ) + 1 ≤ 269
    norm_num
  have hCr : (0 : ℝ) ≤ Cr_278 := by
    show (0 : ℝ) ≤ 0
    norm_num
  exact Erdos787Analytic.Sub384Hfit.hpof279_discharge283
    hprime hinj hρpos hρle1 hΓle hΓpos hd030 K63_278_ge525 hfit.1
    hC10 hCd2 hCr hρlog hrΓlog hRlog hfloor hrank85

/-- **`hpof283_discharge284`** (Sub284Hfit283 sibling): the field
`DblEtaPof283` verbatim modulo the bundled remaining inputs
`hrem_all` (`30 \u2264 d0`, the \u03c1/\u0393/R log bounds, \u2200`\u0394,\u03c1'` uniform floor,
\u2200`\u0394,\u03c1'` h85 rank clause).  The log conjuncts are supplied by
`h\u03c1log284`/`hRlog284` in `hpof283_fields_discharge284` below. -/
theorem hpof283_discharge284
    (hrem_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
      {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ → 0 ≤ d0 → ∀ (Dpar : ℕ),
      30 ≤ d0 ∧ Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2
        ∧ Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
              ≤ (d0 + 2) ^ 2)
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
              / (8000000 * (Γ.card : ℝ) ^ 2
                * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
                    + 4 * Real.log 2))) ≤ ρ')
        ∧ (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
              + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
                  + 4 * Real.log 2))) :
    DblEtaPof283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  obtain ⟨hd030, hρlog, hrΓlog, hRlog, hfloor, hrank85⟩ :=
    hrem_all hh hΓeq hρeq hd0 Dpar
  exact hpof283_pointwise284 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
    hd030 hρlog hrΓlog hRlog hfloor hrank85


/-- **`hrΓlog` from the `Lb272` threshold** (Sub384 `hrlog283`
wrapper): `#Γ ≤ Rbound270 K63 (d0+2)` and `Lb272 K63 ≤ d0+2`
give `logb₂(#Γ) ≤ (d0+2)²` — the route intended to discharge
the second conjunct of `RLog284`. -/
theorem hrGammaLog_of_Lb284 {r d0 : ℝ} {K63 : ℕ} (hd0 : 0 ≤ d0)
    (hrpos : 0 < r)
    (hrbound : r
      ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hLb : Lb272 K63 ≤ d0 + 2) :
    Real.logb 2 r ≤ (d0 + 2) ^ 2 :=
  Erdos787Analytic.Sub384Hfit.hrlog283 hd0 hrpos hrbound hLb

/-- **`hfit283_discharge284`**: local replacement for the
`hfit283` field (Sub384 `hfit279_discharge283`): at a preserved
witness, the local exponent `2·hh.d·hh.k'+1 ≤ 522·(d0+2)²`
(no `#Γ·logb₂(10/(ηρ))` term — the global form does not follow,
Sub384 `global_hfit_not_from_dk283`), the Sub372 `^4` budget,
and the local η-fit.  Hypotheses are Sub384's retained
assembly choices (`hkin`, transport `hkbound`, `hnle`, `haB`,
`hW`, `hFloc`). -/
theorem hfit283_local_discharge284 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G} {d0 : ℝ} {k_in aB : ℕ}
    (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
      A2 (1 / 4) X Y)
    (hA2 : A2.Nonempty) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ))
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hkbound : (hh.k : ℝ) ≤ 22 * (k_in : ℝ))
    (hnle : hh.n ≤ 257) (haB : aB ≤ 2)
    (hW : ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (hh.C.card : ℝ))
    (hFloc : (locFloc279 A2 (1 / 16)
      (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).Nonempty) :
    2 * hh.d * (hh.k' : ℝ) + 1 ≤ 522 * (d0 + 2) ^ 2
    ∧ (((Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
    ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB)
      ≤ (X.card : ℝ)
        / ((locL279 A2 (1 / 16)
            (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).card : ℝ) :=
  Erdos787Analytic.Sub384Hfit.hfit279_discharge283 hh hA2 hd0 hdens
    hkin hkbound hnle haB hW hFloc

/-- **`hpof283_fields_discharge284`**: the `hpof283` field discharged
in Sub384 consumption form (Sub384 `hpof279_discharge283`):
the `268·(d0+2)²` hlog is discharged from the floor + `^4`
budget + `d0 ≥ 30`, the Δ-rank from the h85 clause; the
remaining Sub384 inputs `hρlog`/`hRlog`/`hrΓlog` are supplied
by the fields `hρlog284`/`hRlog284` modulo the `Lb272`
threshold hypothesis `hLb`; `hfloor`/`hrank85` remain
theorem-level hypotheses (Sub384 forms verbatim). -/
theorem hpof283_fields_discharge284 (h : KmInputs281) {K63 : ℕ}
    {C10 Cd2 Cr d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {Dpar : ℕ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ)) (hΓpos : 0 < (Γ.card : ℝ))
    (hd030 : 30 ≤ d0)
    (hLb : Lb272 K63_278 ≤ d0 + 2)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63 : ℝ))
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty
        ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
        ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
        ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
        ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
            * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  obtain ⟨hRlogΔ, hrΓlog⟩ := h.hRlog284 (Ns' := Ns') (Γ := Γ)
    (ρ := ρ) (d0 := d0) hd030 hLb hρpos hρle1
  exact Erdos787Analytic.Sub384Hfit.hpof279_discharge283 (K63 := K63)
    hprime hinj hρpos hρle1 hΓle hΓpos hd030 hK63ge hpow4 hC10 hCd2
    hCr (h.hρlog284 (d0 := d0) (ρ := ρ) hd030 hLb hρpos hρle1)
    hrΓlog hRlogΔ hfloor hrank85

/-! ## §7.5. Rank-1 realisation (Sub374 amended pack) -/

/-- **`rank1Realize284`**: the `hRank1Realize278` field replaced
by the Sub374 amended pack theorem (`realize278_discharge279`
above) at the 278 constants: in the regime `1/2 < μ ≤ 3/4`,
`2 < μ|A|`, the β-scale weak successor (density
`(μ/8)(1+1/64-1/160000)`, prime `p ∈ (2N,4N]`) and the Sub351
`StepProps275` successor (density `(1/4)μ`).  The genuine pack
clause `β = μ` is false for the prime realisation (Sub374
`mismatch281`); the `StepProps275` successor is the consumption
form for the amended `Rank1State282` iteration. -/
theorem rank1Realize284 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμgt : 1 / 2 < density261 A (box261 Ns))
    (hμle34 : density261 A (box261 Ns) ≤ 3 / 4)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    (∃ (p : ℕ), p.Prime ∧ 2 * Ns 0 < p ∧ p ≤ 4 * Ns 0 ∧
      ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
        A' ⊆ box261 tt ∧
        (density261 A (box261 Ns) / 8) * (1 + (1 / 64 - 1 / 160000))
          ≤ density261 A' (box261 tt) ∧
        (2 : ℝ) ^ (-(loss269 Csize278 C10_278 Cd2_278 Cr_278 d0 1))
          * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
        midCount261 A' ≤ midCount261 A ∧
        ((box261 tt).card : ℝ) ≤ 4 * ((box261 Ns).card : ℝ)) ∧
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  have hpack := realize278_discharge279 hd0 C10_278_nonneg
    Cd2_278_nonneg Cr_278_nonneg hsub hdens hμgt hμle34 hndiag
  exact ⟨hpack.2.1, hpack.2.2⟩

/-! ## §7.6. `step281` rank-1 branch -/

/-- **`step281` rank-1 branch, rewired**: `step280_rank1` (§6)
with the dom case discharged by `domConv284` (Sub381 genuine
conversion modulo `hPackaging284`), the small case by
`smallRoth284_uncond` (Sub284SmallRoth283 unconditional
branches), and the `μ > 1/2` case by `rank1Realize284` (Sub374
amended pack) where in regime, else the unconditional
`StepProps275` successor.  Consumption form (Sub378
`rank1_iter_terminal282`): KM terminal
`ManyPropsKM282 C0total278 d0` at the initial config, or a
successor — genuine `StepProps270` in the dom/spec-large case,
`StepProps275` (the `Rank1State282` iteration input, `d_j`
shift `seqCfg281_exists` below) in all other non-terminal cases. -/
theorem step281_rank1 (h : KmInputs281) {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  have h275 : ∃ c', StepProps275 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c' :=
    step275succ284 hd0 hsub hdens
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl (manyKM284_of_absorb284 hAbs)
  · by_cases hNlarge : N0_279 ≤ Ns 0
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
        · exact Or.inl (manyKM284_of_smallDiag hd0 hdiag)
        · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ :=
            hprime279 (Ns 0) hNlarge
          haveI : NeZero p := ⟨hpprime.pos.ne'⟩
          by_cases hdom : compFourth
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
              (1 / 4 : ℝ)
            < (1 / 2 : ℝ) * specFourth
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
              (1 / 4 : ℝ)
          · by_cases hspec : (3589 / 512 : ℝ) ≤ specFourth
                (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
                (1 / 4 : ℝ)
            · rcases domConv284 h hd0 hsub hdens hμle
                (not_le.mp hdiag) hpgt hp25 hdom hspec with
                hs | hm | hs275
              · exact Or.inr (Or.inl hs)
              · exact Or.inl (manyKM284_of_many14 hd0 hm)
              · exact Or.inr (Or.inr hs275)
            · exact Or.inr (Or.inr h275)
          · exact Or.inr (Or.inr h275)
      · by_cases hμ34 : density261 A (box261 Ns) ≤ 3 / 4
        · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
          · exact Or.inl (manyKM284_of_smallDiag hd0 hdiag)
          · exact Or.inr (Or.inr
              (rank1Realize284 hd0 hsub hdens (not_le.mp hμle)
                hμ34 (not_le.mp hdiag)).2)
        · exact Or.inr (Or.inr h275)
    · rcases smallRoth284_uncond hd0 hsub hdens with
        ha | hm | hs275
      · exact absurd ha hAbs
      · exact Or.inl hm
      · exact Or.inr (Or.inr hs275)

/-- **Amended iteration (`seqCfg281` form)**: Sub378
`exists_seq282` at the 278 constants — a `Rank1State282`
sequence with `d_j = d0 + 2j`, `WeakSucc277` steps and
`StepProps275` successors, the amended-iteration input for
`step281_rank1`'s `StepProps275` successors (Sub378
`Rank1State282` `d_j` shift).  Modulo record signs only. -/
theorem seqCfg281_exists {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, WeakSucc277 (seq j).Ns (seq j).A
          (seq (j + 1)).Ns (seq (j + 1)).A ∧
        (seq j).d = d0 + 2 * (j : ℝ) ∧
        StepProps275 (K63 := K63_278) (Csize := Csize278)
          (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) (seq j).d
          ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns,
            (seq (j + 1)).A⟩ ∧
        Rank1Chain277 j Ns A (seq j).Ns (seq j).A :=
  Erdos787Analytic.Sub378Rank1Term.exists_seq282
    (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
    (Cd2 := Cd2_278) (Cr := Cr_278)
    C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens

/-! ## §7.7. Final arithmetic and KM assembly (281 forms) -/

/-- **281 total-loss coefficient**: `C0total281 := C0total280`
(§6), the coefficient absorbing the KM-form exponent of
`final_arith281`. -/
noncomputable def C0total281 : ℝ := C0total280

/-- **281 assembled KM constant**: `Cexpl281 = Cexpl280`. -/
noncomputable def Cexpl281 : ℝ :=
  C0total281 * 531441 / (Real.log 2) ^ 11

theorem Cexpl281_pos281 : 0 < Cexpl281 :=
  Cexpl280_pos280

/-- **`final_arith281`**: `final_arith280` (§6) at `Cexpl281`,
with `hmany` in Sub378 `ManyPropsKM282` coefficient form
`2^{-C0total278·(d0+2)^12}·μn·An² ≤ midn` (definitionally the
`ManyPropsKM282 C0total278 d0` body). -/
theorem final_arith281
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl281
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn :=
  final_arith280 hM1 hcardpos hcardleM hd0 hd0eq hmany hμn hAn hn hμnn

/-- **`kmInput230le281` assembly** (rank-1 terminal form):
modulo the `KmInputs281` fields (consumed via `step281_rank1`'s
terminal case, which supplies `hmany` at the initial config)
and the terminal `ManyPropsKM282`-form bound `hmany`, the KM
RHS at `Cexpl281`.  The rank-≥2 `KmInputs279` chain is not
rerun (see `kmInput230le281_initial` for the initial-config
form). -/
theorem kmInput230le281 (_h : KmInputs281)
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl281
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn ∧ 0 < Cexpl281 :=
  ⟨final_arith281 hM1 hcardpos hcardleM hd0 hd0eq hmany hμn hAn hn
    hμnn, Cexpl281_pos281⟩

/-- **`kmInput230le281_initial`**: at the KM initial rank-1
config `⟨1, fun _ => M+1, initA0265 T⟩`, a terminal
`ManyPropsKM282 C0total278 d0` bound (Sub378 def, `d0 =
logb₂((M+1)/|T|)`) gives the verbatim KM RHS at `Cexpl281`:
`|T|²·exp(-(Cexpl281·log(2M/|T|)^12)) ≤ midRepInt T`, via
`final_arith281` at `n = 0`, `μn = μ₀ = 2^{-d0}`, `An = |T|`
(Sub302 `initA0265_card`/`initA0265_midCount`).  Modulo
`KmInputs281` and the terminal outcome at the initial config
(the successor cases of `step281_rank1` iterate via
`seqCfg281_exists` to a terminal config; that iteration +
rank-≥2 chain is the old `kmInput230le279` assembly, not
rerun here). -/
theorem kmInput230le281_initial (_h : KmInputs281) {M : ℕ}
    {T : Finset ℤ}
    (hM1 : 1 ≤ M) (hpos : 0 < T.card) (hle : T.card ≤ M)
    (hmany : ManyPropsKM282 C0total278
      (Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)))
      (fun _ => M + 1) (initA0265 T)) :
    (T.card : ℝ) ^ 2
      * Real.exp (-(Cexpl281
          * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T ∧ 0 < Cexpl281 := by
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hcardTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [one_le_div hcardTposR]
    have hcast : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  have hd0nn : 0 ≤ d0 := Real.logb_nonneg (by norm_num) hratio1
  have hμeq : mu277 (fun _ => M + 1) (initA0265 T)
      = (T.card : ℝ) / ((M : ℝ) + 1) := by
    simpa [initA0265_card] using
      mu277_eq_div277 (fun _ => M + 1) (initA0265 T)
  have hratiopos : (0 : ℝ) < ((M : ℝ) + 1) / (T.card : ℝ) :=
    div_pos (by linarith) hcardTposR
  have h2d0 : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ d0 = ((M : ℝ) + 1) / (T.card : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hratiopos
    rw [show (-d0) = -(d0) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      hpow, inv_div]
  have hμn : (2 : ℝ) ^ (-(d0 + 2))
      ≤ mu277 (fun _ => M + 1) (initA0265 T) := by
    rw [hμeq, ← h2d0]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-d0) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have h2neg : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    have heq : (2 : ℝ) ^ (-(d0 + 2)) = (1 / 4) * (2 : ℝ) ^ (-d0) := by
      rw [show (-(d0 + 2)) = -d0 + (-(2 : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2neg]
      ring
    rw [heq]
    linarith [hnn]
  have hAn : (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (T.card : ℝ)
      ≤ ((initA0265 T).card : ℝ) := by
    simp [initA0265_card]
  have hn : (((0 : ℕ) : ℝ)) ≤ Cstep265 * (d0 + 2) := by
    have hh := mul_nonneg Cstep265_nonneg (show (0 : ℝ) ≤ d0 + 2 by linarith)
    simpa using hh
  have hμnn : (0 : ℝ) ≤ mu277 (fun _ => M + 1) (initA0265 T) := by
    rw [hμeq]
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmany' : (2 : ℝ) ^ (-(C0total278 * (d0 + 2) ^ 12))
        * mu277 (fun _ => M + 1) (initA0265 T)
        * ((initA0265 T).card : ℝ) ^ 2
      ≤ ((midCount261 (initA0265 T) : ℕ) : ℝ) := hmany
  have hfin := final_arith281 (M := M) (cardT := T.card) (n := 0)
    (d0 := d0) (μn := mu277 (fun _ => M + 1) (initA0265 T))
    (An := ((initA0265 T).card : ℝ))
    (midn := ((midCount261 (initA0265 T) : ℕ) : ℝ))
    hM1 hpos hle hd0nn rfl hmany' hμn hAn hn hμnn
  rw [initA0265_midCount] at hfin
  exact ⟨hfin, Cexpl281_pos281⟩



/-! ## §8. Round-31 merge: `KmInputs283` (Sub286 capstone13)

§7's record `KmInputs281` cloned to `KmInputs283` with fields
replaced by the round-30/31 discharger theorems, consumed inline
below.  Sibling check: no `sub286_*.lean` existed at the start;
`sub286_dompack285.lean`, `sub286_smallroth283.lean` and
`sub286_repair283full.lean` landed during this patch and are
consumed by their exact statements (copied here; proofs via the
in-tree Sub391/Sub392 theorems they wrap).  `sub286_hfit283full`
was absent at patch time, so §8.4 follows §7's local forms with
Sub393's Eta weakening copied in.

* `hPackaging284` (sharp) → **deleted**: amended
  `DomPackaging286` (growth clause) is a theorem (§8.1, sibling
  `domPackaging286_discharge286` via Sub391).  The dom site in
  `largePrimeRouting286` (§8.3) consumes the growth successor
  `StepProps285` (Sub391, `∃ L`), not sharp `StepProps270`.
* `hSmallRoth283` (already deleted in §7) → sibling discharge
  (§8.3): `SmallRoth286` / `step286_rank1` conclusion
  `KM ∨ (∃ L c', StepProps285 L) ∨ StepProps275`, modulo field
  `hRoth283` (sibling inputs (i) strong ∀-piece
  `Packaging286Amended283` — Sanders subcase a theorem, off-spec
  `Bsize281` the remainder — and (ii) `RothInput271284`).
  Prime supply (iii) is a theorem.  The `StepProps275` disjunct
  is consumed by the Sub378 `Rank1State282` iteration
  (`seqCfg286_exists`, §8.3, pattern copied from
  `seqCfg281_exists`).
* `hRepair283` → `repair283_discharge286` (§8.5, sibling verbatim
  discharge) modulo field `hRatio283` (exact sibling `Ratio286`
  restricted-average form): **not discharged** (sibling report
  §3: the average form is false in general under the discharge
  hypotheses; the card form `card_ratio285` is proved in-tree
  but does not imply it).
* `hfit283`/`hpof283` → deleted (§8.4): fit via
  `hfit283_discharge286` modulo field `hFloc283` (Eta form,
  Sub393 `hEta_all` verbatim); progression via
  `hpof283_fields_discharge286` modulo bundled field `hRho283`
  (`RhoLog283 ∧ RLog283`, exact Sub384 forms from §7) with
  `hfloor`/`hrank85` theorem-level (as in §7).
* Growth consumption (§8.6): `seqCfg286` midCount invariant in
  Sub391 `seq_midCount_le_rpow285` form
  (`midCount (seq n) ≤ 2^{n·Lbound} · midRepInt T` at assembly),
  terminal transfer `many_terminal_transfer286`, absorption
  `exp_absorb_growth286` (Sub391 form).  `final_arith286`
  (§8.7) is Sub394 `final_arith285`'s proof copied (itself
  `final_arith280` rerun) at KM coefficient `C0total278 + K286`
  with `hmany` at the growth-adjusted site, i.e. the
  `Σ lossMid ≤ K·(d0+2)^12` budget absorbed into `Cexpl286 K286`.

Remaining fields (4): `hFloc283`, `hRho283`, `hRoth283`,
`hRatio283`.  (Deviation from the ≤3 target: the ratio field is
retained because the repair sibling does not discharge
`Ratio286` — see §8.5.) -/

/-! ## §8.0. Remaining-input definitions and the record `KmInputs283` -/

/-- **Amended packaging `Packaging286`** (sibling
`sub286_dompack285.lean` verbatim): Sub376 `Packaging281` with
the sharp clause replaced by the Sub391 growth clause
`midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A`, density
recorded.  Definitionally Sub391 `Packaging285`. -/
def Packaging286 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) : Prop :=
  ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
    A' ⊆ box261 tt ∧
    (A'.card : ℝ)
      = ((Erdos787Analytic.Sub333Rank1Succ.translateBack272
          (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
          (bohrSet D' ρ') x).card : ℝ) ∧
    ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ) ∧
    density261 A' (box261 tt)
      = dens127 (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
        (bohrSet D' ρ') x ∧
    ((midCount261 A' : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub391DomPackaging.lossMid285 p)
        * ((midCount261 A : ℕ) : ℝ)

/-- **Amended field `DomPackaging286`** (sibling
`sub286_dompack285.lean` verbatim): `DomPackaging285` hypotheses
with conclusion `Packaging286`.  A theorem (§8.1), not a field. -/
def DomPackaging286 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset
              (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))) γ‖) →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Packaging286 (A := A) D' ρ' x

/-- **Remaining fit input `Floc283`** (exact form: Sub393
`hfit283_discharge285` hypothesis `hEta_all`): at every preserved
witness `hh` (at `Γ, ρ`), the Eta clause `|Y| ≤ |negSublevel269
A2 (1/16)|`.  This is the global-route remainder of `hfit283`
(the local-route `hFloc` window form is §7's
`hfit283_local_discharge284`).  REMAINING (field `hFloc283`). -/
def Floc283 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y),
    hh.Γ = Γ → hh.ρ = ρ →
    (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)

/-- **Remaining ρ-log threshold `RhoLog283`** (exact §7
`RhoLog284` form, Sub384 `hpof279_discharge283` hypothesis
`hρlog` with `30 ≤ d0` / `Lb272` antecedents).  REMAINING
(bundled in field `hRho283`). -/
def RhoLog283 : Prop :=
  ∀ {d0 ρ : ℝ}, 30 ≤ d0 → Lb272 K63_278 ≤ d0 + 2 → 0 < ρ → ρ ≤ 1 →
    Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2

/-- **Remaining R/Γ-log threshold `RLog283`** (exact §7
`RLog284` form, Sub384 hypotheses `hRlog`/`hrΓlog`).
REMAINING (bundled in field `hRho283`). -/
def RLog283 : Prop :=
  ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ d0 : ℝ},
    30 ≤ d0 → Lb272 K63_278 ≤ d0 + 2 → 0 < ρ → ρ ≤ 1 →
    (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
        ≤ (d0 + 2) ^ 2)
    ∧ Real.logb 2 (Γ.card : ℝ) ≤ (d0 + 2) ^ 2

/-- **Bundled log thresholds `Rho283`** (cf. §7's separate
`hρlog284`/`hRlog284` fields). -/
def Rho283 : Prop := RhoLog283 ∧ RLog283

/-- **Input (i) `Packaging286Amended283`** (exact sibling
`sub286_smallroth283.lean` `Packaging286Amended` form): Sub391
`Packaging285` (growth) ∧ `Bsize281` for **every** Bohr piece at
a prime `p ∈ (2N, (5/2)N]`.  The Sanders-dom subcase is a theorem
(`packaging286_sanders286`, §8.2); the off-spectrum `Bsize281`
conjunct is the genuine remainder.  REMAINING (bundled in field
`hRoth283`). -/
def Packaging286Amended283 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        Erdos787Analytic.Sub391DomPackaging.Packaging285 (A := A) D' ρ' x ∧
          Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ')

/-- **Roth/packaging remainder `RothRemainder283`**: sibling
inputs (i) `Packaging286Amended283` and (ii) `RothInput271284`
(§7 abbrev, Sub329 verbatim at 278 constants).  REMAINING (field
`hRoth283`). -/
def RothRemainder283 : Prop :=
  RothInput271284 ∧ Packaging286Amended283

/-- **Ratio hypothesis `Ratio286`** (exact sibling
`sub286_repair283full.lean` form): restricted average over
`a ∈ cubeBox263 m'` of `mu2Exp285` at `a + paperV265 δ N` is at
least `density / 2`.  The exact remaining hypothesis of the
verbatim repair discharge (§8.5); not discharged (sibling
report §3). -/
def Ratio286 {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {δ : ℝ} {m' : Fin r → ℕ} : Prop :=
  density261 A₀ (box261 N) / 2
    ≤ (∑ a ∈ cubeBox263 m',
        Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
          (a + paperV265 δ N))
      / ((cubeBox263 m').card : ℝ)

/-- **Remaining ratio input `Ratio283`**: `Ratio286` at every
bounded nice adjusted site (antecedents verbatim from the
sibling discharge).  REMAINING (field `hRatio283`). -/
def Ratio283 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    {m' : Fin r → ℕ},
    0 < δ → δ ≤ 1 / 2 → (∀ i, 3 ≤ δ * (N i : ℝ)) →
    (r : ℝ) * δ ≤ 3 / 8 →
    IsNice810 δ N A₀ → (∀ i, m' i ≤ shrunkM265 δ N i) →
    Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')

/-- **Record `KmInputs283`** (§8 clone of §7's `KmInputs281`):
four genuinely-open fields.  Deleted relative to `KmInputs281`:
`hPackaging284` → §8.1 theorem; `hDomConv283`/`hSmallRoth283`
already deleted in §7, re-discharged in §8.3 modulo `hRoth283`;
`hRepair283` → §8.5 modulo `hRatio283`; `hfit283`/`hpof283` →
§8.4 modulo `hFloc283`/`hRho283`. -/
structure KmInputs283 where
  /-- Eta input at preserved witnesses: see `Floc283`. REMAINING. -/
  hFloc283 : Floc283
  /-- Bundled ρ/R/Γ log thresholds: see `Rho283`. REMAINING. -/
  hRho283 : Rho283
  /-- Roth input + ∀-piece packaging remainder:
  see `RothRemainder283`. REMAINING. -/
  hRoth283 : RothRemainder283
  /-- Restricted-average ratio at nice sites: see `Ratio283`.
  REMAINING. -/
  hRatio283 : Ratio283

/-! ## §8.1. DomPackaging amended discharge (sibling Sub286DomPackaging) -/

/-- **`domPackaging286_discharge286`**: the amended field
`DomPackaging286` is a theorem (sibling proof verbatim: Sub391
`domPackaging283_discharge285`).  Hence no packaging field. -/
theorem domPackaging286_discharge286 : DomPackaging286 := by
  intro d0 hd0 Ns A hsub hdens p _inst hpgt hp25 D' ρ' x hDdis hDspec hρeq
  exact Erdos787Analytic.Sub391DomPackaging.domPackaging283_discharge285
    hd0 hsub hdens hpgt hp25 D' ρ' x hDdis hDspec hρeq

/-- **High-regime dom conversion, growth form** (Sub391
`dom_conversion285`): successor with `StepProps285` (Sub391) at
`L = lossMid285 p`. -/
theorem dom_conversion286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth
          (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
          (1 / 4 : ℝ)) :
    ∃ c', Erdos787Analytic.Sub391DomPackaging.StepProps285
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) d0 ⟨1, Ns, A⟩ c' :=
  Erdos787Analytic.Sub391DomPackaging.dom_conversion285
    hC10 hCd2 hCr hd0 hsub hdens hpgt hp25 hspec

/-! ## §8.2. Packaging inputs: Sanders subcase theorem, prime supply -/

/-- **Sanders subcase of (i) is a theorem** (sibling
`packaging286_sanders285`, proof verbatim with local
`C10_278_ge_1000_284`): growth packaging (Sub391 discharge) +
`Bsize281` (`bsize282_sanders`) at a `1/4`-large dissociated piece. -/
theorem packaging286_sanders286 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p)
    (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset
          (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))) γ‖)
    (hρeq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Erdos787Analytic.Sub391DomPackaging.Packaging285 (A := A) D' ρ' x ∧
      Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') :=
  ⟨Erdos787Analytic.Sub391DomPackaging.domPackaging283_discharge285
      hd0 hsub hdens hpgt hp25 D' ρ' x hDdis hDspec hρeq,
    bsize282_sanders (Csize := Csize278) C10_278_ge_1000_284
      Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens hpgt hp25 hDdis
      hDspec hρeq⟩

/-- **Input (iii) `PrimeSupply286`** (sibling verbatim): a prime
`p ∈ (2N, (5/2)N]` for every `N ≥ N0_279`. -/
def PrimeSupply286 : Prop :=
  ∀ N : ℕ, N0_279 ≤ N →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ (p : ℝ) ≤ 5 * (N : ℝ) / 2

/-- Input (iii) is a theorem (local `hprime279`). -/
theorem primeSupply286_proved : PrimeSupply286 := by
  intro N hN
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 N hN
  exact ⟨p, hpprime, hpgt, hp25⟩

/-- **Genuine ⇒ growth at loss `0`** (sibling
`step285_of_genuine270_286`): a local genuine `StepProps270`
successor satisfies Sub391 `StepProps285` at `L = 0`. -/
theorem step285_of_genuine270_286 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') :
    Erdos787Analytic.Sub391DomPackaging.StepProps285 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) 0
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have hloss : loss270 Csize278 C10_278 Cd2_278 Cr_278 d0 1
        = Erdos787Analytic.Sub361Capstone6.loss270 Csize278
          C10_278 Cd2_278 Cr_278 d0 1 := by
      simp only [loss270, Erdos787Analytic.Sub361Capstone6.loss270]
    rw [← hloss]
    exact h4
  · simpa using h5

/-! ## §8.3. SmallRoth dichotomy discharge283 (sibling Sub286SmallRoth283) -/

/-- **Amended field `SmallRoth286`** (sibling verbatim):
`SmallRoth283` antecedents, conclusion `Absorb ∨ KM ∨ growth
successor (∃ L, Sub391 StepProps285 L) ∨ StepProps275`. -/
def SmallRoth286 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Ns 0 < N0_279 →
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), Erdos787Analytic.Sub391DomPackaging.StepProps285
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c')

/-- **Large-prime routing** (sibling `largePrimeRouting286`,
proof verbatim with local §7 helpers): `¬dom` / dom-high ⇒ growth
successor at `L = lossMid285 p` via input (i); dom-low ⇒ KM or
`StepProps275` (Sub377). -/
theorem largePrimeRouting286
    (hPack286 : Packaging286Amended283)
    (hPrime286 : PrimeSupply286)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    (hlarge : N0_279 ≤ Ns 0) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), Erdos787Analytic.Sub391DomPackaging.StepProps285
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨p, hpprime, hpgt, hp25⟩ := hPrime286 (Ns 0) hlarge
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  by_cases hdom : compFourth
        (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth
          (A.image (Erdos787Analytic.Sub357RothInput.castP276 p)) (1 / 4 : ℝ)
  · by_cases hspec : (3589 / 512 : ℝ)
        ≤ specFourth
            (A.image (Erdos787Analytic.Sub357RothInput.castP276 p))
            (1 / 4 : ℝ)
    · obtain ⟨D', ρ', x, -, -, -, hg, -⟩ :=
        dom_dens_gain283 hsub hdens hpgt hp25 hspec
      obtain ⟨hpack285, hBsize⟩ :=
        hPack286 hd0 hsub hdens hpgt hp25 D' ρ' x
      exact Or.inr (Or.inl
        ⟨Erdos787Analytic.Sub391DomPackaging.lossMid285 p,
          Erdos787Analytic.Sub391DomPackaging.step285_of_packaging285
            hd0 hsub hdens hg hpack285 hBsize⟩)
    · rcases domInput281Amended284_of_sub377 hd0 hsub hdens hμle
        hndiag hpgt hdom with hm | hs275
      · exact Or.inl (manyKM284_of_many14 hd0 hm)
      · exact Or.inr (Or.inr hs275)
  · obtain ⟨D', ρ', x, hg⟩ :=
      Erdos787Analytic.Sub376RothDichotomy.not_dom_gain281 hd0
        hsub hdens hpgt hp25 hdom
    obtain ⟨hpack285, hBsize⟩ :=
      hPack286 hd0 hsub hdens hpgt hp25 D' ρ' x
    exact Or.inr (Or.inl
      ⟨Erdos787Analytic.Sub391DomPackaging.lossMid285 p,
        Erdos787Analytic.Sub391DomPackaging.step285_of_packaging285
          hd0 hsub hdens hg hpack285 hBsize⟩)

/-- **`step286_rank1`** (sibling `step280_rank1_286`, proof
verbatim with local helpers): KM terminal ∨ growth successor ∨
`StepProps275` successor at every rank-1 config, modulo field
`hRoth283`; prime supply is `primeSupply286_proved`.  The
`StepProps275` disjunct (mismatch vs the verbatim field's
`Step270` form) is consumed by `seqCfg286_exists` below. -/
theorem step286_rank1 (h : KmInputs283) {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ (L : ℝ) (c' : Cfg265), Erdos787Analytic.Sub391DomPackaging.StepProps285
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) L d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl (manyKM284_of_absorb284 hAbs)
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inl (manyKM284_of_smallDiag hd0 hdiag)
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · by_cases hlarge : N0_279 ≤ Ns 0
        · exact largePrimeRouting286 h.hRoth283.2
            primeSupply286_proved hd0 hsub hdens hμle (not_le.mp hdiag)
            hlarge
        · rcases h.hRoth283.1 hd0 hsub hdens hμle (not_le.mp hdiag) with
            hm | ⟨c', hc'⟩
          · exact Or.inl (manyKM284_of_many14 hd0 hm)
          · exact Or.inr (Or.inl ⟨0, c',
              step285_of_genuine270_286 (step270284_of_step269284 hc')⟩)
      · exact Or.inr (Or.inr (step275succ284 hd0 hsub hdens))

/-- **`hSmallRoth283_discharge286`**: the amended field
`SmallRoth286` modulo field `hRoth283` (sibling proof verbatim
via `step286_rank1`).  This replaces the `KmInputs280.hSmallRoth283`
field; no SmallRoth field remains. -/
theorem hSmallRoth283_discharge286 (h : KmInputs283) : SmallRoth286 := by
  intro d0 hd0 Ns A hsub hdens _hNlt
  rcases step286_rank1 h hd0 hsub hdens with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- **Amended iteration (`seqCfg286` form)**: Sub378
`exists_seq282` at the 278 constants (pattern copied from
`seqCfg281_exists`): `Rank1State282` sequence, `d_j = d0 + 2j`,
`WeakSucc277` steps, `StepProps275` successors — consuming
`step286_rank1`'s `StepProps275` disjunct. -/
theorem seqCfg286_exists {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, WeakSucc277 (seq j).Ns (seq j).A
          (seq (j + 1)).Ns (seq (j + 1)).A ∧
        (seq j).d = d0 + 2 * (j : ℝ) ∧
        StepProps275 (K63 := K63_278) (Csize := Csize278)
          (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) (seq j).d
          ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns,
            (seq (j + 1)).A⟩ ∧
        Rank1Chain277 j Ns A (seq j).Ns (seq j).A :=
  Erdos787Analytic.Sub378Rank1Term.exists_seq282
    (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
    (Cd2 := Cd2_278) (Cr := Cr_278)
    C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens

/-! ## §8.4. Fit/progression discharges (hfit283/hpof283 deleted) -/


/-! ## §8.4. Fit/progression discharges (hfit283/hpof283 deleted) -/


/-- **Sibling `hfit283_pointwise286`**: §7
`hfit283_pointwise284` copied with the exact Sub393 Eta input
`hEta : |Y| ≤ |negSublevel269 A2 (1/16)|` in place of the
`Bδ`-smallness input (the final Eta step is the hypothesis). -/
theorem hfit283_pointwise286 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ d0 : ℝ}
    {A2 X Y : Finset G}
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ)) (hd0 : 0 ≤ d0)
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2) (hρpos : 0 < ρ)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (hEta : (Y.card : ℝ)
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)) :
    ∃ (Dpar : ℕ) (K : ℝ),
      ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  -- Field exponent hypotheses in `hh` form (rewrite `ρ` to `hh.ρ`).
  rw [← hρeq] at hexp0 hexp
  have hρposhh : 0 < hh.ρ := by rw [hρeq]; exact hρpos
  have hηρ2hh : hh.η * hh.ρ ≤ 2 := by rw [hρeq]; exact hηρ2
  -- Budget and global η-fit at `DparNat` (Sub371).
  have hpow4 : ((hh.DparNat : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    DparNat_pow4_le_preserved279 hh hd0 hexp0 hexp
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ hh.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_fit_preserved279 hA2 hh hρposhh hηpos hηρ2hh
  -- Bohr density exponent at `t = ηρ` for `Bδ` (Sub355).
  have htpos : (0 : ℝ) < hh.η * hh.ρ := mul_pos hηpos hρposhh
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    Erdos787Analytic.Sub355DblEta2.exists_density_exponent_bohr276
      (Γ := hh.Γ) (t := hh.η * hh.ρ) htpos hηρ2hh
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (hh.Bδ.card : ℝ) / (Fintype.card G : ℝ) := by
    rw [hh.hBδ_eq]
    exact hdensB0
  -- X-density (Sub355) and `0 ≤ d` (Sub384 `d_bounds283`).
  have hXdens : (2 : ℝ) ^ (-(2 * hh.d * (hh.k' : ℝ) + 1 + aB))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) :=
    Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
      hh.hpair hh.hBC hdensB
  have hdnn : 0 ≤ hh.d :=
    (Erdos787Analytic.Sub384Hfit.d_bounds283 hA2 hh hd0 hdens).1
  have hd0dbl : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) + aB := by
    have h1 : (0 : ℝ) ≤ 2 * hh.d * (hh.k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg _)
    linarith
  have hdensX' : (2 : ℝ) ^ (-((2 * hh.d * (hh.k' : ℝ) + aB) + 1))
      ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
    have e : -((2 * hh.d * (hh.k' : ℝ) + aB) + 1)
        = -(2 * hh.d * (hh.k' : ℝ) + 1 + aB) := by ring
    rw [e]
    exact hXdens
  have hDparge : (2 * hh.d * (hh.k' : ℝ) + aB) + 1
      ≤ (hh.DparNat : ℝ) := by
    have hDp : ((hh.DparNat : ℕ) : ℝ)
        = ((Nat.ceil (2 * hh.d * (hh.k' : ℝ)
            + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1) : ℕ) : ℝ) :=
      rfl
    rw [hDp, haBeq]
    have h := Nat.le_ceil (2 * hh.d * (hh.k' : ℝ)
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * hh.ρ)) + 1)
    linarith [h]
  have hXne : X.Nonempty := hh.hpair.2.2.1
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ :=
    Erdos787Analytic.Sub326DblEta.Dbl269 (A := X) (B := bohrSet Γ ρ)
      (d0 := 2 * hh.d * (hh.k' : ℝ) + aB) (Dpar := hh.DparNat)
      hd0dbl hXne hdensX' hDparge
  -- Eta (`|Y| ≤ |−F|`) is the retained hypothesis `hEta` (Sub393 form).
  exact ⟨hh.DparNat, K, hpow4, hK1, hKle, hdbl, hEta, hηfit⟩


/-- **`hpof283_fields_discharge286`**: §7
`hpof283_fields_discharge284` copied with the bundled field
`hRho283` (proof verbatim modulo field access): the Δ-progression
clause modulo `30 ≤ d0`, `Lb272` threshold, `^4` budget and the
theorem-level `hfloor`/`hrank85` (Sub384 forms). -/
theorem hpof283_fields_discharge286 (h : KmInputs283) {K63 : ℕ}
    {C10 Cd2 Cr d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {Dpar : ℕ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ)) (hΓpos : 0 < (Γ.card : ℝ))
    (hd030 : 30 ≤ d0)
    (hLb : Lb272 K63_278 ≤ d0 + 2)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63 : ℝ))
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hfloor : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
        ≤ ρ')
    (hrank85 : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
        (θ' : ∀ i, ZMod (Ns' i)),
        IsProperProg262 P r'' ∧ P.Nonempty
        ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
        ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
        ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
        ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
            * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  obtain ⟨hRlogΔ, hrΓlog⟩ := h.hRho283.2 (Ns' := Ns') (Γ := Γ)
    (ρ := ρ) (d0 := d0) hd030 hLb hρpos hρle1
  exact Erdos787Analytic.Sub384Hfit.hpof279_discharge283 (K63 := K63)
    hprime hinj hρpos hρle1 hΓle hΓpos hd030 hK63ge hpow4 hC10 hCd2
    hCr (h.hRho283.1 (d0 := d0) (ρ := ρ) hd030 hLb hρpos hρle1)
    hrΓlog hRlogΔ hfloor hrank85

/-- **`hfit283_discharge286`**: the `DblEtaFit283` field
discharged modulo field `hFloc283` (Eta form; proof as §7
`hfit283_discharge284` with `hfit283_pointwise286`). -/
theorem hfit283_discharge286 (h : KmInputs283) : DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  exact hfit283_pointwise286 hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (h.hFloc283 hh hΓeq hρeq)


/-! ## §8.5. Repair discharge modulo `Ratio286` (sibling Sub286Repair283Full) -/

/-- **Averaging centre at the verbatim threshold** (sibling
`exists_centre286` verbatim): `Ratio286` gives some
`a ∈ cubeBox263 m'` with verbatim niceness-(3) (threshold
`density / 2`) at centre `a + paperV265 δ N`. -/
theorem exists_centre286 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hratio : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ cubeBox263 m',
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  unfold Ratio286 at hratio
  obtain ⟨a, ha, havg⟩ :=
    Erdos787Analytic.Sub347Red810.exists_ge_avg810 (cubeBox263 m')
      (Erdos787Analytic.Sub360RepairAdj.cubeBox277_nonempty m')
      (fun a => Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
        (a + paperV265 δ N))
  have hμ : density261 A₀ (box261 N) / 2
      ≤ Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
          (a + paperV265 δ N) := le_trans hratio havg
  unfold Erdos787Analytic.Sub392Repair283.mu2Exp285 at hμ
  exact ⟨a, ha,
    Erdos787Analytic.Sub360RepairAdj.niceness3_of_expectation277 hμ⟩

/-- **`repair283_discharge286`**: the `hRepair283` field body
(10 clauses verbatim at a single centre `v := a + paperV265 δ N`,
`M := midBox265 δ N`) under the bounded site hypotheses, modulo
field `hRatio283` (sibling `hRepair283_discharge286` proof
verbatim). -/
theorem repair283_discharge286 (h : KmInputs283) {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, _, h8, h9, _⟩ :=
    Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
      hNice hm'le hδ0 hδle hlarge3 hrδ
  obtain ⟨a, ha, ha10⟩ := exists_centre286
    (h.hRatio283 hδ0 hδle hlarge3 hrδ hNice hm'le)
  exact ⟨a + paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    Erdos787Analytic.Sub392Repair283.hvmid_window285 hδ0.le hlarge3
      hm'le ha, h8, h9, ha10⟩

/-! ## §8.6. Growth telescoping and absorption (Sub391 forms) -/

/-- **Sequence transfer, rpow-loss form** (Sub391
`seq_midCount_le_rpow285`): with `seq 0` at the initial config
and `initA0265_midCount`, the assembly form is
`midCount (seq n) ≤ 2^{n·Lbound} · midRepInt T`. -/
theorem seqCfg286_midCount_le_rpow {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lbound : ℝ}
    (hL : ∀ i, L i ≤ Lbound)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ)) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) * Lbound)
        * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) :=
  Erdos787Analytic.Sub391DomPackaging.seq_midCount_le_rpow285 hL hstep n

/-- **Growth `hcount` with initial bound** (sibling dompack
`hcount286_growth` form): at assembly `B = midRepInt T`. -/
theorem seqCfg286_hcount_growth {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lbound B : ℝ}
    (hL : ∀ i, L i ≤ Lbound)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    (hinit : ((midCount261 (seq 0).2.2 : ℕ) : ℝ) ≤ B) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) * Lbound) * B :=
  le_trans (seqCfg286_midCount_le_rpow hL hstep n)
    (mul_le_mul_of_nonneg_left hinit (Real.rpow_nonneg (by norm_num) _))

/-- **Terminal transfer** (Sub391 `many_terminal_transfer285`):
a terminal bound `X ≤ midCount (seq n)` transfers to
`X ≤ 2^{n·Lbound} · midCount (seq 0)`. -/
theorem many_terminal_transfer286 {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lbound X : ℝ}
    (hL : ∀ i, L i ≤ Lbound)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    {n : ℕ}
    (hmany : X ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ)) :
    X ≤ (2 : ℝ) ^ ((n : ℝ) * Lbound)
      * ((midCount261 (seq 0).2.2 : ℕ) : ℝ) :=
  le_trans hmany (seqCfg286_midCount_le_rpow hL hstep n)

/-- **Final-arithmetic absorption** (Sub391
`exp_absorb_growth285` form verbatim): a conclusion at constant
`C` against `2^S · M` with `S·log 2 ≤ (Cbig − C)·ℓ^12` gives the
conclusion against `M` at `Cbig`. -/
theorem exp_absorb_growth286 {cardT C Cbig ℓ S M : ℝ}
    (h : cardT ^ 2 * Real.exp (-(C * ℓ ^ 12)) ≤ (2 : ℝ) ^ S * M)
    (hS : S * Real.log 2 ≤ (Cbig - C) * ℓ ^ 12) :
    cardT ^ 2 * Real.exp (-(Cbig * ℓ ^ 12)) ≤ M :=
  Erdos787Analytic.Sub391DomPackaging.exp_absorb_growth285 h hS

theorem many286_of_endpoint_growth {C K286 L d0 μn An midEnd mid0 : ℝ}
    (hEnd : (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midEnd)
    (hGrow : midEnd ≤ mid0 * (2 : ℝ) ^ L)
    (hL : L ≤ K286 * (d0 + 2) ^ 12)
    (hxxnn : 0 ≤ μn * An ^ 2) :
    (2 : ℝ) ^ (-((C + K286) * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ mid0 := by
  have hfactor : (2 : ℝ) ^ (-((C + K286) * (d0 + 2) ^ 12))
      ≤ (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (2 : ℝ) ^ (-L) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hL]
  have hEnd0 : (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2) ≤ midEnd := by
    calc (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2)
        = (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * μn * An ^ 2 := by ring
      _ ≤ midEnd := hEnd
  calc (2 : ℝ) ^ (-((C + K286) * (d0 + 2) ^ 12)) * μn * An ^ 2
      = ((2 : ℝ) ^ (-((C + K286) * (d0 + 2) ^ 12))) * (μn * An ^ 2) := by
        ring
    _ ≤ ((2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (2 : ℝ) ^ (-L))
          * (μn * An ^ 2) :=
        mul_le_mul_of_nonneg_right hfactor hxxnn
    _ = ((2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2)) * (2 : ℝ) ^ (-L) := by
        ring
    _ ≤ midEnd * (2 : ℝ) ^ (-L) :=
        mul_le_mul_of_nonneg_right hEnd0
          (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (mid0 * (2 : ℝ) ^ L) * (2 : ℝ) ^ (-L) :=
        mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg (by norm_num) _)
    _ = mid0 := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp


/-! ## §8.7. Final arithmetic and KM assembly (286 forms) -/

noncomputable def C0total286 (K286 : ℝ) : ℝ :=
  C0total280 + K286

theorem C0total286_ge_two286 {K286 : ℝ} (hK286 : 0 ≤ K286) :
    (2 : ℝ) ≤ C0total286 K286 := by
  unfold C0total286
  linarith [C0total280_ge_two280, hK286]

/-- **286 assembled KM constant** at growth budget `K286`. -/
noncomputable def Cexpl286 (K286 : ℝ) : ℝ :=
  C0total286 K286 * 531441 / (Real.log 2) ^ 11

theorem Cexpl286_pos286 {K286 : ℝ} (hK286 : 0 ≤ K286) :
    0 < Cexpl286 K286 := by
  have hC0 : (0 : ℝ) < C0total286 K286 :=
    lt_of_lt_of_le (by norm_num) (C0total286_ge_two286 hK286)
  unfold Cexpl286
  exact div_pos (mul_pos hC0 (by norm_num))
    (pow_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) 11)


/-- **`final_arith286`**: Sub394 `final_arith285` proof copied
(`final_arith280` rerun) at KM coefficient `C0total278 + K286`,
`Cexpl286 K286`; the `hmany` site is the growth-adjusted form
produced by `many286_of_endpoint_growth` (`Σ lossMid` budget
`K286·(d0+2)^12` via `seqCfg286_hcount_growth` +
`many_terminal_transfer286`). -/
theorem final_arith286 {K286 : ℝ} (hK286 : 0 ≤ K286)
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-((C0total278 + K286) * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl286 K286
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC280nn : (0 : ℝ) ≤ C0total286 K286 := by
    have hh := C0total286_ge_two286 hK286; linarith
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total286 K286 * D ^ 12 * Real.log 2
      ≤ Cexpl286 K286 * ℓ ^ 12 := by
    unfold Cexpl286
    have h2ne : Real.log 2 ≠ 0 :=
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC280nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total286 K286 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total286 K286 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total286 K286 * D ^ 12 * Real.log 2
        = (C0total286 K286 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total286 K286 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have htermD : D ≤ 2 * D ^ 12 := by
    have hh := Erdos787Analytic.Sub340Rank1High.D_add_five_le273 hD2
    linarith
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg280
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : (C0total278 + K286) * D ^ 12 + D + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total286 K286 * D ^ 12 := by
    have hEeq : C0total286 K286 * D ^ 12
        = (C0total278 + K286) * D ^ 12 + 2 * D ^ 12
          + (2 * Cstep265 * Closs278) * D ^ 12 := by
      unfold C0total286 C0total280; ring
    rw [hEeq]
    linarith [htermD, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total286 K286 * D ^ 12)) ≤ midn := by
    have h2 : (2 : ℝ) ^ (-D)
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ μn * An ^ 2 :=
      mul_le_mul hμn hAn2 (by positivity) hμnn
    have hE' : (2 : ℝ) ^ (-(C0total286 K286 * D ^ 12))
        ≤ (2 : ℝ) ^ (-((C0total278 + K286) * D ^ 12)) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total286 K286 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-((C0total278 + K286) * D ^ 12)) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-((C0total278 + K286) * D ^ 12))
            * ((2 : ℝ) ^ (-D)
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-((C0total278 + K286) * D ^ 12)) * (μn * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 : ℝ) ^ (-((C0total278 + K286) * (d0 + 2) ^ 12)) * μn * An ^ 2 := by
          rw [hDdef]; ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total286 K286 * D ^ 12))
      = Real.exp (-(C0total286 K286 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])

/-- **`kmInput230le286` assembly** (rank-1 terminal form at
growth budget `K286`): modulo `KmInputs283` and the terminal
growth-adjusted `hmany` (`2^{-((C0total278+K286)·(d0+2)^12)}`
coefficient, the site produced by `many286_of_endpoint_growth`
from `many_terminal_transfer286` under a
`Σ lossMid ≤ K286·(d0+2)^12` budget; the κ = 2⁻⁶² form is
`final_arith279` in §4 above, retained verbatim). -/
theorem kmInput230le286 (h : KmInputs283) {K286 : ℝ} (hK286 : 0 ≤ K286)
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-((C0total278 + K286) * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl286 K286
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn ∧ 0 < Cexpl286 K286 :=
  ⟨final_arith286 hK286 hM1 hcardpos hcardleM hd0 hd0eq hmany hμn hAn hn
    hμnn, Cexpl286_pos286 hK286⟩

/-- **`kmInput230le286_initial`**: at the KM initial rank-1
config, a terminal `ManyPropsKM282 (C0total278 + K286)` bound
gives the verbatim KM RHS at `Cexpl286 K286` against
`midRepInt T`, via `final_arith286` at `n = 0` (proof copied
from `kmInput230le281_initial` with the growth-adjusted
coefficient).  The successor iteration + rank-≥2 chain is not
rerun, as in §7. -/
theorem kmInput230le286_initial (h : KmInputs283) {K286 : ℝ}
    (hK286 : 0 ≤ K286) {M : ℕ}
    {T : Finset ℤ}
    (hM1 : 1 ≤ M) (hpos : 0 < T.card) (hle : T.card ≤ M)
    (hmany : ManyPropsKM282 (C0total278 + K286)
      (Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)))
      (fun _ => M + 1) (initA0265 T)) :
    (T.card : ℝ) ^ 2
      * Real.exp (-(Cexpl286 K286
          * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T ∧ 0 < Cexpl286 K286 := by
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hcardTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) := by
    rw [one_le_div hcardTposR]
    have hcast : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  have hd0nn : 0 ≤ d0 := Real.logb_nonneg (by norm_num) hratio1
  have hμeq : mu277 (fun _ => M + 1) (initA0265 T)
      = (T.card : ℝ) / ((M : ℝ) + 1) := by
    simpa [initA0265_card] using
      mu277_eq_div277 (fun _ => M + 1) (initA0265 T)
  have hratiopos : (0 : ℝ) < ((M : ℝ) + 1) / (T.card : ℝ) :=
    div_pos (by linarith) hcardTposR
  have h2d0 : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ d0 = ((M : ℝ) + 1) / (T.card : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hratiopos
    rw [show (-d0) = -(d0) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      hpow, inv_div]
  have hμn : (2 : ℝ) ^ (-(d0 + 2))
      ≤ mu277 (fun _ => M + 1) (initA0265 T) := by
    rw [hμeq, ← h2d0]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-d0) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have h2neg : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    have heq : (2 : ℝ) ^ (-(d0 + 2)) = (1 / 4) * (2 : ℝ) ^ (-d0) := by
      rw [show (-(d0 + 2)) = -d0 + (-(2 : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2neg]
      ring
    rw [heq]
    linarith [hnn]
  have hAn : (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (T.card : ℝ)
      ≤ ((initA0265 T).card : ℝ) := by
    simp [initA0265_card]
  have hn : (((0 : ℕ) : ℝ)) ≤ Cstep265 * (d0 + 2) := by
    have hh := mul_nonneg Cstep265_nonneg (show (0 : ℝ) ≤ d0 + 2 by linarith)
    simpa using hh
  have hμnn : (0 : ℝ) ≤ mu277 (fun _ => M + 1) (initA0265 T) := by
    rw [hμeq]
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmany' : (2 : ℝ) ^ (-((C0total278 + K286) * (d0 + 2) ^ 12))
        * mu277 (fun _ => M + 1) (initA0265 T)
        * ((initA0265 T).card : ℝ) ^ 2
      ≤ ((midCount261 (initA0265 T) : ℕ) : ℝ) := hmany
  have hfin := final_arith286 hK286 (M := M) (cardT := T.card) (n := 0)
    (d0 := d0) (μn := mu277 (fun _ => M + 1) (initA0265 T))
    (An := ((initA0265 T).card : ℝ))
    (midn := ((midCount261 (initA0265 T) : ℕ) : ℝ))
    hM1 hpos hle hd0nn rfl hmany' hμn hAn hn hμnn
  rw [initA0265_midCount] at hfin
  exact ⟨hfin, Cexpl286_pos286 hK286⟩


end Erdos787Analytic.Sub399Capstone13

#print axioms Erdos787Analytic.Sub399Capstone13.step277

#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230_of_inputs279

#print axioms Erdos787Analytic.Sub399Capstone13.relPerStep270_proved

#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le279

#print axioms Erdos787Analytic.Sub399Capstone13.hB3stage3_272

#print axioms Erdos787Analytic.Sub399Capstone13.hProp810_272

#print axioms Erdos787Analytic.Sub399Capstone13.reduced810Form270_proved272

#print axioms Erdos787Analytic.Sub399Capstone13.rothInput271_of_W270_realize272

#print axioms Erdos787Analytic.Sub399Capstone13.dens_gain1024_of_iiiV272

#print axioms Erdos787Analytic.Sub399Capstone13.loss_bound277

#print axioms Erdos787Analytic.Sub399Capstone13.final_arith277

#print axioms Erdos787Analytic.Sub399Capstone13.hProp810_277_of_record

#print axioms Erdos787Analytic.Sub399Capstone13.Csize274_le_Cprog274_277

#print axioms Erdos787Analytic.Sub399Capstone13.hTboundS270_discharged277

#print axioms Erdos787Analytic.Sub399Capstone13.exponent12_277

#print axioms Erdos787Analytic.Sub399Capstone13.factor_many_gen276

#print axioms Erdos787Analytic.Sub399Capstone13.factor_size_gen276

#print axioms Erdos787Analytic.Sub399Capstone13.variant_excess_le276

#print axioms Erdos787Analytic.Sub399Capstone13.hProp810_strong276

#print axioms Erdos787Analytic.Sub399Capstone13.hRed273_discharged276

#print axioms Erdos787Analytic.Sub399Capstone13.hRed273_outcome270_276

#print axioms Erdos787Analytic.Sub399Capstone13.hRed273_consumption_discharged276

#print axioms Erdos787Analytic.Sub399Capstone13.final_arith279
#print axioms Erdos787Analytic.Sub399Capstone13.rothInput281_of_279
#print axioms Erdos787Analytic.Sub399Capstone13.realize278_discharge279
#print axioms Erdos787Analytic.Sub399Capstone13.rank1High273_of_pack279
#print axioms Erdos787Analytic.Sub399Capstone13.lemma84_of_stage2_preserved279
#print axioms Erdos787Analytic.Sub399Capstone13.hB3stage3_279
#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le279
#print axioms Erdos787Analytic.Sub399Capstone13.step280_rank1
#print axioms Erdos787Analytic.Sub399Capstone13.final_arith280
#print axioms Erdos787Analytic.Sub399Capstone13.dblEtaRepaired278_of_280
#print axioms Erdos787Analytic.Sub399Capstone13.manyKM280_of_manyWeak280

#print axioms Erdos787Analytic.Sub399Capstone13.C10_278_ge_1000_284
#print axioms Erdos787Analytic.Sub399Capstone13.domConv284
#print axioms Erdos787Analytic.Sub399Capstone13.hSmallRoth283_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.smallRoth284_uncond
#print axioms Erdos787Analytic.Sub399Capstone13.large_prime_routing284_uncond
#print axioms Erdos787Analytic.Sub399Capstone13.niceness3_284
#print axioms Erdos787Analytic.Sub399Capstone13.ratio284_of_bounds
#print axioms Erdos787Analytic.Sub399Capstone13.repair283_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.hrGammaLog_of_Lb284
#print axioms Erdos787Analytic.Sub399Capstone13.hfit283_pointwise284
#print axioms Erdos787Analytic.Sub399Capstone13.hfit283_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.hpof283_pointwise284
#print axioms Erdos787Analytic.Sub399Capstone13.hpof283_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.hfit283_local_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.hpof283_fields_discharge284
#print axioms Erdos787Analytic.Sub399Capstone13.rank1Realize284
#print axioms Erdos787Analytic.Sub399Capstone13.step281_rank1
#print axioms Erdos787Analytic.Sub399Capstone13.seqCfg281_exists
#print axioms Erdos787Analytic.Sub399Capstone13.final_arith281
#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le281
#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le281_initial
#print axioms Erdos787Analytic.Sub399Capstone13.domPackaging286_discharge286
#print axioms Erdos787Analytic.Sub399Capstone13.dom_conversion286
#print axioms Erdos787Analytic.Sub399Capstone13.packaging286_sanders286
#print axioms Erdos787Analytic.Sub399Capstone13.primeSupply286_proved
#print axioms Erdos787Analytic.Sub399Capstone13.step285_of_genuine270_286
#print axioms Erdos787Analytic.Sub399Capstone13.largePrimeRouting286
#print axioms Erdos787Analytic.Sub399Capstone13.step286_rank1
#print axioms Erdos787Analytic.Sub399Capstone13.hSmallRoth283_discharge286
#print axioms Erdos787Analytic.Sub399Capstone13.seqCfg286_exists
#print axioms Erdos787Analytic.Sub399Capstone13.hfit283_pointwise286
#print axioms Erdos787Analytic.Sub399Capstone13.hfit283_discharge286
#print axioms Erdos787Analytic.Sub399Capstone13.hpof283_fields_discharge286
#print axioms Erdos787Analytic.Sub399Capstone13.exists_centre286
#print axioms Erdos787Analytic.Sub399Capstone13.repair283_discharge286
#print axioms Erdos787Analytic.Sub399Capstone13.seqCfg286_midCount_le_rpow
#print axioms Erdos787Analytic.Sub399Capstone13.seqCfg286_hcount_growth
#print axioms Erdos787Analytic.Sub399Capstone13.many_terminal_transfer286
#print axioms Erdos787Analytic.Sub399Capstone13.exp_absorb_growth286
#print axioms Erdos787Analytic.Sub399Capstone13.many286_of_endpoint_growth
#print axioms Erdos787Analytic.Sub399Capstone13.final_arith286
#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le286
#print axioms Erdos787Analytic.Sub399Capstone13.kmInput230le286_initial
