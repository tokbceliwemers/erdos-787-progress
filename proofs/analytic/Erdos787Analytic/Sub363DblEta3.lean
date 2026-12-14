import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.Sub358BohrUpper
import Erdos787Analytic.Sub356HlogInv

/-!
# Sub278: discharge of the `hDblEta277` field (`DblEtaRepaired277`)

Scratch only: `C:\Temp\opencode\sub278_dbleta3.lean` (+ report
`C:\Temp\opencode\sub278_dbleta3.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub278_dbleta3.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub363DblEta3`.

Target field (verbatim): `Sub361Capstone6.DblEtaRepaired277`
(Sub361Capstone6.lean:355-384) — clause 1 repaired to
`((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`, then `1 ≤ K ≤ 2^Dpar`, (Dbl), (Eta),
η-fit, and strong-Pof (size exponent `^10`/`^2`). Consumption:
`h85_package277_repaired` (Sub361:2152-2166) needs exactly
`hEta`, `hηfit`, `hK1`, `hKle`, `hdbl`, `hpow4`; `m1a_closed277_repaired`
additionally needs the trigger `≤ 1/128`.

## Per-conjunct status (see report for line citations)

* (Dbl) **discharged** per pair: `X_density_of_stage2_276` (Sub355)
  + `Dbl269` density route (Sub326), at
  `Dpar277 = ⌈2dk'+1+aB+aB⌉₊`, `aB = #Γ·logb₂(10/(ηρ))`
  (`exists_density_exponent_bohr276`, Sub355), `aC := aB` via
  `|Bδ| ≤ |C|`; `K := 2^Dpar277` literally.
* (Eta) **NOT discharged by the assignment's ratio route**: the
  stage-2 ratio (`Stage2Pair269` clause 6, Sub321M45:432-433) is the
  *lower* bound `½·2^{-2dk'} ≤ |Y|/|Bδ|`, so
  `|Y| ≤ 2^{-2dk'}|Bδ|` does not follow (counter-lemma
  `lower_ratio_not_upper278` below). The arithmetic of that route is
  formalised as `eta_le_of_upper_ratio278` (upper-ratio hypothesis),
  which is *not* available from `Stage2Pair269`. (Eta) is instead
  discharged modulo the explicit smallness input
  `|Bδ| ≤ |G|/17` via `eta_le_of_Bsmall276` (Sub355) +
  `card_negSublevel_ge275` (Sub350, unconditional). That input is
  supplied in the single-prime case by
  `bohr_card_le_div277_of_exists` (Sub358, `∃γ≠0∈Γ`, `t ≤ 1/25`,
  `p ≥ 100`); on the product group `∀ i, ZMod (Ns' i)` it remains an
  input (spacing/`γ≠0` of large order is not in the field hypotheses;
  `Γ = {0}` gives `Bδ = univ`).
* η-fit **discharged** per pair: `eta_fit_of_stage2_276` (Sub355) at
  `Dpar277`; `^4` budget via `Dpar275_pow4_le` (Sub350) modulo the
  exponent bound (below).
* Trigger `≤ 1/128` **discharged**: clause 5 of `Stage2Pair269`
  (`trigger_of_stage2Pair276`, Sub355); included in the of-pair
  conclusion for the `h85`/`m1a_closed277_repaired` site.
* Strong-Pof: **discharged modulo** the `268·(d0+2)^2` hlog + Δ-rank
  inputs via `pof_clause276` (Sub355, enlarged constants
  `269·K63 ≤ C10`, `269 ≤ Cd2`). The Sub356 invariant chain gives
  `logb₂(2πR/ρ_j) ≤ Chlog277·(d0+2)^3` and an `^11` sbound
  (`hlog277_discharge`, Sub356:498-528), which does **not** imply the
  field's `^10` size bound; formalised as the instantiation wrapper
  `hlog277_discharge_inst278` (with `hDlog` there discharged by
  `hDlog278` below, `d0 ≥ 30`, repaired `^4` `D263`). The `268`-hlog
  is supplied at a floor site by `hlog268_of_floor278` (Sub355
  `hlog_le_of_floor276`) modulo `logb₂(1/ρ), logb₂(2πR), logb₂(Den)
  ≤ (d0+2)^2`; `logb₂r ≤ (d0+2)^2` is supplied by
  `logb_r_le278` (Sub356) under `r ≤ Rbound270`, `Lb272 ≤ d0+2`.
  `hρ0 : logb₂(1/ρ₀) ≤ C_ρ·(d0+2)^3` remains an input: the field gives
  only `0 < ρ ≤ 1` (no floor), and the invariant is for the floor
  sequence `ρ_j`, not for arbitrary `ρ' ≤ ρ` in the field's ∀-Pof.
* Exponent bound `2dk'+1+2·#Γ·logb₂(10/(ηρ)) ≤ 522·(d0+2)^2` remains
  an input (needs jointly: `d`, `k'` upper bounds from the repaired
  assembly choices, and a `ρ`/`η` floor for the log term).

Main theorems: `hDblEta277_discharge278_of_pair` (per-pair, with
`Dpar277` formula + trigger) and `hDblEta277_discharge278`
(the verbatim `DblEtaRepaired277` field) modulo exactly the inputs
`hfit278` (per-pair: `0 ≤ d`, stage-1 identification
`Bδ = Bohr(Γ,ηρ)`, `|Bδ| ≤ |G|/17`, exponent bound) and `hpof278`
(`268`-hlog + Δ-rank for all `Δ, ρ'`), plus enlarged constants.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub350DblEta
open Erdos787Analytic.Sub355DblEta2
open Erdos787Analytic.Sub356HlogInv
open Erdos787Analytic.Sub358BohrUpper

namespace Erdos787Analytic.Sub363DblEta3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. `hDlog` discharge: `logb₂(1+D263) ≤ (d0+2)^2` for `d0 ≥ 30` -/

/-- Crude `logb₂ X ≤ 2X` for `X > 0` (`log X ≤ X`, `log 2 ≥ 1/2`). -/
theorem logb2_le_two_mul278 {X : ℝ} (hX : 0 < X) :
    Real.logb 2 X ≤ 2 * X := by
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogX : Real.log X ≤ X :=
    le_trans (Real.log_le_sub_one_of_pos hX) (by linarith)
  unfold Real.logb
  rw [div_le_iff₀ hlog2pos]
  have hmul : (2 * X) * (1 / 2 : ℝ) ≤ (2 * X) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2half (by positivity)
  linarith [hlogX, hmul]

/-- `Css271 = 322122547200001 ≤ 2^49`. -/
theorem Css271_le_pow49_278 : Css271 ≤ (2 : ℝ) ^ 49 := by
  unfold Css271 Erdos787Analytic.Sub317Sampling.C0268
  norm_num

/-- **`hDlog` discharged** (repaired `^4` `D263` of
`h85_package277_repaired`, Sub361:2198): for `d0 ≥ 30` and the `^4`
budget `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`,
`logb₂(1 + (2·Css271·(Dpar+2)^4 + 4·log 2)) ≤ (d0+2)^2`.
Proof: the argument is `≤ 2^88·(d0+2)^8`
(`2·2^49·2^37` for `2·Css271·525^4`, small terms absorbed), so the
log is `≤ 88 + 8·logb₂(d0+2) ≤ 88 + 16·(d0+2) ≤ (d0+2)^2` at
`d0+2 ≥ 32`. -/
theorem hDlog278 {Dpar : ℕ} {d0 : ℝ} (hd0 : 30 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ (d0 + 2) ^ 2 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (32 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hX8nn : (0 : ℝ) ≤ X ^ 8 := by positivity
  have hCssnn : (0 : ℝ) ≤ Css271 := Css271_nonneg271
  have hPnn : (0 : ℝ) ≤ ((Dpar : ℝ) + 2) ^ 4 := by positivity
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num)
  have h525le : (525 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 37 := by norm_num
  have hPle : ((Dpar : ℝ) + 2) ^ 4 ≤ (2 : ℝ) ^ 37 * X ^ 8 := by
    have h1 : (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
        ≤ (2 : ℝ) ^ 37 * (d0 + 2) ^ 8 :=
      mul_le_mul_of_nonneg_right h525le (by positivity)
    have h2 : (d0 + 2) ^ 8 = X ^ 8 := by rw [hXdef]
    rw [h2] at h1
    exact le_trans hpow4 h1
  set coef : ℝ := 2 * (2 : ℝ) ^ 49 * (2 : ℝ) ^ 37 with hcoefdef
  have hcoefnn : (0 : ℝ) ≤ coef := by rw [hcoefdef]; positivity
  have hmain : 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 ≤ coef * X ^ 8 := by
    have h1 : 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
        ≤ (2 * (2 : ℝ) ^ 49) * (((Dpar : ℝ) + 2) ^ 4) := by
      have h := mul_le_mul_of_nonneg_right Css271_le_pow49_278
        hPnn
      have h2 : (2 : ℝ) * (Css271 * ((Dpar : ℝ) + 2) ^ 4)
          ≤ 2 * (((2 : ℝ) ^ 49) * (((Dpar : ℝ) + 2) ^ 4)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      linarith [h2]
    have h2 : (2 * (2 : ℝ) ^ 49) * (((Dpar : ℝ) + 2) ^ 4)
        ≤ (2 * (2 : ℝ) ^ 49) * ((2 : ℝ) ^ 37 * X ^ 8) :=
      mul_le_mul_of_nonneg_left hPle
        (mul_nonneg (by norm_num) (by positivity))
    have heq : (2 * (2 : ℝ) ^ 49) * ((2 : ℝ) ^ 37 * X ^ 8)
        = coef * X ^ 8 := by rw [hcoefdef]; ring
    linarith [h1, h2, heq.le]
  have hsmall : 1 + 4 * Real.log 2 ≤ coef * X ^ 8 := by
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hX8ge1 : (1 : ℝ) ≤ X ^ 8 := by
      calc (1 : ℝ) = 1 ^ 8 := by norm_num
        _ ≤ X ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
    have hcoefge5 : (5 : ℝ) ≤ coef := by
      rw [hcoefdef]; norm_num
    calc 1 + 4 * Real.log 2 ≤ 5 := by linarith [hlog2le1]
      _ ≤ coef * 1 := by linarith [hcoefge5]
      _ ≤ coef * X ^ 8 :=
        mul_le_mul_of_nonneg_left hX8ge1 hcoefnn
  have hargpos : (0 : ℝ)
      < 1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) hCssnn) hPnn
    linarith [h1, hlog2nn]
  have hargle : 1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)
      ≤ 2 * (coef * X ^ 8) := by
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) hCssnn) hPnn
    linarith [hmain, hsmall, h1]
  have hlogcoef : Real.logb 2 coef = 87 := by
    rw [hcoefdef, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  have hlogspl : Real.logb 2 (2 * (coef * X ^ 8))
      = 88 + 8 * Real.logb 2 X := by
    rw [Real.logb_mul (by norm_num)
        (mul_ne_zero (by positivity : coef ≠ 0) (by positivity)),
      Real.logb_mul (by positivity : coef ≠ 0) (by positivity),
      Real.logb_pow, hlogcoef,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    push_cast
    ring
  have hlogle : Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
        + 4 * Real.log 2))
      ≤ 88 + 8 * Real.logb 2 X :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hargpos hargle)
      hlogspl.le
  have hlogXle : Real.logb 2 X ≤ 2 * X := logb2_le_two_mul278 hXpos
  have hXsq : 88 + 16 * X ≤ X ^ 2 := by
    have h1 : (32 : ℝ) * X ≤ X * X :=
      mul_le_mul_of_nonneg_right hX hXpos.le
    have h2 : X ^ 2 = X * X := by ring
    linarith [h1, hX, h2.le]
  have heq : (d0 + 2) ^ 2 = X ^ 2 := by rw [hXdef]
  rw [heq]
  linarith [hlogle, hlogXle, hXsq]

/-! ## §1. (Eta) audit: the ratio route is reversed; smallness via `/17` -/

/-- **Audit**: the stage-2 *lower* ratio does not imply the upper
ratio `|Y|/|Bδ| ≤ 2^{-2dk'}` used in the assignment's spacing-free
(Eta) sketch. Witness `r = 1` at `d = 1, k' = 257`:
`½·2^{-514} ≤ 1` but `¬ 1 ≤ 2^{-514}`. -/
theorem lower_ratio_not_upper278 :
    ∃ r : ℝ, (0 : ℝ) ≤ r
      ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * 1 * ((257 : ℕ) : ℝ))) ≤ r
      ∧ ¬ r ≤ (2 : ℝ) ^ (-(2 * 1 * ((257 : ℕ) : ℝ))) := by
  have hlt : (2 : ℝ) ^ (-(514 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(514 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨1, by norm_num, ?_, ?_⟩
  · have heq : (2 * (1 : ℝ) * ((257 : ℕ) : ℝ)) = 514 := by norm_num
    rw [heq]
    linarith [hlt.le, hpos.le]
  · have heq : (2 * (1 : ℝ) * ((257 : ℕ) : ℝ)) = 514 := by norm_num
    rw [heq]
    linarith [hlt]

/-- **(Eta) via an upper ratio + `2dk' ≥ 5`** (the assignment's
arithmetic, conditional form): *if* `|Y|/|Bδ| ≤ 2^{-2dk'}` (not a
`Stage2Pair269` clause — see `lower_ratio_not_upper278`) and
`2dk' ≥ 5`, then `|Y| ≤ |G|/17 ≤ |{-F}|`
(`card_negSublevel_ge275`, Sub350). -/
theorem eta_le_of_upper_ratio278 {A2 Bδ Y : Finset G} {d : ℝ} {k' : ℕ}
    (hA2 : A2.Nonempty) (hY : Y.Nonempty) (hYBδ : Y ⊆ Bδ)
    (hupper : (Y.card : ℝ) / (Bδ.card : ℝ)
      ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ))))
    (hge : (5 : ℝ) ≤ 2 * d * (k' : ℝ)) :
    (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  have hBpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    obtain ⟨y, hy⟩ := hY
    exact_mod_cast Finset.card_pos.mpr ⟨y, hYBδ hy⟩
  have hqnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    Real.rpow_nonneg (by norm_num) _
  have hYle : (Y.card : ℝ)
      ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) * (Bδ.card : ℝ) :=
    (div_le_iff₀ hBpos).mp hupper
  have hqle : (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) ≤ 1 / 17 := by
    have h1 : (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) ≤ (2 : ℝ) ^ (-(5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [show (-(5 : ℝ)) = -(((5 : ℕ) : ℝ)) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast]
      norm_num
    calc (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) ≤ (2 : ℝ) ^ (-(5 : ℝ)) := h1
      _ = 1 / 32 := h2
      _ ≤ 1 / 17 := by norm_num
  have hBle : (Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ Bδ
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  calc (Y.card : ℝ)
      ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) * (Bδ.card : ℝ) := hYle
    _ ≤ (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) * (Fintype.card G : ℝ) :=
      mul_le_mul_of_nonneg_left hBle hqnn
    _ ≤ (1 / 17 : ℝ) * (Fintype.card G : ℝ) :=
      mul_le_mul_of_nonneg_right hqle hGpos.le
    _ = (Fintype.card G : ℝ) / 17 := by ring
    _ ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
      card_negSublevel_ge275 hA2

/-- **(Eta) from `|Bδ| ≤ |G|/17`** (the route actually used; Sub355
`eta_le_of_Bsmall276`). -/
theorem eta_le_of_Bsmall278 {A2 Bδ C X Y : Finset G} {ε0 d : ℝ} {k' : ℕ}
    (hA2 : A2.Nonempty)
    (hpair : Stage2Pair269 A2 ε0 Bδ C X Y d k')
    (hBsmall : (Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17) :
    (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
  eta_le_of_Bsmall276 hA2 hpair hBsmall

/-- **`/17` in `ZMod p` from one nontrivial coordinate** (Sub358):
`p ≥ 100` prime, `t ≤ 1/25`, `∃ γ ≠ 0 ∈ Γ`. (Single-coordinate
group only; the product group of the field is not covered.) -/
theorem bohr_small_zmodp278 {p : ℕ} [Fact p.Prime] (hp100 : 100 ≤ p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {t : ℝ} (ht : t ≤ 1 / 25)
    (hex : ∃ γ ∈ Γ, γ ≠ 0) :
    ((bohrSet Γ t).card : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) / 17 :=
  bohr_card_le_div277_of_exists hp100 ht hex

/-! ## §2. hlog instantiations (Sub356 sequence form; Sub355 floor form) -/

/-- **`hrlog` supply** (Sub356 `logb_le_Xsq_of_Rbound270_277`):
`r ≤ Rbound270 K63 (d0+2)` and `Lb272 K63 ≤ d0+2` give
`logb₂ r ≤ (d0+2)^2`. -/
theorem logb_r_le278 {r d0 : ℝ} {K63 : ℕ} (hd0 : 0 ≤ d0) (hrpos : 0 < r)
    (hrbound : r
      ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hLb : Lb272 K63 ≤ d0 + 2) :
    Real.logb 2 r ≤ (d0 + 2) ^ 2 :=
  logb_le_Xsq_of_Rbound270_277 hd0 hrpos hrbound hLb

/-- **`268`-hlog from a floor** (Sub355 `hlog_le_of_floor276`):
modulo `logb₂(1/ρ), logb₂(2πR), logb₂(Den) ≤ (d0+2)^2` and the `^4`
budget. This is the form consumed at an `h85` floor site; the
field's ∀-`ρ'` form takes it as the `hpof278` input. -/
theorem hlog268_of_floor278 {ρ ρ' Den Rr d0 : ℝ} {Dpar : ℕ}
    (hd0 : 0 ≤ d0)
    (hDparpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hRlog : Real.logb 2 (2 * Real.pi * Rr) ≤ (d0 + 2) ^ 2)
    (hDenlog : Real.logb 2 Den ≤ (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hDen : 0 < Den) (hRr : 0 < Rr)
    (hfloor : ρ * (Real.sqrt (1 / (2 : ℝ) ^ Dpar) / 512) / Den ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ') ≤ 268 * (d0 + 2) ^ 2 :=
  hlog_le_of_floor276 hd0 hDparpow4 hρlog hRlog hDenlog hρ hρ' hDen
    hRr hfloor

/-- **Sub356 `hlog277_discharge` instantiated** at the repaired `^4`
`D263` sequence: the `hDlog` hypothesis of `hlog277_discharge` is
discharged here by `hDlog278` (needs `30 ≤ d0` and the per-step `^4`
budgets); `hρ0`, the floors, `hrlog`, and the step/rank bounds remain
inputs. Conclusion is Sub356's: `Chlog·(d0+2)^3` hlog and `^11`
sbound for `j ≤ n` — note this does **not** give the field's `^10`
Pof size (see header). -/
theorem hlog277_discharge_inst278 {K63 : ℕ} {Cρ C10 Cd2 Cr N d0 : ℝ}
    {r' n : ℕ} {ρseq rseq : ℕ → ℝ} {Dparseq : ℕ → ℕ} {Rseq : ℕ → ℕ}
    (hd0 : 30 ≤ d0) (hCρ : 0 ≤ Cρ) (hN : 0 ≤ N)
    (hρ0 : Real.logb 2 (1 / ρseq 0) ≤ Cρ * (d0 + 2) ^ 3)
    (hρpos : ∀ j, 0 < ρseq j)
    (hfloor : ∀ j, ρseq j
        * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ (Dparseq j)) / 512)
        / (8000000 * (rseq j) ^ 2
          * (1 + (2 * Css271 * (((Dparseq j : ℝ) + 2) ^ 4)
            + 4 * Real.log 2))) ≤ ρseq (j + 1))
    (hrpos : ∀ j, 0 < rseq j)
    (hDparpow4 : ∀ j, ((Dparseq j : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hrlog : ∀ j, Real.logb 2 (rseq j) ≤ (d0 + 2) ^ 2)
    (hn : (n : ℝ) ≤ Erdos787Analytic.Sub302KmAssembly.Cstep265 * (d0 + 2))
    (hRpos : ∀ j, 0 < Rseq j)
    (hRmax : ∀ j, (Rseq j : ℝ)
      ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hRrank : ∀ j, (Rseq j : ℝ)
      ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hC10 : (Chlog277 Cρ K63 + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : Chlog277 Cρ K63 + 1 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ j ≤ n,
      Real.logb 2 (2 * Real.pi * (Rseq j : ℝ) / ρseq j)
        ≤ Chlog277 Cρ K63 * (d0 + 2) ^ 3
      ∧ (Rseq j : ℝ) * Real.logb 2 (4 * Real.pi * (Rseq j : ℝ) / ρseq j)
        ≤ C10 * (d0 + 2) ^ 11 + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
      ∧ N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 11
          + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (ρseq j / (4 * Real.pi * (Rseq j : ℝ))) ^ (Rseq j) * N := by
  have hDnn : ∀ j, (0 : ℝ)
      ≤ 2 * Css271 * (((Dparseq j : ℝ) + 2) ^ 4) + 4 * Real.log 2 := by
    intro j
    have h1 : (0 : ℝ)
        ≤ 2 * Css271 * (((Dparseq j : ℝ) + 2) ^ 4) :=
      mul_nonneg (mul_nonneg (by norm_num) Css271_nonneg271)
        (by positivity)
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  exact hlog277_discharge (by linarith : (0 : ℝ) ≤ d0) hCρ hN hρ0
    hρpos hfloor hrpos hDnn hDparpow4 hrlog
    (fun j => hDlog278 hd0 (hDparpow4 j)) hn hRpos hRmax hRrank
    hC10 hCd2 hCr

/-! ## §3. Per-pair discharge (Dbl, ^4 budget, η-fit, trigger, Pof) -/

/-- **`hDblEta277_discharge278_of_pair`** — the field conclusion for
one stage-2 pair with the stage-1 identification `Bδ = Bohr(Γ,ηρ)`,
modulo exactly: `|Bδ| ≤ |G|/17` (Eta input — see §1 audit; *not*
spacing-free from the pair alone), the exponent bound
`2dk'+1+2·#Γ·logb₂(10/(ηρ)) ≤ 522·(d0+2)^2`, and `hpof` in
`268·(d0+2)^2`-hlog + Δ-rank form. (Dbl)/η-fit/`^4`/trigger are
discharged in-copy; `K = 2^Dpar277` literally, with
`Dpar277 = ⌈2dk'+1+aB+aB⌉₊`, `aB = #Γ·logb₂(10/(ηρ))` (`aC := aB`).
The trigger conjunct (extra, for `m1a_closed277_repaired`) is
`Stage2Pair269` clause 5. -/
theorem hDblEta277_discharge278_of_pair {K63 : ℕ} {C10 Cd2 Cr : ℝ}
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty → 0 ≤ d0 →
      ∀ {d : ℝ} {k' : ℕ} {Bδ C X Y : Finset (∀ i, ZMod (Ns' i))}
        {η : ℝ},
        Stage2Pair269 A2 (1 / 4) Bδ C X Y d k' →
        (Bδ.card : ℝ) ≤ (C.card : ℝ) → 0 ≤ d →
        Bδ = bohrSet Γ (η * ρ) → 0 < η * ρ → η * ρ ≤ 2 →
        (Bδ.card : ℝ)
          ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17 →
        (2 * d * (k' : ℝ) + 1
          + 2 * ((Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ)))
          ≤ 522 * (d0 + 2) ^ 2) →
        (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
          0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
          Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
            ≤ 268 * (d0 + 2) ^ 2
          ∧ ((Γ ∪ Δ).card : ℝ) + 1
            ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) →
        ∃ (Dpar : ℕ) (K : ℝ),
          Dpar = Nat.ceil (2 * d * (k' : ℝ) + 1
            + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))
            + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ)))
          ∧ ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8
          ∧ K = (2 : ℝ) ^ Dpar
          ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          innerExp259 (convR260 (densR259 X) (densR259 Y))
            (subInd262 A2 (1 / 16)) ≤ 1 / 128 ∧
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
                ≤ (P.card : ℝ)) := by
  classical
  intro r' Ns' _inst Γ ρ A2 d0 hprime hinj _hreg hρpos hρle1 _hΓ1 hΓle
    hA2 hd0 d k' Bδ C X Y η hpair hBC hd hBδeq htpos ht2 hBsmall hexp hpof
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    exists_density_exponent_bohr276 (Γ := Γ) (t := η * ρ) htpos ht2
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (Bδ.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
    rw [hBδeq]
    exact hdensB0
  set Dpar : ℕ := Nat.ceil (2 * d * (k' : ℝ) + 1 + aB + aB) with hDdef
  have hceil : 2 * d * (k' : ℝ) + 1 + aB + aB ≤ (Dpar : ℝ) := by
    rw [hDdef]
    exact Nat.le_ceil _
  have hXne : X.Nonempty := hpair.2.2.1
  have hXdens := X_density_of_stage2_276 hpair hBC hdensB
  have hd0dbl : (0 : ℝ) ≤ 2 * d * (k' : ℝ) + aB := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _)
    linarith [h1, haBnn]
  have hdensX' : (2 : ℝ) ^ (-((2 * d * (k' : ℝ) + aB) + 1))
      ≤ (X.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) := by
    have e : -((2 * d * (k' : ℝ) + aB) + 1)
        = -(2 * d * (k' : ℝ) + 1 + aB) := by ring
    rw [e]
    exact hXdens
  have hDparge : (2 * d * (k' : ℝ) + aB) + 1 ≤ (Dpar : ℝ) := by
    linarith [hceil, haBnn]
  obtain ⟨K0, _hK0pos, _hK01, hK0le, hdbl0⟩ :=
    Dbl269 (A := X) (B := bohrSet Γ ρ) (d0 := 2 * d * (k' : ℝ) + aB)
      (Dpar := Dpar) hd0dbl hXne hdensX' hDparge
  have hdbl : ((sumset265 X (bohrSet Γ ρ)).card : ℝ)
      ≤ (2 : ℝ) ^ Dpar * (X.card : ℝ) :=
    le_trans hdbl0
      (mul_le_mul_of_nonneg_right hK0le (Nat.cast_nonneg _))
  have hEta : (Y.card : ℝ)
      ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_le_of_Bsmall276 hA2 hpair hBsmall
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_fit_of_stage2_276 hA2 hpair hdensB (by linarith [hceil, haBnn])
  have hexp0 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) + 1 + aB + aB := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k' : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hd) (Nat.cast_nonneg _)
    linarith [h1, haBnn]
  have hexp' : 2 * d * (k' : ℝ) + 1 + aB + aB ≤ 522 * (d0 + 2) ^ 2 := by
    rw [haBeq]
    linarith [hexp]
  have hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
    rw [hDdef]
    exact Dpar275_pow4_le hd0 hexp0 hexp'
  have hDdef' : Dpar = Nat.ceil (2 * d * (k' : ℝ) + 1
      + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))
      + (Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ))) := by
    rw [hDdef, haBeq]
  have htrig := trigger_of_stage2Pair276 hpair
  have hPof := pof_clause276 hprime hinj hρpos hρle1 hΓle hd0 hC10
    hCd2 hCr
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).1)
    (fun Δ ρ' h1 h2 h3 => (hpof Δ ρ' h1 h2 h3).2)
  exact ⟨Dpar, (2 : ℝ) ^ Dpar, hDdef', hpow4, rfl,
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), le_rfl, hdbl, hEta,
    hηfit, htrig, hPof⟩

/-! ## §4. Field-form assembly -/

/-- **`hDblEta277_discharge278`** — the verbatim Sub361 field
`DblEtaRepaired277` (clause 1 `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`),
modulo exactly:
* enlarged constants `269·K63 ≤ C10`, `269 ≤ Cd2`, `0 ≤ Cr`
  (for the `268`-hlog Pof, Sub355 `pof_clause276`);
* `hfit278`: for every stage-2 pair (any `Γ, ρ, A2, d0`), `0 ≤ d`,
  a stage-1 identification `Bδ = Bohr(Γ, ηρ)` with `0 < ηρ ≤ 2`,
  the (Eta) smallness `|Bδ| ≤ |G|/17`, and the exponent bound
  `2dk'+1+2·#Γ·logb₂(10/(ηρ)) ≤ 522·(d0+2)^2`;
* `hpof278`: for every `Δ, ρ'` (`0 < ρ' ≤ ρ`, regular `Γ∪Δ`), the
  `268·(d0+2)^2` hlog and the Δ-rank bound
  `#(Γ∪Δ)+1 ≤ #Γ + K63·(d0+2)^8`.
(Dbl), η-fit, `^4` budget, and strong-Pof are then discharged by
`hDblEta277_discharge278_of_pair`; the trigger needed at the
`h85_package277_repaired`/`m1a_closed277_repaired` consumption site
is the extra conjunct of the of-pair form. -/
theorem hDblEta277_discharge278 {K63 : ℕ} {C10 Cd2 Cr : ℝ}
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hfit278 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
      {d : ℝ} {k' : ℕ} {Bδ C X Y : Finset (∀ i, ZMod (Ns' i))},
      Stage2Pair269 A2 (1 / 4) Bδ C X Y d k' →
      (Bδ.card : ℝ) ≤ (C.card : ℝ) →
      0 ≤ d ∧ ∃ η : ℝ, Bδ = bohrSet Γ (η * ρ) ∧ 0 < η * ρ
        ∧ η * ρ ≤ 2
        ∧ (Bδ.card : ℝ)
          ≤ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) / 17
        ∧ (2 * d * (k' : ℝ) + 1
          + 2 * ((Γ.card : ℝ) * Real.logb 2 (10 / (η * ρ)))
          ≤ 522 * (d0 + 2) ^ 2))
    (hpof278 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ} {d0 : ℝ},
      ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
        0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
        Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
          ≤ 268 * (d0 + 2) ^ 2
        ∧ ((Γ ∪ Δ).card : ℝ) + 1
          ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    Erdos787Analytic.Sub361Capstone6.DblEtaRepaired277
      (K63 := K63) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) := by
  intro r' Ns' instNs Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne _hdensA2 hd0 X Y hshape
  haveI : ∀ i, NeZero (Ns' i) := instNs
  obtain ⟨d, k', Bδ, C, hpair, hBC⟩ := hshape
  obtain ⟨hd, η, hBδeq, htpos, ht2, hBsmall, hexp⟩ :=
    hfit278 (Γ := Γ) (ρ := ρ) (d0 := d0) hpair hBC
  obtain ⟨Dpar, K, _hDdef, hpow4, _hKeq, hK1, hKle, hdbl, hEta, hηfit,
    _htrig, hPof⟩ :=
    hDblEta277_discharge278_of_pair hC10 hCd2 hCr hprime hinj hreg
      hρpos hρle1 hΓ1 hΓle hA2ne hd0 hpair hBC hd hBδeq htpos ht2
      hBsmall hexp (hpof278 (r' := r') (Ns' := Ns') (Γ := Γ) (ρ := ρ)
        (d0 := d0))
  exact ⟨Dpar, K, hpow4, hK1, hKle, hdbl, hEta, hηfit, hPof⟩

end Erdos787Analytic.Sub363DblEta3

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub361Capstone6.DblEtaRepaired277
#check @Erdos787Analytic.Sub361Capstone6.h85_package277_repaired
#check @Erdos787Analytic.Sub361Capstone6.m1a_closed277_repaired
#check @Erdos787Analytic.Sub355DblEta2.hDblEta270_discharge276_of_pair
#check @Erdos787Analytic.Sub355DblEta2.X_density_of_stage2_276
#check @Erdos787Analytic.Sub355DblEta2.eta_fit_of_stage2_276
#check @Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276
#check @Erdos787Analytic.Sub355DblEta2.trigger_of_stage2Pair276
#check @Erdos787Analytic.Sub355DblEta2.pof_clause276
#check @Erdos787Analytic.Sub355DblEta2.hlog_le_of_floor276
#check @Erdos787Analytic.Sub358BohrUpper.bohr_card_le_div277_of_exists
#check @Erdos787Analytic.Sub356HlogInv.hlog277_discharge
#check @Erdos787Analytic.Sub356HlogInv.rhoLog_le_of_steps277
#check @Erdos787Analytic.Sub350DblEta.card_negSublevel_ge275
#check @Erdos787Analytic.Sub350DblEta.Dpar275_pow4_le
#check @Erdos787Analytic.Sub326DblEta.Dbl269

#print axioms Erdos787Analytic.Sub363DblEta3.logb2_le_two_mul278
#print axioms Erdos787Analytic.Sub363DblEta3.hDlog278
#print axioms Erdos787Analytic.Sub363DblEta3.lower_ratio_not_upper278
#print axioms Erdos787Analytic.Sub363DblEta3.eta_le_of_upper_ratio278
#print axioms Erdos787Analytic.Sub363DblEta3.eta_le_of_Bsmall278
#print axioms Erdos787Analytic.Sub363DblEta3.hlog277_discharge_inst278
#print axioms Erdos787Analytic.Sub363DblEta3.hDblEta277_discharge278_of_pair
#print axioms Erdos787Analytic.Sub363DblEta3.hDblEta277_discharge278
