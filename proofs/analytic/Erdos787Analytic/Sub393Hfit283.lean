import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub389Hfit283
import Erdos787Analytic.Sub372RankCap
import Erdos787Analytic.Sub384Hfit
import Erdos787Analytic.Sub356HlogInv
import Erdos787Analytic.Sub363DblEta3
import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.Sub330M1aResid

/-!
# Sub285: discharge of `hfit283` + `hpof283` (Sub385 `KmInputs280` fields)

Scratch only: `C:\Temp\opencode\sub285_hfit283.lean` (+ report
`C:\Temp\opencode\sub285_hfit283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub285_hfit283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub393Hfit283`.

Verbatim fields (Sub385Capstone10 §6, lines 5548-5616): `DblEtaFit283`
(`hfit283`) and `DblEtaPof283` (`hpof283`).

## What is proved here (vs Sub389 `...284`)

* `hfit283_discharge285`: `DblEtaFit283` modulo exactly the Eta input
  `hEta_all` (`|Y| ≤ |−F|` at every preserved witness) — strictly
  weaker than Sub389's `|Bδ| ≤ |G|/17` bundle, and proved by the same
  Sub371/Sub355/Sub326 pointwise core with Eta taken directly.
  `hfit283_discharge285_of_spacing285` discharges Eta from the
  Sub355 spacing hypothesis (`bohr_card_le_div275`: `∃γ∈Γ, a`,
  `2ηρ < ‖γ(m•a)−1‖` for `0<|m|≤16`) via Sub355
  `eta_le_of_Bsmall276`. Audit: `hh.n ≥ 257` always (never `≤257`
  except equality), the real log exponent `#Γ·logb₂(10/(ηρ)) > 2`
  always, transport `hh.k ≤ 22k_in` holds at the actual site only
  through `actual_stage_outputs_preserved279`'s `hh.k = k`.
* `hpof283_discharge285`: `DblEtaPof283` verbatim modulo the
  Sub389 bundle with `30 ≤ d0` improved to `19 ≤ d0`
  (`hlog268_285`: `hDlog`≤`X²` at `X≥21` from `88+16X≤X²`, constants
  `32 ≤ X²/2` at `X≥8`), the three unit log inputs, and the ∀`Δ`
  floor/rank85 clauses (which are *not* dischargeable ∀`Δ`: the
  h85 package produces one `(Δ,ρ')`).
* All-`d0` (no threshold) produced-pair form
  `hpof285_at_m1a_produced`: at a preserved witness with Eta,
  `#Γ ≤ Rmax272`, `logb₂(1/ρ) ≤ Cρ·X²`, and the weak ∀`Δ`
  nonempty-progression supply, the Sub385 `m1a_closed277_repaired`
  output `(Δ,ρ')` (uniform `^4` floor + `^4` rank85) carries a
  strong-Pof progression with sbound at the enlarged constants
  `(Chlog285+1)·K63_278`, `Chlog285+1` (`Chlog285` from the all-`d0`
  `hlog285_all`: `hDlog ≤ 30X²` for all `d0≥0`, log coefficients
  `logb₂#Γ ≤ Lb272·X²`, `logb₂(2πRΔ) ≤ (Lb272+4)·X²` from
  `#Γ ≤ Rmax272` with no `Lb272` threshold). The field's
  `269·K63` constants need the `268` coefficient, hence `d0≥19`
  in the verbatim field form above; the all-`d0` form enlarges
  the constants instead. `logb₂(1/ρ)` remains an explicit input
  with coefficient `Cρ` (sandwich discharge
  `rhoLog285_of_sandwich`: `Cρ = Lb272+11` under `πδ/6 ≤ ρ`).
  There is no initial `ρ₀` in Sub385 to discharge it from: the
  initial config is `⟨1, fun _ => M+1, initA0265 T⟩` (no Bohr
  radius field; `Cfg265` is rank/box/set), and `ρ` is fresh from
  Ex73 at each step site with only `0 < ρ ≤ 1`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub355DblEta2
open Erdos787Analytic.Sub356HlogInv
open Erdos787Analytic.Sub371Stage2Preserved
open Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub384Hfit
open Erdos787Analytic.Sub385Capstone10
open Erdos787Analytic.Sub389Hfit283

namespace Erdos787Analytic.Sub393Hfit283

/-! ## §0. Audit lemmas (assignment premises checked against the fields) -/

/-- Preserved `n` is **at least** 257 (Sub389
`preserved_n_ge_257284`): `hh.hn_lt` at `ε0=1/4` forces `n≥257`, and
`257≤k'`. Hence `hh.n≤257` holds iff `hh.n=257`. -/
theorem hh_n_ge_257285 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G}
    (hh : Stage2Preserved279 A (1 / 4) X Y) :
    257 ≤ hh.n ∧ 257 ≤ hh.k' :=
  Erdos787Analytic.Sub389Hfit283.preserved_n_ge_257284 hh

/-- `hh.n ≤ 257` at a preserved witness forces `hh.n = 257` (the
minimal trigger choice; the actual construction
`actual_stage_outputs_preserved279` takes `n` from
`exists_pow_lt_of_lt_one` with no minimality retained). -/
theorem hh_n_eq_257_of_le285 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A X Y : Finset G}
    (hh : Stage2Preserved279 A (1 / 4) X Y) (hnle : hh.n ≤ 257) :
    hh.n = 257 :=
  le_antisymm hnle (hh_n_ge_257285 hh).1

/-- The **real** log exponent `aB := #Γ·logb₂(10/(ηρ))` is `> 2`
always (for `#Γ ≥ 1`, `0 < ηρ ≤ 2`): `10/(ηρ) ≥ 5 > 4`, so
`logb₂(10/(ηρ)) > 2` and `#Γ·logb₂ ≥ logb₂ > 2`. The `aB ≤ 2` of
Sub372 `Dpar279_pow4_le279` is the *natural* dilate-growth exponent
in `|W| ≤ 2^aB|C|` (two regularity dilate steps), not this real
number; conflating them makes `aB ≤ 2` false. -/
theorem aB_real_gt_two285 {Γc t : ℝ} (hΓ : 1 ≤ Γc) (ht : 0 < t) (ht2 : t ≤ 2) :
    ¬ (Γc * Real.logb 2 (10 / t) ≤ 2) := by
  have hlognn : (0 : ℝ) ≤ Real.logb 2 (10 / t) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ ht]
    linarith
  have hloggt : (2 : ℝ) < Real.logb 2 (10 / t) := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      have e : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [e, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    have hlt : (4 : ℝ) < 10 / t := by
      rw [lt_div_iff₀ ht]
      linarith
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h4.symm
      _ < Real.logb 2 (10 / t) :=
        Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num)
          (show (0 : ℝ) < (4 : ℝ) by norm_num) hlt
  have hmul : Real.logb 2 (10 / t) ≤ Γc * Real.logb 2 (10 / t) := by
    calc Real.logb 2 (10 / t) = 1 * Real.logb 2 (10 / t) := by ring
      _ ≤ Γc * Real.logb 2 (10 / t) :=
          mul_le_mul_of_nonneg_right hΓ hlognn
  intro hle
  linarith [hloggt, hmul, hle]

/-- Transport at the actual site: `actual_stage_outputs_preserved279`
returns `hh.k = k` for the stage-1 input `k`, so a site bound
`k ≤ 22·k_in` transports to `hh.k`. No field of
`Stage2Preserved279` bounds `hh.k` above (`hk : 1 ≤ k` only). -/
theorem transport_of_actual285 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ}
    {k k_in : ℕ}
    (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hΓa : 1 ≤ Γ.card)
    (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) (hk : 1 ≤ k)
    (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k)
    (hkbound : (k : ℝ) ≤ 22 * (k_in : ℝ)) :
    ∃ X Y : Finset G, ∃ hh : Stage2Preserved279 A ε0 X Y,
      hh.Γ = Γ ∧ hh.ρ = ρ ∧ hh.k = k ∧ (hh.k : ℝ) ≤ 22 * (k_in : ℝ) := by
  obtain ⟨X, Y, hh, h1, h2, h3⟩ :=
    Erdos787Analytic.Sub371Stage2Preserved.actual_stage_outputs_preserved279
      hA hρ hΓa hε0 hε1 hk hreg hnorm
  refine ⟨X, Y, hh, h1, h2, h3, ?_⟩
  rw [h3]
  exact hkbound

/-- The global log term in `hexp` does not follow from `d,k'`
bounds (Sub384 countermodel, via Sub389). Hence `hexp` remains a
hypothesis of `DblEtaFit283`/`DblEtaPof283` themselves. -/
theorem global_hfit_not_from_dk285 :
    ∃ d0 d : ℝ, ∃ k' : ℕ, ∃ Γc t : ℝ,
      0 ≤ d0 ∧ 0 ≤ d ∧ d ≤ d0 + 1 ∧ (k' : ℝ) ≤ 132 * (d0 + 2)
      ∧ 0 < t ∧ t ≤ 2
      ∧ ¬ (2 * d * (k' : ℝ) + 1 + 2 * (Γc * Real.logb 2 (10 / t))
          ≤ 522 * (d0 + 2) ^ 2) :=
  Erdos787Analytic.Sub389Hfit283.global_hfit_not_from_dk284

/-! ## §1. `hDlog` at all `d0 ≥ 0` (mid bound `88 + 16X`, coefficients `30`, `X²` at `X≥21`) -/

/-- **`hDlog` mid bound, all `d0 ≥ 0`**: for the `^4` budget,
`logb₂(1+D263) ≤ 88 + 16·(d0+2)` with
`D263 = 2·Css271·(Dpar+2)^4 + 4·log2`. Proof: Sub363 `hDlog278`
proof up to `≤ 88 + 8·logb₂X`, then Sub363 `logb2_le_two_mul278`. -/
theorem hDlog285_mid {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ 88 + 16 * (d0 + 2) := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hXpos : (0 : ℝ) < X := by linarith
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
    have hCss49 := Erdos787Analytic.Sub363DblEta3.Css271_le_pow49_278
    have h1 : 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
        ≤ (2 * (2 : ℝ) ^ 49) * (((Dpar : ℝ) + 2) ^ 4) := by
      have h := mul_le_mul_of_nonneg_right hCss49 hPnn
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
  have hlogXle : Real.logb 2 X ≤ 2 * X :=
    Erdos787Analytic.Sub363DblEta3.logb2_le_two_mul278 hXpos
  linarith [hlogle, hlogXle]

/-- **`hDlog` at all `d0 ≥ 0`**: `logb₂(1+D263) ≤ 30·(d0+2)²`
(`88+16X ≤ 30X²` for `X≥2`, since `30X²−16X−88 = (X−2)(30X+44)`).
No `d0 ≥ 30` threshold (Sub363 `hDlog278`). -/
theorem hDlog285_all {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ 30 * (d0 + 2) ^ 2 := by
  have hmid := hDlog285_mid hd0 hpow4
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hfactor : (0 : ℝ) ≤ (X - 2) * (30 * X + 44) := by
    apply mul_nonneg <;> linarith
  have heq : (X - 2) * (30 * X + 44) = 30 * X ^ 2 - 16 * X - 88 := by ring
  have hsq : (d0 + 2) ^ 2 = X ^ 2 := by rw [hXdef]
  rw [hsq]
  have hmid' : Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ 88 + 16 * X := hmid
  linarith [hmid', hfactor, heq.le]

/-- **`hDlog ≤ X²` at `d0 ≥ 19`** (`X ≥ 21`: `88+16X ≤ X²` since
`X²−16X−88 ≥ (X−21)(X+5)+17`). Improves Sub363/Sub384's `d0≥30`. -/
theorem hDlog285_ge19 {Dpar : ℕ} {d0 : ℝ} (hd0 : 19 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ (d0 + 2) ^ 2 := by
  have hmid := hDlog285_mid (by linarith) hpow4
  set X : ℝ := d0 + 2 with hXdef
  have hX : (21 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hfactor : (0 : ℝ) ≤ (X - 21) * (X + 5) := by
    apply mul_nonneg <;> linarith
  have heq : (X - 21) * (X + 5) = X ^ 2 - 16 * X - 105 := by ring
  have hsq : (d0 + 2) ^ 2 = X ^ 2 := by rw [hXdef]
  rw [hsq]
  have hmid' : Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ 88 + 16 * X := hmid
  linarith [hmid', hfactor, heq.le]

/-! ## §2. Repaired hlog at all `d0` (coefficient form) and `268` at `d0 ≥ 19` -/

/-- All-`d0` hlog coefficient: `Chlog285 Cρ CR Cr = Cρ+CR+2Cr+302`
(`262.5` from `Dpar/2`, `30` from `hDlog285_all`, `≤6` from `23`,
`≤3` from `9`, at `X²≥4`). -/
noncomputable def Chlog285 (Cρ CR Cr : ℝ) : ℝ :=
  Cρ + CR + 2 * Cr + 302

/-- **All-`d0` hlog**: from the uniform floor at `D263` (`^4` form),
`logb₂(2πRr/ρ') ≤ Chlog285 Cρ CR Cr · (d0+2)²` modulo exactly the
three coefficient log inputs
`logb₂(1/ρ) ≤ Cρ·X²`, `logb₂(2πRr) ≤ CR·X²`, `logb₂ rΓ ≤ Cr·X²`.
No `d0` threshold. Proof: Sub355 `hlog_of_floor_explicit276` +
Sub356 `logb2_Den277` + `hDlog285_all` + Sub355
`Dpar_le_of_pow4_le276`. -/
theorem hlog285_all {ρ ρ' rΓ Rr d0 Cρ CR Cr : ℝ} {Dpar : ℕ}
    (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hρlog : Real.logb 2 (1 / ρ) ≤ Cρ * (d0 + 2) ^ 2)
    (hRlog : Real.logb 2 (2 * Real.pi * Rr) ≤ CR * (d0 + 2) ^ 2)
    (hrlog : Real.logb 2 rΓ ≤ Cr * (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hrΓ : 0 < rΓ) (hRr : 0 < Rr)
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
      / (8000000 * rΓ ^ 2
        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ')
      ≤ Chlog285 Cρ CR Cr * (d0 + 2) ^ 2 := by
  have hDnn : (0 : ℝ)
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2 := by
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) Css271_nonneg271) (by positivity)
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hDenpos : (0 : ℝ) < 8000000 * rΓ ^ 2
      * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) := by
    have h1 : (0 : ℝ)
        < 1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
      linarith [hDnn]
    positivity
  have hexplicit := hlog_of_floor_explicit276 hρ hρ' hDenpos hRr hfloor
  have hDlog := hDlog285_all hd0 hpow4
  have hDen := logb2_Den277 hrΓ hDnn
  have hDparle := Dpar_le_of_pow4_le276 hd0 hpow4
  have hX2ge4 : (4 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h1
    exact h1
  have hChlogEq : Chlog285 Cρ CR Cr * (d0 + 2) ^ 2
      = Cρ * (d0 + 2) ^ 2 + CR * (d0 + 2) ^ 2 + 2 * (Cr * (d0 + 2) ^ 2)
        + 302 * (d0 + 2) ^ 2 := by
    unfold Chlog285; ring
  linarith [hexplicit, hDlog, hDen, hρlog, hRlog, hrlog, hDparle,
    hX2ge4, hChlogEq.le]

/-- **`268` hlog at `d0 ≥ 19`** (unit log inputs): improves
Sub384 `hlog268_total283`'s `30 ≤ d0` to `19 ≤ d0`
(`hDlog285_ge19` gives `logb₂(1+D263) ≤ X²` at `X≥21`; the
constant `32 ≤ X²/2` needs only `X≥8`). -/
theorem hlog268_285 {ρ ρ' rΓ Rr d0 : ℝ} {Dpar : ℕ}
    (hd0 : 19 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2)
    (hRlog : Real.logb 2 (2 * Real.pi * Rr) ≤ (d0 + 2) ^ 2)
    (hrlog : Real.logb 2 rΓ ≤ (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hrΓ : 0 < rΓ) (hRr : 0 < Rr)
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
      / (8000000 * rΓ ^ 2
        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ') ≤ 268 * (d0 + 2) ^ 2 := by
  have hDnn : (0 : ℝ)
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2 := by
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) Css271_nonneg271) (by positivity)
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hDenpos : (0 : ℝ) < 8000000 * rΓ ^ 2
      * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) := by
    have h1 : (0 : ℝ)
        < 1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
      linarith [hDnn]
    positivity
  have hexplicit := hlog_of_floor_explicit276 hρ hρ' hDenpos hRr hfloor
  have hDlog := hDlog285_ge19 hd0 hpow4
  have hDen := logb2_Den277 hrΓ hDnn
  have hDparle := Dpar_le_of_pow4_le276 (by linarith) hpow4
  have hX2ge64 : (64 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 : (21 : ℝ) ≤ d0 + 2 := by linarith
    have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 21 by norm_num) h1 2
    norm_num at h2
    linarith
  linarith [hexplicit, hDlog, hDen, hρlog, hRlog, hrlog, hDparle, hX2ge64]

/-! ## §3. Log coefficients at all `d0` from `#Γ ≤ Rmax272` (no `Lb272` threshold) -/

/-- **`logb₂#Γ ≤ Lb272·X²` at all `d0≥0`** from `#Γ ≤ Rmax272`
(Sub389 `logb_card_le284` had coefficient `1` under `Lb272 ≤ X`). -/
theorem logb_card285_all {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {K63 : ℕ} {d0 : ℝ} {Γ : Finset (AddChar G ℂ)}
    (hd0 : 0 ≤ d0) (hΓpos : 0 < (Γ.card : ℝ))
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63 (d0 + 2)) :
    Real.logb 2 (Γ.card : ℝ) ≤ (Lb272 K63) * (d0 + 2) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have h1 : Real.logb 2 (Γ.card : ℝ)
      ≤ Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
    Real.logb_le_logb_of_le (by norm_num) hΓpos hΓbound
  have h2 := logb2_Rmax272_le K63 hX1
  have hXX : d0 + 2 ≤ (d0 + 2) ^ 2 := by
    calc d0 + 2 = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have h3 : (Lb272 K63) * (d0 + 2) ≤ (Lb272 K63) * (d0 + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hXX (Lb272_nonneg K63)
  linarith [h1, h2, h3]

/-- **`logb₂(2πRΔ) ≤ (Lb272+4)·X²` at all `d0≥0`** from
`#Γ ≤ Rmax272` and the `+1` rank form at this `Δ` (Sub389
`logb_rank_le284` proof with coefficient conclusion; no
`Lb272+4 ≤ X` threshold). -/
theorem logb_rank285_all {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {K63 : ℕ} {d0 : ℝ}
    {Γ Δ : Finset (AddChar G ℂ)}
    (hd0 : 0 ≤ d0)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63 (d0 + 2))
    (hrank : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ (Lb272 K63 + 4) * (d0 + 2) ^ 2 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hRmax1 : (1 : ℝ) ≤ Rmax272 K63 X := Rmax272_ge_one K63 hX1
  have hRmaxpos : (0 : ℝ) < Rmax272 K63 X :=
    lt_of_lt_of_le (by norm_num) hRmax1
  have hKleA : (K63 : ℝ) ≤ 1 + Cstep265 * (K63 : ℝ) := by
    have h1 : (K63 : ℝ) ≤ Cstep265 * (K63 : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _)
        Erdos787Analytic.Sub389Hfit283.Cstep265_ge_one284
    linarith
  have hKleRmax : (K63 : ℝ) * X ^ 8 ≤ Rmax272 K63 X := by
    calc (K63 : ℝ) * X ^ 8 ≤ (K63 : ℝ) * X ^ 9 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hX1 (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ Rmax272 K63 X := by
          unfold Rmax272 Acoef272
          exact mul_le_mul_of_nonneg_right hKleA
            (pow_nonneg (by linarith) 9)
  have hRr : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ)
      = ((Γ ∪ Δ).card : ℝ) + 1 := by push_cast; ring
  have hRle : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) ≤ 2 * Rmax272 K63 X := by
    rw [hRr]
    linarith [hrank, hΓbound, hKleRmax]
  have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hmono : Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRpos)
      (mul_le_mul_of_nonneg_left hRle (by positivity))
  have hsplit1 : Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X))
      = Real.logb 2 (2 * Real.pi) + Real.logb 2 (2 * Rmax272 K63 X) :=
    Real.logb_mul (mul_ne_zero (by norm_num) Real.pi_pos.ne')
      (mul_ne_zero (by norm_num) hRmaxpos.ne')
  have hsplit2 : Real.logb 2 (2 * Rmax272 K63 X)
      = 1 + Real.logb 2 (Rmax272 K63 X) := by
    rw [Real.logb_mul (by norm_num) hRmaxpos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have h2pi : Real.logb 2 (2 * Real.pi) ≤ 3 :=
    Erdos787Analytic.Sub356HlogInv.logb2_twoPi_le3_277
  have hlogRmax : Real.logb 2 (Rmax272 K63 X) ≤ Lb272 K63 * X :=
    logb2_Rmax272_le K63 hX1
  have hXX : X ≤ X ^ 2 := by
    calc X = X ^ 1 := (pow_one _).symm
      _ ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX2ge1 : (1 : ℝ) ≤ X ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX1 2
  have hLX : Lb272 K63 * X + 4 ≤ (Lb272 K63 + 4) * X ^ 2 := by
    have h1 : Lb272 K63 * X ≤ Lb272 K63 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hXX (Lb272_nonneg K63)
    have h2 : (4 : ℝ) ≤ 4 * X ^ 2 := by linarith [hX2ge1]
    have heq : (Lb272 K63 + 4) * X ^ 2 = Lb272 K63 * X ^ 2 + 4 * X ^ 2 := by ring
    linarith [h1, h2, heq.le]
  have hgoal : (d0 + 2) ^ 2 = X ^ 2 := by rw [hXdef]
  rw [hgoal]
  calc Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ))
      ≤ Real.logb 2 (2 * Real.pi * (2 * Rmax272 K63 X)) := hmono
    _ = Real.logb 2 (2 * Real.pi) + (1 + Real.logb 2 (Rmax272 K63 X)) := by
        rw [hsplit1, hsplit2]
    _ ≤ 3 + (1 + Lb272 K63 * X) := by linarith [h2pi, hlogRmax]
    _ ≤ (Lb272 K63 + 4) * X ^ 2 := by linarith [hLX]

/-- **`logb₂(1/ρ) ≤ (Lb272+11)·X²` at all `d0≥0`** from the
sandwich lower bound `πδ/6 ≤ ρ`, `δ = (1/512)/(2rn)`,
`rn ≤ Rmax272` (Sub389 `rhoLog_le_of_sandwich284` with coefficient
conclusion; no `Lb272+11 ≤ X` threshold). Site mismatch as in
Sub389: sandwich (Sub301) form, not the exact Sub349 Ex73 form. -/
theorem rhoLog285_of_sandwich {δ ρ rn d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : Real.pi * δ / 6 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63 (d0 + 2)) :
    Real.logb 2 (1 / ρ) ≤ (Lb272 K63 + 11) * (d0 + 2) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hρpos : (0 : ℝ) < ρ :=
    lt_of_lt_of_le (by positivity) hρge
  have hle1 : (1 : ℝ) / ρ ≤ 2048 * rn := by
    have step1 : (1 : ℝ) / ρ ≤ 6 / (Real.pi * δ) := by
      have h := one_div_le_one_div_of_le
        (show (0 : ℝ) < Real.pi * δ / 6 by positivity) hρge
      rwa [one_div_div] at h
    have step2 : 6 / (Real.pi * δ) ≤ 2048 * rn := by
      rw [hδeq]
      have heq : 6 / (Real.pi * ((1 / 512) / (2 * rn)))
          = 6144 * rn / Real.pi := by
        field_simp
        ring
      rw [heq, div_le_iff₀ Real.pi_pos]
      have hmul : 3 * rn ≤ Real.pi * rn :=
        mul_le_mul_of_nonneg_right Real.pi_gt_three.le hrnpos.le
      nlinarith [hmul]
    exact le_trans step1 step2
  have hlog1 : Real.logb 2 (1 / ρ) ≤ 11 + Real.logb 2 rn := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 1 / ρ) hle1
    have hsplit : Real.logb 2 (2048 * rn) = 11 + Real.logb 2 rn := by
      rw [Real.logb_mul (by norm_num) hrnpos.ne']
      have e : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      rw [e, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rwa [hsplit] at hmono
  have hlogr : Real.logb 2 rn ≤ Lb272 K63 * (d0 + 2) :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hrnpos hrnbound)
      (logb2_Rmax272_le K63 hX1)
  have hXX : d0 + 2 ≤ (d0 + 2) ^ 2 := by
    calc d0 + 2 = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX2ge1 : (1 : ℝ) ≤ (d0 + 2) ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hX1 2
  have h1 : Lb272 K63 * (d0 + 2) ≤ Lb272 K63 * (d0 + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hXX (Lb272_nonneg K63)
  have h2 : (11 : ℝ) ≤ 11 * (d0 + 2) ^ 2 := by linarith [hX2ge1]
  have heq : (Lb272 K63 + 11) * (d0 + 2) ^ 2
      = Lb272 K63 * (d0 + 2) ^ 2 + 11 * (d0 + 2) ^ 2 := by ring
  linarith [hlog1, hlogr, h1, h2, heq.le]

/-! ## §4. `hfit283`: pointwise core with exact Eta input, field form, spacing discharge -/

/-- **Pointwise `hfit283` core** (Sub389 `hfit283_pointwise284`
with the Eta conclusion taken as the exact hypothesis `hEta`
instead of deriving it from `|Bδ| ≤ |G|/17`): budget Sub371,
η-fit Sub371, doubling Sub326 `Dbl269` fed by Sub355
`X_density_of_stage2_276` at `Dpar = hh.DparNat`. -/
theorem hfit285_pointwise {G : Type*} [AddCommGroup G] [Fintype G]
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
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)) :
    ∃ (Dpar : ℕ) (K : ℝ),
      ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 ∧
      1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
      ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
        (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  classical
  rw [← hρeq] at hexp0 hexp
  have hρposhh : 0 < hh.ρ := by rw [hρeq]; exact hρpos
  have hηρ2hh : hh.η * hh.ρ ≤ 2 := by rw [hρeq]; exact hηρ2
  have hpow4 : ((hh.DparNat : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    DparNat_pow4_le_preserved279 hh hd0 hexp0 hexp
  have hηfit : (1 : ℝ) / (2 : ℝ) ^ hh.DparNat
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    eta_fit_preserved279 hA2 hh hρposhh hηpos hηρ2hh
  have htpos : (0 : ℝ) < hh.η * hh.ρ := mul_pos hηpos hρposhh
  obtain ⟨aB, haBnn, haBeq, hdensB0⟩ :=
    Erdos787Analytic.Sub355DblEta2.exists_density_exponent_bohr276
      (Γ := hh.Γ) (t := hh.η * hh.ρ) htpos hηρ2hh
  have hdensB : (2 : ℝ) ^ (-aB)
      ≤ (hh.Bδ.card : ℝ) / (Fintype.card G : ℝ) := by
    rw [hh.hBδ_eq]
    exact hdensB0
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
  exact ⟨hh.DparNat, K, hpow4, hK1, hKle, hdbl, hEta, hηfit⟩

/-- **`hfit283_discharge285`** — the Sub385 field `DblEtaFit283`
verbatim, modulo exactly the Eta input `hEta_all` at preserved
witnesses (the `|Y| ≤ |−F|` clause itself). Sub389's
`|Bδ|≤|G|/17` bundle implies this via Sub355
`eta_le_of_Bsmall276`; no transport/`n≤257`/`aB`/window/`hFloc`
input is needed on the global route (the field hypothesises
`hexp0/hexp`). -/
theorem hfit283_discharge285
    (hEta_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ)) :
    DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  exact hfit285_pointwise hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (hEta_all hh hΓeq hρeq)

/-- Eta from the Sub355 spacing hypothesis at `Bδ = Bohr(Γ, ηρ)`:
`bohr_card_le_div275` gives `|Bδ| ≤ |G|/17`, then
`eta_le_of_Bsmall276`. -/
theorem eta_of_spacing285 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 X Y : Finset G}
    (hA2 : A2.Nonempty)
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    {γ : AddChar G ℂ} {a : G} (hγ : γ ∈ hh.Γ)
    (hspacing : ∀ m : ℤ, m ≠ 0 → |m| ≤ 16 →
      2 * (hh.η * hh.ρ) < ‖γ (m • a) - 1‖) :
    (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
  have hBsmall : (hh.Bδ.card : ℝ) ≤ (Fintype.card G : ℝ) / 17 := by
    rw [hh.hBδ_eq]
    exact Erdos787Analytic.Sub355DblEta2.bohr_card_le_div275 hγ hspacing
  exact Erdos787Analytic.Sub355DblEta2.eta_le_of_Bsmall276
    hA2 hh.hpair hBsmall

/-- **`hfit283_discharge285_of_spacing`** — `DblEtaFit283` modulo
exactly the spacing input at preserved witnesses
(`∃γ∈hh.Γ, ∃a`, `2ηρ < ‖γ(m•a)−1‖` for `0<|m|≤16`). -/
theorem hfit283_discharge285_of_spacing
    (hspacing_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ →
      ∃ (γ : AddChar (∀ i, ZMod (Ns' i)) ℂ), γ ∈ hh.Γ ∧
        ∃ a : ∀ i, ZMod (Ns' i), ∀ m : ℤ, m ≠ 0 → |m| ≤ 16 →
          2 * (hh.η * hh.ρ) < ‖γ (m • a) - 1‖) :
    DblEtaFit283 := by
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  obtain ⟨γ, hγ, a, hsp⟩ := hspacing_all hh hΓeq hρeq
  exact hfit285_pointwise hA2ne hdens hd0 hh hΓeq hρeq hηpos hηρ2
    hρpos hexp0 hexp (eta_of_spacing285 hA2ne hh hγ hsp)

/-- Sub372/Sub384 **local** route, for audit (not the field form):
under transport `hh.k ≤ 22k_in`, minimal `hh.n = 257`, dilate
`aB ≤ 2` (natural), window `hW`, local nonemptiness `hFloc`,
the local exponent bound, `^4` budget at `⌈2dk'+1⌉₊+aB`, and
local η-fit `2^{-Dpar} ≤ |X|/|L_loc|` (Sub389
`hfit283_local_of_transport284` via Sub384
`hfit279_discharge283`). The window/`hFloc` inputs are exactly
Sub372's `hWcard`/`hFloc`; neither follows from the field
hypotheses (window density/F_loc nonemptiness is not entailed
by the trigger, which is consistent with `F∩W = ∅`). -/
theorem hfit285_local_of_transport {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A2 X Y : Finset G} {d0 : ℝ} {k_in aB : ℕ}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hA2 : A2.Nonempty) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ))
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hkbound : (hh.k : ℝ) ≤ 22 * (k_in : ℝ))
    (hn257 : hh.n = 257) (haB : aB ≤ 2)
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
  Erdos787Analytic.Sub389Hfit283.hfit283_local_of_transport284
    hh hA2 hd0 hdens hkin hkbound (le_of_eq hn257) haB hW hFloc

/-! ## §5. Pointwise strong-Pof at one `(Δ, ρ')` (general hlog coefficient `C0`) -/

/-- **Pointwise strong-Pof** (Sub355 `pof_clause276` proof at a
single `(Δ,ρ')` with general coefficient `C0` and constants
`(C0+1)K63 ≤ C10`, `C0+1 ≤ Cd2`): a proper progression `P` of
rank `#(Γ∪Δ)+1` inside `Bohr(Γ∪Δ,ρ')` and a translate of
`Bohr(Γ,ρ)`, with the record sbound size. -/
theorem pof285_pointwise {K63 : ℕ} {C10 Cd2 Cr C0 d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hd0 : 0 ≤ d0) (hC0 : 0 ≤ C0)
    (hC10 : (C0 + 1) * (K63 : ℝ) ≤ C10) (hCd2 : C0 + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    {Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ' : ℝ}
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ)
    (hlog1 : Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
      ≤ C0 * (d0 + 2) ^ 2)
    (hrank1 : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
      ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
            + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  classical
  have hρ'le1 : ρ' ≤ 1 := le_trans hρ'le hρle1
  obtain ⟨P, R, hprog, hPsub, hReq, hsize⟩ :=
    Erdos787Analytic.Sub323H77Weak.exists_properProg_product4π270
      (Γ' := Γ ∪ Δ) (ρ0 := ρ') hprime hinj hρ'pos.le hρ'le1
  have hRpos : 0 < R := by
    rw [hReq]
    omega
  have hRcast : (R : ℝ) = ((Γ ∪ Δ).card : ℝ) + 1 := by
    rw [hReq]
    push_cast
    ring
  have hrankP : (R : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    rw [hRcast]
    exact hrank1
  have hRle : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    linarith [hrankP, hΓle]
  have hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ C0 * (d0 + 2) ^ 2 := by
    have h := hlog1
    have e : (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) = (R : ℝ) := by
      rw [hReq]
    rwa [e] at h
  have hprodpos : (0 : ℝ) < ((∏ i, Ns' i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (Ns' i)))
  have hPne : P.Nonempty := by
    have hpos : (0 : ℝ)
        < (ρ' / (4 * Real.pi * (R : ℝ))) ^ R
          * (2 * ((∏ i, Ns' i : ℕ) : ℝ)) :=
      mul_pos (pow_pos (div_pos hρ'pos (by positivity)) _)
        (mul_pos (by norm_num) hprodpos)
    have hPpos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le hpos hsize
    exact Finset.card_pos.mp (by exact_mod_cast hPpos)
  have hPsubΓ : P ⊆ bohrSet Γ ρ := by
    intro x hx
    have hxB' : x ∈ bohrSet (Γ ∪ Δ) ρ' := hPsub hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [h, hρ'le]
  have hGcard : Fintype.card (∀ i, ZMod (Ns' i)) = ∏ i, Ns' i := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact ZMod.card (Ns' i)
  have hsbound := Erdos787Analytic.Sub355DblEta2.sbound_le_of_exponent_domination276
    (C0 := C0)
    (N := ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) (R := R) (ρ' := ρ')
    hρ'pos hRpos (Nat.cast_nonneg _) hd0 hC0 hC10 hCd2 hCr hRle hlog
  have hbase : (0 : ℝ) ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R :=
    pow_nonneg (div_nonneg hρ'pos.le (by positivity)) _
  have hGle : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
      ≤ 2 * ((∏ i, Ns' i : ℕ) : ℝ) := by
    have e : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
        = ((∏ i, Ns' i : ℕ) : ℝ) := by exact_mod_cast hGcard
    rw [e]
    linarith [hprodpos.le]
  have hsizebound : ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
        * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (P.card : ℝ) :=
    le_trans (le_trans hsbound
      (mul_le_mul_of_nonneg_left hGle hbase)) hsize
  refine ⟨P, R, 0, hprog, hPne, hPsub, ?_, hrankP, hsizebound⟩
  intro x hx
  exact Finset.mem_image.mpr ⟨x, hPsubΓ hx, by simp⟩

/-! ## §6. `hpof283` at the h85-produced pair (all `d0`, enlarged constants) -/

/-- **Pointwise `hpof` at one produced `Δ`** (all `d0 ≥ 0`):
given the `^4` budget, `#Γ ≤ Rmax272 K63_278 (d0+2)`,
`logb₂(1/ρ) ≤ Cρ·X²`, the uniform `^4` floor at this `Δ,ρ'`, and
the `^4` h85 rank clause at this `Δ`, the strong-Pof progression
at enlarged constants
`C10' = (Chlog285 Cρ (Lb272+4) (Lb272)+1)·K63_278`,
`Cd2' = Chlog285 … + 1`, `Cr' = 0`. Log coefficients for `#Γ`
(`Lb272`) and `RΔ` (`Lb272+4`) are discharged at all `d0` (§3);
rank `+1` form from Sub384 `rank_h85_pow4283`. -/
theorem hpof285_at_produced_pair {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {d0 Cρ : ℝ} {Dpar : ℕ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hd0 : 0 ≤ d0) (hCρ : 0 ≤ Cρ)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hρlogC : Real.logb 2 (1 / ρ) ≤ Cρ * (d0 + 2) ^ 2)
    {Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ' : ℝ}
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ)
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
      / (8000000 * (Γ.card : ℝ) ^ 2
        * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ')
    (hrank85 : ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
      + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
      ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          * (2 : ℝ) ^ (-(((Chlog285 Cρ (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
                * (K63_278 : ℝ)) * (d0 + 2) ^ 10
            + (Chlog285 Cρ (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
              * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + (0 : ℝ) * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  have hΓposR : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  have hrank1 : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
    Erdos787Analytic.Sub384Hfit.rank_h85_pow4283
      K63_278_ge525 hd0 hpow4 hrank85
  have hrlog := logb_card285_all hd0 hΓposR hΓbound
  have hRlog := logb_rank285_all hd0 hΓbound hrank1
  have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hlog := hlog285_all hd0 hpow4 hρlogC hRlog hrlog
    hρpos hρ'pos hΓposR hRpos hfloor
  have hLbnn := Lb272_nonneg K63_278
  have hC0nn : 0 ≤ Chlog285 Cρ (Lb272 K63_278 + 4) (Lb272 K63_278) := by
    unfold Chlog285
    linarith [hCρ, hLbnn]
  exact pof285_pointwise hprime hinj hρpos hρle1 hΓle hd0 hC0nn
    le_rfl le_rfl (by norm_num) hρ'pos hρ'le hlog hrank1

set_option maxHeartbeats 1600000 in
/-- **`hpof285_at_m1a_produced`** — strong-Pof at the pair
produced by Sub385 `m1a_closed277_repaired` (the repaired `^4`
h85 package: uniform floor + `4·D263` rank at the produced
`(Δ,ρ')`, via Sub344 `dexp_bound274`/`budget_fit274` inside
`h85_package277_repaired`), composed with §4's fit at a preserved
witness. Remaining inputs exactly: Eta at `hh`, `#Γ ≤ Rmax272`,
`logb₂(1/ρ) ≤ Cρ·X²`, and the weak ∀`Δ` nonempty-progression
supply `hPofWeak` (consumed by `m1a_closed277_repaired` itself).
No `d0` threshold; constants enlarged as in
`hpof285_at_produced_pair`. -/
theorem hpof285_at_m1a_produced {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 Cρ : ℝ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hreg : IsRegularBohr Γ ρ) (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hA2 : A2.Nonempty)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
    (hd0 : 0 ≤ d0) (hCρ : 0 ≤ Cρ)
    {X Y : Finset (∀ i, ZMod (Ns' i))}
    (hh : Stage2Preserved279 A2 (1 / 4) X Y)
    (hΓeq : hh.Γ = Γ) (hρeq : hh.ρ = ρ) (hηpos : 0 < hh.η)
    (hηρ2 : hh.η * ρ ≤ 2)
    (hexp0 : 0 ≤ 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ)))
    (hexp : 2 * hh.d * (hh.k' : ℝ) + 1
      + (hh.Γ.card : ℝ) * Real.logb 2 (10 / (hh.η * ρ))
      ≤ 522 * (d0 + 2) ^ 2)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hρlogC : Real.logb 2 (1 / ρ) ≤ Cρ * (d0 + 2) ^ 2)
    (hPofWeak : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ∃ P : Finset (∀ i, ZMod (Ns' i)), P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ') :
    ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
      (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ ∪ Δ) ρ'
      ∧ IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
      ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          * (2 : ℝ) ^ (-(((Chlog285 Cρ (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
                * (K63_278 : ℝ)) * (d0 + 2) ^ 10
            + (Chlog285 Cρ (Lb272 K63_278 + 4) (Lb272 K63_278) + 1)
              * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + (0 : ℝ) * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  classical
  obtain ⟨Dpar, K, hpow4, hK1, hKle, hdbl, _hEta2, hηfit⟩ :=
    hfit285_pointwise hA2 hdens hd0 hh hΓeq hρeq hηpos hηρ2
      hρpos hexp0 hexp hEta
  have htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 :=
    Erdos787Analytic.Sub355DblEta2.trigger_of_stage2Pair276 hh.hpair
  have hXne : X.Nonempty := hh.hpair.2.2.1
  have hYne : Y.Nonempty := hh.hpair.2.2.2.1
  have hdposR : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  obtain ⟨Δ, ρ', ν, T, X', Pw, Pw', z, t, _hTsub, _hXeq, _hzT,
    hρ'pos, hρ'le, hreg', hrank85, _hfloorν, hfloorU, _hinv,
    _hrankK63, _hν0, _hν1, _hνlow, _hPeq, _hpne, _ht⟩ :=
    Erdos787Analytic.Sub385Capstone10.m1a_closed277_repaired
      (Γ₀ := Γ) (ρ := ρ) (X := X) (Y := Y) (A2 := A2) (Dpar := Dpar)
      (d0 := d0) (K63n := K63_278)
      hρpos (le_trans hρle1 (by norm_num)) hreg hdposR hXne hYne hA2
      hEta hηfit hK1 hKle hdbl hd0 hpow4 K63_278_ge525 htrig hPofWeak
  obtain ⟨P, r'', θ', hprog, hPne, hPsub, hPsubIm, hrankP, hsizeP⟩ :=
    hpof285_at_produced_pair hprime hinj hρpos hρle1 hΓ1 hΓle hd0 hCρ
      hpow4 hΓbound hρlogC hρ'pos hρ'le hfloorU hrank85
  exact ⟨Δ, ρ', P, r'', θ', hρ'pos, hρ'le, hreg', hprog, hPne, hPsub,
    hPsubIm, hrankP, hsizeP⟩

/-! ## §7. `hpof283_discharge285`: verbatim field form at `d0 ≥ 19` -/

/-- **`hpof283_discharge285`** — the Sub385 field `DblEtaPof283`
verbatim, modulo exactly: `19 ≤ d0` (improving Sub389's
`30 ≤ d0` via `hlog268_285`), the unit log inputs
`logb₂(1/ρ) ≤ X²`, `logb₂#Γ ≤ X²`, ∀`Δ,ρ'` `logb₂(2π(#(Γ∪Δ)+1)) ≤ X²`,
and the ∀`Δ,ρ'` uniform floor and h85 rank clauses. The ∀`Δ`
floor/rank clauses are *not* supplied by any h85 package (which
produces one `(Δ,ρ')`); §6 discharges them at the produced pair.
At the field constants `C10_278 = 269·K63_278`, `Cd2_278 = 269`
the `268` coefficient is essential; the all-`d0` form (§6)
enlarges the constants instead. -/
theorem hpof283_discharge285
    (hrem_all : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ}
      {X Y : Finset (∀ i, ZMod (Ns' i))}
      (hh : Stage2Preserved279 A2 (1 / 4) X Y),
      hh.Γ = Γ → hh.ρ = ρ → 0 ≤ d0 → ∀ (Dpar : ℕ),
      19 ≤ d0 ∧ Real.logb 2 (1 / ρ) ≤ (d0 + 2) ^ 2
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
  classical
  intro r' Ns' instNs' Γ ρ A2 d0 hprime hinj hreg hρpos hρle1 hΓ1 hΓle
    hA2ne hdens hd0 X Y hh hΓeq hρeq hηpos hηρ2 hexp0 hexp Dpar K hfit
  haveI : ∀ i, NeZero (Ns' i) := instNs'
  obtain ⟨hd019, hρlog, hrΓlog, hRlog, hfloor, hrank85⟩ :=
    hrem_all hh hΓeq hρeq hd0 Dpar
  have hΓposR : (0 : ℝ) < (Γ.card : ℝ) := by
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
  intro Δ ρ' hρ'pos hρ'le hreg'
  have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hlog1 : Real.logb 2
        (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
      ≤ 268 * (d0 + 2) ^ 2 :=
    hlog268_285 hd019 hfit.1 hρlog (hRlog Δ ρ' hρ'pos hρ'le hreg')
      hrΓlog hρpos hρ'pos hΓposR hRpos (hfloor Δ ρ' hρ'pos hρ'le hreg')
  have hrank1 : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
    Erdos787Analytic.Sub384Hfit.rank_h85_pow4283
      K63_278_ge525 hd0 hfit.1 (hrank85 Δ ρ' hρ'pos hρ'le hreg')
  exact pof285_pointwise hprime hinj hρpos hρle1 hΓle hd0
    (by norm_num) hC10 hCd2 hCr hρ'pos hρ'le hlog1 hrank1

end Erdos787Analytic.Sub393Hfit283

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub385Capstone10.DblEtaFit283
#check @Erdos787Analytic.Sub385Capstone10.DblEtaPof283
#check @Erdos787Analytic.Sub385Capstone10.m1a_closed277_repaired
#check @Erdos787Analytic.Sub389Hfit283.hfit283_discharge284
#check @Erdos787Analytic.Sub389Hfit283.hpof283_discharge284
#check @Erdos787Analytic.Sub384Hfit.hfit279_discharge283
#check @Erdos787Analytic.Sub384Hfit.hpof279_discharge283
#check @Erdos787Analytic.Sub384Hfit.rank_h85_pow4283
#check @Erdos787Analytic.Sub372RankCap.Dpar279_pow4_le279
#check @Erdos787Analytic.Sub372RankCap.eta_loc_ge279
#check @Erdos787Analytic.Sub356HlogInv.hlog277_discharge
#check @Erdos787Analytic.Sub355DblEta2.bohr_card_le_div275

#print axioms Erdos787Analytic.Sub393Hfit283.hh_n_eq_257_of_le285
#print axioms Erdos787Analytic.Sub393Hfit283.aB_real_gt_two285
#print axioms Erdos787Analytic.Sub393Hfit283.transport_of_actual285
#print axioms Erdos787Analytic.Sub393Hfit283.hDlog285_all
#print axioms Erdos787Analytic.Sub393Hfit283.hlog285_all
#print axioms Erdos787Analytic.Sub393Hfit283.hlog268_285
#print axioms Erdos787Analytic.Sub393Hfit283.logb_rank285_all
#print axioms Erdos787Analytic.Sub393Hfit283.rhoLog285_of_sandwich
#print axioms Erdos787Analytic.Sub393Hfit283.hfit285_pointwise
#print axioms Erdos787Analytic.Sub393Hfit283.hfit283_discharge285
#print axioms Erdos787Analytic.Sub393Hfit283.hfit283_discharge285_of_spacing
#print axioms Erdos787Analytic.Sub393Hfit283.pof285_pointwise
#print axioms Erdos787Analytic.Sub393Hfit283.hpof285_at_produced_pair
#print axioms Erdos787Analytic.Sub393Hfit283.hpof285_at_m1a_produced
#print axioms Erdos787Analytic.Sub393Hfit283.hpof283_discharge285
