import Erdos787Analytic.Sub379Capstone9
import Erdos787Analytic.Sub363DblEta3
import Erdos787Analytic.Sub344EtaFit
import Erdos787Analytic.Sub356HlogInv
import Erdos787Analytic.Sub371Stage2Preserved
import Erdos787Analytic.Sub372RankCap
import Erdos787Analytic.Sub355DblEta2

/-!
# Sub283: discharge of `hfit278`/`hpof278` (local replacement)

Scratch only: `C:\Temp\opencode\sub283_hfit.lean` (+ report
`C:\Temp\opencode\sub283_hfit.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub283_hfit.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub384Hfit`.

Verbatim fields read:
* Sub363 `hDblEta277_discharge278` inputs (Sub363DblEta3.lean:529-549):
  `hfit278` exponent `2dk'+1+2·(#Γ·logb₂(10/(ηρ))) ≤ 522(d0+2)²` and
  `hpof278` (`268·(d0+2)²` hlog + `#(Γ∪Δ)+1 ≤ #Γ+K63·(d0+2)⁸`, for all
  `Δ,ρ'`).
* Sub379 `KmInputs279.hBudget279` (Sub379Capstone9.lean:912-923):
  single-copy log term `2·hh.d·hh.k'+1+#Γ·logb₂(10/(ηρ)) ≤ 522(d0+2)²`
  at preserved witnesses.

Verdicts (see report):
* (1) Global-log form is NOT discharged: the `#Γ·logb₂(10/(ηρ))` term
  does not follow from the Sub344 T3 `d,k'` inputs (countermodel
  `global_hfit_not_from_dk283`), and the available controls
  (`#Γ ≤ Rbound270 ≈ K63(d0+2)⁹`, `ηρ ≥ 2^{-(d0+2)³}`-type invariant)
  give only `Θ((d0+2)¹²)`. Replacement `hfit279_discharge283`: the
  LOCAL exponent `2hh.d·hh.k'+1 ≤ 522(d0+2)²` (no log term), the
  Sub372 `Dpar279` `^4` budget, and the Sub372 local η-fit
  `2^{-s} ≤ |X|/|L_loc|` at `s = ⌈2dk'+1⌉₊+aB`, `aB ≤ 2`.
* (2) `hpof279_discharge283`: Sub363/Sub355 `pof_clause276`
  consumption form. The `268·(d0+2)²` hlog is discharged at a floor
  site by `hlog268_total283` from the `^4` budget, `d0 ≥ 30`, and the
  explicit remaining inputs `logb₂(1/ρ) ≤ (d0+2)²`,
  `logb₂(2πR) ≤ (d0+2)²`, `logb₂(#Γ) ≤ (d0+2)²`; the `hDlog` piece is
  discharged in-tree (Sub363 `hDlog278`, `d0 ≥ 30`) and Den via
  Sub356 `logb2_Den277` (`≤ 23+2logb₂r+logb₂(1+D) ≤ 3(d0+2)²+23`,
  still fits `268` at `(d0+2)² ≥ 1024`). Δ-rank is discharged from
  the h85 rank clause + Sub344 `rank_allowance274`
  (`rank_h85_pow4283`). The ρ-floor input `logb₂(1/ρ) ≤ (d0+2)²` is
  NOT discharged at the Sub379 assembly site: `step277` takes
  `Γ,ρ` fresh from Ex73 (`0 < ρ ≤ 1` only; slice interval can have
  lower endpoint `0`), and the Sub379 initial config
  `⟨1, fun _ => M+1, initA0265 T⟩` carries no `ρ₀` (the
  `rho0160 = 1/(42(#Γ₀+1))` of Sub160 is a `ZMod p` aligned-iteration
  object, not the Sub379 init). Sub356's invariant gives only
  `Θ((d0+2)³)` for `logb₂(1/ρⱼ)`, hence the repaired `^11` sbound,
  not the `268·(d0+2)²`/`^10` field form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub355DblEta2
open Erdos787Analytic.Sub356HlogInv
open Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub335Exponent

namespace Erdos787Analytic.Sub384Hfit

/-! ## §0. Global-log form does not follow from the `d,k'` inputs -/

set_option maxRecDepth 10000 in
/-- **Countermodel**: `d0=0, d=0, k'=0` satisfy every Sub344 T3 input
(`0≤d≤d0+1`, `k' ≤ 132(d0+2)`) and `0<t≤2`, yet the global exponent
`2dk'+1+2·(#Γ·logb₂(10/t))` exceeds `522(d0+2)²`: the log term is
uncontrolled by `d,k'` bounds alone. Witness `#Γ=100`,
`10/t = 2^1000`: LHS `= 1+2·(100·1000) = 200001 > 2088`. -/
theorem global_hfit_not_from_dk283 :
    ∃ d0 d : ℝ, ∃ k' : ℕ, ∃ Γc t : ℝ,
      0 ≤ d0 ∧ 0 ≤ d ∧ d ≤ d0 + 1 ∧ (k' : ℝ) ≤ 132 * (d0 + 2)
      ∧ 0 < t ∧ t ≤ 2
      ∧ ¬ (2 * d * (k' : ℝ) + 1 + 2 * (Γc * Real.logb 2 (10 / t))
          ≤ 522 * (d0 + 2) ^ 2) := by
  refine ⟨0, 0, 0, 100, 10 / (2 : ℝ) ^ 1000, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact div_pos (by norm_num) (by positivity)
  · have h : (10 : ℝ) / (2 : ℝ) ^ 1000 ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 1000)]
      have h3 : (1024 : ℝ) ≤ (2 : ℝ) ^ 1000 := by
        have h4 : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        rw [h4]
        exact pow_le_pow_right₀ (by norm_num) (show (10 : ℕ) ≤ 1000 by norm_num)
      exact le_trans (by norm_num : (10 : ℝ) ≤ 1024)
        (le_trans h3 (le_mul_of_one_le_left (by positivity) (by norm_num)))
    exact h
  · have hlog : Real.logb 2 (10 / (10 / (2 : ℝ) ^ 1000)) = 1000 := by
      have heq : (10 : ℝ) / (10 / (2 : ℝ) ^ 1000) = (2 : ℝ) ^ 1000 := by
        field_simp
      rw [heq, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
      norm_num
    rw [hlog]
    norm_num

/-! ## §1. Preserved density exponent bounds (Sub344 T1 at `hh`) -/

/-- **Density-exponent bounds at a preserved witness**: from
`2^{-(d0+1)} ≤ |A2|/|G|` (the `step277` consumption hypothesis,
Sub379:4057-4061) and `hh.d = logb₂(|G|/|A2|)` (`hh.hd_logb`),
`0 ≤ hh.d ≤ d0+1`. (Sub344 `d_le_of_density274` T1 form.) -/
theorem d_bounds283 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A2 X Y : Finset G} {ε0 d0 : ℝ} (hA2 : A2.Nonempty)
    (hh : Erdos787Analytic.Sub371Stage2Preserved.Stage2Preserved279
      A2 ε0 X Y) (_hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ)) :
    0 ≤ hh.d ∧ hh.d ≤ d0 + 1 := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < (A2.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA2
  have hcardle : (A2.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ A2
  have hdivpos : (0 : ℝ) < (Fintype.card G : ℝ) / (A2.card : ℝ) :=
    div_pos hGpos hApos
  have hdnn : 0 ≤ hh.d := by
    rw [hh.hd_logb]
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div hApos).mpr hcardle
  have hdle : hh.d ≤ d0 + 1 := by
    rw [hh.hd_logb, Real.logb_le_iff_le_rpow (by norm_num) hdivpos]
    have h1 : (2 : ℝ) ^ (-(d0 + 1)) * (Fintype.card G : ℝ) ≤ (A2.card : ℝ) :=
      (le_div_iff₀ hGpos).mp hdens
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d0 + 1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hBA : (2 : ℝ) ^ (d0 + 1) * (2 : ℝ) ^ (-(d0 + 1)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
        Real.rpow_zero]
    have h3 : (Fintype.card G : ℝ)
        ≤ (2 : ℝ) ^ (d0 + 1) * (A2.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 h2pos.le
      have heq : (2 : ℝ) ^ (d0 + 1)
          * ((2 : ℝ) ^ (-(d0 + 1)) * (Fintype.card G : ℝ))
          = (Fintype.card G : ℝ) := by
        rw [← mul_assoc, hBA, one_mul]
      linarith [hmul, heq.le]
    exact (div_le_iff₀ hApos).mpr h3
  exact ⟨hdnn, hdle⟩

/-! ## §2. `hfit279_discharge283`: local exponent bound -/

/-- **`hfit279_discharge283`** — the local replacement for
Sub363 `hfit278` / Sub379 `hBudget279`: at a preserved witness `hh`
(`Stage2Preserved279 A2 (1/4) X Y`), under the repaired assembly
choices retained as hypotheses
`k_in = 4(⌈d0+1⌉₊+1)`, transport `(hh.k:ℝ) ≤ 22·k_in` (Sub295:522,
discarded at Sub342/Sub379 step sites), minimal trigger choice
`hh.n ≤ 257` (forced `n ≥ 257` by Sub344 T2; `257` works),
dilate growth `aB ≤ 2` with window bound `hW` (Sub372 `hWcard`),
and local sublevel nonemptiness `hFloc` (Sub372), one gets:

1. **local exponent bound** `2·hh.d·hh.k'+1 ≤ 522·(d0+2)²` — no
   `#Γ·logb₂(10/(ηρ))` term (the global term is dropped, not
   bounded: see `global_hfit_not_from_dk283`);
2. **Sub372 `^4` budget** at `Dpar279 = ⌈2dk'+1⌉₊+aB`
   (`Dpar279_pow4_le279`);
3. **local η-fit** `2^{-Dpar279} ≤ |X|/|L_loc|`
   (`eta_loc_ge279` via `card_le_pow_mul_of_stage2_279`).

Arithmetic: `hh.k' = max hh.k hh.n ≤ max (22·k_in) 257 ≤ 132·(d0+2)`
(`k_in ≤ 6(d0+2)`, `d0+2 ≥ 2`), `hh.d ≤ d0+1` (`d_bounds283`), so
`2dk'+1 ≤ 264(d0+1)(d0+2)+1 ≤ 522(d0+2)²` (slack `258(d0+2)² ≥ 1`). -/
theorem hfit279_discharge283 {G : Type*} [AddCommGroup G] [Fintype G]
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
            (locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ)))).card : ℝ) := by
  classical
  obtain ⟨hdnn, hdle⟩ := d_bounds283 hA2 hh hd0 hdens
  set X2 : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X2 := by rw [hXdef]; linarith
  have hX2sq : (4 : ℝ) ≤ X2 ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have hceilX : ((Nat.ceil (d0 + 1) : ℕ) : ℝ) ≤ X2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ d0 + 1 by linarith)
    linarith [h]
  have hkincast : (k_in : ℝ) = 4 * (((Nat.ceil (d0 + 1) : ℕ) : ℝ) + 1) := by
    simp only [hkin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hkinR : (k_in : ℝ) ≤ 6 * X2 := by linarith [hkincast, hceilX, hX]
  have hkR : (hh.k : ℝ) ≤ 132 * X2 := by linarith [hkbound, hkinR]
  have hnR : (hh.n : ℝ) ≤ 132 * X2 := by
    have h1 : (hh.n : ℝ) ≤ 257 := by exact_mod_cast hnle
    linarith [h1, hX]
  have hk'R : (hh.k' : ℝ) ≤ 132 * X2 := by
    rw [hh.hk'_eq]
    push_cast
    exact max_le_iff.mpr ⟨hkR, hnR⟩
  have hexp : 2 * hh.d * (hh.k' : ℝ) + 1 ≤ 522 * (d0 + 2) ^ 2 := by
    have h2d : 2 * hh.d ≤ 2 * (d0 + 1) := by linarith [hdle]
    have hmul := mul_le_mul h2d hk'R (Nat.cast_nonneg hh.k')
      (by linarith [hdnn] : (0 : ℝ) ≤ 2 * (d0 + 1))
    have hprod : (2 * (d0 + 1)) * (132 * X2) ≤ 522 * X2 ^ 2 := by
      have hle : (d0 + 1) * X2 ≤ X2 ^ 2 := by
        have h1 : d0 + 1 ≤ X2 := by rw [hXdef]; linarith
        have h2 : (d0 + 1) * X2 ≤ X2 * X2 :=
          mul_le_mul_of_nonneg_right h1 (by linarith [hX])
        have h3 : X2 * X2 = X2 ^ 2 := by ring
        linarith [h2, h3.le]
      nlinarith [hle, hX2sq]
    have heq : (d0 + 2) ^ 2 = X2 ^ 2 := by rw [hXdef]
    have h1nn : (0 : ℝ) ≤ 2 * hh.d := by linarith [hdnn]
    calc 2 * hh.d * (hh.k' : ℝ) + 1
        ≤ (2 * (d0 + 1)) * (132 * X2) + 1 := by linarith [hmul, h1nn]
      _ ≤ 522 * X2 ^ 2 := by linarith [hprod, hX2sq]
      _ = 522 * (d0 + 2) ^ 2 := by rw [heq]
  have hk3le : hh.k' ≤ max hh.k 257 := by
    rw [hh.hk'_eq]
    exact max_le_max le_rfl hnle
  have hpow4 : (((Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    Dpar279_pow4_le279 hd0 hdnn hdle hkin hkbound hk3le haB
  obtain ⟨hXC, _hYBδ, hX, _hY, _htrig, _hratioY, hratioX⟩ := hh.hpair
  have hCne : hh.C.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, hXC hx⟩
  have hCpos : (0 : ℝ) < (hh.C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hCne
  have hW2 : ((locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))).card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + aB)
        * (X.card : ℝ) :=
    card_le_pow_mul_of_stage2_279 hW hratioX hCpos
  have hηloc := eta_loc_ge279 hX hFloc hW2
  exact ⟨hexp, hpow4, hηloc⟩

/-! ## §3. `hDlog` / `hrlog` / Den log pieces -/

/-- **`hDlog` discharged** (wrapper of Sub363 `hDlog278`): for
`d0 ≥ 30` and the `^4` budget, `logb₂(1+D263) ≤ (d0+2)²` with the
repaired `D263 = 2·Css271·(Dpar+2)^4 + 4·log2`. (The `^6` form of
Sub330 `D263` is superseded by the Sub344 `^4` repair; Sub363 proves
`≤ 88+8·logb₂(d0+2) ≤ 88+16(d0+2) ≤ (d0+2)²` at `d0+2 ≥ 32`.) -/
theorem hDlog283 {Dpar : ℕ} {d0 : ℝ} (hd0 : 30 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4
      + 4 * Real.log 2)) ≤ (d0 + 2) ^ 2 :=
  Erdos787Analytic.Sub363DblEta3.hDlog278 hd0 hpow4

/-- **`hrlog` supply** (wrapper of Sub363 `logb_r_le278` / Sub356
`logb_le_Xsq_of_Rbound270_277`): `r ≤ Rbound270 K63 (d0+2)` and
`Lb272 K63 ≤ d0+2` give `logb₂ r ≤ (d0+2)²`. Threshold note:
`Lb272 K63 = (Acoef272 K63+9)/log2` is enormous at `K63_278`, so
this input is a genuine `d0` threshold in-tree (see report). -/
theorem hrlog283 {r d0 : ℝ} {K63 : ℕ} (hd0 : 0 ≤ d0) (hrpos : 0 < r)
    (hrbound : r
      ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hLb : Lb272 K63 ≤ d0 + 2) :
    Real.logb 2 r ≤ (d0 + 2) ^ 2 :=
  Erdos787Analytic.Sub363DblEta3.logb_r_le278 hd0 hrpos hrbound hLb

/-- **Denominator log audit** (Sub356 `logb2_Den277`): for
`Den = 8·10⁶·r²·(1+D)`, `logb₂ Den ≤ 23 + 2·logb₂r + logb₂(1+D)`. -/
theorem denlog283 {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    Real.logb 2 (8000000 * r ^ 2 * (1 + D))
      ≤ 23 + 2 * Real.logb 2 r + Real.logb 2 (1 + D) :=
  logb2_Den277 hr hD

/-! ## §4. `hlog268_total283`: the `268·(d0+2)²` hlog at a floor site -/

/-- **`hlog268_total283`** — `logb₂(2πR/ρ') ≤ 268·(d0+2)²` at the
Sub330 uniform floor `ρ·ν₀/Den ≤ ρ'` with the concrete
`Den = 8·10⁶·(#Γ)²·(1+D263)`, `D263` at the repaired `^4` budget.
Proof: Sub355 `hlog_of_floor_explicit276` split
`≤ logb₂(2πR)+logb₂Den+logb₂(1/ρ)+(Dpar/2+9)`, with
`logb₂Den ≤ 23+2·logb₂r+logb₂(1+D263) ≤ 3(d0+2)²+23`
(Sub356 `logb2_Den277` + `hDlog283` + `hrlog` input) and
`Dpar/2 ≤ 262.5·(d0+2)²` (Sub355 `Dpar_le_of_pow4_le276`):
total `≤ 267.5·(d0+2)²+32 ≤ 268·(d0+2)²` at `d0 ≥ 30`
(`(d0+2)² ≥ 1024`). Remaining explicit inputs: `logb₂(1/ρ) ≤ X²`
(ρ floor — NOT supplied at the Sub379 Ex73 site, see header),
`logb₂(2πR) ≤ X²`, `logb₂(#Γ) ≤ X²` (`hrlog283` modulo its
`Lb272` threshold). -/
theorem hlog268_total283 {ρ ρ' rΓ Rr d0 : ℝ} {Dpar : ℕ}
    (hd0 : 30 ≤ d0)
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
  set D263 : ℝ := 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2
    with hDdef
  have hDnn : (0 : ℝ) ≤ D263 := by
    rw [hDdef]
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) Css271_nonneg271) (by positivity)
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hDenpos : (0 : ℝ) < 8000000 * rΓ ^ 2 * (1 + D263) := by
    have h1 : (0 : ℝ) < (1 : ℝ) + D263 := by linarith [hDnn]
    positivity
  have hexplicit := hlog_of_floor_explicit276 hρ hρ' hDenpos hRr hfloor
  have hDlog := hDlog283 hd0 hpow4
  have hDen := denlog283 hrΓ hDnn
  have hDparle := Dpar_le_of_pow4_le276 (by linarith : (0 : ℝ) ≤ d0) hpow4
  have hX2ge : (1024 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 : (32 : ℝ) ≤ d0 + 2 := by linarith
    have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 32 by norm_num) h1 2
    norm_num at h2
    exact h2
  have hDlog' : Real.logb 2 (1 + D263) ≤ (d0 + 2) ^ 2 := hDlog
  linarith [hexplicit, hRlog, hρlog, hDen, hrlog, hDlog', hDparle, hX2ge]

/-! ## §5. Δ-rank from the h85 package (`rank_h85_pow4283`) -/

/-- **Δ-rank `+1` form** (pure arithmetic): h85 rank clause
`#(Γ∪Δ) ≤ #Γ+4·D263` (`M1aPackage271`, Sub330:522-523) plus the
allowance `4·D263+1 ≤ K63·(d0+2)⁸` gives the `hpof278` rank form
`#(Γ∪Δ)+1 ≤ #Γ+K63·(d0+2)⁸`. -/
theorem rank_h85_283 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ Δ : Finset (AddChar G ℂ)} {D263 d0 : ℝ} {K63n : ℕ}
    (hrank85 : ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + 4 * D263)
    (hallow : 4 * D263 + 1 ≤ (K63n : ℝ) * (d0 + 2) ^ 8) :
    ((Γ ∪ Δ).card : ℝ) + 1 ≤ (Γ.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 := by
  linarith [hrank85, hallow]

/-- **Δ-rank at the `^4` budget**: the h85 rank clause at
`D263 = 2·Css271·(Dpar+2)^4+4·log2` plus Sub344 `rank_allowance274`
(`8·525⁴·Css271+16 ≤ K63`, `^4` budget) gives the `hpof278` rank
form. -/
theorem rank_h85_pow4283 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ Δ : Finset (AddChar G ℂ)} {Dpar : ℕ} {d0 : ℝ}
    {K63n : ℕ}
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hrank85 : ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
      + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ((Γ ∪ Δ).card : ℝ) + 1 ≤ (Γ.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 :=
  rank_h85_283 hrank85
    (rank_allowance274 Css271_nonneg271 (by positivity) hK63ge hd0 hpow4)

/-! ## §6. `hpof279_discharge283`: StrongPof in consumption form -/

/-- **`hpof279_discharge283`** — StrongPof (the `hDblEta278`-field
`∀Δ` progression clause) in Sub363 `hpof278` consumption form
(Sub355 `pof_clause276`), with the `268·(d0+2)²` hlog *discharged*
by `hlog268_total283` from the floor + `^4` budget + `d0 ≥ 30`
and the Δ-rank discharged by `rank_h85_pow4283` from the h85 rank
clause + Sub344 allowance. Remaining explicit inputs (exactly the
`hpof278` content not supplied in-tree): the ρ-floor
`logb₂(1/ρ) ≤ (d0+2)²`, the `logb₂(2πR_Δ) ≤ (d0+2)²` bound for all
`Δ`, `logb₂(#Γ) ≤ (d0+2)²` (via `hrlog283` modulo the `Lb272`
threshold), the uniform floor for all `Δ,ρ'`, and the h85 rank
clause for all `Δ,ρ'`. Constants: `269·K63 ≤ C10`, `269 ≤ Cd2`
(the `268+1` of `pof_clause276`; at the Sub379 record constants
`C10_278 = 269·K63_278`, `Cd2_278 = 269`, `Cr_278 = 0`). -/
theorem hpof279_discharge283 {K63 : ℕ} {C10 Cd2 Cr d0 ρ : ℝ}
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {Dpar : ℕ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ)) (hΓpos : 0 < (Γ.card : ℝ))
    (hd030 : 30 ≤ d0)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63 : ℝ))
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hC10 : ((268 : ℝ) + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : (268 : ℝ) + 1 ≤ Cd2) (hCr : 0 ≤ Cr)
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
        IsProperProg262 P r'' ∧ P.Nonempty
        ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
        ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
        ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
        ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
            * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
              + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
              + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
          ≤ (P.card : ℝ) := by
  have hd0 : (0 : ℝ) ≤ d0 := by linarith
  have hlogΔ : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      Real.logb 2 (2 * Real.pi * (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) / ρ')
        ≤ 268 * (d0 + 2) ^ 2 := by
    intro Δ ρ' hρ'pos hρ'le hreg'
    have hRpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
    exact hlog268_total283 hd030 hpow4 hρlog (hRlog Δ ρ' hρ'pos hρ'le hreg')
      hrΓlog hρpos hρ'pos hΓpos hRpos (hfloor Δ ρ' hρ'pos hρ'le hreg')
  have hrankΔ : ∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
      0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
      ((Γ ∪ Δ).card : ℝ) + 1
        ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    intro Δ ρ' hρ'pos hρ'le hreg'
    exact rank_h85_pow4283 hK63ge hd0 hpow4 (hrank85 Δ ρ' hρ'pos hρ'le hreg')
  exact pof_clause276 hprime hinj hρpos hρle1 hΓle hd0 hC10 hCd2 hCr
    hlogΔ hrankΔ

end Erdos787Analytic.Sub384Hfit

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub379Capstone9.KmInputs279
#check @Erdos787Analytic.Sub379Capstone9.DblEtaRepaired278
#check @Erdos787Analytic.Sub363DblEta3.hDblEta277_discharge278
#check @Erdos787Analytic.Sub363DblEta3.hDlog278
#check @Erdos787Analytic.Sub355DblEta2.pof_clause276
#check @Erdos787Analytic.Sub356HlogInv.hlog277_discharge
#check @Erdos787Analytic.Sub344EtaFit.rank_allowance274
#check @Erdos787Analytic.Sub372RankCap.Dpar279_pow4_le279
#check @Erdos787Analytic.Sub372RankCap.eta_loc_ge279

#print axioms Erdos787Analytic.Sub384Hfit.global_hfit_not_from_dk283
#print axioms Erdos787Analytic.Sub384Hfit.d_bounds283
#print axioms Erdos787Analytic.Sub384Hfit.hfit279_discharge283
#print axioms Erdos787Analytic.Sub384Hfit.hDlog283
#print axioms Erdos787Analytic.Sub384Hfit.hrlog283
#print axioms Erdos787Analytic.Sub384Hfit.hlog268_total283
#print axioms Erdos787Analytic.Sub384Hfit.rank_h85_pow4283
#print axioms Erdos787Analytic.Sub384Hfit.hpof279_discharge283
