import Erdos787Analytic.Sub543Pullstep
import Erdos787Analytic.Sub539Equid

/-!
Scratch only: C:\Temp\opencode\sub495_thin.lean (+ .md).
Namespace Erdos787Analytic.Sub552Thin.
Verify from C:\Users\skaya\Desktop\temp\proofs\analytic:
lake env lean C:\Temp\opencode\sub495_thin.lean (retry once).
No sorry. Never edit proofs/.

Goal: eliminate the thin-box third disjunct of
`Sub543Pullstep.km_AP_dichotomy_pull492_uncond` (Sub543Pullstep:795)
at genuine produced scale by a volume + rank crude bound.

Exact Sub543 thin data used here (k the AP parameter):
  T ⊆ box261 Ms,  density T ≥ 1 - 1/(16k·log(2k)),
  (2:ℝ)^(-((j:ℝ)*(B407*(d0+2)^11))) * |A0| ≤ |T|,
  ((max 2 s:ℕ):ℝ) ≤ 2 + (j:ℝ)*(K63_278:ℝ)*(d0+2)^8,
  (j:ℝ) ≤ Cstep265 * d0,  PullData T A0 φ,
  ∀ i, Ms i < 3*k - 2.

`box261 Ms = ∏ [1, Ms i]`, so `(box261 Ms).card = ∏ i, Ms i`
(`card_box261`, Sub281Km6:74; note: side card is `Ms i`, not `Ms i + 1`).

Argument formalised: if `d0 ≤ 800 * logb2 kf` (i.e. the Sub543 density
hypothesis `2^{-d0} ≤ dens_{A0}` has `2^{-d0} ≥ kf^{-800}`), `k ≤ kf`,
`kf ≥ 2^88`, and `exp(kf^13/4096) ≤ |A0|`, then the thin case is
impossible: with `L = log kf`,
  log|T| ≥ log|A0| - j*B407*(d0+2)^11*log 2,
  log|T| ≤ s*log(3k),
and the explicit upper bounds
  Cstep265 ≤ 2000 (proved here; ≈710),
  K63_278 ≤ 10^27 (explicit nat 195771032489411167753125016),
  Acoef272 ≤ 10^31,  Lb272 ≤ 10^32,  localCoeff ≤ 10^33,
  B407 ≤ 10^100 (all proved here from the Sub411/Sub335/Sub405 defs;
  Sub539 gives the lower bounds 700 / 10^26 / 10^28 / 10^28 / 10^80,
  which are the wrong direction for this upper-bound argument),
give
  j*B407*(d0+2)^11*log 2 + s*log(3k) ≤ 10^145 * L^12
    ≤ 10^145 * kf^6 < kf^13/4096 ≤ log|A0|,
using `L^2 ≤ kf` (Sub523 `log_le_sqrt_div490_spec`: `L ≤ sqrt(kf)/250`
for `kf ≥ 10^12`) and `10^145 * 4096 < 2^616 ≤ kf^7`.
Hence `|T| ≥ exp(-loss)·|A0| > (3k)^s ≥ |box261 Ms| ≥ |T|`, contradiction.
The threshold is the produced floor `kf ≥ 2^88` itself: no larger
explicit threshold is needed (the margin at `2^88` is ~170 orders of
magnitude: LHS ≈ 10^165 vs kf^13/4096 ≈ 10^341).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub281Km6 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73 Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub324PrimeSmall Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub349Ex73Adj Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub404Adjusted403 Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub541Pull
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub343D12Uncond
open Erdos787Analytic.Sub348Red273

namespace Erdos787Analytic.Sub552Thin

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

/-! ## §1. Explicit upper bounds for the in-tree constants -/

/-- `Cstep265 = log 2 / log (1 + 1/1024) ≤ 2000`, by Bernoulli:
`(1+1/1024)^2000 ≥ 1 + 2000/1024 > 2`. (Sub539 proves the lower
bound `≥ 700`; the upper bound is what the loss/rank estimates need.) -/
theorem Cstep265_le495 : Cstep265 ≤ 2000 := by
  have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
    Real.log_pos (by norm_num)
  have hbern : (1 : ℝ) + (2000 : ℝ) * (1 / 1024) ≤ (1 + 1 / 1024) ^ 2000 :=
    one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1024 by norm_num) 2000
  have h2le : (2 : ℝ) ≤ (1 + 1 / 1024) ^ 2000 := by
    have hnum : (2 : ℝ) ≤ 1 + (2000 : ℝ) * (1 / 1024) := by norm_num
    exact le_trans hnum hbern
  have hlogle : Real.log 2 ≤ 2000 * Real.log (1 + 1 / 1024) := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) h2le
    rw [Real.log_pow] at h
    push_cast at h
    linarith [h]
  unfold Cstep265
  rw [div_le_iff₀ hlogpos]
  linarith [hlogle]

/-- `K63_278 = 195771032489411167753125016 ≤ 10^27` (Sub399Capstone13:490). -/
theorem K63_278_le495 : (K63_278 : ℝ) ≤ 10 ^ 27 := by
  exact_mod_cast (show K63_278 ≤ 10 ^ 27 by decide)

/-- `Acoef272 K63_278 = 1 + Cstep265 * K63_278 ≤ 10^31`. -/
theorem Acoef272_le495 : Acoef272 K63_278 ≤ 10 ^ 31 := by
  have hmul : Cstep265 * (K63_278 : ℝ) ≤ 2000 * (10 ^ 27 : ℝ) :=
    mul_le_mul Cstep265_le495 K63_278_le495 (Nat.cast_nonneg _)
      (by norm_num)
  have hnum : (2000 : ℝ) * (10 ^ 27 : ℝ) ≤ 10 ^ 31 := by norm_num
  unfold Acoef272
  linarith [hmul, hnum]

/-- `Lb272 K63_278 = (Acoef272 + 9) / log 2 ≤ 10^32`
(using Sub539 `log_two_ge493 : 0.69 ≤ log 2`). -/
theorem Lb272_le495 : Lb272 K63_278 ≤ 10 ^ 32 := by
  have hlog2ge : (0.69 : ℝ) ≤ Real.log 2 :=
    Erdos787Analytic.Sub539Equid.log_two_ge493
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA := Acoef272_le495
  have hge : (10 ^ 32 : ℝ) * 0.69 ≤ (10 ^ 32 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2ge (by norm_num)
  have hnum : (10 ^ 31 : ℝ) + 9 ≤ (10 ^ 32 : ℝ) * 0.69 := by norm_num
  unfold Lb272
  rw [div_le_iff₀ hlogpos]
  linarith [hA, hge, hnum]

/-- `localCoeff = 5 * Lb272 + 324 ≤ 10^33` (`localCoeff_eq`, Sub405). -/
theorem localCoeff_le495 : localCoeff ≤ 10 ^ 33 := by
  have hL := Lb272_le495
  have hnum : (5 : ℝ) * (10 ^ 32 : ℝ) + 324 ≤ 10 ^ 33 := by norm_num
  rw [localCoeff_eq]
  linarith [hL, hnum]

/-- `B407 ≤ 10^100`, from the Sub411 definition
`B407 = 2a(50+41b) + a(38+2b)b + Lc(K+a+1) + 140` with
`a = Acoef272 ≤ 10^31`, `b = Lb272 ≤ 10^32`, `Lc ≤ 10^33`, `K ≤ 10^27`.
Dominant term `a·(38+2b)·b ≤ 10^31 · 10^34 · 10^32 = 10^97`. -/
theorem B407_le495 : B407 ≤ 10 ^ 100 := by
  have hA := Acoef272_le495
  have hL := Lb272_le495
  have hLc := localCoeff_le495
  have hK := K63_278_le495
  have hAnn : (0 : ℝ) ≤ Acoef272 K63_278 := Acoef272_nonneg _
  have hLnn : (0 : ℝ) ≤ Lb272 K63_278 := Lb272_nonneg _
  have hLcnn : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]; linarith [hLnn]
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hf1 : 50 + 41 * Lb272 K63_278 ≤ (10 : ℝ) ^ 34 := by
    have h41 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 41 by norm_num)
    have hnum : (50 : ℝ) + 41 * (10 ^ 32 : ℝ) ≤ 10 ^ 34 := by norm_num
    linarith [h41, hnum]
  have hf2 : 38 + 2 * Lb272 K63_278 ≤ (10 : ℝ) ^ 34 := by
    have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 2 by norm_num)
    have hnum : (38 : ℝ) + 2 * (10 ^ 32 : ℝ) ≤ 10 ^ 34 := by norm_num
    linarith [h2, hnum]
  have hf3 : (K63_278 : ℝ) + Acoef272 K63_278 + 1 ≤ (10 : ℝ) ^ 32 := by
    have hnum : (10 ^ 27 : ℝ) + (10 ^ 31 : ℝ) + 1 ≤ 10 ^ 32 := by norm_num
    linarith [hK, hA, hnum]
  have ht1 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      ≤ (10 : ℝ) ^ 70 := by
    calc 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
        ≤ (2 * (10 ^ 31 : ℝ)) * (10 ^ 34 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hf1
            (by linarith [hLnn]) (by norm_num)
      _ ≤ (10 : ℝ) ^ 70 := by norm_num
  have ht2 : Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      ≤ (10 : ℝ) ^ 98 := by
    calc Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
        ≤ ((10 ^ 31 : ℝ) * (10 ^ 34 : ℝ)) * (10 ^ 32 : ℝ) :=
          mul_le_mul
            (mul_le_mul hA hf2 (by linarith [hLnn]) (by norm_num)) hL hLnn
            (by positivity)
      _ ≤ (10 : ℝ) ^ 98 := by norm_num
  have ht3 : localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1)
      ≤ (10 : ℝ) ^ 65 := by
    calc localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1)
        ≤ (10 ^ 33 : ℝ) * (10 ^ 32 : ℝ) :=
          mul_le_mul hLc hf3 (by linarith [hKnn, hAnn]) (by norm_num)
      _ ≤ (10 : ℝ) ^ 65 := by norm_num
  have hnum : (10 ^ 70 : ℝ) + (10 ^ 98 : ℝ) + (10 ^ 65 : ℝ) + 140
      ≤ 10 ^ 100 := by norm_num
  unfold B407
  linarith [ht1, ht2, ht3, hnum]

/-! ## §2. The exponent bound: loss + rank term `< kf^13 / 4096` -/

/-- **Numeric core**: for `2^88 ≤ kf`, `0 ≤ d0 ≤ 800·logb₂ kf`,
`j ≤ Cstep265·d0`, `max 2 s ≤ 2 + j·K63_278·(d0+2)^8` (Sub543 thin
accounting) and `k ≤ kf`,
`j·B407·(d0+2)^11·log 2 + s·log(3k) < kf^13/4096`.
Proof: `d0 ≤ 1600·log kf`, `d0+2 ≤ 2000·log kf`, `j ≤ 10^7·log kf`,
`s ≤ 10^62·(log kf)^9`, `log(3k) ≤ 2·log kf`, `B407 ≤ 10^100`, hence
the LHS `≤ 10^145·(log kf)^12 ≤ 10^145·kf^6 < kf^13/4096`, the last
step by `(log kf)^2 ≤ kf` (Sub523 sqrt bound) and
`10^145·4096 < 2^616 ≤ kf^7`. -/
theorem thin_exponent_lt495 {kf k j s : ℕ} {d0 : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ k) (hkle : k ≤ kf)
    (hd0 : 0 ≤ d0) (hd0le : d0 ≤ 800 * Real.logb 2 (kf : ℝ))
    (hj : (j : ℝ) ≤ Cstep265 * d0)
    (hrank : ((max 2 s : ℕ) : ℝ)
      ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8) :
    (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
      + (s : ℝ) * Real.log (3 * (k : ℝ)) < (kf : ℝ) ^ 13 / 4096 := by
  have hkpos : (0 : ℝ) < (kf : ℝ) :=
    lt_of_lt_of_le (by positivity) hk88
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 88 := one_le_pow₀ (by norm_num)
    linarith [h1, hk88]
  have hLnn : 0 ≤ Real.log (kf : ℝ) := Real.log_nonneg hk1R
  have hlog2ge : (0.69 : ℝ) ≤ Real.log 2 :=
    Erdos787Analytic.Sub539Equid.log_two_ge493
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- `60 ≤ log kf` from `kf ≥ 2^88`.
  have hL60 : (60 : ℝ) ≤ Real.log (kf : ℝ) := by
    have hle := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ 88 by positivity) hk88
    rw [Real.log_pow] at hle
    push_cast at hle
    have h88 := mul_le_mul_of_nonneg_left hlog2ge
      (show (0 : ℝ) ≤ 88 by norm_num)
    have hnum : (60 : ℝ) ≤ 88 * 0.69 := by norm_num
    linarith [hle, h88, hnum]
  have hL1 : (1 : ℝ) ≤ Real.log (kf : ℝ) := by linarith [hL60]
  -- `(log kf)^2 ≤ kf` via Sub523 `log kf ≤ sqrt(kf)/250` (`kf ≥ 10^12`).
  have hk12 : 10 ^ 12 ≤ kf := by
    have h12R : (10 : ℝ) ^ 12 ≤ (kf : ℝ) :=
      le_trans (by norm_num) hk88
    exact_mod_cast h12R
  have hLsq : (Real.log (kf : ℝ)) ^ 2 ≤ (kf : ℝ) := by
    have hsqrt := Erdos787Analytic.Sub523Cover.log_le_sqrt_div490_spec hk12
    calc (Real.log (kf : ℝ)) ^ 2 ≤ (Real.sqrt (kf : ℝ) / 250) ^ 2 :=
          pow_le_pow_left₀ hLnn hsqrt 2
      _ = (kf : ℝ) / 62500 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (kf : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 62500)]
          nlinarith [hkpos]
  -- `d0 ≤ 1600·log kf` and `d0 + 2 ≤ 2000·log kf`.
  have hlogb_le : Real.logb 2 (kf : ℝ) ≤ 2 * Real.log (kf : ℝ) := by
    unfold Real.logb
    rw [div_le_iff₀ hlog2pos]
    calc Real.log (kf : ℝ) = Real.log (kf : ℝ) * 1 := by ring
      _ ≤ Real.log (kf : ℝ) * (2 * Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hlog2ge]) hLnn
      _ = (2 * Real.log (kf : ℝ)) * Real.log 2 := by ring
  have hd0leL : d0 ≤ 1600 * Real.log (kf : ℝ) := by
    calc d0 ≤ 800 * Real.logb 2 (kf : ℝ) := hd0le
      _ ≤ 800 * (2 * Real.log (kf : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogb_le (by norm_num)
      _ = 1600 * Real.log (kf : ℝ) := by ring
  have hDle : d0 + 2 ≤ 2000 * Real.log (kf : ℝ) := by
    linarith [hd0leL, hL60]
  have hDnn : (0 : ℝ) ≤ d0 + 2 := by linarith [hd0]
  -- `j ≤ 10^7·log kf`.
  have hjle : (j : ℝ) ≤ (10 : ℝ) ^ 7 * Real.log (kf : ℝ) := by
    calc (j : ℝ) ≤ Cstep265 * d0 := hj
      _ ≤ 2000 * d0 := mul_le_mul_of_nonneg_right Cstep265_le495 hd0
      _ ≤ 2000 * (1600 * Real.log (kf : ℝ)) :=
          mul_le_mul_of_nonneg_left hd0leL (by norm_num)
      _ = 3200000 * Real.log (kf : ℝ) := by ring
      _ ≤ (10 : ℝ) ^ 7 * Real.log (kf : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hLnn
  -- Powers of `d0 + 2`.
  have hpow8 : (d0 + 2) ^ 8 ≤ (10 : ℝ) ^ 27 * (Real.log (kf : ℝ)) ^ 8 := by
    calc (d0 + 2) ^ 8 ≤ (2000 * Real.log (kf : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hDnn hDle 8
      _ = (2000 : ℝ) ^ 8 * (Real.log (kf : ℝ)) ^ 8 := by rw [mul_pow]
      _ ≤ (10 : ℝ) ^ 27 * (Real.log (kf : ℝ)) ^ 8 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hLnn 8)
  have hpow11 : (d0 + 2) ^ 11 ≤ (10 : ℝ) ^ 37 * (Real.log (kf : ℝ)) ^ 11 := by
    calc (d0 + 2) ^ 11 ≤ (2000 * Real.log (kf : ℝ)) ^ 11 :=
          pow_le_pow_left₀ hDnn hDle 11
      _ = (2000 : ℝ) ^ 11 * (Real.log (kf : ℝ)) ^ 11 := by rw [mul_pow]
      _ ≤ (10 : ℝ) ^ 37 * (Real.log (kf : ℝ)) ^ 11 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hLnn 11)
  -- Rank: `s ≤ 10^62·(log kf)^9`.
  have hsle : (s : ℝ) ≤ (10 : ℝ) ^ 62 * (Real.log (kf : ℝ)) ^ 9 := by
    have hsle0 : (s : ℝ)
        ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
      le_trans (by exact_mod_cast (le_max_right 2 s)) hrank
    have hprod8 : (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
        ≤ (10 : ℝ) ^ 61 * (Real.log (kf : ℝ)) ^ 9 := by
      have hstepA : (j : ℝ) * (K63_278 : ℝ)
          ≤ ((10 : ℝ) ^ 7 * Real.log (kf : ℝ)) * (10 ^ 27 : ℝ) :=
        mul_le_mul hjle K63_278_le495 (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) hLnn)
      calc (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
          ≤ (((10 : ℝ) ^ 7 * Real.log (kf : ℝ)) * (10 ^ 27 : ℝ))
              * ((10 : ℝ) ^ 27 * (Real.log (kf : ℝ)) ^ 8) :=
            mul_le_mul hstepA hpow8 (pow_nonneg hDnn 8) (by positivity)
        _ = (10 : ℝ) ^ 61 * (Real.log (kf : ℝ)) ^ 9 := by ring
    have hL9 : (1 : ℝ) ≤ (Real.log (kf : ℝ)) ^ 9 := one_le_pow₀ hL1
    linarith [hsle0, hprod8, hL9]
  -- `log (3k) ≤ log (3kf) ≤ 2·log kf`.
  have hlog3k_le : Real.log (3 * (k : ℝ)) ≤ 2 * Real.log (kf : ℝ) := by
    have hkR : (k : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkle
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep1 : Real.log (3 * (k : ℝ)) ≤ Real.log (3 * (kf : ℝ)) := by
      apply Real.log_le_log (mul_pos (by norm_num) hkposR)
      exact mul_le_mul_of_nonneg_left hkR (by norm_num)
    have hlog3le : Real.log 3 ≤ 2 := by
      have h34 : Real.log 3 ≤ Real.log 4 :=
        Real.log_le_log (by norm_num) (by norm_num)
      have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [heq] at h34
      linarith [h34, hlog2le1]
    calc Real.log (3 * (k : ℝ)) ≤ Real.log (3 * (kf : ℝ)) := hstep1
      _ = Real.log 3 + Real.log (kf : ℝ) := by
          rw [Real.log_mul (by norm_num) hkpos.ne']
      _ ≤ 2 + Real.log (kf : ℝ) := by linarith [hlog3le]
      _ ≤ 2 * Real.log (kf : ℝ) := by linarith [hL60]
  -- Loss term `≤ 10^144·(log kf)^12`.
  have hBnn : (0 : ℝ) ≤ B407 :=
    Erdos787Analytic.Sub412KMFinal.B407_nonneg412
  have hloss : (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
      ≤ (10 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 12 := by
    have hstep1 : (j : ℝ) * B407
        ≤ ((10 : ℝ) ^ 7 * Real.log (kf : ℝ)) * (10 ^ 100 : ℝ) :=
      mul_le_mul hjle B407_le495 hBnn (mul_nonneg (by norm_num) hLnn)
    calc (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
        ≤ ((((10 : ℝ) ^ 7 * Real.log (kf : ℝ)) * (10 ^ 100 : ℝ))
            * ((10 : ℝ) ^ 37 * (Real.log (kf : ℝ)) ^ 11)) * 1 :=
          mul_le_mul
            (mul_le_mul hstep1 hpow11 (pow_nonneg hDnn 11) (by positivity))
            hlog2le1 hlog2pos.le (by positivity)
      _ = (10 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 12 := by ring
  -- Rank term `s·log(3k) ≤ 10^63·(log kf)^12`.
  have hrankterm : (s : ℝ) * Real.log (3 * (k : ℝ))
      ≤ (10 : ℝ) ^ 63 * (Real.log (kf : ℝ)) ^ 12 := by
    have hlognn : (0 : ℝ) ≤ Real.log (3 * (k : ℝ)) := by
      apply Real.log_nonneg
      have hkcast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    calc (s : ℝ) * Real.log (3 * (k : ℝ))
        ≤ ((10 : ℝ) ^ 62 * (Real.log (kf : ℝ)) ^ 9)
            * (2 * Real.log (kf : ℝ)) :=
          mul_le_mul hsle hlog3k_le hlognn (by positivity)
      _ = (2 * (10 : ℝ) ^ 62) * (Real.log (kf : ℝ)) ^ 10 := by ring
      _ ≤ (10 : ℝ) ^ 63 * (Real.log (kf : ℝ)) ^ 12 := by
          have h10le12 : (Real.log (kf : ℝ)) ^ 10
              ≤ (Real.log (kf : ℝ)) ^ 12 :=
            pow_le_pow_right₀ hL1 (by norm_num)
          calc (2 * (10 : ℝ) ^ 62) * (Real.log (kf : ℝ)) ^ 10
              ≤ (2 * (10 : ℝ) ^ 62) * (Real.log (kf : ℝ)) ^ 12 :=
                mul_le_mul_of_nonneg_left h10le12 (by norm_num)
            _ ≤ (10 : ℝ) ^ 63 * (Real.log (kf : ℝ)) ^ 12 :=
                mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hLnn 12)
  -- Total `≤ 10^145·(log kf)^12 ≤ 10^145·kf^6 < kf^13/4096`.
  have htot : (j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
        + (s : ℝ) * Real.log (3 * (k : ℝ))
      ≤ (10 : ℝ) ^ 145 * (Real.log (kf : ℝ)) ^ 12 := by
    have hsum := add_le_add hloss hrankterm
    have hcoeff : (10 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 12
          + (10 : ℝ) ^ 63 * (Real.log (kf : ℝ)) ^ 12
        ≤ (10 : ℝ) ^ 145 * (Real.log (kf : ℝ)) ^ 12 := by
      calc (10 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 12
              + (10 : ℝ) ^ 63 * (Real.log (kf : ℝ)) ^ 12
          = ((10 : ℝ) ^ 144 + (10 : ℝ) ^ 63) * (Real.log (kf : ℝ)) ^ 12 := by ring
        _ ≤ (10 : ℝ) ^ 145 * (Real.log (kf : ℝ)) ^ 12 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hLnn 12)
    linarith [hsum, hcoeff]
  have hL12le : (Real.log (kf : ℝ)) ^ 12 ≤ (kf : ℝ) ^ 6 := by
    calc (Real.log (kf : ℝ)) ^ 12 = ((Real.log (kf : ℝ)) ^ 2) ^ 6 := by ring
      _ ≤ (kf : ℝ) ^ 6 := pow_le_pow_left₀ (pow_nonneg hLnn 2) hLsq 6
  have hcoeffkf : (10 : ℝ) ^ 145 * 4096 < (kf : ℝ) ^ 7 := by
    have h145le : (10 : ℝ) ^ 145 ≤ ((2 : ℝ) ^ 4) ^ 145 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 145
    calc (10 : ℝ) ^ 145 * 4096 ≤ ((2 : ℝ) ^ 4) ^ 145 * (2 : ℝ) ^ 12 := by
          rw [show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num]
          exact mul_le_mul_of_nonneg_right h145le (by norm_num)
      _ = (2 : ℝ) ^ 592 := by
          rw [show (592 : ℕ) = 4 * 145 + 12 by norm_num, pow_add, pow_mul]
      _ < (2 : ℝ) ^ 616 :=
          pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 88) ^ 7 := by
          rw [show (616 : ℕ) = 88 * 7 by norm_num, pow_mul]
      _ ≤ (kf : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hk88 7
  have hfinal : (10 : ℝ) ^ 145 * (Real.log (kf : ℝ)) ^ 12
      < (kf : ℝ) ^ 13 / 4096 := by
    have hstep : (10 : ℝ) ^ 145 * (kf : ℝ) ^ 6 < (kf : ℝ) ^ 13 / 4096 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]
      calc (10 : ℝ) ^ 145 * (kf : ℝ) ^ 6 * 4096
          = ((10 : ℝ) ^ 145 * 4096) * (kf : ℝ) ^ 6 := by ring
        _ < (kf : ℝ) ^ 7 * (kf : ℝ) ^ 6 :=
            mul_lt_mul_of_pos_right hcoeffkf (pow_pos hkpos 6)
        _ = (kf : ℝ) ^ 13 := by
            rw [show (13 : ℕ) = 7 + 6 by norm_num, pow_add]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hL12le (by norm_num)) hstep
  exact lt_of_le_of_lt htot hfinal

/-! ## §3. Main theorem: thin disjunct eliminated at produced scale -/

/-- **Thin eliminated at produced scale** (`thin_eliminated495`):
the `km_AP_dichotomy_pull492_uncond` trichotomy (Sub543:795) with the
thin disjunct removed, under the explicit produced-scale hypotheses

* `2^88 ≤ kf` (real cast; the Sub501 `hkbig` floor),
* `k ≤ kf` (intended application `k = kf`, AP length `2k`),
* `d0 ≤ 800·logb₂ kf` — i.e. `2^{-d0} ≥ kf^{-800}`: the density
  exponent of `A0` in its box is `O(log kf)`. In `(D+1)`-form:
  `dens_{A0} ≥ 2^{-(D+1)}` with `D + 1 ≤ 800·logb₂ kf` (take `d0 = D+1`)
  suffices. This is the hypothesis that fails for tiny pieces
  (`|A0| = 1` in a box of size `≈ exp(kf^13/1024)` forces
  `d0 ≈ kf^13/1024`); those are handled upstream by the diagonal bound,
* `exp(kf^13/4096) ≤ |A0|` (Sub540 `log|X0| ≥ kf^13/4096` form),

the conclusion is many-triples ∨ a length-`2k` AP in `A0`. No thin
disjunct, and no extra threshold on `kf` beyond `2^88`. -/
theorem thin_eliminated495 {kf k r0 : ℕ} {Ns0 : Fin r0 → ℕ}
    {A0 : Finset (Fin r0 → ℤ)} {d0 : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ k) (hkle : k ≤ kf)
    (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2)
    (hd0le : d0 ≤ 800 * Real.logb 2 (kf : ℝ))
    (hA0size : Real.exp ((kf : ℝ) ^ 13 / 4096) ≤ (A0.card : ℝ)) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ (∃ a0 d' : Fin r0 → ℤ, d' ≠ 0 ∧ ∀ j < 2 * k, a0 + j • d' ∈ A0) := by
  have hkpos : (0 : ℝ) < (kf : ℝ) :=
    lt_of_lt_of_le (by positivity) hk88
  rcases Erdos787Analytic.Sub543Pullstep.km_AP_dichotomy_pull492_uncond
      (k := k) hk2 hd0 hsub0 hdens0 hr0 with h | h | hthin
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨j, s, Ms, T, _φ, hTsub, _hdensT, hsize, hrank, _hmid, hj, _hφ,
      hthinSides⟩ := hthin
    -- Exponent bound (§2).
    have hexp := thin_exponent_lt495 hk88 hk2 hkle hd0 hd0le hj hrank
    -- Volume upper bound: `|T| ≤ |box261 Ms| = ∏ Ms i ≤ (3k)^s`.
    have hMsle : ∀ i, Ms i ≤ 3 * k := fun i => by
      have hlt := hthinSides i
      omega
    have hTbox : (T.card : ℝ) ≤ (3 * (k : ℝ)) ^ s := by
      have hprodNat : (∏ i, Ms i) ≤ (3 * k) ^ s := by
        calc (∏ i, Ms i) ≤ ∏ _i : Fin s, (3 * k) := by
              apply Finset.prod_le_prod
              intro i _
              exact hMsle i
          _ = (3 * k) ^ s := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (T.card : ℝ) ≤ ((box261 Ms).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hTsub
        _ = ((∏ i, Ms i : ℕ) : ℝ) := by rw [card_box261]
        _ ≤ (((3 * k) ^ s : ℕ) : ℝ) := by exact_mod_cast hprodNat
        _ = (3 * (k : ℝ)) ^ s := by norm_cast
    -- Size lower bound in exp form.
    have hTlower : Real.exp (-(((j : ℝ) * (B407 * (d0 + 2) ^ 11))
          * Real.log 2)) * (A0.card : ℝ) ≤ (T.card : ℝ) := by
      have heq : (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11)))
          = Real.exp (-(((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
        congr 1
        ring
      rw [heq] at hsize
      exact hsize
    -- `exp(loss + rank) < |A0|` from §2 and `hA0size`.
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h3kpos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    have hAgt : Real.exp ((j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
          + (s : ℝ) * Real.log (3 * (k : ℝ))) < (A0.card : ℝ) :=
      lt_of_lt_of_le (Real.exp_lt_exp.mpr hexp) hA0size
    have hmul := mul_lt_mul_of_pos_left hAgt
      (Real.exp_pos (-(((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * Real.log 2)))
    have heqexp : Real.exp (-(((j : ℝ) * (B407 * (d0 + 2) ^ 11))
            * Real.log 2))
          * Real.exp ((j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
            + (s : ℝ) * Real.log (3 * (k : ℝ)))
        = (3 * (k : ℝ)) ^ s := by
      rw [← Real.exp_add]
      have hExpEq : -(((j : ℝ) * (B407 * (d0 + 2) ^ 11)) * Real.log 2)
            + ((j : ℝ) * B407 * (d0 + 2) ^ 11 * Real.log 2
              + (s : ℝ) * Real.log (3 * (k : ℝ)))
          = (s : ℝ) * Real.log (3 * (k : ℝ)) := by ring
      rw [hExpEq, Real.exp_nat_mul, Real.exp_log h3kpos]
    rw [heqexp] at hmul
    linarith [hmul, hTlower, hTbox]

#print axioms Erdos787Analytic.Sub552Thin.Cstep265_le495
#print axioms Erdos787Analytic.Sub552Thin.K63_278_le495
#print axioms Erdos787Analytic.Sub552Thin.B407_le495
#print axioms Erdos787Analytic.Sub552Thin.thin_exponent_lt495
#print axioms Erdos787Analytic.Sub552Thin.thin_eliminated495

end Erdos787Analytic.Sub552Thin
