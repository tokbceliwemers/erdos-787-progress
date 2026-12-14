import Erdos787Analytic.Sub551Theta
import Erdos787Analytic.Sub552Thin
import Erdos787Analytic.Sub405Local403
import Erdos787Analytic.Sub393Hfit283
import Erdos787Analytic.Sub367Eta
import Erdos787Analytic.Sub350DblEta

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

/-!
# Sub496 — verdict on the general-`θ` density increment

Scratch only: `C:\Temp\opencode\sub496_thetaKM.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub557ThetaKM`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub496_thetaKM.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Verdict (details in `.md`)

* **Positive, dyadic range, enlarged constants:**
  `density_increment_theta496` is proved for every real
  `θ ∈ [1/256, 1/4]`, with density gain `(1 + θ/16)` (the dyadic form
  `density_increment_dyadic496` at `θ = 2^{-s}`, `2 ≤ s ≤ 8`, has gain
  `(1 + θ/8)`), rank bound `Γ.card + K496·(d0+2)^8` with
  `K496 = 2^126`, and size loss with `localCoeff496` (§0). The proof is a
  parametrisation of the Sub405 chain
  (`Padding.from_norm → Padding.local_stage → Rho → hpof285_at_produced_pair
  → inner_star_ge`) with three constants moved off their `θ = 1/4`
  calibration: the stage-2 moment order `k' = max k Nstage496 s`
  (`Nstage496 s = (s+7)·2^{s+3}`, replacing `257`), the SS/H85 tolerance
  `ε85 = 2^{-(s+7)} = θ/128` (replacing `1/512`), and the sublevel
  `εs = θ/4` (replacing `1/16`), at the cost of `Css496 = 2^62`
  (replacing `Css271`), the `Dpar` coefficient `2^60` (replacing `525^4`)
  and `K496 = 2^126` (replacing `K63_278`). The stage-1 smoothing scale is
  `u = θ/(400·|Γ|)` (replacing `1/(1600·|Γ|)`), whence the radius floor
  `ρ·θ²/(4·(400|Γ|)²) ≤ t` and `Crho496 = 3·Lb272 K63_278 + 20`.
  The Bohr-size cap `|Bohr| ≤ |G|/17` is replaced by
  `|Bohr| ≤ |G|·θ/(4+θ)` (Markov at sublevel `θ/4`), discharged in the
  product group by the stronger volume bound `|doubledCube| ≤ |G|/2048`
  (Sub367 `volume`/`scaled_sides` at `b = 11`), which suffices iff
  `θ ≥ 4/2047`; `θ ≥ 1/256` is more than enough.
* **Obstruction at the fixed in-tree constants:** every hard-coded
  constant of Sub405 is calibrated *exactly* at `θ = 1/4`, and each fails
  below it: `k' = 257` (§1: the Cor. 4.13 trigger at `θ ≤ 1/8` already
  forces `k' ≥ 576`; in general `k' ≥ (8/θ)·log₂(64/θ)`), `ε85 = 1/512`
  (§1: the stage-3 target needs `ε85 ≤ θ/128`), the cap `1/17`
  (§1: `θ/(4+θ) < 1/17` for `θ < 1/4`), and the `525^4`/`K63_278` budget
  (§1: counterexample at the `θ = 1/512` moment order `61440`).
  So no `θ < 1/4` version exists *at the in-tree constants*; the range
  `[1/256, 1/4]` above is bought entirely by enlarging them.
* **Downstream (`.md` §5–6):** the dyadic `θ_J ≈ kf^{-4}·k^{-8}` needed
  by the RowKept-direct route is `≤ 2^{-352}` at produced scale
  (`kf ≥ 2^88`), far below `1/256`; even with `θ`-dependent constants
  the required `k' ≳ (8/θ_J)·log₂(64/θ_J)` makes the rank/size loss
  `≫ kf^{13}/1024`. That route is dead; §6 analyses why the
  disc-deviation variant (Sub406 `reduced_step` is *not* disc-triggered;
  it is the `AdjustedNice` alignment dichotomy, whose nice branch goes
  through `prop89`'s knorm trigger at `1/4`) does not rescue it either.
  For fixed dyadic `θ = 2^{-s}`, `s ≤ 8`, the loss numerics against
  `kf^{13}/1024` are fine (`.md` §5) *provided* the iteration is re-run
  with the enlarged constants — that re-run is not done here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44 Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub312Bridges Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub405Local403.Local Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub519Dom2 Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub537Km492 Erdos787Analytic.Sub546Variance
open Erdos787Analytic.Sub541Pull Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub241KMFormal Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub372RankCap Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub284Km411 Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub335Exponent Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub405Local403.Padding Erdos787Analytic.Sub371Stage2Preserved
open Erdos787Analytic.Sub393Hfit283 Erdos787Analytic.Sub367Eta Erdos787Analytic.Sub350DblEta
open Erdos787Analytic.Sub384Hfit Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub298CrootSisask Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub316B3 Erdos787Analytic.Sub356HlogInv Erdos787Analytic.Sub363DblEta3
open Erdos787Analytic.Sub320M1a Erdos787Analytic.Sub299Ss51 Erdos787Analytic.Sub292Km85Dyadic

namespace Erdos787Analytic.Sub557ThetaKM

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Enlarged constants for `θ ∈ [1/256, 1/4]` -/

/-- SS/H85 budget coefficient at `ε85 = 2^{-(s+7)}`, `s ≤ 8`
(replacing `Css271`, calibrated at `ε85 = 1/512`). -/
noncomputable def Css496 : ℝ := 2 ^ 62

/-- Rank coefficient (nat) absorbing `8·2^60·Css496 + 16 = 2^125 + 16`
(replacing `K63_278 = 195771032489411167753125016`). -/
def K496 : ℕ := 2 ^ 126

/-- `1/ρ`-log coefficient after the two `θ`-dilations
(`u = θ/(400|Γ|)`): the `ρ_local` coefficient at general `θ ≥ 1/256`. -/
noncomputable def Crho496 : ℝ := 3 * Lb272 K63_278 + 20

/-- hlog coefficient: `Cρ + CR + 2·Cr + 16434`, where `16434 = 2^14 + 50`
(`Dpar/2 ≤ 2^14·X²` from `M = 2^15`, `hDlog ≤ 40·X²`, `23 + 15 ≤ 10·X²`). -/
noncomputable def Chlog496 (Cρ CR Cr : ℝ) : ℝ := Cρ + CR + 2 * Cr + 16434

/-- Size-loss coefficient at the enlarged constants (the `+1` is the
`hpof` `(C0+1)` folding, as `localCoeff` in Sub405). -/
noncomputable def localCoeff496 : ℝ :=
  Chlog496 Crho496 (Lb272 K496 + 4) (Lb272 K496) + 1

/-- Stage-2 moment order at `θ = 2^{-s}`: `a^{N} = 2^{-(s+7)} < 2^{-(s+6)}`
for `a = 2^{-θ/8}` (replacing the hard-coded `257` at `s = 2`). -/
def Nstage496 (s : ℕ) : ℕ := (s + 7) * 2 ^ (s + 3)

theorem Css496_nonneg : (0 : ℝ) ≤ Css496 := by unfold Css496; positivity

theorem K496_ge_rank496 : 8 * (2 : ℝ) ^ 60 * Css496 + 16 ≤ (K496 : ℝ) := by
  unfold Css496 K496
  norm_num

theorem K63_278_le_K496 : (K63_278 : ℝ) ≤ (K496 : ℝ) := by
  have h := Erdos787Analytic.Sub552Thin.K63_278_le495
  have h2 : (10 : ℝ) ^ 27 ≤ (2 : ℝ) ^ 126 := by norm_num
  unfold K496
  push_cast
  linarith [h, h2]

/-- `Rmax272` monotone in the rank coefficient (nat cast). -/
theorem Rmax272_mono496 {K1 K2 : ℕ} (hK : K1 ≤ K2) {X : ℝ} (hX : 0 ≤ X) :
    Rmax272 K1 X ≤ Rmax272 K2 X := by
  unfold Rmax272 Acoef272
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hX 9)
  have hcast : (K1 : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast hK
  have hmul := mul_le_mul_of_nonneg_left hcast Cstep265_nonneg
  linarith [hmul]

/-- Crude upper bound for the enlarged size coefficient, for the
downstream numerics (`.md` §5): `localCoeff496 ≤ 10^43`. -/
theorem localCoeff496_le : localCoeff496 ≤ 10 ^ 43 := by
  have hKcast : (K496 : ℝ) ≤ 10 ^ 38 := by
    unfold K496
    push_cast
    norm_num
  have hAcoef : Acoef272 K496 ≤ 3 * 10 ^ 41 := by
    unfold Acoef272
    have hmul : Cstep265 * (K496 : ℝ) ≤ 2000 * (10 ^ 38 : ℝ) :=
      mul_le_mul Erdos787Analytic.Sub552Thin.Cstep265_le495 hKcast
        (Nat.cast_nonneg _) (by norm_num)
    linarith [hmul]
  have hLbK : Lb272 K496 ≤ 10 ^ 42 := by
    unfold Lb272
    rw [div_le_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    have hlog := Erdos787Analytic.Sub539Equid.log_two_ge493
    have hmul := mul_le_mul_of_nonneg_left hlog
      (show (0 : ℝ) ≤ (10 : ℝ) ^ 42 by norm_num)
    linarith [hAcoef, hmul]
  have hLb278 := Erdos787Analytic.Sub552Thin.Lb272_le495
  have hCrho : Crho496 ≤ 3 * 10 ^ 32 + 20 := by
    unfold Crho496
    linarith [hLb278]
  unfold localCoeff496 Chlog496
  linarith [hLbK, hCrho]

/-! ## §1. Obstructions at the fixed in-tree constants -/

theorem cor413_a257_gt496 :
    (1 / 16 : ℝ) < 2 * ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ 257 := by
  have h257 : ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ 257 = (2 : ℝ) ^ (-(257 / 64 : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 64 : ℝ))) 257,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num
  have hgt : (2 : ℝ) ^ (-(5 : ℝ)) < (2 : ℝ) ^ (-(257 / 64 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [h257]
  have hlt := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < 2 by norm_num)
  rw [h5] at hlt
  linarith [hlt]

/-- `k' = 257` already fails the Cor. 4.13 trigger bound at every
`θ ≤ 1/8` (Sub551 proves the endpoint `θ = 1/8`). -/
theorem cor413_k257_insufficient_of_le_eighth496 {θ : ℝ} (hθ0 : 0 < θ)
    (hθ8 : θ ≤ 1 / 8) :
    ¬ (2 * ((2 : ℝ) ^ (-(θ / 8))) ^ 257 ≤ (θ / 4) / 8) := by
  intro h
  have hge : (2 : ℝ) ^ (-(1 / 64 : ℝ)) ≤ (2 : ℝ) ^ (-(θ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hθ8])
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hge 257
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 by norm_num)
  have htgt : (θ / 4) / 8 ≤ 1 / 256 := by linarith [hθ8]
  linarith [h, hmul, cor413_a257_gt496, htgt]

/-- **Moment-order lower bound (general `θ`)**: if the Cor. 4.13 trigger
bound `2·a^{k'} ≤ (θ/4)/8` holds at `a = 2^{-θ/8}`, then
`k' ≥ (8/θ)·log₂(64/θ)`. This is the `f(θ) → ∞` obstruction: any
stage-2 route through Cor. 4.13 at deviation `θ` needs moment order
`k' ≳ θ^{-1}·log(1/θ)`. -/
theorem kprime_lower_bound496 {θ : ℝ} {k' : ℕ} (hθ0 : 0 < θ)
    (h : 2 * ((2 : ℝ) ^ (-(θ / 8))) ^ k' ≤ (θ / 4) / 8) :
    (8 / θ) * (6 + Real.logb 2 (1 / θ)) ≤ (k' : ℝ) := by
  have hapow : ((2 : ℝ) ^ (-(θ / 8))) ^ k' = (2 : ℝ) ^ (-(θ * (k' : ℝ) / 8)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(θ / 8))) k',
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hapow] at h
  have hle : (2 : ℝ) ^ (-(θ * (k' : ℝ) / 8)) ≤ θ / 64 := by linarith [h]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num) _) hle
  have hloglhs : Real.logb 2 ((2 : ℝ) ^ (-(θ * (k' : ℝ) / 8))) = -(θ * (k' : ℝ) / 8) :=
    Real.logb_rpow (by norm_num) (by norm_num)
  have h64 : Real.logb 2 (64 : ℝ) = 6 := by
    have e : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [e, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  have hlogrhs : Real.logb 2 (θ / 64) = Real.logb 2 θ - 6 := by
    rw [Real.logb_div hθ0.ne' (by norm_num), h64]
  rw [hloglhs, hlogrhs] at hlog
  have hlog_inv : Real.logb 2 (1 / θ) = - Real.logb 2 θ := by
    rw [one_div, Real.logb_inv]
  have hθk : 6 + Real.logb 2 (1 / θ) ≤ θ * (k' : ℝ) / 8 := by
    rw [hlog_inv]
    linarith [hlog]
  have hmul := mul_le_mul_of_nonneg_left hθk (show (0 : ℝ) ≤ 8 / θ by positivity)
  have heq : (8 / θ) * (θ * (k' : ℝ) / 8) = (k' : ℝ) := by
    field_simp
  rwa [heq] at hmul

theorem kprime_ge_576_of_le_eighth496 {θ : ℝ} {k' : ℕ} (hθ0 : 0 < θ)
    (hθ8 : θ ≤ 1 / 8)
    (h : 2 * ((2 : ℝ) ^ (-(θ / 8))) ^ k' ≤ (θ / 4) / 8) : 576 ≤ k' := by
  have hlb := kprime_lower_bound496 hθ0 h
  have h8le : (8 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith [hθ8]
  have hlog3 : (3 : ℝ) ≤ Real.logb 2 (1 / θ) := by
    have h8 : Real.logb 2 (8 : ℝ) = 3 := by
      have e : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [e, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
      norm_num
    rw [← h8]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8le
  have h8θ : (64 : ℝ) ≤ 8 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith [hθ8]
  have h576 : (576 : ℝ) ≤ (8 / θ) * (6 + Real.logb 2 (1 / θ)) := by
    have h1 : (64 : ℝ) * 9 ≤ (8 / θ) * (6 + Real.logb 2 (1 / θ)) :=
      mul_le_mul h8θ (by linarith [hlog3]) (by norm_num) (by linarith [h8θ])
    linarith [h1]
  have : (576 : ℝ) ≤ (k' : ℝ) := le_trans h576 hlb
  exact_mod_cast this

theorem kprime_ge_28672_of_le_256496 {θ : ℝ} {k' : ℕ} (hθ0 : 0 < θ)
    (hθ256 : θ ≤ 1 / 256)
    (h : 2 * ((2 : ℝ) ^ (-(θ / 8))) ^ k' ≤ (θ / 4) / 8) : 28672 ≤ k' := by
  have hlb := kprime_lower_bound496 hθ0 h
  have h256le : (256 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith [hθ256]
  have hlog8 : (8 : ℝ) ≤ Real.logb 2 (1 / θ) := by
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      have e : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [e, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
      norm_num
    rw [← h256]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h256le
  have h8θ : (2048 : ℝ) ≤ 8 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith [hθ256]
  have hprod : (28672 : ℝ) ≤ (8 / θ) * (6 + Real.logb 2 (1 / θ)) := by
    have h1 : (2048 : ℝ) * 14 ≤ (8 / θ) * (6 + Real.logb 2 (1 / θ)) :=
      mul_le_mul h8θ (by linarith [hlog8]) (by norm_num) (by linarith [h8θ])
    linarith [h1]
  have : (28672 : ℝ) ≤ (k' : ℝ) := le_trans hprod hlb
  exact_mod_cast this

theorem kprime_ge_61440_at_512496 {k' : ℕ}
    (h : 2 * ((2 : ℝ) ^ (-((1 / 512 : ℝ) / 8))) ^ k' ≤ ((1 / 512 : ℝ) / 4) / 8) :
    61440 ≤ k' := by
  have hlb := kprime_lower_bound496 (show (0 : ℝ) < 1 / 512 by norm_num) h
  have hlog : Real.logb 2 (1 / (1 / 512 : ℝ)) = 9 := by
    have e : (1 : ℝ) / (1 / 512) = 512 := by norm_num
    rw [e]
    have e2 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [e2, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  rw [hlog] at hlb
  norm_num at hlb
  exact_mod_cast hlb

/-- At `d0 = 0` the in-tree cap is `max k2 257 ≤ 257` (`k_in = 8`,
`k2 ≤ 176`), which the `θ = 1/512` moment order `61440` violates. -/
theorem cap257_binds_at_d0_zero496 :
    ¬ (61440 ≤ max (22 * (4 * (Nat.ceil ((0 : ℝ) + 1) + 1))) 257) := by
  norm_num [Nat.ceil_one]

/-- The `525^4·(d0+2)^8` budget fails at the `θ = 1/512` moment order
with `d = 1`, `d0 = 0` (`Dpar = 122882`, `(Dpar+2)^4 > 525^4·2^8`). -/
theorem dpar525_counterexample496 :
    ¬ ((((Nat.ceil (2 * (1 : ℝ) * (61440 : ℝ) + 1) + 1 : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (0 + 2) ^ 8) := by
  intro h
  have hceil : (122881 : ℝ) ≤ ((Nat.ceil (2 * (1 : ℝ) * (61440 : ℝ) + 1) : ℕ) : ℝ) := by
    norm_num
  have hbase : (122884 : ℝ)
      ≤ (((Nat.ceil (2 * (1 : ℝ) * (61440 : ℝ) + 1) + 1 : ℕ) : ℝ) + 2) := by
    push_cast
    linarith [hceil]
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 122884 by norm_num) hbase 4
  have hnum : (525 : ℝ) ^ 4 * (0 + 2 : ℝ) ^ 8 < (122884 : ℝ) ^ 4 := by norm_num
  linarith [h, hpow, hnum]

/-- The fixed `ε85 = 1/512` fails the stage-3 target
`θ/32 + 4·ε85 ≤ θ/16` for every `θ < 1/4` (needs `ε85 ≤ θ/128`). -/
theorem eps85_512_fails_below_quarter496 {θ : ℝ} (hθ : θ < 1 / 4) :
    ¬ (θ / 32 + 4 * (1 / 512 : ℝ) ≤ θ / 16) := by
  intro h
  linarith [h, hθ]

/-- The fixed cap `1/17` is calibrated at `θ = 1/4`:
`θ/(4+θ) < 1/17` for `θ < 1/4`, so `|Bohr| ≤ |G|/17` does not imply
`|Bohr| ≤ |G|·θ/(4+θ)` (the Markov sublevel bound at `εs = θ/4`). -/
theorem cap17_insufficient_below_quarter496 {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 4) :
    θ / (4 + θ) < 1 / 17 := by
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 + θ) (by norm_num : (0 : ℝ) < 17)]
  linarith [hθ, hθ0]

/-! ## §2. Stage 1+2 at dyadic `θ = 2^{-s}` with explicit moment order -/

theorem a_pow_Nstage_lt496 {s : ℕ} :
    ((2 : ℝ) ^ (-(((1 / 2 : ℝ) ^ s) / 8))) ^ (Nstage496 s) < ((1 / 2 : ℝ) ^ s) / 64 := by
  have hpow : ((2 : ℝ) ^ (-(((1 / 2 : ℝ) ^ s) / 8))) ^ (Nstage496 s)
      = (2 : ℝ) ^ (-((s : ℝ) + 7)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(((1 / 2 : ℝ) ^ s) / 8))) (Nstage496 s),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hN : ((Nstage496 s : ℕ) : ℝ) = ((s : ℝ) + 7) * (2 : ℝ) ^ (s + 3) := by
      unfold Nstage496
      push_cast
      ring
    have h1 : (((1 / 2 : ℝ) ^ s) / 8) * (2 : ℝ) ^ (s + 3) = 1 := by
      have hswap : (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ s = 1 := by
        rw [← mul_pow]
        norm_num
      have h23 : (2 : ℝ) ^ (s + 3) = (2 : ℝ) ^ s * 8 := by
        rw [pow_add]
        norm_num
      rw [h23]
      calc (((1 / 2 : ℝ) ^ s) / 8) * ((2 : ℝ) ^ s * 8)
          = (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ s := by field_simp
        _ = 1 := hswap
    rw [hN]
    have heq : (-(((1 / 2 : ℝ) ^ s) / 8)) * (((s : ℝ) + 7) * (2 : ℝ) ^ (s + 3))
        = -(((s : ℝ) + 7) * ((((1 / 2 : ℝ) ^ s) / 8) * (2 : ℝ) ^ (s + 3))) := by ring
    rw [heq, h1]
    ring
  have hRHS : ((1 / 2 : ℝ) ^ s) / 64 = (2 : ℝ) ^ (-((s : ℝ) + 6)) := by
    have h1 : (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (-(s : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp
    rw [h1]
    have h64 : (64 : ℝ)⁻¹ = (2 : ℝ) ^ (-(6 : ℝ)) := by
      rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    rw [div_eq_mul_inv, h64, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hpow, hRHS]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

set_option maxHeartbeats 1600000 in
/-- **Stage 1+2 at dyadic `θ = 2^{-s}`** with the explicit moment order
`k' = max k (Nstage496 s)` (Sub551 `regular_pair_theta495` with the
`exists_pow_lt_of_lt_one` choice replaced by `Nstage496 s`). -/
theorem regular_pair_dyadic496 {s : ℕ} {A : Finset G} {Γ : Finset (AddChar G ℂ)}
    {ρ η d0 : ℝ} {k : ℕ}
    (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hsmall : 100 * η * (Γ.card : ℝ) ≤ ((1 / 2 : ℝ) ^ s) / 4)
    (hηle : η ≤ 1 / (100 * (Γ.card : ℝ)))
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤
      (A.card : ℝ) / (Fintype.card G : ℝ))
    (hnorm : 1 + (1 / 2 : ℝ) ^ s ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ (X Y : Finset G) (t : G) (d : ℝ), 0 ≤ d ∧ d ≤ d0 + 1 ∧
      Stage2Pair269 A ((1 / 2 : ℝ) ^ s) (bohrSet Γ (η * ρ))
        ((bohrSet Γ ρ).image (fun b => t - b)) X Y d (max k (Nstage496 s)) := by
  classical
  have hθpos : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
  have hθle1 : (1 / 2 : ℝ) ^ s ≤ 1 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le s)
      _ = 1 := by norm_num
  have hloss0 : 0 ≤ 100 * η * (Γ.card : ℝ) := by positivity
  obtain ⟨t, _htmem, hnormt⟩ :=
    stage1_package_of_smoothing263 (ε0 := ((1 / 2 : ℝ) ^ s)) hA hρ hη.le hk hθpos.le
      hloss0 (by linarith [hsmall, hθle1]) hnorm
      (fun f hf => cor710_of_isRegular262 hρ hη hηle hreg hf)
      (pow_gap263 hθpos.le hθle1 hk hloss0 hsmall)
  have hBδne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hη.le hρ)⟩
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hCne : ((bohrSet Γ ρ).image (fun b => t - b)).Nonempty :=
    hB0ne.image _
  have hstage1norm : 1 + 2 * (((1 / 2 : ℝ) ^ s) / 4) ≤ knormLoc261
      (convR260 (densR259 (bohrSet Γ (η * ρ)))
        (densR259 ((bohrSet Γ ρ).image (fun b => t - b))))
      (starDens259 A) k := by
    have e : (1 : ℝ) + 2 * (((1 / 2 : ℝ) ^ s) / 4) = 1 + ((1 / 2 : ℝ) ^ s) / 2 := by ring
    rw [e]
    exact hnormt
  obtain ⟨d, hd, hd0, hd1⟩ := d_le_of_density274 hA hdens
  set ε : ℝ := ((1 / 2 : ℝ) ^ s) / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith [hθpos]
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith [hθle1]
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith [hεpos])
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  set n : ℕ := Nstage496 s with hndef
  have hn : a ^ n < ε / 16 := by
    have h := a_pow_Nstage_lt496 (s := s)
    have e1 : ε / 2 = ((1 / 2 : ℝ) ^ s) / 8 := by rw [hεdef]; ring
    have e2 : ε / 16 = ((1 / 2 : ℝ) ^ s) / 64 := by rw [hεdef]; ring
    rw [hadef, hndef, e1, e2]
    exact h
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδne hCne hk hk'ge hεpos.le hεle1 hd
      (by exact hstage1norm)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδne (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hCne (lt_of_lt_of_le hsizepos hsizeC)
  have htrig : innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (((1 / 2 : ℝ) ^ s) / 4)) ≤ (((1 / 2 : ℝ) ^ s) / 4) / 8 := by
    calc innerExp259 (convR260 (densR259 C') (densR259 B'))
          (subInd262 A (((1 / 2 : ℝ) ^ s) / 4))
        = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
          rw [subInd_eq_sublevel263]
          congr 1
          funext x
          exact convR260_comm263 _ _ x
      _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
      _ ≤ ε / 8 := hbound
      _ = (((1 / 2 : ℝ) ^ s) / 4) / 8 := by rw [hεdef]
  exact ⟨C', B', t, d, hd0, hd1, hC'sub, hB'sub, hC'ne, hB'ne,
    htrig, hsizeB, hsizeC⟩

/-! ## §3. Sublevel Markov bound at general `εs`, `Dpar` budget, input-`k` bound -/

/-- **Markov sublevel bound at general `εs`**: `|{starDens ≤ 1+εs}| ≥
|G|·εs/(1+εs)` (Sub350 `card_negSublevel_ge275` at `εs = 1/16` gives
`|G|/17`). -/
theorem card_sublevel_ge496 {A2 : Finset G} (hA2 : A2.Nonempty) {εs : ℝ}
    (hε0 : 0 < εs) :
    (Fintype.card G : ℝ) * (εs / (1 + εs))
      ≤ ((sublevelFinset269 A2 εs).card : ℝ) := by
  classical
  set S : Finset G := sublevelFinset269 A2 εs with hSdef
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hsum : (∑ x : G, starDens259 A2 x) = (Fintype.card G : ℝ) := by
    have hexp := expectReal_starDens259 hA2
    unfold expectReal259 at hexp
    have h2 := congrArg (fun t : ℝ => (Fintype.card G : ℝ) * t) hexp
    rw [mul_inv_cancel_left₀ hGpos.ne', mul_one] at h2
    exact h2
  have hcompl : (1 + εs) * (Sᶜ.card : ℝ) ≤ ∑ x : G, starDens259 A2 x := by
    calc (1 + εs) * (Sᶜ.card : ℝ)
        = ∑ _x ∈ Sᶜ, (1 + εs : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Sᶜ, starDens259 A2 x := by
          apply Finset.sum_le_sum
          intro x hx
          have hxnot : x ∉ S := Finset.mem_compl.mp hx
          rw [hSdef, mem_sublevelFinset269] at hxnot
          push_neg at hxnot
          exact hxnot.le
      _ ≤ ∑ x : G, starDens259 A2 x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => starDens259_nonneg hA2 x)
  have hcardadd : (Sᶜ.card : ℝ) + (S.card : ℝ) = (Fintype.card G : ℝ) := by
    have h := S.card_compl_add_card
    exact_mod_cast h
  have hkey : εs * (Fintype.card G : ℝ) ≤ (1 + εs) * (S.card : ℝ) := by
    have h1 : (1 + εs) * (S.card : ℝ)
        = (1 + εs) * (Fintype.card G : ℝ) - (1 + εs) * (Sᶜ.card : ℝ) := by
      rw [← hcardadd]; ring
    rw [hsum] at hcompl
    linarith [hcompl, h1]
  rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < 1 + εs by linarith [hε0])]
  linarith [hkey]

/-- Input moment bound: `(k:ℝ) ≤ 132·(d0+2)` from Sub405's `hkt`
(Sub372 `Dpar279_pow4_le279` snippet). -/
theorem k_le_132_of_hkt496 {d0 : ℝ} {k : ℕ} (hd0 : 0 ≤ d0)
    (hkt : (k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ)) :
    (k : ℝ) ≤ 132 * (d0 + 2) := by
  have hX : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hceilX : ((Nat.ceil (d0 + 1) : ℕ) : ℝ) ≤ d0 + 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ d0 + 1 by linarith)
    linarith [h]
  have hkcast : ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ)
      = 4 * (((Nat.ceil (d0 + 1) : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  rw [hkcast] at hkt
  linarith [hkt, hceilX, hX]

/-- **`Dpar` budget at the enlarged coefficient**: with
`(k3:ℝ) ≤ 16000·(d0+2)`, `((⌈2dk3+1⌉₊+1)+2)^4 ≤ 2^60·(d0+2)^8`
(replacing `525^4` in Sub372 `Dpar279_pow4_le279`). -/
theorem Dpar_pow4_theta496 {d0 d : ℝ} {k3 : ℕ}
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hk3 : (k3 : ℝ) ≤ 16000 * (d0 + 2)) :
    (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1 : ℕ) : ℝ) + 2) ^ 4
      ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hX2 : (4 : ℝ) ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have hk3X : (k3 : ℝ) ≤ 16000 * X := by rw [hXdef]; exact hk3
  have hdk : 2 * d * (k3 : ℝ) ≤ 32000 * X ^ 2 := by
    have h2d : 2 * d ≤ 2 * X := by rw [hXdef] at *; linarith [hdle]
    have hmul := mul_le_mul h2d hk3X (Nat.cast_nonneg k3)
      (by linarith [hX] : (0 : ℝ) ≤ 2 * X)
    have heq : (2 * X) * (16000 * X) = 32000 * X ^ 2 := by ring
    linarith [hmul, heq.le]
  have hnn : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) + 1 := by
    have h1 : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg k3)
    linarith
  have hceil := Nat.ceil_lt_add_one hnn
  have hcast : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1 : ℕ)) : ℝ)
      = ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have hDp2 : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1 : ℕ) : ℝ)) + 2
      ≤ 32768 * X ^ 2 := by
    rw [hcast] at *
    linarith [hceil, hdk, hX2]
  calc ((((Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1 : ℕ) : ℝ)) + 2) ^ 4
      ≤ (32768 * X ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hDp2 4
    _ = (2 : ℝ) ^ 60 * (d0 + 2) ^ 8 := by rw [hXdef]; ring

/-! ## §4. SS51 parameters at `ε85 = 2^{-(s+7)}` -/

/-- **Dexp budget at `ε85 = 2^{-(s+7)}`, `s ≤ 8`** (Sub344 `dexp_bound274`
at `ε = 1/512`): numerator `≤ 192·C0268·D^4`, division factor
`2^{2s+16} ≤ 2^32`, total `≤ 2^62·D^4 = Css496·D^4`. -/
theorem dexp_bound_theta496 {s Dpar : ℕ} {η K : ℝ} (hs8 : s ≤ 8)
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    C0268 * (3 * Real.log (2 / η)) * (((Dpar + (s + 8) : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / ((((1 / 2 : ℝ) ^ (s + 7))) / 2) ^ 2 + 1
      ≤ Css496 * ((Dpar : ℝ) + 2) ^ 4 := by
  classical
  set D : ℝ := (Dpar : ℝ) + 2 with hDdef
  have hDge2 : (2 : ℝ) ≤ D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  obtain ⟨hlogη0, hlogηle⟩ := log_two_div_bounds271 hηpos hη1 hηge
  obtain ⟨hlogK0, hlogKle⟩ := log_two_mul_bounds271 hK1 hK
  have hp0 : (0 : ℝ) ≤ 3 * Real.log (2 / η) := by linarith
  have hp : 3 * Real.log (2 / η) ≤ 3 * D := by
    rw [hDdef]
    linarith [hlogηle]
  have hs8R : (s : ℝ) ≤ 8 := by exact_mod_cast hs8
  have hkkcast : (((Dpar + (s + 8) : ℕ)) : ℝ) = (Dpar : ℝ) + ((s : ℝ) + 8) := by
    push_cast
    ring
  have hkkle : (((Dpar + (s + 8) : ℕ)) : ℝ) ≤ 8 * D := by
    rw [hkkcast, hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith [hs8R, hnn]
  have hkk2 : (((Dpar + (s + 8) : ℕ)) : ℝ) ^ 2 ≤ 64 * D ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (((Dpar + (s + 8) : ℕ)) : ℝ))
      hkkle 2
    have heq : (8 * D) ^ 2 = 64 * D ^ 2 := by ring
    rwa [heq] at h
  have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have hnum : C0268 * (3 * Real.log (2 / η)) * (((Dpar + (s + 8) : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K)
      ≤ C0268 * (3 * D) * (64 * D ^ 2) * D :=
    prod4_le271 hC0nn le_rfl hp0 hp (by positivity) hkk2 hlogK0
      (by rw [hDdef]; exact hlogKle) hC0nn
      (by linarith [hDge2]) (by positivity)
  have hdivfac : ((((1 / 2 : ℝ) ^ (s + 7)) / 2) ^ 2)⁻¹ ≤ (2 : ℝ) ^ 32 := by
    have he : ((1 / 2 : ℝ) ^ (s + 7)) / 2 = ((2 : ℝ) ^ (s + 8))⁻¹ := by
      rw [pow_succ]
      simp
      rw [pow_succ]
      field_simp
      ring
    rw [he]
    have h2 : (((2 : ℝ) ^ (s + 8))⁻¹ ^ 2)⁻¹ = (2 : ℝ) ^ (2 * s + 16) := by
      rw [← inv_pow, inv_inv, ← pow_mul]
      congr 1
      ring
    rw [h2]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : C0268 * (3 * Real.log (2 / η)) * (((Dpar + (s + 8) : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / ((((1 / 2 : ℝ) ^ (s + 7))) / 2) ^ 2
      ≤ (C0268 * (3 * D) * (64 * D ^ 2) * D) * (2 : ℝ) ^ 32 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hnum hdivfac (by positivity)
      (by positivity : (0 : ℝ) ≤ C0268 * (3 * D) * (64 * D ^ 2) * D)
  have hC0268le : C0268 ≤ (2 : ℝ) ^ 22 := by norm_num [C0268]
  have hD4nn : (0 : ℝ) ≤ D ^ 4 := by positivity
  have hmain : (C0268 * (3 * D) * (64 * D ^ 2) * D) * (2 : ℝ) ^ 32
      ≤ 3 * (2 : ℝ) ^ 60 * D ^ 4 := by
    have h1 : C0268 * (3 * D) * (64 * D ^ 2) * D = (192 * C0268) * D ^ 4 := by ring
    rw [h1]
    have h2 : (192 * C0268) * D ^ 4 * (2 : ℝ) ^ 32
        ≤ (192 * (2 : ℝ) ^ 22) * D ^ 4 * (2 : ℝ) ^ 32 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC0268le (by norm_num)) hD4nn
    refine le_trans h2 (le_of_eq ?_)
    ring
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ 60 * D ^ 4 := by
    have hD4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD1
    calc (1 : ℝ) ≤ D ^ 4 := hD4
      _ = 1 * D ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ 60 * D ^ 4 :=
          mul_le_mul_of_nonneg_right (by norm_num) hD4nn
  calc C0268 * (3 * Real.log (2 / η)) * (((Dpar + (s + 8) : ℕ)) : ℝ) ^ 2
          * Real.log (2 * K) / ((((1 / 2 : ℝ) ^ (s + 7))) / 2) ^ 2 + 1
      ≤ 3 * (2 : ℝ) ^ 60 * D ^ 4 + 1 := by linarith [le_trans hdiv hmain]
    _ ≤ 3 * (2 : ℝ) ^ 60 * D ^ 4 + (2 : ℝ) ^ 60 * D ^ 4 := by
        linarith [hone]
    _ = Css496 * ((Dpar : ℝ) + 2) ^ 4 := by
        unfold Css496
        rw [hDdef]
        ring

/-- **Parameters at `ε85 = 2^{-(s+7)}`** (Sub330 `exists_params271` at
`1/512`): `ν = min 1 (ε85·√η)`, `k = Dpar + s + 8`. -/
theorem exists_params_theta496 {s Dpar : ℕ} {η : ℝ} (hηpos : 0 < η)
    (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η) :
    ∃ (ν : ℝ) (k : ℕ),
      0 < ν ∧ ν ≤ 1 ∧ ν ≤ ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt η
        ∧ ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ ν
        ∧ 2 * (1 / 2 : ℝ) ^ k ≤ ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt η
        ∧ k = Dpar + (s + 8) := by
  classical
  have hεpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 7) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (s + 7) ≤ 1 := by
    calc (1 / 2 : ℝ) ^ (s + 7) ≤ (1 / 2 : ℝ) ^ 0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le _)
      _ = 1 := by norm_num
  have hsqrtη : (1 / 2 : ℝ) ^ Dpar ≤ Real.sqrt η :=
    Sub316B3.sqrt_ge_pow_half268 hηge
  have hsle : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt η :=
    Real.sqrt_le_sqrt hηge
  have hs1 : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ 1 := by
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ 1 := by
      have heq : ((1 : ℝ) / (2 : ℝ) ^ Dpar) = (1 / 2 : ℝ) ^ Dpar := by
        rw [div_pow, one_pow]
      rw [heq]
      calc (1 / 2 : ℝ) ^ Dpar ≤ (1 / 2 : ℝ) ^ 0 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le _)
        _ = 1 := by norm_num
    calc Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  have hsqrtpos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηpos
  refine ⟨min 1 (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt η), Dpar + (s + 8),
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_, ?_, rfl⟩
  · exact min_le_right _ _
  · apply le_min
    · calc ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar)
          ≤ 1 * 1 := mul_le_mul hε1 hs1 (Real.sqrt_nonneg _) (by norm_num)
        _ = 1 := by ring
    · exact mul_le_mul_of_nonneg_left hsle hεpos.le
  · have hLHS : 2 * (1 / 2 : ℝ) ^ (Dpar + (s + 8))
        = (1 / 2 : ℝ) ^ Dpar * ((1 / 2 : ℝ) ^ (s + 7)) := by
      rw [pow_add]
      have h2 : 2 * (1 / 2 : ℝ) ^ (s + 8) = (1 / 2 : ℝ) ^ (s + 7) := by
        rw [pow_succ]
        ring
      calc 2 * ((1 / 2 : ℝ) ^ Dpar * (1 / 2 : ℝ) ^ (s + 8))
          = (1 / 2 : ℝ) ^ Dpar * (2 * (1 / 2 : ℝ) ^ (s + 8)) := by ring
        _ = (1 / 2 : ℝ) ^ Dpar * ((1 / 2 : ℝ) ^ (s + 7)) := by rw [h2]
    rw [hLHS]
    calc (1 / 2 : ℝ) ^ Dpar * ((1 / 2 : ℝ) ^ (s + 7))
        = ((1 / 2 : ℝ) ^ (s + 7)) * (1 / 2 : ℝ) ^ Dpar := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt η :=
          mul_le_mul_of_nonneg_left hsqrtη hεpos.le

/-- **SS51 at the local triple, `ε85 = 2^{-(s+7)}`** (Sub405 `ss_padded`
at `1/512`): via `ss51_unconditional268` at general `ε`, with the
`dexp_bound_theta496` budget. -/
theorem ss_padded_theta496 {Γ : Finset (AddChar G ℂ)} {ρη : ℝ}
    {X Y A2 V : Finset G} {Dpar s : ℕ} (hs8 : s ≤ 8)
    (hρη : 0 ≤ ρη) (hX : X.Nonempty) (_hY : Y.Nonempty)
    (hFloc : (locFloc279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).Nonempty)
    (hXleL : (X.card : ℝ)
      ≤ ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
    (hKexists : ∃ K : ℝ, 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ ((sumset265 Y (bohrSet Γ ρη)).card : ℝ) ≤ K * (Y.card : ℝ)) :
    ∃ (Dexp K : ℝ),
      Ss51Output264 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
        (L := locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V)
        (Dpar + (s + 8)) ((1 / 2 : ℝ) ^ (s + 7)) Dexp
      ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ (1 : ℝ) / (2 : ℝ) ^ Dpar
        ≤ (X.card : ℝ)
          / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ)
      ∧ Dexp ≤ Css496 * ((Dpar : ℝ) + 2) ^ 4 := by
  classical
  obtain ⟨K, hK1, hKle, hdbl⟩ := hKexists
  have hLne : (locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).Nonempty :=
    hFloc.image _
  have hLpos : (0 : ℝ) < ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) :=
    div_pos hXpos hLpos
  have hη1 : (X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hXleL
  have hεpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 7) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (s + 7) ≤ 1 := by
    calc (1 / 2 : ℝ) ^ (s + 7) ≤ (1 / 2 : ℝ) ^ 0 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.zero_le _)
      _ = 1 := by norm_num
  have hSS := ss51_unconditional268 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
    (L := locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V)
    (ε := (1 / 2 : ℝ) ^ (s + 7)) (K := K)
    (η := (X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
    (p := 3 * Real.log (2 / ((X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))))
    hρη hεpos hε1 hX hLne rfl rfl hXleL hK1 hdbl
    (kk := Dpar + (s + 8))
  have hDexp := dexp_bound_theta496 hs8 hηpos hη1 hηfit hK1 hKle
  exact ⟨_, K, hSS, hK1, hKle, hηfit, hDexp⟩

/-! ## §5. Local stage at dyadic `θ` -/

/-- **Fit from window at dyadic `θ`** (Sub405 `fit_from_window` at
`1/4`/`1/16`, with `εs = θ/4`). -/
theorem fit_from_window_theta496 {s : ℕ} {A X Y B Bδ C : Finset G} {d : ℝ} {k3 : ℕ}
    (hh : Stage2Pair269 A ((1 / 2 : ℝ) ^ s) Bδ C X Y d k3)
    (hcap : X.card ≤ (sublevelFinset269 A (((1 / 2 : ℝ) ^ s) / 4)).card)
    (hwin : ((locWindow279 X Y B).card : ℝ) ≤ (2 : ℝ) ^ 1 * (C.card : ℝ)) :
    ∃ V : Finset G, locWindow279 X Y B ⊆ V ∧
      (locFloc279 A (((1 / 2 : ℝ) ^ s) / 4) V).Nonempty ∧
      (X.card : ℝ) ≤ ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) ∧
      ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) ≤ 2 * (C.card : ℝ) ∧
      (1 : ℝ) / 2 ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1)
        ≤ (X.card : ℝ) / ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) := by
  classical
  let W := locWindow279 X Y B
  obtain ⟨V, hV, hcnt⟩ := Erdos787Analytic.Sub405Local403.Padding.pad (W := W) hcap
  have hv : locWindow279 X Y B ⊆ V := hV
  have hxpos := Finset.card_pos.mpr hh.2.2.1
  have hxc := Finset.card_le_card hh.1
  have hxp : X.card ≤ (locFloc279 A (((1 / 2 : ℝ) ^ s) / 4) V).card :=
    hcnt.symm ▸ le_max_right _ _
  have hn := Finset.card_pos.mp (hxpos.trans_le hxp)
  have hlo : (X.card : ℝ) ≤ ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) := by
    rw [card_locL279]
    exact_mod_cast hxp
  have hhi : ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ)
      ≤ (2 : ℝ) ^ 1 * (C.card : ℝ) := by
    rw [card_locL279, locFloc279, hcnt, Nat.cast_max]
    apply max_le
    · exact le_trans (by exact_mod_cast (Finset.card_le_card
        (Finset.inter_subset_right :
          sublevelFinset269 A (((1 / 2 : ℝ) ^ s) / 4) ∩ W ⊆ W)))
        hwin
    · have hxr : (X.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hxc
      linarith [Nat.cast_nonneg (α := ℝ) C.card]
  have hp : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hxpos.trans_le hxc
  have hpow := card_le_pow_mul_of_stage2_279 hhi hh.2.2.2.2.2.2 hp
  refine ⟨V, hv, hn, hlo, by simpa using hhi, ?_⟩
  have hlp : (0 : ℝ) < ((locL279 A (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hxpos) hlo
  rw [div_le_div_iff₀ (by positivity) hlp, one_mul, mul_comm (X.card : ℝ)]
  exact hpow

set_option maxHeartbeats 1600000 in
/-- **Local stage-3 at dyadic `θ = 2^{-s}`** (Sub405 `Padding.local_stage`
at `1/4`): trigger `θ/32` at sublevel `θ/4`, invariance tolerance
`ε85 = θ/128`, target `θ/16`; budget `Css496`, `2^60`, `K496`. -/
theorem local_stage_theta496 {A2 Bδ C X Y : Finset G} {Γ : Finset (AddChar G ℂ)}
    {rhoEta d d0 : ℝ} {k3 aB s : ℕ}
    (hs8 : s ≤ 8)
    (hpair : Stage2Pair269 A2 ((1 / 2 : ℝ) ^ s) Bδ C X Y d k3)
    (hd0nn : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hpow4 : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8)
    (hρpos : 0 < rhoEta) (hρ2 : rhoEta ≤ 2) (hreg : IsRegularBohr Γ rhoEta)
    (hΓpos : 0 < (Γ.card : ℝ))
    {V : Finset G}
    (hV : locWindow279 X Y (bohrSet Γ rhoEta) ⊆ V)
    (hFloc : (locFloc279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).Nonempty)
    (hXleL : (X.card : ℝ) ≤ ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
    (hfit : (1 : ℝ) / 2 ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) ≤
      (X.card : ℝ) / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
    (hYgrow : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (Bδ.card : ℝ)) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ rhoEta ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8 ∧
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) +
        4 * (2 * Css496 * (((Nat.ceil (2*d*(k3:ℝ)+1) + aB : ℕ):ℝ) + 2)^4 + 4 * Real.log 2) ∧
      rhoEta * (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2*d*(k3:ℝ)+1) + aB)))
        / (8000000 * (Γ.card : ℝ)^2 *
          (1 + (2 * Css496 * (((Nat.ceil (2*d*(k3:ℝ)+1) + aB : ℕ):ℝ) + 2)^4
            + 4 * Real.log 2))) ≤ ρ' ∧
      ∀ P : Finset G, P.Nonempty → P ⊆ bohrSet (Γ ∪ Δ) ρ' →
        ∃ (P' : Finset G) (t : G), P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
          innerExp259 (densR259 P') (subInd262 A2 (((1 / 2 : ℝ) ^ s) / 4))
            ≤ ((1 / 2 : ℝ) ^ s) / 16 := by
  classical
  obtain ⟨hXC, hYBδ, hX, hY, htrig4, hratioY, hratioX⟩ := hpair
  have htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (((1 / 2 : ℝ) ^ s) / 4)) ≤ ((1 / 2 : ℝ) ^ s) / 32 := by
    have e : ((((1 / 2 : ℝ) ^ s) / 4) / 8) = ((1 / 2 : ℝ) ^ s) / 32 := by ring
    rwa [e] at htrig4
  have hBδne : Bδ.Nonempty := by
    obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYBδ hy⟩
  have hBδpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBδne
  have hYdbl : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) * (Y.card : ℝ) :=
    card_le_pow_mul_of_stage2_279 hYgrow hratioY hBδpos
  have hLne : (locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).Nonempty :=
    hFloc.image _
  obtain ⟨Dexp, K, hSS, hK1, hKle, hηfit, hDexp⟩ :=
    ss_padded_theta496 hs8 hρpos.le hX hY hFloc hXleL hfit
      ⟨(2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB),
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), le_refl _, hYdbl⟩
  have hLpos : (0 : ℝ) < ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hX) hLpos
  obtain ⟨ν, k, hν0, hν1, hνle, hνlow, hdecay, hkEq⟩ :=
    exists_params_theta496 hηpos hηfit
  subst hkEq
  have hD263bd : 2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css496 * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2 := by linarith [hDexp]
  obtain ⟨Δ, ρ'out, _T, _X', _z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, _hsize, _hclose, hinv, _hcs, _hD263T⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γ) (ρ := rhoEta) (A := Y) (M := X)
      (L := locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V)
      (ε := (1 / 2 : ℝ) ^ (s + 7)) (ν := ν)
      (η := (X.card : ℝ)
        / ((locL279 A2 (((1 / 2 : ℝ) ^ s) / 4) V).card : ℝ))
      (D263 := 2 * Css496
        * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2)
      (Dexp := Dexp)
      (k := Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB + (s + 8))
      hρpos hρ2 hreg hΓpos hX hLne (by positivity) hν0 hν1 rfl hνle hdecay
      hSS hD263bd
  have hBsub : bohrSet (Γ ∪ Δ) ρ'out ⊆ bohrSet Γ rhoEta := by
    intro z hz
    rw [mem_bohrSet] at hz ⊢
    intro γ hγ
    have h := hz γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le, h]
  have hinv_loc : ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'out, ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (((1 / 2 : ℝ) ^ s) / 4)
            V)) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (((1 / 2 : ℝ) ^ s) / 4)
            V)) x‖
        ≤ 4 * ((1 / 2 : ℝ) ^ (s + 7)) * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))) := by
    intro t ht x
    have h := hinv t ht x
    rw [convExp_triple_swap279 (X := X) (Y := Y) (x + t),
      convExp_triple_swap279 (X := X) (Y := Y) x]
    have hscale : ((Y.card : ℝ) / (Fintype.card G : ℝ))
        * ((X.card : ℝ) / (Fintype.card G : ℝ))
        = ((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ)) := mul_comm _ _
    rw [hscale] at h
    exact h
  let D := Nat.ceil (2*d*(k3:ℝ)+1) + aB
  have hD0 : (0 : ℝ) ≤ 2*Css496*((D:ℝ)+2)^4 + 4*Real.log 2 := by
    have hl : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hCss := Css496_nonneg
    positivity
  have hden : (0:ℝ) < 8000000 * (Γ.card:ℝ)^2 *
      (1 + (2*Css496*((D:ℝ)+2)^4 + 4*Real.log 2)) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hΓpos 2)) (by linarith)
  have hu := rho'_floor_uniform271 hρpos.le hνlow hden hfloor
  have hallo := rank_allowance274 Css496_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^60)
    K496_ge_rank496 hd0nn hpow4
  refine ⟨Δ, ρ'out, hρ'pos, hρ'le, hreg', by linarith [hrank, hallo], hrank, hu, ?_⟩
  intro P hPne hPsub
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    Erdos787Analytic.Sub405Local403.Padding.stage3_translate_padded
      (εs := ((1 / 2 : ℝ) ^ s) / 4) (δ0 := ((1 / 2 : ℝ) ^ s) / 32)
      (ε85 := (1 / 2 : ℝ) ^ (s + 7))
      hV hPne hX hY hPsub hBsub (zero_mem_bohrSet hρpos.le) htrig hinv_loc
  refine ⟨P', t, hP'eq, hP'ne, ?_⟩
  have he : ((1 / 2 : ℝ) ^ s) / 32 + 4 * (1 / 2 : ℝ) ^ (s + 7)
      = ((1 / 2 : ℝ) ^ s) / 16 := by
    have h128 : (1 / 2 : ℝ) ^ (s + 7) = ((1 / 2 : ℝ) ^ s) / 128 := by
      rw [pow_add]
      norm_num
      ring
    rw [h128]
    ring
  linarith [ht, he.le]

/-! ## §6. hlog and strong-Pof at the enlarged constants -/

theorem logb_sqrt_mul_pow496 (Dpar s : ℕ) :
    Real.logb 2 (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt (1 / (2 : ℝ) ^ Dpar))
      = -((s : ℝ) + 7) - (Dpar : ℝ) / 2 := by
  have hu : (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar := by positivity
  have h1 : Real.logb 2 (1 / (2 : ℝ) ^ Dpar) = -(Dpar : ℝ) := by
    have e : (1 / (2 : ℝ) ^ Dpar) = ((2 : ℝ) ^ Dpar)⁻¹ := by rw [one_div]
    rw [e, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    simp
  have hsqrt : Real.logb 2 (Real.sqrt (1 / (2 : ℝ) ^ Dpar)) = -(Dpar : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hu, h1]
    ring
  have hpow : Real.logb 2 ((1 / 2 : ℝ) ^ (s + 7)) = -((s : ℝ) + 7) := by
    have e : (1 / 2 : ℝ) ^ (s + 7) = (((2 : ℝ) ^ (s + 7))⁻¹) := by
      simp
    rw [e, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    push_cast
    ring
  rw [Real.logb_mul (by positivity) (Real.sqrt_pos.mpr hu).ne', hsqrt, hpow]
  ring

/-- hlog explicit at `ν0 = ε85·√(2^{-Dpar})`, `ε85 = 2^{-(s+7)}`
(Sub355 `hlog_of_floor_explicit276` at `1/512`). -/
theorem hlog_of_floor_theta496 {ρ ρ' Den Rr : ℝ} {Dpar s : ℕ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hDen : 0 < Den) (hRr : 0 < Rr)
    (hfloor : ρ * (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt (1 / (2 : ℝ) ^ Dpar)) / Den ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ')
      ≤ Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 Den
        + Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + ((s : ℝ) + 7)) := by
  set ν0 : ℝ := ((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt (1 / (2 : ℝ) ^ Dpar) with hνdef
  have hu : (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar := by positivity
  have hνpos : 0 < ν0 := by
    rw [hνdef]
    positivity
  have hfloorpos : 0 < ρ * ν0 / Den := by positivity
  have hle : 2 * Real.pi * Rr / ρ' ≤ 2 * Real.pi * Rr * Den / (ρ * ν0) := by
    have h1 : 2 * Real.pi * Rr / ρ' ≤ 2 * Real.pi * Rr / (ρ * ν0 / Den) :=
      div_le_div_of_nonneg_left (by positivity) hfloorpos hfloor
    have e : 2 * Real.pi * Rr / (ρ * ν0 / Den)
        = 2 * Real.pi * Rr * Den / (ρ * ν0) := by
      rw [div_div_eq_mul_div]
    rwa [e] at h1
  have hargpos : (0 : ℝ) < 2 * Real.pi * Rr / ρ' := by
    exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRr) hρ'
  have hlogle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    hargpos hle
  have hνlog : Real.logb 2 ν0 = -((s : ℝ) + 7) - (Dpar : ℝ) / 2 := by
    rw [hνdef]
    exact logb_sqrt_mul_pow496 Dpar s
  have hsplit : Real.logb 2 (2 * Real.pi * Rr * Den / (ρ * ν0))
      = Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 Den
        + Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + ((s : ℝ) + 7)) := by
    have h2piR : (2 * Real.pi * Rr) ≠ 0 := by positivity
    rw [Real.logb_div (mul_ne_zero h2piR hDen.ne')
      (mul_ne_zero hρ.ne' hνpos.ne'),
      Real.logb_mul h2piR hDen.ne',
      Real.logb_mul hρ.ne' hνpos.ne', hνlog, one_div, Real.logb_inv]
    ring
  rw [hsplit] at hlogle
  exact hlogle

theorem Dpar_le_theta496 {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (h : ((Dpar : ℝ) + 2) ^ 4 ≤ ((2 : ℝ) ^ 15) ^ 4 * (d0 + 2) ^ 8) :
    (Dpar : ℝ) ≤ (2 : ℝ) ^ 15 * (d0 + 2) ^ 2 := by
  by_contra hgt
  push_neg at hgt
  have hX2nn : (0 : ℝ) ≤ (2 : ℝ) ^ 15 * (d0 + 2) ^ 2 := by positivity
  have hlt : (2 : ℝ) ^ 15 * (d0 + 2) ^ 2 < (Dpar : ℝ) + 2 := by linarith
  have hpowlt : ((2 : ℝ) ^ 15 * (d0 + 2) ^ 2) ^ 4 < ((Dpar : ℝ) + 2) ^ 4 :=
    pow_lt_pow_left₀ hlt hX2nn (by norm_num)
  have heq : ((2 : ℝ) ^ 15 * (d0 + 2) ^ 2) ^ 4 = ((2 : ℝ) ^ 15) ^ 4 * (d0 + 2) ^ 8 := by
    ring
  rw [heq] at hpowlt
  linarith

/-- `logb₂(1+D263) ≤ 40·X²` at `Css496 = 2^62`, budget `2^60`
(Sub393 `hDlog285_all` at `Css271`, `525^4`: `30·X²`). -/
theorem hDlog_theta496 {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8) :
    Real.logb 2 (1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2))
      ≤ 40 * (d0 + 2) ^ 2 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hCssnn : (0 : ℝ) ≤ Css496 := Css496_nonneg
  have hPnn : (0 : ℝ) ≤ ((Dpar : ℝ) + 2) ^ 4 := by positivity
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num)
  set coef : ℝ := (2 : ℝ) ^ 123 with hcoefdef
  have hcoefnn : (0 : ℝ) ≤ coef := by rw [hcoefdef]; positivity
  have hmain : 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 ≤ coef * X ^ 8 := by
    have h1 : 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4
        ≤ 2 * Css496 * ((2 : ℝ) ^ 60 * X ^ 8) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2 * Css496)
      rwa [hXdef] at hpow4
    refine le_trans h1 (le_of_eq ?_)
    unfold Css496
    rw [hcoefdef]
    ring
  have hsmall : 1 + 4 * Real.log 2 ≤ coef * X ^ 8 := by
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hX8ge1 : (1 : ℝ) ≤ X ^ 8 := by
      calc (1 : ℝ) = 1 ^ 8 := by norm_num
        _ ≤ X ^ 8 :=
            pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hX]) 8
    have hcoefge5 : (5 : ℝ) ≤ coef := by
      rw [hcoefdef]; norm_num
    calc 1 + 4 * Real.log 2 ≤ 5 := by linarith [hlog2le1]
      _ ≤ coef * 1 := by linarith [hcoefge5]
      _ ≤ coef * X ^ 8 :=
        mul_le_mul_of_nonneg_left hX8ge1 hcoefnn
  have hargpos : (0 : ℝ)
      < 1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
    have h1 : (0 : ℝ) ≤ 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) hCssnn) hPnn
    linarith [h1, hlog2nn]
  have hargle : 1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)
      ≤ 2 * (coef * X ^ 8) := by
    have h1 : (0 : ℝ) ≤ 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) hCssnn) hPnn
    linarith [hmain, hsmall, h1]
  have hlogcoef : Real.logb 2 coef = 123 := by
    rw [hcoefdef, Real.logb_pow,
      Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  have hlogspl : Real.logb 2 (2 * (coef * X ^ 8))
      = 124 + 8 * Real.logb 2 X := by
    have e1 : (2 : ℝ) * (coef * X ^ 8) = (2 : ℝ) ^ 124 * X ^ 8 := by
      rw [hcoefdef]
      ring
    rw [e1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    push_cast
    ring
  have hlogle : Real.logb 2 (1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4
        + 4 * Real.log 2))
      ≤ 124 + 8 * Real.logb 2 X :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hargpos hargle)
      hlogspl.le
  have hlogXle : Real.logb 2 X ≤ 2 * X :=
    Erdos787Analytic.Sub363DblEta3.logb2_le_two_mul278 hXpos
  have hX2ge4 : (4 : ℝ) ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have h16 : (16 : ℝ) * X ≤ 8 * X ^ 2 := by
    have h := mul_nonneg (show (0 : ℝ) ≤ 8 * X by linarith)
      (show (0 : ℝ) ≤ X - 2 by linarith)
    nlinarith [h]
  have h125 : (125 : ℝ) ≤ 32 * X ^ 2 := by linarith [hX2ge4]
  rw [hXdef] at *
  linarith [hlogle, hlogXle, h125, h16]

/-- **hlog at the enlarged constants** (Sub393 `hlog285_all` at
`525^4`/`Css271`/`1/512`): coefficient `Chlog496`. -/
theorem hlog285_theta496 {ρ ρ' rΓ Rr d0 Cρ CR Cr : ℝ} {Dpar s : ℕ}
    (hd0 : 0 ≤ d0) (hs8 : s ≤ 8)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8)
    (hρlog : Real.logb 2 (1 / ρ) ≤ Cρ * (d0 + 2) ^ 2)
    (hRlog : Real.logb 2 (2 * Real.pi * Rr) ≤ CR * (d0 + 2) ^ 2)
    (hrlog : Real.logb 2 rΓ ≤ Cr * (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hrΓ : 0 < rΓ) (hRr : 0 < Rr)
    (hfloor : ρ * (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar))
      / (8000000 * rΓ ^ 2
        * (1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ') :
    Real.logb 2 (2 * Real.pi * Rr / ρ')
      ≤ Chlog496 Cρ CR Cr * (d0 + 2) ^ 2 := by
  have hDnn : (0 : ℝ)
      ≤ 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2 := by
    have h1 : (0 : ℝ) ≤ 2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) Css496_nonneg) (by positivity)
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hDenpos : (0 : ℝ) < 8000000 * rΓ ^ 2
      * (1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) := by
    have h1 : (0 : ℝ)
        < 1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) := by
      linarith [hDnn]
    positivity
  have hexplicit := hlog_of_floor_theta496 hρ hρ' hDenpos hRr hfloor
  have hDlog := hDlog_theta496 hd0 hpow4
  have hDen := logb2_Den277 hrΓ hDnn
  have hpow15 : ((Dpar : ℝ) + 2) ^ 4 ≤ ((2 : ℝ) ^ 15) ^ 4 * (d0 + 2) ^ 8 := by
    have e : ((2 : ℝ) ^ 15) ^ 4 = (2 : ℝ) ^ 60 := by ring
    rwa [e]
  have hDparle := Dpar_le_theta496 hd0 hpow15
  have hX2ge4 : (4 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h1
    exact h1
  have hs8R : (s : ℝ) ≤ 8 := by exact_mod_cast hs8
  have hChlogEq : Chlog496 Cρ CR Cr * (d0 + 2) ^ 2
      = Cρ * (d0 + 2) ^ 2 + CR * (d0 + 2) ^ 2 + 2 * (Cr * (d0 + 2) ^ 2)
        + 16434 * (d0 + 2) ^ 2 := by
    unfold Chlog496; ring
  have hDparBound : (Dpar : ℝ) / 2 ≤ 16384 * (d0 + 2) ^ 2 := by
    calc (Dpar : ℝ) / 2 ≤ ((2 : ℝ) ^ 15 * (d0 + 2) ^ 2) / 2 := by linarith [hDparle]
      _ = 16384 * (d0 + 2) ^ 2 := by ring
  linarith [hexplicit, hDlog, hDen, hρlog, hRlog, hrlog, hDparBound,
    hX2ge4, hs8R, hChlogEq.le]

set_option maxHeartbeats 1600000 in
/-- **Strong-Pof at one produced pair, enlarged constants**
(Sub393 `hpof285_at_produced_pair` at `525^4`/`Css271`/`K63_278`):
rank `≤ Γ + K496·X^8`, size with `Chlog496 … + 1`. The `#Γ` bound is
still at `K63_278` (input), weakened to `K496` for the log coefficients
(`Rmax272` monotone, `K63_278 ≤ K496`). -/
theorem hpof285_theta496 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
    {d0 Cρ : ℝ} {Dpar s : ℕ} (hs8 : s ≤ 8)
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (hρpos : 0 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓle : (Γ.card : ℝ) ≤ (r' : ℝ))
    (hd0 : 0 ≤ d0) (hCρ : 0 ≤ Cρ)
    (hpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8)
    (hΓbound : (Γ.card : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hρlogC : Real.logb 2 (1 / ρ) ≤ Cρ * (d0 + 2) ^ 2)
    {Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ' : ℝ}
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ)
    (hfloor : ρ * (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar))
      / (8000000 * (Γ.card : ℝ) ^ 2
        * (1 + (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)))
      ≤ ρ')
    (hrank85 : ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ)
      + 4 * (2 * Css496 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2)) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
      (θ' : ∀ i, ZMod (Ns' i)),
      IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (r'' : ℝ) ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8
      ∧ ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)
          * (2 : ℝ) ^ (-(((Chlog496 Cρ (Lb272 K496 + 4) (Lb272 K496) + 1)
                * (K496 : ℝ)) * (d0 + 2) ^ 10
            + (Chlog496 Cρ (Lb272 K496 + 4) (Lb272 K496) + 1)
              * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
            + (0 : ℝ) * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  have hΓposR : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := lt_of_lt_of_le (by norm_num) hΓ1
    exact_mod_cast h
  have hrank1 : ((Γ ∪ Δ).card : ℝ) + 1
      ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8 :=
    rank_h85_283 hrank85
      (rank_allowance274 Css496_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^60)
        K496_ge_rank496 hd0 hpow4)
  have hΓbound496 : (Γ.card : ℝ) ≤ Rmax272 K496 (d0 + 2) :=
    le_trans hΓbound
      (Rmax272_mono496 (by exact_mod_cast K63_278_le_K496)
        (show (0:ℝ) ≤ d0 + 2 by linarith))
  have hrlog := logb_card285_all (K63 := K496) hd0 hΓposR hΓbound496
  have hRlog := logb_rank285_all (K63 := K496) hd0 hΓbound496 hrank1
  have hRrpos : (0 : ℝ) < (((Γ ∪ Δ).card + 1 : ℕ) : ℝ) := by positivity
  have hlog := hlog285_theta496 hd0 hs8 hpow4 hρlogC hRlog hrlog
    hρpos hρ'pos hΓposR hRrpos hfloor
  have hLbnn := Lb272_nonneg K496
  have hC0nn : 0 ≤ Chlog496 Cρ (Lb272 K496 + 4) (Lb272 K496) := by
    unfold Chlog496
    linarith [hCρ, hLbnn]
  exact pof285_pointwise hprime hinj hρpos hρle1 hΓle hd0 hC0nn
    le_rfl le_rfl (by norm_num) hρ'pos hρ'le hlog hrank1

/-! ## §7. `from_norm` at dyadic `θ` -/

set_option maxHeartbeats 4800000 in
/-- **Sub405 `Padding.from_norm` at dyadic `θ = 2^{-s}`** (`2 ≤ s ≤ 8`):
smoothing scale `u = θ/(400|Γ|)`, radius floor
`ρ·θ²/(4·(400|Γ|)²) ≤ t`, cap hypothesis
`|Bohr(Γ,ρ)| ≤ |G|·θ/(4+θ)`, trigger `1+θ ≤ knorm_k`. -/
theorem from_norm_theta496 {s : ℕ} (hs2 : 2 ≤ s) (hs8 : s ≤ 8)
    {A : Finset G} {Γ : Finset (AddChar G ℂ)} {ρ d0 : ℝ} {k : ℕ}
    (hA : A.Nonempty) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hg : 1 ≤ Γ.card)
    (hreg : IsRegularBohr Γ ρ)
    (hcap : ((bohrSet Γ ρ).card : ℝ)
      ≤ (Fintype.card G : ℝ) * (((1 / 2 : ℝ) ^ s) / (4 + ((1 / 2 : ℝ) ^ s))))
    (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤ (A.card : ℝ) / (Fintype.card G : ℝ))
    (hk : 1 ≤ k) (hkt : (k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ))
    (hnorm : 1 + (1 / 2 : ℝ) ^ s ≤ knormLoc261 (starDens259 (bohrSet Γ ρ)) (starDens259 A) k) :
    ∃ (D : ℕ) (t : ℝ) (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      ((D : ℝ) + 2) ^ 4 ≤ (2 : ℝ) ^ 60 * (d0 + 2) ^ 8 ∧
      ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * (Γ.card : ℝ)) ^ 2) ≤ t ∧ t ≤ ρ ∧
      0 < ρ' ∧ ρ' ≤ t ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8 ∧
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) +
        4 * (2 * Css496 * ((D : ℝ) + 2) ^ 4 + 4 * Real.log 2) ∧
      t * (((1 / 2 : ℝ) ^ (s + 7)) * Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ D))
        / (8000000 * (Γ.card : ℝ) ^ 2 *
          (1 + (2 * Css496 * ((D : ℝ) + 2) ^ 4 + 4 * Real.log 2))) ≤ ρ' ∧
      ∀ P : Finset G, P.Nonempty → P ⊆ bohrSet (Γ ∪ Δ) ρ' →
        ∃ (P' : Finset G) (z : G), P' = P.image (fun p => p + z) ∧ P'.Nonempty ∧
          innerExp259 (densR259 P') (subInd262 A (((1 / 2 : ℝ) ^ s) / 4))
            ≤ ((1 / 2 : ℝ) ^ s) / 16 := by
  classical
  have hθpos : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
  have hθle14 : (1 / 2 : ℝ) ^ s ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
      _ = 1 / 4 := by norm_num
  have hgr : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hg
  have hgp : (0 : ℝ) < (Γ.card : ℝ) := by linarith
  let u : ℝ := ((1 / 2 : ℝ) ^ s) / (400 * (Γ.card : ℝ))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    rw [div_le_one (by positivity : (0:ℝ) < 400 * (Γ.card:ℝ))]
    linarith [hθle14, hgp]
  have hu2 : 2 * u ≤ 1 / (100 * (Γ.card : ℝ)) := by
    have e : 2 * u = ((1 / 2 : ℝ) ^ s) / (200 * (Γ.card : ℝ)) := by
      unfold u
      field_simp
      ring
    rw [e]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 200 * (Γ.card:ℝ))
      (by positivity : (0:ℝ) < 100 * (Γ.card:ℝ))]
    nlinarith [hθle14, hgp]
  have hu3 : 100 * u * (Γ.card : ℝ) = ((1 / 2 : ℝ) ^ s) / 4 := by
    unfold u
    field_simp
    ring
  have hule : u * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hu1
  obtain ⟨b, hb0, hb1, hbreg⟩ := exists_isRegularBohr_dilate
    (Γ := Γ) (ρ := u * ρ) (by positivity) (by linarith [hu1, hρ1, hρ])
  have hb : 0 < b := (by positivity : 0 < u * ρ / 2).trans_le hb0
  let η := b / ρ
  have heta : 0 < η := div_pos hb hρ
  have heq : η * ρ = b := div_mul_cancel₀ _ hρ.ne'
  have he : η ≤ u := (div_le_iff₀ hρ).mpr hb1
  have hes : 100 * η * (Γ.card : ℝ) ≤ ((1 / 2 : ℝ) ^ s) / 4 := by
    rw [← hu3]
    have h1 : η * (Γ.card : ℝ) ≤ u * (Γ.card : ℝ) :=
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 100 by norm_num)
    linarith [h2]
  have hηle100 : η ≤ 1 / (100 * (Γ.card : ℝ)) := by linarith [he, hu2, hu.le]
  obtain ⟨X, Y, c0, d, hd, hdle, hpair⟩ :=
    regular_pair_dyadic496 hA hρ.le heta hes hηle100 hk hreg hdens hnorm
  rw [heq] at hpair
  have hub : u * b ≤ b := mul_le_of_le_one_left hb.le hu1
  obtain ⟨t, ht0, ht1, htreg⟩ := exists_isRegularBohr_dilate
    (Γ := Γ) (ρ := u * b) (by positivity) (by linarith [hu1, hb1, hule, hρ1])
  have ht : 0 < t := (by positivity : 0 < u * b / 2).trans_le ht0
  have htr : t ≤ ρ := ht1.trans (hub.trans (hb1.trans hule))
  have htl : ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * (Γ.card : ℝ)) ^ 2) ≤ t := by
    calc ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * (Γ.card : ℝ)) ^ 2)
        = u * (u * ρ / 2) / 2 := by
          unfold u
          field_simp
          ring
      _ ≤ u * b / 2 := by
          have h := mul_le_mul_of_nonneg_left hb0 hu.le
          linarith [h]
      _ ≤ t := ht0
  have hYgrow : ((sumset265 Y (bohrSet Γ t)).card : ℝ)
      ≤ (2 : ℝ) ^ 1 * ((bohrSet Γ b).card : ℝ) := by
    have hs : bohrSet Γ t ⊆ bohrSet Γ (u * b) := by
      intro z hz
      rw [mem_bohrSet] at hz ⊢
      exact fun γ hγ => (hz γ hγ).trans ht1
    have hsub := bohr_sum_subset269 hpair.2.1 hs
    rw [show b + u * b = (1 + u) * b by ring] at hsub
    exact (show ((sumset265 Y (bohrSet Γ t)).card : ℝ)
        ≤ ((bohrSet Γ ((1 + u) * b)).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans
      (Erdos787Analytic.Sub405Local403.Padding.reg_step hbreg hu
        (by linarith [hu2, hu.le]) (by linarith [hu3, hθle14]))
  have hcard : ((bohrSet Γ ρ).image (fun a => c0 - a)).card = (bohrSet Γ ρ).card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact sub_right_injective hxy
  -- Moment-order bound for `k3 = max k (Nstage496 s)`.
  have hk132 : (k : ℝ) ≤ 132 * (d0 + 2) := k_le_132_of_hkt496 hd0 hkt
  have hNle : Nstage496 s ≤ 30720 := by
    unfold Nstage496
    calc (s + 7) * 2 ^ (s + 3) ≤ 15 * 2 ^ 11 :=
          Nat.mul_le_mul (by omega) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = 30720 := by norm_num
  have hk3le : ((max k (Nstage496 s) : ℕ) : ℝ) ≤ 16000 * (d0 + 2) := by
    push_cast
    apply max_le_iff.mpr
    constructor
    · linarith [hk132, hd0]
    · have hN : ((Nstage496 s : ℕ) : ℝ) ≤ 30720 := by exact_mod_cast hNle
      linarith [hN, hd0]
  have hxcap : X.card ≤ (sublevelFinset269 A (((1 / 2 : ℝ) ^ s) / 4)).card := by
    have efrac : ((1 / 2 : ℝ) ^ s) / (4 + ((1 / 2 : ℝ) ^ s))
        = (((1 / 2 : ℝ) ^ s) / 4) / (1 + ((1 / 2 : ℝ) ^ s) / 4) := by
      field_simp
    rw [efrac] at hcap
    have hF := hcap.trans (card_sublevel_ge496 hA
      (show (0:ℝ) < ((1 / 2 : ℝ) ^ s) / 4 by positivity))
    have hxR : (X.card : ℝ)
        ≤ ((sublevelFinset269 A (((1 / 2 : ℝ) ^ s) / 4)).card : ℝ) := by
      have h1 : (X.card : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
        have h2 := Finset.card_le_card hpair.1
        rw [hcard] at h2
        exact_mod_cast h2
      exact le_trans h1 hF
    exact_mod_cast hxR
  have hy : Y ⊆ bohrSet Γ (η * ρ) := by rw [heq]; exact hpair.2.1
  have hw := Erdos787Analytic.Sub405Local403.Padding.window_flexible hreg heta
    (by linarith [he, hu2]) (by linarith [hes, hθle14]) hpair.1 hy
    (t := t) (by rw [heq]; exact ht1.trans hub)
  rw [heq] at hy
  rw [← hcard] at hw
  obtain ⟨V, hv, hn, hXle, _, hf⟩ := fit_from_window_theta496 hpair hxcap hw
  have hD := Dpar_pow4_theta496 hd0 hd hdle hk3le
  obtain ⟨Δ, ρ', hp, hpt, hreg', hrank, hr85, hfloor, htrans⟩ :=
    local_stage_theta496 hs8 hpair hd0 hd hdle hD ht (by linarith [htr, hρ1]) htreg hgp
      hv hn hXle hf hYgrow
  exact ⟨_, t, Δ, ρ', hD, htl, htr, hp, hpt, hreg', hrank, hr85, hfloor, htrans⟩

/-! ## §8. Radius log at `t`, and the `1/2048` volume cap -/

/-- **Radius log after two `θ`-dilations** (Sub405 `Rho.rho_local` at
`u = 1/(1600g)`): `logb₂(1/t) ≤ Crho496·X²` from
`ρ·θ²/(4·(400g)²) ≤ t`, `θ ≥ 1/256`. -/
theorem rho_local_theta496 {ρ t d0 g : ℝ} {s : ℕ}
    (hd0 : 0 ≤ d0) (hg : 0 < g) (hr : 0 < ρ)
    (hθge : (1 / 256 : ℝ) ≤ (1 / 2 : ℝ) ^ s)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (Lb272 K63_278 + 11) * (d0 + 2) ^ 2)
    (ht : ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * g) ^ 2) ≤ t)
    (hgmax : g ≤ Rmax272 K63_278 (d0 + 2)) :
    Real.logb 2 (1 / t) ≤ Crho496 * (d0 + 2) ^ 2 := by
  have hθpos : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hθ2 : (1 / 65536 : ℝ) ≤ ((1 / 2 : ℝ) ^ s) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 / 256 by norm_num) hθge 2
    norm_num at h
    exact h
  have hub : (1 : ℝ) / t ≤ ((1 : ℝ) / ρ) * ((2 : ℝ) ^ 36 * g ^ 2) := by
    calc (1 : ℝ) / t ≤ (1 : ℝ) / (ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * g) ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) ht
      _ = (1 : ℝ) / ρ * (4 * (400 * g) ^ 2 / ((1 / 2 : ℝ) ^ s) ^ 2) := by
          field_simp
      _ ≤ (1 : ℝ) / ρ * ((2 : ℝ) ^ 36 * g ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity : (0:ℝ) < ((1 / 2 : ℝ) ^ s) ^ 2)]
          have h1 : (640000 : ℝ) * g ^ 2 ≤ (2 : ℝ) ^ 36 * g ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hθ2
              (show (0:ℝ) ≤ (2 : ℝ) ^ 36 * g ^ 2 by positivity)
            have heq : (2 : ℝ) ^ 36 * g ^ 2 * (1 / 65536) = (2 : ℝ) ^ 20 * g ^ 2 := by
              ring
            have h2 : (640000 : ℝ) * g ^ 2 ≤ (2 : ℝ) ^ 20 * g ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hg.le 2)
            have h3 : (2 : ℝ) ^ 20 * g ^ 2
                ≤ (2 : ℝ) ^ 36 * g ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 := by
              rw [← heq]
              exact hmul
            linarith [h2, h3]
          have heq2 : 4 * (400 * g) ^ 2 = 640000 * g ^ 2 := by ring
          rw [heq2]
          -- goal after `div_le_iff₀`: `640000 * g^2 ≤ 2^36 * g^2 * θ^2`
          linarith [h1]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 1 / t) hub
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hh
  push_cast at hh
  have hX : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hlogg : Real.logb 2 g ≤ Lb272 K63_278 * (d0 + 2) :=
    (Real.logb_le_logb_of_le (by norm_num) hg hgmax).trans
      (logb2_Rmax272_le K63_278 hX)
  have hLbX : Lb272 K63_278 * (d0 + 2) ≤ Lb272 K63_278 * (d0 + 2) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (Lb272_nonneg K63_278)
    calc d0 + 2 = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_right₀ hX (by norm_num)
  have hX2ge4 : (4 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h
    exact h
  unfold Crho496 at *
  linarith [hh, hρlog, hlogg, hLbX, hX2ge4, Lb272_nonneg K63_278]

/-- **Volume cap `1/2048`** (Sub367 `eta_upper_of_scaled` strengthened
from `/17` to `/2048` via `volume` at `b = 11`, `r ≥ 1`). -/
theorem bohr_card_le_2048_496 {r' : ℕ} {Ns' m : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)] {δ : ℝ}
    (hr : 1 ≤ r') (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 1024)
    (hn : ∀ i, 3 ≤ δ * (Ns' i : ℝ)) (hm : ∀ i, m i ≤ shrunkM265 δ Ns' i) :
    ((doubledCube263 Ns' m).card : ℝ)
      ≤ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) / 2048 := by
  have hvol := Erdos787Analytic.Sub367Eta.volume
    (scaled_sides hδ hd hn hm) (Finset.Subset.refl (doubledCube263 Ns' m))
  have h17 : (2048 : ℕ) ≤ (2 : ℕ) ^ (11 * r') := by
    calc (2048 : ℕ) = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ (11 * r') :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 11 hr)
  have h : (2048 : ℝ) * ((doubledCube263 Ns' m).card : ℝ)
      ≤ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) := by
    have hnat : 2048 * (doubledCube263 Ns' m).card
        ≤ Fintype.card (∀ i, ZMod (Ns' i)) :=
      (Nat.mul_le_mul_right _ h17).trans hvol
    exact_mod_cast hnat
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2048), mul_comm]
  exact h

/-! ## §9. Density increment at dyadic `θ`, then at real `θ ∈ [1/256, 1/4]` -/

set_option maxHeartbeats 1600000 in
/-- **Density increment at dyadic `θ = 2^{-s}`, `2 ≤ s ≤ 8`**
(Sub405 `Local.density_increment` at `θ = 1/4`): trigger
`1+θ ≤ knormLoc261 (Bohr⋆) (A2⋆) k` gives a proper progression
`P ⊆ Bohr` translate with rank `≤ |Γ| + K496·(d0+2)^8`, size loss at
`localCoeff496`, and density gain `(1 + θ/8)`. -/
theorem density_increment_dyadic496 {r' : ℕ} {Ns' m : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ δ rn : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} {k s : ℕ}
    (hs2 : 2 ≤ s) (hs8 : s ≤ 8)
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) (hinj : Function.Injective Ns')
    (hA : A2.Nonempty) (hk : 1 ≤ k)
    (hkt : (k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ))
    (hreg : IsRegularBohr Γ ρ) (hρfloor : δ / 12 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓcard : Γ.card = r')
    (hrank : (r' : ℝ) ≤ rn) (hrn : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hδeq : δ = (1 / 512) / (2 * rn))
    (hlarge : ∀ i, 3 ≤ δ * (Ns' i : ℝ))
    (hm : ∀ i, m i ≤ shrunkM265 δ Ns' i) (hB : doubledCube263 Ns' m = bohrSet Γ ρ)
    (hd0 : 0 ≤ d0) (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤
      (A2.card : ℝ) / (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ))
    (hnorm : 1 + (1 / 2 : ℝ) ^ s ≤ knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k) :
    ∃ P : Finset (∀ i, ZMod (Ns' i)), ∃ rprog : ℕ,
      ∃ θv : ∀ i, ZMod (Ns' i), IsProperProg262 P rprog
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θv)
      ∧ (rprog : ℝ) ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8
      ∧ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) *
        (2 : ℝ) ^ (-((localCoeff496 * (K496 : ℝ)) * (d0 + 2) ^ 10
          + localCoeff496 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1))) ≤ (P.card : ℝ)
      ∧ (1 + ((1 / 2 : ℝ) ^ s) / 8) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
        ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  have hg : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hΓ1
  have hgg : (Γ.card : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hΓcard.le
  have hΓmax := hgg.trans (hrank.trans hrn)
  have hrn1 : (1 : ℝ) ≤ rn := hg.trans (hgg.trans hrank)
  have hrp : 0 < rn := by linarith
  have hd : 0 < δ := by rw [hδeq]; positivity
  have hδ : δ ≤ 1 / 1024 := by
    rw [hδeq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * rn)]
    linarith
  have hρpos : 0 < ρ := by linarith
  have hθge : (1 / 256 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
    calc (1 / 256 : ℝ) = (1 / 2 : ℝ) ^ 8 := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ s :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs8
  have hcapθ : ((bohrSet Γ ρ).card : ℝ)
      ≤ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ)
        * (((1 / 2 : ℝ) ^ s) / (4 + ((1 / 2 : ℝ) ^ s))) := by
    have h2048 := bohr_card_le_2048_496 (hΓ1.trans hΓcard.le) hd.le hδ hlarge hm
    rw [hB] at h2048
    have hfrac : (1 : ℝ) / 2048 ≤ ((1 / 2 : ℝ) ^ s) / (4 + ((1 / 2 : ℝ) ^ s)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)
        (by positivity : (0 : ℝ) < 4 + ((1 / 2 : ℝ) ^ s))]
      nlinarith [hθge]
    calc ((bohrSet Γ ρ).card : ℝ)
        ≤ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) / 2048 := h2048
      _ = (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) * (1 / 2048) := by ring
      _ ≤ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ)
            * (((1 / 2 : ℝ) ^ s) / (4 + ((1 / 2 : ℝ) ^ s))) :=
          mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
  obtain ⟨D, t, Δ, ρ', hpow, hslow, hsle, hp, hps, _hreg', hrankK, hr85, hf, hall⟩ :=
    from_norm_theta496 hs2 hs8 hA hρpos hρle1 hΓ1 hreg hcapθ hd0 hdens hk hkt hnorm
  have hρlog := Erdos787Analytic.Sub405Local403.Rho.rho_at_adjusted hd0 hd hrp
    hρfloor.le hδeq hrn
  have hslog := rho_local_theta496 hd0 (by linarith : (0 : ℝ) < (Γ.card : ℝ))
    hρpos hθge hρlog hslow hΓmax
  have hcoef : 0 ≤ Crho496 := by
    unfold Crho496
    have h := Lb272_nonneg K63_278
    linarith [h]
  have htpos : 0 < t :=
    lt_of_lt_of_le (by positivity : (0:ℝ)
      < ρ * ((1 / 2 : ℝ) ^ s) ^ 2 / (4 * (400 * (Γ.card : ℝ)) ^ 2)) hslow
  obtain ⟨P, rprog, θ', hprog, hPne, hPsmall, hPsubS, hrankP, hsize⟩ :=
    hpof285_theta496 hs8 hprime hinj htpos (hsle.trans hρle1)
      hΓ1 hgg hd0 hcoef hpow hΓmax hslog hp hps hf hr85
  have hPsub : P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') := by
    refine hPsubS.trans (Finset.image_mono _ ?_)
    intro a ha
    rw [mem_bohrSet] at ha ⊢
    exact fun γ hγ => (ha γ hγ).trans hsle
  obtain ⟨P', ttrans, hP'eq, hP'ne, hP'inner⟩ := hall P hPne hPsmall
  have hθle14 : (1 / 2 : ℝ) ^ s ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
      _ = 1 / 4 := by norm_num
  have hP'inner' : innerExp259 (densR259 P') (subInd262 A2 (((1 / 2 : ℝ) ^ s) / 4))
      ≤ (((1 / 2 : ℝ) ^ s) / 4) / 4 := by
    have e : (((1 / 2 : ℝ) ^ s) / 4) / 4 = ((1 / 2 : ℝ) ^ s) / 16 := by ring
    rw [e]
    exact hP'inner
  have hstar := inner_star_ge_of_inner_ind_le262 hA hP'ne
    (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ s) / 4 by positivity)
    (by linarith [hθle14]) hP'inner'
  have heq8 : (((1 / 2 : ℝ) ^ s) / 4) / 2 = ((1 / 2 : ℝ) ^ s) / 8 := by ring
  obtain ⟨b, _hbA, hb⟩ := exists_translate_density_ge262 hA hP'ne
    (η := ((1 / 2 : ℝ) ^ s) / 8) (by rw [← heq8]; exact hstar)
  have hprog' : IsProperProg262 P' rprog := by
    rw [hP'eq]
    exact hprog.translate262 ttrans
  have hcP' : (P'.card : ℝ) = (P.card : ℝ) := by
    rw [hP'eq]
    exact_mod_cast card_image_add262 P ttrans
  have hcP'' : ((P'.image (fun p => p + b)).card : ℝ) = (P'.card : ℝ) := by
    exact_mod_cast card_image_add262 P' b
  have hP''ne : (P'.image (fun p => p + b)).Nonempty := hP'ne.image _
  have hP''pos : (0 : ℝ) < ((P'.image (fun p => p + b)).card : ℝ) :=
    cardA_posR259 hP''ne
  have hGpos : (0 : ℝ) < (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) :=
    cardG_posR259 (G := ∀ i, ZMod (Ns' i))
  refine ⟨P'.image (fun p => p + b), rprog, θ' + (ttrans + b),
    hprog'.translate262 b, ?_, hrankP, ?_, ?_⟩
  · rw [hP'eq]
    exact prog_subset_translate262 hPsub
  · rw [hcP'', hcP']
    unfold localCoeff496
    simp only [zero_mul, add_zero] at hsize
    exact hsize
  · rw [← mul_div_assoc, div_le_div_iff₀ hGpos hP''pos, hcP'']
    exact hb

set_option maxHeartbeats 1600000 in
/-- **Density increment at real `θ ∈ [1/256, 1/4]`**: apply the dyadic
form at `θ_s = 2^{-s} ∈ (θ/2, θ]` (`s = Nat.find`, `2 ≤ s ≤ 8`), gain
`(1 + θ/16)`. Rank/size bounds are the dyadic ones (`K496`,
`localCoeff496`), independent of `θ`. -/
theorem density_increment_theta496 {r' : ℕ} {Ns' m : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ δ rn θ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} {k : ℕ}
    (hθge : (1 / 256 : ℝ) ≤ θ) (hθle : θ ≤ 1 / 4)
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) (hinj : Function.Injective Ns')
    (hA : A2.Nonempty) (hk : 1 ≤ k)
    (hkt : (k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ))
    (hreg : IsRegularBohr Γ ρ) (hρfloor : δ / 12 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓcard : Γ.card = r')
    (hrank : (r' : ℝ) ≤ rn) (hrn : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hδeq : δ = (1 / 512) / (2 * rn))
    (hlarge : ∀ i, 3 ≤ δ * (Ns' i : ℝ))
    (hm : ∀ i, m i ≤ shrunkM265 δ Ns' i) (hB : doubledCube263 Ns' m = bohrSet Γ ρ)
    (hd0 : 0 ≤ d0) (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤
      (A2.card : ℝ) / (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ))
    (hnorm : 1 + θ ≤ knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k) :
    ∃ P : Finset (∀ i, ZMod (Ns' i)), ∃ rprog : ℕ,
      ∃ θv : ∀ i, ZMod (Ns' i), IsProperProg262 P rprog
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θv)
      ∧ (rprog : ℝ) ≤ (Γ.card : ℝ) + (K496 : ℝ) * (d0 + 2) ^ 8
      ∧ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) *
        (2 : ℝ) ^ (-((localCoeff496 * (K496 : ℝ)) * (d0 + 2) ^ 10
          + localCoeff496 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1))) ≤ (P.card : ℝ)
      ∧ (1 + θ / 16) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
        ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  have hθpos : (0 : ℝ) < θ := by linarith [hθge]
  have hex8 : ((1 / 2 : ℝ) ^ 8) ≤ θ := by
    have e : (1 / 2 : ℝ) ^ 8 = 1 / 256 := by norm_num
    rw [e]
    exact hθge
  have hex : ∃ s : ℕ, ((1 / 2 : ℝ) ^ s) ≤ θ := ⟨8, hex8⟩
  set s : ℕ := Nat.find hex with hsdef
  have hs_spec : ((1 / 2 : ℝ) ^ s) ≤ θ := Nat.find_spec hex
  have hs8 : s ≤ 8 := Nat.find_min' hex hex8
  have hs2 : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have hge12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 1 := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ s :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hs_spec, hge12, hθle]
  have hθlt : θ < 2 * ((1 / 2 : ℝ) ^ s) := by
    have hmin := Nat.find_min hex (show s - 1 < s by omega)
    push_neg at hmin
    have e : ((1 / 2 : ℝ) ^ (s - 1)) = 2 * ((1 / 2 : ℝ) ^ s) := by
      conv_rhs => rw [← show s - 1 + 1 = s by omega, pow_succ]
      ring
    rw [e] at hmin
    exact hmin
  have hnorm' : 1 + (1 / 2 : ℝ) ^ s ≤ knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k := by
    linarith [hs_spec, hnorm]
  obtain ⟨P, rprog, θv, hprog, hPsub, hrankP, hsize, hgain⟩ :=
    density_increment_dyadic496 hs2 hs8 hprime hinj hA hk hkt hreg hρfloor hρle1
      hΓ1 hΓcard hrank hrn hδeq hlarge hm hB hd0 hdens hnorm'
  refine ⟨P, rprog, θv, hprog, hPsub, hrankP, hsize, ?_⟩
  have hGpos : (0 : ℝ) < (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) := by positivity
  have hApos : (0 : ℝ) ≤ (A2.card : ℝ) / (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) := by
    positivity
  calc (1 + θ / 16) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
      ≤ (1 + ((1 / 2 : ℝ) ^ s) / 8) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [hθlt.le]) hApos
    _ ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := hgain

#print axioms density_increment_dyadic496
#print axioms density_increment_theta496
#print axioms kprime_lower_bound496
#print axioms kprime_ge_61440_at_512496
#print axioms localCoeff496_le

end

end Erdos787Analytic.Sub557ThetaKM
