import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub474Vol
import Erdos787Analytic.Sub473Coset

/-!
# Sub476 — Sharp ledger verdicts for the available Row-gain forms

Scratch only: `C:\Temp\opencode\sub476_ledger.lean`.
Namespace `Erdos787Analytic.Sub481Ledger`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub476_ledger.lean` (retry once).
No edits under `proofs/`. No `sorry`.

## Parameters (tree-verbatim)

* `Dd k = 2^30 · (C2 k)^6 · (3k/2)^13`, `C2 k = ⌈115200·C1²·k^28⌉₊`,
  `C1 = 2^36·(3/2)^13` (`Sub69MdblBound`, TuranConflict:19648-19658).
  Hence `Dd ≍ k^181`: §1 proves `k^181 ≤ Dd k ≤ 2^739·k^181` (`k≥1`)
  and `Dd k ≤ k^200` eventually.
* Config density floor (`Sub437Scaled435.Config`, Sub462 `Init460`):
  `α ≥ 1/(17·Dd(k)^4)`.  §1: `α ≥ cA476·k^{-724}` with
  `cA476 = (17·2^2956)⁻¹` (since `181·4 = 724`), i.e.
  `log(1/α) = O(log k)` with exponent `724` (tree form:
  `log α⁻¹ ≤ 4000·H442 k`, Sub447 `log_alpha_inv_le442`).
* `H442 k = log(2k)+1`, `eps452 k = 1/(9216k²)` (trim `εs`),
  `deltac452 k = 1/(92160000k³)` (the `δB` floor of Sub454 `ledger452`).
* Config threshold (`oneThirteenthThreshold`, OneThirteenthScale:40):
  `exp(C·k^13·H^9)`.  Budget below: `budget476 C k = C·k^13·H^9`.

## Available gain forms audited

(G1) **αδB unscaled (Sub446 `cor442_proved`)**:
`min(ε²·α·δB, 1/16) ≤ τE²`, Row factor `1+min(...)/2`.
Floored at `α = alphaPoly476 k = cA·k^{-724}`, `δB = deltac452 k`:
gain `= cGainDelta476·k^{-731}` (`731 = 4+724+3`), §3.
Floored at `δB = alphaPoly` instead (both densities at the Config
floor): gain `= cGainSq476·k^{-1452}` (`1452 = 4+2·724`); the
`α^{-2}` part alone is `k^{1448}`, §3 `stepsScale_alphaSq_ge_1448`.
(G2) **Coset `α_B·E` (Sub473 corrected form, modulo its named
`ParsevalCentred471`)**: `E ≥ inSum²·α_B·δB`, `inSum ≥ εs/2` gives
gain `≥ α_B²·δB·εs²/4` (algebra §4).  With the Terminal460 floor
`α_B ≥ exp(-Cinit452·H²)`, `Cinit452 = 20001` (assumed, not proved:
Sub462 `Terminal460` is a hypothesis; Sub472 shows the StepSpec
coherence obstructions): gain
`= cGainCoset476·exp(-40002H²)·k^{-7}`, steps scale
`≥ exp(20001H²)·k^{1448}` eventually (§4; the `k^{1448}` is absorbed
by `exp(cH²)`, superpolynomial).  With the polynomial floor
`α_B ≥ alphaPoly` instead: gain `= c·k^{-1455}`.
(G3) **TauE460 form (Sub462, benchmark)**: gain
`c460·ε²·(α_{X'}/γ)`; under comparability `γ ≤ 2α_{X'}` this is
`≳ ε² ≈ k^{-4}` (exponent `e=4`), steps `≤ Csteps460·k⁴·H` per
coordinate (Sub462 `row_count460`, cited §5).  *False as stated*
(Sub475 `not_tauE471`: `¬TauE460` on `ZMod 4`); §5 is the
conditional benchmark `would fit`.

## Per-step costs

Row insert: rank `+1`; volume shrink `|B'| ≤ |B|/2` for active `χ`
(Sub474 `volStep471_proved`, `/10` is false there); log-radius
increment `log ρ'⁻¹ ≤ log ρ⁻¹ + 2log τ⁻¹ + 2log|Γ| + log(1+T) + 21`
(Sub462 `floor_step_log_inv_le460`, `T = 2log(2|B|/|X|)+2log2`).
Both cited verbatim in §5.  `T ≤ O(log(1/α)+log|Γ|)` (density floors
above), `log(1/τE) = (1/2)log(1/gain)`, so for polynomial gains the
per-step increment is `O(H)` uniformly, hence `≤ H²` eventually
(`A·H ≤ H²` once `H ≥ A`).  Total log-cost scale is therefore
modelled as `stepsScale · H²`, exactly the `steps·H²` form of the
assignment; `cum_log_inv_le460` (Sub462) telescopes the increments.

## Verdicts proved (§2–§6, all `∃k0 ∀k≥k0` unless stated)

* **Threshold exponent.**  For cost `A·k^e·H³` (`steps ≈ k^e·H` from
  gain `k^{-e}` times per-step `H²`): if `e ≤ 13` it is
  `≤ C·k^13H^9` eventually for every `C>0`; if `e ≥ 14` the budget
  is `<` cost eventually for every `C≥0`.  Hence **`e_max = 13`**
  (§2, `emax13_476`; uses `H^6 = o(k)`, proved via triple sqrt).
* **(i)** `stepsScale` for (G1) is `≍ k^{731}·H` (resp. `k^{1452}·H`
  in the `α²` floor, `≥ c·k^{1448}·H`), and
  `budget < stepsScale·H²` eventually for every `C≥0` (§3).
  `731 > 13` (resp. `1452 > 13`): already fatal, polynomially.
* **(ii)** For (G2), `stepsScale ≥ exp(20001H²)·k^{1448}` eventually
  and `budget < stepsScale·H²` eventually for every `C≥0` (§4).
* **(iii)** (G3) would fit: total steps `O(k^5H)`, cost
  `O(k^5H·H²) ≤ C·k^13H^9` eventually (§5, `e=4≤13=e_max`).

**Conclusion.**  Under the available gains (G1)–(G2), `Config C k`
(Sub437: threshold `exp(C·k^13H^9)`, density `1/(17Dd^4)`) is
**NOT reachable by the 435 iterator** with these gains: the
ledger-certified steps/cost scale from (G1)–(G2) exceeds every
budget `C·k^13H^9` eventually (§6, `config_not_reachable476`).
Required: gain exponent `e ≤ e_max = 13`.  Nota bene on direction:
`stepsScale` is the bound the ledger-fin/count argument certifies
from the floored gain (`n ≤ stepsScale`, §3 `row_steps476`); the
verdict is that *this certified scale* does not fit the Config
budget — the same convention as Sub464 `row_count464_exp` /
Sub475 `budget_lt471`.  §3 also proves the abstract sharpness
lower bound (`steps_ge_of_gain_le476`): for constant-gain
sequences saturating the floor, `n ≥ log(T/A)/g`, so the exponent
in `stepsScale` cannot be improved from the gain floor alone.
-/

open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub69MdblBound
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub481Ledger

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-! ## §0. Constants and scale functions -/

/-- `cA476 = (17·2^2956)⁻¹`: the constant in `α ≥ cA476·k^{-724}`
(from `Dd ≤ 2^739·k^181`). -/
noncomputable def cA476 : ℝ := (17 * (2 : ℝ) ^ 2956)⁻¹

/-- Polynomial α-floor: `cA476 / k^724`. -/
noncomputable def alphaPoly476 (k : ℕ) : ℝ := cA476 / (k : ℝ) ^ 724

/-- Gain constant of (G1) with `δB = deltac452`: `eps²·alphaPoly·deltac
= cGainDelta476·k^{-731}`. -/
noncomputable def cGainDelta476 : ℝ := cA476 / ((9216 : ℝ) ^ 2 * 92160000)

/-- Gain constant of (G1) in `α²` floor: `eps²·alphaPoly²
= cGainSq476·k^{-1452}`. -/
noncomputable def cGainSq476 : ℝ := cA476 ^ 2 / (9216 : ℝ) ^ 2

/-- Gain constant of (G2) exp-floor: `α_B²·deltac·eps²/4
= cGainCoset476·exp(-40002H²)·k^{-7}` at `α_B = exp(-20001H²)`. -/
noncomputable def cGainCoset476 : ℝ := 1 / (4 * (9216 : ℝ) ^ 2 * 92160000)

/-- Gain constant of (G2) poly-floor: `alphaPoly²·deltac·eps²/4
= cGainCosetPoly476·k^{-1455}`. -/
noncomputable def cGainCosetPoly476 : ℝ :=
  cA476 ^ 2 / (4 * (9216 : ℝ) ^ 2 * 92160000)

/-- **(G1) floored gain** (Sub446 `cor442_proved` form
`min(ε²αδB,1/16)` at `α=alphaPoly476`, `δB=deltac452`). -/
noncomputable def gainAlphaDelta476 (k : ℕ) : ℝ :=
  min ((eps452 k) ^ 2 * alphaPoly476 k * deltac452 k) (1 / 16)

/-- **(G1) floored gain, α² form** (`δB` floored by `alphaPoly` too). -/
noncomputable def gainAlphaSq476 (k : ℕ) : ℝ :=
  min ((eps452 k) ^ 2 * (alphaPoly476 k) ^ 2) (1 / 16)

/-- Terminal460 α_B floor: `exp(-20001·H²)` (`Cinit452 = 20001`). -/
noncomputable def alphaBfloor476 (k : ℕ) : ℝ :=
  Real.exp (-(20001 * (H442 k) ^ 2))

/-- **(G2) floored coset gain** `α_B²·δB·εs²/4` at the exp floor. -/
noncomputable def gainCoset476 (k : ℕ) : ℝ :=
  (alphaBfloor476 k) ^ 2 * deltac452 k * (eps452 k) ^ 2 / 4

/-- **(G2) floored coset gain, polynomial α_B floor.** -/
noncomputable def gainCosetPoly476 (k : ℕ) : ℝ :=
  (alphaPoly476 k) ^ 2 * deltac452 k * (eps452 k) ^ 2 / 4

/-- Ledger steps scale from a gain `g`: `(2/(g/2))·4000H = 16000H/g`
(`ledger_fin452` at `αmin = exp(-4000H)`; cf. Sub464 `row_count464`). -/
noncomputable def stepsScale476 (g : ℝ) (k : ℕ) : ℝ := 16000 * H442 k / g

/-- Config log-budget: `C·k^13·H^9` (`oneThirteenthThreshold` exponent). -/
noncomputable def budget476 (C : ℝ) (k : ℕ) : ℝ :=
  C * (k : ℝ) ^ 13 * (H442 k) ^ 9

theorem cA476_pos : 0 < cA476 := by
  unfold cA476; positivity

theorem cA476_le_one : cA476 ≤ 1 := by
  unfold cA476
  apply inv_le_one_of_one_le₀
  calc (1 : ℝ) ≤ 17 * 1 := by norm_num
    _ ≤ 17 * (2 : ℝ) ^ 2956 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact one_le_pow₀ (by norm_num)

theorem alphaPoly476_pos {k : ℕ} (hk : 1 ≤ k) : 0 < alphaPoly476 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold alphaPoly476
  exact div_pos cA476_pos (pow_pos hkpos 724)

theorem budget476_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 0 ≤ budget476 C k := by
  unfold budget476
  exact mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg k) 13))
    (pow_nonneg (H442_pos k).le 9)

/-! ## §1. `Dd(k)` polynomial bounds and the α-floor -/

/-- `C1 = 2^36(3/2)^13 ≤ 2^49` (as in tree `log_C1_le_49`). -/
theorem C1_le_two_pow49 : C1 ≤ (2 : ℝ) ^ 49 := by
  unfold C1
  calc (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13
      ≤ (2 : ℝ) ^ 36 * (2 : ℝ) ^ 13 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) 13) (by positivity)
    _ = (2 : ℝ) ^ (36 + 13) := (pow_add _ _ _).symm
    _ = (2 : ℝ) ^ 49 := by norm_num

/-- `C2 k ≤ 2^116·k^28` for `k ≥ 1` (tree `C2_le` + `C1 ≤ 2^49`). -/
theorem C2_le_two116 {k : ℕ} (hk : 1 ≤ k) :
    (C2 k : ℝ) ≤ (2 : ℝ) ^ 116 * (k : ℝ) ^ 28 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC1nn : (0 : ℝ) ≤ C1 := le_trans zero_le_one C1_ge_one
  have hC1sq : C1 ^ 2 ≤ ((2 : ℝ) ^ 49) ^ 2 :=
    pow_le_pow_left₀ hC1nn C1_le_two_pow49 2
  have hcoef : 2 * 115200 * C1 ^ 2 ≤ (2 : ℝ) ^ 116 := by
    calc 2 * 115200 * C1 ^ 2 ≤ 2 * 115200 * ((2 : ℝ) ^ 49) ^ 2 :=
          mul_le_mul_of_nonneg_left hC1sq (by norm_num)
      _ = 230400 * (2 : ℝ) ^ 98 := by
          rw [← pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ 18 * (2 : ℝ) ^ 98 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          norm_num
      _ = (2 : ℝ) ^ 116 := by rw [← pow_add]
  calc (C2 k : ℝ) ≤ 2 * 115200 * C1 ^ 2 * (k : ℝ) ^ 28 := C2_le hk
    _ ≤ (2 : ℝ) ^ 116 * (k : ℝ) ^ 28 :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg hkpos.le 28)

/-- **Upper bound:** `Dd k ≤ 2^739·k^181` for `k ≥ 1`
(`181 = 6·28+13`, `739 = 30+6·116+13`). -/
theorem Dd_le_const_pow181 {k : ℕ} (hk : 1 ≤ k) :
    Dd k ≤ (2 : ℝ) ^ 739 * (k : ℝ) ^ 181 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC2nn : (0 : ℝ) ≤ (C2 k : ℝ) := Nat.cast_nonneg _
  have hC2pow : ((C2 k : ℝ)) ^ 6 ≤ (2 : ℝ) ^ 696 * (k : ℝ) ^ 168 := by
    calc ((C2 k : ℝ)) ^ 6 ≤ ((2 : ℝ) ^ 116 * (k : ℝ) ^ 28) ^ 6 :=
          pow_le_pow_left₀ hC2nn (C2_le_two116 hk) 6
      _ = ((2 : ℝ) ^ 116) ^ 6 * ((k : ℝ) ^ 28) ^ 6 := mul_pow _ _ _
      _ = (2 : ℝ) ^ 696 * (k : ℝ) ^ 168 := by
          rw [← pow_mul, ← pow_mul]
  have h3k : 3 * (k : ℝ) / 2 ≤ 2 * (k : ℝ) := by linarith [hkpos.le]
  have h3knn : (0 : ℝ) ≤ 3 * (k : ℝ) / 2 := by linarith [hkpos.le]
  have h3kpow : (3 * (k : ℝ) / 2) ^ 13 ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 13 := by
    calc (3 * (k : ℝ) / 2) ^ 13 ≤ (2 * (k : ℝ)) ^ 13 :=
          pow_le_pow_left₀ h3knn h3k 13
      _ = (2 : ℝ) ^ 13 * (k : ℝ) ^ 13 := mul_pow _ _ _
  unfold Dd
  calc (2 : ℝ) ^ 30 * ((C2 k : ℝ)) ^ 6 * (3 * (k : ℝ) / 2) ^ 13
      ≤ (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 696 * (k : ℝ) ^ 168) *
          ((2 : ℝ) ^ 13 * (k : ℝ) ^ 13) := by
        apply mul_le_mul _ h3kpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hC2pow (by positivity)
    _ = (2 : ℝ) ^ 739 * (k : ℝ) ^ 181 := by
        rw [show (739 : ℕ) = 30 + 696 + 13 by norm_num, pow_add, pow_add,
          show (181 : ℕ) = 168 + 13 by norm_num, pow_add]
        ring

/-- **Lower bound:** `k^181 ≤ Dd k` for `k ≥ 1`. -/
theorem pow181_le_Dd {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ^ 181 ≤ Dd k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC1sq : (1 : ℝ) ≤ C1 ^ 2 := one_le_pow₀ C1_ge_one
  have hcoef : (1 : ℝ) ≤ 115200 * C1 ^ 2 := by
    calc (1 : ℝ) ≤ 115200 * 1 := by norm_num
      _ ≤ 115200 * C1 ^ 2 :=
          mul_le_mul_of_nonneg_left hC1sq (by norm_num)
  have hC2ge : (k : ℝ) ^ 28 ≤ (C2 k : ℝ) := by
    calc (k : ℝ) ^ 28 = 1 * (k : ℝ) ^ 28 := (one_mul _).symm
      _ ≤ (115200 * C1 ^ 2) * (k : ℝ) ^ 28 :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg hkpos.le 28)
      _ ≤ (C2 k : ℝ) := le_C2 k
  have hC2pow : (k : ℝ) ^ 168 ≤ ((C2 k : ℝ)) ^ 6 := by
    calc (k : ℝ) ^ 168 = ((k : ℝ) ^ 28) ^ 6 := by rw [← pow_mul]
      _ ≤ ((C2 k : ℝ)) ^ 6 :=
          pow_le_pow_left₀ (pow_nonneg hkpos.le 28) hC2ge 6
  have h3k : (k : ℝ) ^ 13 ≤ (3 * (k : ℝ) / 2) ^ 13 :=
    pow_le_pow_left₀ hkpos.le (by linarith [hkpos.le]) 13
  unfold Dd
  calc (k : ℝ) ^ 181 = (k : ℝ) ^ 168 * (k : ℝ) ^ 13 := by
        rw [show (181 : ℕ) = 168 + 13 by norm_num, pow_add]
    _ ≤ ((C2 k : ℝ)) ^ 6 * (3 * (k : ℝ) / 2) ^ 13 :=
        mul_le_mul hC2pow h3k (pow_nonneg hkpos.le 13)
          (pow_nonneg (Nat.cast_nonneg _) 6)
    _ ≤ (2 : ℝ) ^ 30 * (((C2 k : ℝ)) ^ 6 * (3 * (k : ℝ) / 2) ^ 13) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    _ = (2 : ℝ) ^ 30 * ((C2 k : ℝ)) ^ 6 * (3 * (k : ℝ) / 2) ^ 13 := by ring

/-- **Eventually `Dd k ≤ k^200`** (absorbing `2^739 ≤ k^19` for
`k ≥ 2^40`). -/
theorem Dd_le_pow200_eventually :
    ∃ k0 : ℕ, ∀ k ≥ k0, Dd k ≤ (k : ℝ) ^ 200 := by
  refine ⟨2 ^ 40, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by
    have : (1 : ℕ) ≤ 2 ^ 40 := Nat.one_le_pow 40 2 (by norm_num)
    omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk40 : (2 : ℝ) ^ 40 ≤ (k : ℝ) := by exact_mod_cast hk
  have h739 : (2 : ℝ) ^ 739 ≤ (k : ℝ) ^ 19 := by
    calc (2 : ℝ) ^ 739 ≤ (2 : ℝ) ^ 760 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 40) ^ 19 := by rw [← pow_mul]
      _ ≤ (k : ℝ) ^ 19 := pow_le_pow_left₀ (by positivity) hk40 19
  calc Dd k ≤ (2 : ℝ) ^ 739 * (k : ℝ) ^ 181 := Dd_le_const_pow181 hk1
    _ ≤ (k : ℝ) ^ 19 * (k : ℝ) ^ 181 :=
        mul_le_mul_of_nonneg_right h739 (pow_nonneg hkpos.le 181)
    _ = (k : ℝ) ^ 200 := by
        rw [show (200 : ℕ) = 19 + 181 by norm_num, pow_add]

/-- `alphaPoly476 k = 1/(17·2^2956·k^724)`. -/
theorem alphaPoly476_eq {k : ℕ} (hk : 1 ≤ k) :
    alphaPoly476 k = 1 / (17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold alphaPoly476 cA476
  field_simp [hkpos.ne']

/-- **Polynomial α-floor (sharp exponent 724):** the Config density
`1/(17·Dd^4) ≥ alphaPoly476 k = cA476·k^{-724}` for `k ≥ 1`. -/
theorem alphaPoly476_le_config {k : ℕ} (hk : 1 ≤ k) :
    alphaPoly476 k ≤ 1 / (17 * (Dd k) ^ 4) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hDdpos : (0 : ℝ) < Dd k :=
    lt_of_lt_of_le zero_lt_one (one_le_Dd hk)
  have hDd4 : (Dd k) ^ 4 ≤ (17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) / 17 := by
    have h := Dd_le_const_pow181 hk
    have h4 : (Dd k) ^ 4 ≤ ((2 : ℝ) ^ 739 * (k : ℝ) ^ 181) ^ 4 :=
      pow_le_pow_left₀ hDdpos.le h 4
    refine le_trans h4 ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 724 := pow_nonneg hkpos.le 724
    have heq : (17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) / 17 =
        (2 : ℝ) ^ (739 * 4) * (k : ℝ) ^ (181 * 4) := by
      rw [show (739 * 4 : ℕ) = 2956 by norm_num]
      field_simp
    rw [heq]
  rw [alphaPoly476_eq hk]
  have h17 : (0 : ℝ) < 17 * (Dd k) ^ 4 := by positivity
  have hle : 17 * (Dd k) ^ 4 ≤ 17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724 := by
    have := mul_le_mul_of_nonneg_left hDd4 (show (0 : ℝ) ≤ 17 by norm_num)
    calc 17 * (Dd k) ^ 4 ≤ 17 * ((17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724) / 17) :=
          this
      _ = 17 * (2 : ℝ) ^ 2956 * (k : ℝ) ^ 724 := by field_simp
  exact one_div_le_one_div_of_le h17 hle

/-- Extremal upper side: `1/(17·Dd^4) ≤ (1/17)·k^{-724}` (`Dd ≥ k^181`). -/
theorem config_le_pow724 {k : ℕ} (hk : 1 ≤ k) :
    1 / (17 * (Dd k) ^ 4) ≤ (1 / 17) * ((k : ℝ) ^ 724)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hDdpos : (0 : ℝ) < Dd k := lt_of_lt_of_le zero_lt_one (one_le_Dd hk)
  have h4 : (k : ℝ) ^ 724 ≤ (Dd k) ^ 4 := by
    calc (k : ℝ) ^ 724 = ((k : ℝ) ^ 181) ^ 4 := by rw [← pow_mul]
      _ ≤ (Dd k) ^ 4 :=
          pow_le_pow_left₀ (pow_nonneg hkpos.le 181) (pow181_le_Dd hk) 4
  have h17 : (0 : ℝ) < 17 * (k : ℝ) ^ 724 := by positivity
  have hle : 17 * (k : ℝ) ^ 724 ≤ 17 * (Dd k) ^ 4 :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have h1 : 1 / (17 * (Dd k) ^ 4) ≤ 1 / (17 * (k : ℝ) ^ 724) :=
    one_div_le_one_div_of_le h17 hle
  refine le_trans h1 ?_
  rw [one_div, mul_inv]
  norm_num

/-- Weaker `k^200` form: eventually `1/(17·k^800) ≤ 1/(17·Dd^4)`. -/
theorem alpha_ge_pow800_eventually :
    ∃ k0 : ℕ, ∀ k ≥ k0, 1 / (17 * (k : ℝ) ^ 800) ≤ 1 / (17 * (Dd k) ^ 4) := by
  obtain ⟨k0, hk0⟩ := Dd_le_pow200_eventually
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have hk0' : k0 ≤ k := le_trans (le_max_left k0 1) hk
  have hDd := hk0 k hk0'
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hDdpos : (0 : ℝ) < Dd k := lt_of_lt_of_le zero_lt_one (one_le_Dd hk1)
  have h4 : (Dd k) ^ 4 ≤ (k : ℝ) ^ 800 := by
    calc (Dd k) ^ 4 ≤ ((k : ℝ) ^ 200) ^ 4 :=
          pow_le_pow_left₀ hDdpos.le hDd 4
      _ = (k : ℝ) ^ 800 := by rw [← pow_mul]
  have h17 : (0 : ℝ) < 17 * (Dd k) ^ 4 := by positivity
  have hle : 17 * (Dd k) ^ 4 ≤ 17 * (k : ℝ) ^ 800 :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  exact one_div_le_one_div_of_le h17 hle

/-! ## §2. `H442` asymptotics and the exponent threshold `e_max = 13` -/

/-- `H442 k ≤ 2k` for `k ≥ 1` (`log x ≤ x-1`). -/
theorem H442_le_two_mul {k : ℕ} (hk : 1 ≤ k) : H442 k ≤ 2 * (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold H442
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (k : ℝ) by positivity)
  linarith

/-- `H442` is unbounded: `∀B, ∃k0 ∀k≥k0, B ≤ H442 k`. -/
theorem H442_unbounded (B : ℝ) : ∃ k0 : ℕ, ∀ k ≥ k0, B ≤ H442 k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp B)
  refine ⟨n + 1, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hkn : Real.exp B ≤ (k : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n ≤ k)
    linarith [hn]
  have hlogk : B ≤ Real.log (k : ℝ) :=
    (Real.le_log_iff_exp_le hkpos).mpr hkn
  have hlog2k : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log hkpos (by linarith [hkpos.le])
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  unfold H442 at hH1 ⊢
  linarith

/-- **`H^6 = o(k)`:** `∀c>0, ∃k0 ∀k≥k0, c·(H442 k)^6 < k`.
Proof via `s = √√√(2k)`: `log(2k) = 8·log s ≤ 8s`, so `H ≤ 9s`,
`H^6 ≤ 9^6·s^6 = 9^6·2k/s²`, and `s² = √(√(2k)) → ∞`. -/
theorem H442_pow6_eventually (c : ℝ) (hc : 0 < c) :
    ∃ k0 : ℕ, ∀ k ≥ k0, c * (H442 k) ^ 6 < (k : ℝ) := by
  set M : ℝ := 4 * 9 ^ 6 * c with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 4 / 2)
  refine ⟨max n 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right n 1) hk
  have hkn : n ≤ k := le_trans (le_max_left n 1) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set x : ℝ := 2 * (k : ℝ) with hxdef
  have hx0 : (0 : ℝ) ≤ x := by rw [hxdef]; positivity
  have hx2 : (2 : ℝ) ≤ x := by
    rw [hxdef]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x)) with hsdef
  have hsnn : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : (1 : ℝ) ≤ s := by
    rw [hsdef]
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr
      (Real.one_le_sqrt.mpr (by linarith [hx2])))
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs1
  have hs2 : s ^ 2 = Real.sqrt (Real.sqrt x) := by
    rw [hsdef]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = Real.sqrt x := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by rw [← pow_mul]
      _ = Real.sqrt x := by
          rw [hs2]; exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have hs8 : s ^ 8 = x := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by rw [← pow_mul]
      _ = x := by rw [hs4]; exact Real.sq_sqrt hx0
  have hlogs : Real.log s = Real.log x / 8 := by
    rw [hsdef, Real.log_sqrt (Real.sqrt_nonneg _),
      Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0]
    ring
  have hlogx : Real.log x ≤ 8 * s := by
    have h := Real.log_le_sub_one_of_pos hspos
    have h2 : Real.log s ≤ s := le_trans h (by linarith)
    rw [hlogs] at h2
    linarith [h2]
  have hHle : H442 k ≤ 9 * s := by
    unfold H442
    have heq : Real.log (2 * (k : ℝ)) = Real.log x := rfl
    rw [heq]
    linarith [hlogx, hs1]
  have hH6 : (H442 k) ^ 6 ≤ 9 ^ 6 * s ^ 6 := by
    calc (H442 k) ^ 6 ≤ (9 * s) ^ 6 :=
          pow_le_pow_left₀ (H442_pos k).le hHle 6
      _ = 9 ^ 6 * s ^ 6 := mul_pow _ _ _
  have hs6 : s ^ 6 = x / s ^ 2 := by
    have hmul : s ^ 6 * s ^ 2 = x := by
      rw [← pow_add]; exact hs8
    rw [eq_div_iff (pow_pos hspos 2).ne']
    exact hmul
  have hxge : M ^ 4 ≤ x := by
    have h1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    rw [hxdef]
    linarith [hn, h1]
  have hs2ge : M ≤ s ^ 2 := by
    rw [hs2]
    have h1 : M ^ 2 ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le
      calc (M ^ 2) ^ 2 = M ^ 4 := by rw [← pow_mul]
        _ ≤ x := hxge
    exact Real.le_sqrt_of_sq_le h1
  have hstep : c * (H442 k) ^ 6 ≤ (k : ℝ) / 2 := by
    calc c * (H442 k) ^ 6 ≤ c * (9 ^ 6 * s ^ 6) :=
          mul_le_mul_of_nonneg_left hH6 hc.le
      _ = c * 9 ^ 6 * (x / s ^ 2) := by rw [hs6]; ring
      _ ≤ c * 9 ^ 6 * (x / M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left hx0 hMpos hs2ge
      _ = (k : ℝ) / 2 := by
          rw [hxdef, hMdef]
          field_simp [hc.ne']
          norm_num
  linarith [hstep, hkpos]

/-- Budget vs high polynomial power: for `E ≥ 23`, any `m`,
`C·k^13H^9 < A·k^E·H^m` eventually (`A>0`, `C≥0`).  Crude form:
`H^9 ≤ (2k)^9`, so LHS `≤ 512C·k^22`, RHS `≥ A·k^E`. -/
theorem budget_lt_pow_mul {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    {E m : ℕ} (hE : 23 ≤ E) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      C * (k : ℝ) ^ 13 * (H442 k) ^ 9 < A * (k : ℝ) ^ E * (H442 k) ^ m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (512 * C / A)
  refine ⟨max 2 n, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 n) hk
  have hkn : n ≤ k := le_trans (le_max_right 2 n) hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hHle : H442 k ≤ 2 * (k : ℝ) := H442_le_two_mul hk1
  have hLHS : C * (k : ℝ) ^ 13 * (H442 k) ^ 9 ≤ 512 * C * (k : ℝ) ^ 22 := by
    have hH9 : (H442 k) ^ 9 ≤ 512 * (k : ℝ) ^ 9 := by
      calc (H442 k) ^ 9 ≤ (2 * (k : ℝ)) ^ 9 :=
            pow_le_pow_left₀ hHnn hHle 9
        _ = 512 * (k : ℝ) ^ 9 := by rw [mul_pow]; norm_num
    calc C * (k : ℝ) ^ 13 * (H442 k) ^ 9
        ≤ C * (k : ℝ) ^ 13 * (512 * (k : ℝ) ^ 9) := by
          apply mul_le_mul_of_nonneg_left hH9
          exact mul_nonneg hC (pow_nonneg hkpos.le 13)
      _ = 512 * C * (k : ℝ) ^ 22 := by
          rw [show (22 : ℕ) = 13 + 9 by norm_num, pow_add]; ring
  have hAk : 512 * C < A * (k : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    have h2 : 512 * C / A < (k : ℝ) := lt_of_lt_of_le hn h1
    have h3 := (div_lt_iff₀ hA).mp h2
    linarith [h3]
  have hmid : 512 * C * (k : ℝ) ^ 22 < A * (k : ℝ) ^ E * (H442 k) ^ m := by
    have hkE : (k : ℝ) ^ 22 * (k : ℝ) ≤ (k : ℝ) ^ E := by
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ (E - 22) := by
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ (E - 22) :=
              pow_le_pow_right₀ hk1R (by omega)
      calc (k : ℝ) ^ 22 * (k : ℝ) ≤ (k : ℝ) ^ 22 * (k : ℝ) ^ (E - 22) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hkpos.le 22)
        _ = (k : ℝ) ^ E := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : 22 ≤ E)]
    have hHm : (1 : ℝ) ≤ (H442 k) ^ m := one_le_pow₀ hH1
    calc 512 * C * (k : ℝ) ^ 22 < (A * (k : ℝ)) * (k : ℝ) ^ 22 :=
          mul_lt_mul_of_pos_right hAk (pow_pos hkpos 22)
      _ = A * ((k : ℝ) ^ 22 * (k : ℝ)) := by ring
      _ ≤ A * (k : ℝ) ^ E := mul_le_mul_of_nonneg_left hkE hA.le
      _ ≤ A * (k : ℝ) ^ E * (H442 k) ^ m :=
          le_mul_of_one_le_right (by positivity) hHm
  exact lt_of_le_of_lt hLHS hmid

/-- **Fits:** for `e ≤ 13`, `A·k^e·H³ ≤ C·k^13·H^9` eventually
(`A≥0`, `C>0`). -/
theorem fits_pow_le_budget {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    {e : ℕ} (he : e ≤ 13) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      A * (k : ℝ) ^ e * (H442 k) ^ 3 ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
  obtain ⟨k0, hk0⟩ := H442_unbounded (max 1 (A / C))
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hHge : max 1 (A / C) ≤ H442 k :=
    hk0 k (le_trans (le_max_left k0 1) hk)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hAC : A / C ≤ H442 k := le_trans (le_max_right 1 (A / C)) hHge
  have hACH : A ≤ C * H442 k := by
    have h := (div_le_iff₀ hC).mp hAC
    linarith [h]
  have hAH6 : A ≤ C * (H442 k) ^ 6 := by
    have h1 : H442 k ≤ (H442 k) ^ 6 := by
      calc H442 k = (H442 k) ^ 1 := (pow_one _).symm
        _ ≤ (H442 k) ^ 6 := pow_le_pow_right₀ hH1 (by norm_num)
    calc A ≤ C * H442 k := hACH
      _ ≤ C * (H442 k) ^ 6 := mul_le_mul_of_nonneg_left h1 hC.le
  have hke : (k : ℝ) ^ e ≤ (k : ℝ) ^ 13 := pow_le_pow_right₀ hk1R he
  have hstep : A * (k : ℝ) ^ e ≤ (C * (H442 k) ^ 6) * (k : ℝ) ^ 13 := by
    calc A * (k : ℝ) ^ e ≤ A * (k : ℝ) ^ 13 :=
            mul_le_mul_of_nonneg_left hke hA
      _ ≤ (C * (H442 k) ^ 6) * (k : ℝ) ^ 13 :=
          mul_le_mul_of_nonneg_right hAH6 (pow_nonneg hkpos.le 13)
  calc A * (k : ℝ) ^ e * (H442 k) ^ 3
      ≤ (C * (H442 k) ^ 6) * (k : ℝ) ^ 13 * (H442 k) ^ 3 :=
        mul_le_mul hstep le_rfl (pow_nonneg (H442_pos k).le 3) (by positivity)
    _ = C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := by
        rw [show (9 : ℕ) = 6 + 3 by norm_num, pow_add]; ring

/-- **Fails:** for `e ≥ 14`, `C·k^13H^9 < A·k^e·H³` eventually
(`A>0`, `C≥0`), via `H^6 = o(k)`. -/
theorem budget_lt_pow3_of_ge14 {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    {e : ℕ} (he : 14 ≤ e) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      C * (k : ℝ) ^ 13 * (H442 k) ^ 9 < A * (k : ℝ) ^ e * (H442 k) ^ 3 := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine ⟨1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    simp only [zero_mul, zero_mul]
    exact mul_pos (mul_pos hA (pow_pos hkpos e)) (pow_pos (H442_pos k) 3)
  · obtain ⟨k0, hk0⟩ := H442_pow6_eventually (2 * C / A) (by positivity)
    refine ⟨max k0 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
    have hHlt : (2 * C / A) * (H442 k) ^ 6 < (k : ℝ) :=
      hk0 k (le_trans (le_max_left k0 1) hk)
    have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (e - 13) := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ (e - 13) := pow_le_pow_right₀ hk1R (by omega)
    have hCH6 : C * (H442 k) ^ 6 < A * (k : ℝ) ^ (e - 13) := by
      have h1 : 2 * C * (H442 k) ^ 6 < A * (k : ℝ) := by
        -- multiply `(2C/A)·H^6 < k` by `A>0`
        have hmul := mul_lt_mul_of_pos_right hHlt hA
        have heq : ((2 * C / A) * (H442 k) ^ 6) * A = 2 * C * (H442 k) ^ 6 := by
          field_simp [hA.ne']
        rw [heq] at hmul
        linarith [hmul]
      have hAk : A * (k : ℝ) ≤ A * (k : ℝ) ^ (e - 13) :=
        mul_le_mul_of_nonneg_left hkpow hA.le
      have hAkpos : (0 : ℝ) < A * (k : ℝ) := mul_pos hA hkpos
      linarith [h1, hAk, hAkpos]
    calc C * (k : ℝ) ^ 13 * (H442 k) ^ 9
        = (C * (H442 k) ^ 6) * ((k : ℝ) ^ 13 * (H442 k) ^ 3) := by
          rw [show (9 : ℕ) = 6 + 3 by norm_num, pow_add]; ring
      _ < (A * (k : ℝ) ^ (e - 13)) * ((k : ℝ) ^ 13 * (H442 k) ^ 3) :=
          mul_lt_mul_of_pos_right hCH6 (by positivity)
      _ = A * (k : ℝ) ^ e * (H442 k) ^ 3 := by
          have hpow : (k : ℝ) ^ (e - 13) * (k : ℝ) ^ 13 = (k : ℝ) ^ e := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : 13 ≤ e)]
          calc A * (k : ℝ) ^ (e - 13) * ((k : ℝ) ^ 13 * (H442 k) ^ 3)
              = A * ((k : ℝ) ^ (e - 13) * (k : ℝ) ^ 13) * (H442 k) ^ 3 := by ring
            _ = A * (k : ℝ) ^ e * (H442 k) ^ 3 := by rw [hpow]

/-- **Exact threshold `e_max = 13`** for gain `≳ k^{-e}` with
cost model `steps·H²`, `steps ≈ k^e·H` (total `A·k^e·H³`):
`e=13` fits every budget, `e=14` fits none. -/
theorem emax13_476 :
    (∀ {A C : ℝ}, 0 < A → 0 < C → ∃ k0 : ℕ, ∀ k ≥ k0,
      A * (k : ℝ) ^ 13 * (H442 k) ^ 3 ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9) ∧
    (∀ {A C : ℝ}, 0 < A → 0 ≤ C → ∃ k0 : ℕ, ∀ k ≥ k0,
      C * (k : ℝ) ^ 13 * (H442 k) ^ 9 < A * (k : ℝ) ^ 14 * (H442 k) ^ 3) :=
  ⟨fun hA hC => fits_pow_le_budget hA.le hC le_rfl,
   fun hA hC => budget_lt_pow3_of_ge14 hA hC le_rfl⟩

/-! ## §3. (G1) αδB gain: steps scale `k^731` (resp. `k^1452 ≥ k^1448`) -/

/-- `(eps452 k)^2 = 1/(9216²·k^4)`. -/
theorem eps452_sq_eq {k : ℕ} (_hk : 1 ≤ k) :
    (eps452 k) ^ 2 = 1 / ((9216 : ℝ) ^ 2 * (k : ℝ) ^ 4) := by
  unfold eps452
  rw [div_pow, one_pow, mul_pow, ← pow_mul]

/-- `eps²·deltac = 1/(9216²·92160000·k^7)` (`7 = 4+3`). -/
theorem eps452_sq_mul_deltac452_eq {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * deltac452 k =
      1 / ((9216 : ℝ) ^ 2 * 92160000 * (k : ℝ) ^ 7) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [eps452_sq_eq hk]
  unfold deltac452
  have h74 : (k : ℝ) ^ 4 * (k : ℝ) ^ 3 = (k : ℝ) ^ 7 := by
    rw [← pow_add]
  field_simp [hkpos.ne', h74]

theorem cGainDelta476_pos : 0 < cGainDelta476 := by
  unfold cGainDelta476
  exact div_pos cA476_pos (by positivity)

theorem cGainDelta476_le : cGainDelta476 ≤ 1 / 16 := by
  unfold cGainDelta476
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (9216 : ℝ) ^ 2 * 92160000)]
  calc cA476 ≤ 1 := cA476_le_one
    _ ≤ 1 / 16 * ((9216 : ℝ) ^ 2 * 92160000) := by norm_num

/-- Raw (G1) product: `ε²·alphaPoly·deltac = cGainDelta·k^{-731}`. -/
theorem gainAlphaDelta476_raw_eq {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k =
      cGainDelta476 * ((k : ℝ) ^ 731)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k =
      alphaPoly476 k * ((eps452 k) ^ 2 * deltac452 k) := by ring
  rw [h1, eps452_sq_mul_deltac452_eq hk]
  unfold alphaPoly476 cGainDelta476
  have hpow : (k : ℝ) ^ 724 * (k : ℝ) ^ 7 = (k : ℝ) ^ 731 := by
    rw [← pow_add]
  field_simp [hkpos.ne', hpow]

/-- Floored (G1) gain resolved: `gainAlphaDelta476 k = cGainDelta·k^{-731}`. -/
theorem gainAlphaDelta476_eq {k : ℕ} (hk : 1 ≤ k) :
    gainAlphaDelta476 k = cGainDelta476 * ((k : ℝ) ^ 731)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k ≤ 1 / 16 := by
    rw [gainAlphaDelta476_raw_eq hk]
    calc cGainDelta476 * ((k : ℝ) ^ 731)⁻¹ ≤ (1 / 16) * 1 :=
          mul_le_mul cGainDelta476_le
            (inv_le_one_of_one_le₀ (one_le_pow₀ hk1R))
            (inv_nonneg.mpr (pow_nonneg hkpos.le 731)) (by norm_num)
      _ = 1 / 16 := mul_one _
  unfold gainAlphaDelta476
  rw [min_eq_left hle, gainAlphaDelta476_raw_eq hk]

theorem gainAlphaDelta476_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < gainAlphaDelta476 k := by
  rw [gainAlphaDelta476_eq hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact mul_pos cGainDelta476_pos (inv_pos.mpr (pow_pos hkpos 731))

theorem gainAlphaDelta476_le {k : ℕ} (hk : 1 ≤ k) :
    gainAlphaDelta476 k ≤ 1 / 16 := by
  rw [gainAlphaDelta476_eq hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc cGainDelta476 * ((k : ℝ) ^ 731)⁻¹ ≤ (1 / 16) * 1 :=
        mul_le_mul cGainDelta476_le
          (inv_le_one_of_one_le₀ (one_le_pow₀ hk1R))
          (inv_nonneg.mpr (pow_nonneg hkpos.le 731)) (by norm_num)
    _ = 1 / 16 := mul_one _

/-- Steps scale (G1): `16000H/gain = (16000/cGainDelta)·k^731·H`. -/
theorem stepsScale_alphaDelta476_eq {k : ℕ} (hk : 1 ≤ k) :
    stepsScale476 (gainAlphaDelta476 k) k =
      (16000 / cGainDelta476) * (k : ℝ) ^ 731 * H442 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold stepsScale476
  rw [gainAlphaDelta476_eq hk]
  field_simp [cGainDelta476_pos.ne', (pow_pos hkpos 731).ne']

/-- **(i) Fatality, δB=deltac floor (e=731):** budget `<` steps·H²
eventually, for every `C≥0`. -/
theorem budget_lt_cost_alphaDelta476 {C : ℝ} (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      budget476 C k < stepsScale476 (gainAlphaDelta476 k) k * (H442 k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := budget_lt_pow_mul hC
    (A := 16000 / cGainDelta476) (E := 731) (m := 3)
    (by exact div_pos (by norm_num) cGainDelta476_pos) (by norm_num)
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have h := hk0 k (le_trans (le_max_left k0 1) hk)
  have heq : stepsScale476 (gainAlphaDelta476 k) k * (H442 k) ^ 2 =
      (16000 / cGainDelta476) * (k : ℝ) ^ 731 * (H442 k) ^ 3 := by
    rw [stepsScale_alphaDelta476_eq hk1]; ring
  unfold budget476 at h ⊢
  rw [heq]
  exact h

theorem cGainSq476_pos : 0 < cGainSq476 := by
  unfold cGainSq476
  exact div_pos (pow_pos cA476_pos 2) (by positivity)

theorem cGainSq476_le : cGainSq476 ≤ 1 / 16 := by
  unfold cGainSq476
  have h1 : cA476 ^ 2 ≤ 1 := pow_le_one₀ cA476_pos.le cA476_le_one
  calc cA476 ^ 2 / (9216 : ℝ) ^ 2 ≤ 1 / (9216 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
    _ ≤ 1 / 16 := by
        apply one_div_le_one_div_of_le (by norm_num)
        norm_num

/-- Raw (G1) `α²` product: `ε²·alphaPoly² = cGainSq·k^{-1452}`. -/
theorem gainAlphaSq476_raw_eq {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * (alphaPoly476 k) ^ 2 =
      cGainSq476 * ((k : ℝ) ^ 1452)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [eps452_sq_eq hk]
  unfold alphaPoly476 cGainSq476
  have hpow : (k : ℝ) ^ 4 * (k : ℝ) ^ 1448 = (k : ℝ) ^ 1452 := by
    rw [← pow_add]
  have hsq : ((k : ℝ) ^ 724) ^ 2 = (k : ℝ) ^ 1448 := by
    rw [← pow_mul]
  field_simp [hkpos.ne', hpow, hsq]

/-- Floored (G1) `α²` gain resolved. -/
theorem gainAlphaSq476_eq {k : ℕ} (hk : 1 ≤ k) :
    gainAlphaSq476 k = cGainSq476 * ((k : ℝ) ^ 1452)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (eps452 k) ^ 2 * (alphaPoly476 k) ^ 2 ≤ 1 / 16 := by
    rw [gainAlphaSq476_raw_eq hk]
    calc cGainSq476 * ((k : ℝ) ^ 1452)⁻¹ ≤ (1 / 16) * 1 :=
          mul_le_mul cGainSq476_le
            (inv_le_one_of_one_le₀ (one_le_pow₀ hk1R))
            (inv_nonneg.mpr (pow_nonneg hkpos.le 1452)) (by norm_num)
      _ = 1 / 16 := mul_one _
  unfold gainAlphaSq476
  rw [min_eq_left hle, gainAlphaSq476_raw_eq hk]

theorem gainAlphaSq476_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < gainAlphaSq476 k := by
  rw [gainAlphaSq476_eq hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact mul_pos cGainSq476_pos (inv_pos.mpr (pow_pos hkpos 1452))

theorem gainAlphaSq476_le {k : ℕ} (hk : 1 ≤ k) :
    gainAlphaSq476 k ≤ 1 / 16 := by
  rw [gainAlphaSq476_eq hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc cGainSq476 * ((k : ℝ) ^ 1452)⁻¹ ≤ (1 / 16) * 1 :=
        mul_le_mul cGainSq476_le
          (inv_le_one_of_one_le₀ (one_le_pow₀ hk1R))
          (inv_nonneg.mpr (pow_nonneg hkpos.le 1452)) (by norm_num)
    _ = 1 / 16 := mul_one _

/-- Steps scale (G1-α²): `(16000/cGainSq)·k^1452·H`. -/
theorem stepsScale_alphaSq476_eq {k : ℕ} (hk : 1 ≤ k) :
    stepsScale476 (gainAlphaSq476 k) k =
      (16000 / cGainSq476) * (k : ℝ) ^ 1452 * H442 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold stepsScale476
  rw [gainAlphaSq476_eq hk]
  field_simp [cGainSq476_pos.ne', (pow_pos hkpos 1452).ne']

/-- **(i) The stated `k^1448` bound:** `c·k^1448·H ≤ stepsScale`
for (G1) in α² floor (`1448 = 2·724`, `1452 = 1448+4`). -/
theorem stepsScale_alphaSq_ge_1448 :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k →
      c * (k : ℝ) ^ 1448 * H442 k ≤ stepsScale476 (gainAlphaSq476 k) k := by
  refine ⟨16000 / cGainSq476, div_pos (by norm_num) cGainSq476_pos, fun {k} hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [stepsScale_alphaSq476_eq hk]
  have hpow : (k : ℝ) ^ 1448 ≤ (k : ℝ) ^ 1452 :=
    pow_le_pow_right₀ hk1R (by norm_num)
  have hcnn : (0 : ℝ) ≤ 16000 / cGainSq476 :=
    div_nonneg (by norm_num) cGainSq476_pos.le
  calc (16000 / cGainSq476) * (k : ℝ) ^ 1448 * H442 k
      ≤ (16000 / cGainSq476) * (k : ℝ) ^ 1452 * H442 k := by
        apply mul_le_mul_of_nonneg_right _ (H442_pos k).le
        exact mul_le_mul_of_nonneg_left hpow hcnn

/-- **(i) Fatality, α² floor (e=1452):** budget `<` steps·H² eventually. -/
theorem budget_lt_cost_alphaSq476 {C : ℝ} (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      budget476 C k < stepsScale476 (gainAlphaSq476 k) k * (H442 k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := budget_lt_pow_mul hC
    (A := 16000 / cGainSq476) (E := 1452) (m := 3)
    (by exact div_pos (by norm_num) cGainSq476_pos) (by norm_num)
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have h := hk0 k (le_trans (le_max_left k0 1) hk)
  have heq : stepsScale476 (gainAlphaSq476 k) k * (H442 k) ^ 2 =
      (16000 / cGainSq476) * (k : ℝ) ^ 1452 * (H442 k) ^ 3 := by
    rw [stepsScale_alphaSq476_eq hk1]; ring
  unfold budget476 at h ⊢
  rw [heq]
  exact h

/-- Generic ledger steps bound from a uniform gain `g`
(`ledger_fin452`, Sub454; cf. Sub464 `row_steps464`). -/
theorem steps_le_of_gain_ge476 {αseq : ℕ → ℝ} {g H : ℝ}
    (hgpos : 0 < g) (hgle : g ≤ 1 / 16)
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hα0 : Real.exp (-(4000 * H)) ≤ αseq 0) {n : ℕ}
    (hgn : ∀ s, s < n → αseq s * (1 + g / 2) ≤ αseq (s + 1)) :
    (n : ℝ) ≤ 16000 * H / g := by
  have hlen := ledger_fin452 (γseq := fun i (_ : Fin 1) => αseq i)
    (δ := g / 2) (αmin := Real.exp (-(4000 * H))) (steps := n)
    (by linarith) (by linarith) (Real.exp_pos _) (by
      simp only [Fin.prod_univ_one]
      exact hα0) (fun i _ => hαpos i) (fun i _ => hαle1 i)
    (by
      intro i hi
      simp only [Fin.prod_univ_one]
      exact hgn i hi)
  have hlogαmin : Real.log (Real.exp (-(4000 * H)))⁻¹ = 4000 * H := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rw [hlogαmin] at hlen
  have heq : (2 : ℝ) / (g / 2) * (4000 * H) = 16000 * H / g := by
    field_simp [hgpos.ne']
    ring
  rwa [heq] at hlen

/-- **Row steps (G1) certified by the floored gain:**
`n ≤ stepsScale476 (gainAlphaDelta476 k) k` from per-step
Sub446-form gains with `αseq ≥ alphaPoly`, `δseq ≥ deltac`. -/
theorem row_steps_alphaDelta476 {k : ℕ} (hk : 2 ≤ k)
    {αseq δseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (_hδpos : ∀ m, 0 < δseq m)
    (hαlow : ∀ s, alphaPoly476 k ≤ αseq s)
    (hδlow : ∀ s, deltac452 k ≤ δseq s)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min ((eps452 k) ^ 2 * αseq s * δseq s) (1 / 16) / 2) ≤ αseq (s + 1)) :
    (n : ℝ) ≤ stepsScale476 (gainAlphaDelta476 k) k := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hδcpos : 0 < deltac452 k := by
    unfold deltac452
    exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hkpos 3))
  have h := steps_le_of_gain_ge476 (g := gainAlphaDelta476 k) (H := H442 k)
    (gainAlphaDelta476_pos hk1) (gainAlphaDelta476_le hk1)
    hαpos hαle1 hα0 (by
      intro s hs
      have hprod : (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k ≤
          (eps452 k) ^ 2 * αseq s * δseq s := by
        have h1 : (eps452 k) ^ 2 * alphaPoly476 k ≤
            (eps452 k) ^ 2 * αseq s :=
          mul_le_mul_of_nonneg_left (hαlow s) (sq_nonneg _)
        calc (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k
            ≤ ((eps452 k) ^ 2 * αseq s) * δseq s :=
              mul_le_mul h1 (hδlow s) hδcpos.le
                (mul_nonneg (sq_nonneg _) (hαpos s).le)
          _ = (eps452 k) ^ 2 * αseq s * δseq s := by ring
      have hmin : gainAlphaDelta476 k ≤
          min ((eps452 k) ^ 2 * αseq s * δseq s) (1 / 16) :=
        min_le_min hprod le_rfl
      have hfac : (1 : ℝ) + gainAlphaDelta476 k / 2 ≤
          1 + min ((eps452 k) ^ 2 * αseq s * δseq s) (1 / 16) / 2 := by
        linarith [hmin]
      exact le_trans (mul_le_mul_of_nonneg_left hfac (hαpos s).le) (hgn s hs))
  unfold stepsScale476 at h ⊢
  exact h

/-- **Abstract sharpness (saturated constant gain):** if every step
gains at most `(1+g)` and `α_n ≥ T`, `α_0 ≤ A`, then
`log(T/A)/g ≤ n`.  So the `1/g` exponent in `stepsScale` is sharp
for constant-gain sequences saturating the floor. -/
theorem steps_ge_of_gain_le476 {αseq : ℕ → ℝ} {g T A : ℝ}
    (hg : 0 < g) (_hαpos : ∀ n, 0 < αseq n)
    (hstep : ∀ s, αseq (s + 1) ≤ αseq s * (1 + g))
    (hα0 : αseq 0 ≤ A) (hA : 0 < A) {n : ℕ}
    (hn : T ≤ αseq n) (hT : 0 < T) :
    Real.log (T / A) / g ≤ (n : ℝ) := by
  have hgrow : ∀ m : ℕ, αseq m ≤ αseq 0 * (1 + g) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc αseq (m + 1) ≤ αseq m * (1 + g) := hstep m
        _ ≤ (αseq 0 * (1 + g) ^ m) * (1 + g) :=
            mul_le_mul_of_nonneg_right ih (by linarith [hg])
        _ = αseq 0 * (1 + g) ^ (m + 1) := by rw [pow_succ]; ring
  have hTA : T / A ≤ (1 + g) ^ n := by
    rw [div_le_iff₀ hA]
    calc T ≤ αseq n := hn
      _ ≤ αseq 0 * (1 + g) ^ n := hgrow n
      _ ≤ A * (1 + g) ^ n :=
          mul_le_mul_of_nonneg_right hα0 (pow_nonneg (by linarith [hg]) n)
      _ = (1 + g) ^ n * A := by ring
  have hlog : Real.log (T / A) ≤ (n : ℝ) * Real.log (1 + g) := by
    have h := Real.log_le_log (div_pos hT hA) hTA
    rwa [Real.log_pow] at h
  have hlog1g : Real.log (1 + g) ≤ g := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + g by linarith [hg])
    linarith [h]
  have hle : Real.log (T / A) ≤ (n : ℝ) * g :=
    le_trans hlog (mul_le_mul_of_nonneg_left hlog1g (Nat.cast_nonneg n))
  exact (div_le_iff₀ hg).mpr hle

/-! ## §4. (G2) Coset gain `α_B·E`: `exp(cH²)` and polynomial forms -/

/-- Coset gain algebra (Sub473 form): `E ≥ inSum²·α_B·δB` and
`inSum ≥ εs/2` give `α_B²·δB·εs²/4 ≤ α_B·E`. -/
theorem coset_gain_algebra476 {αB E inSum δB εs : ℝ}
    (hα : 0 ≤ αB) (hδ : 0 ≤ δB) (hε : 0 ≤ εs)
    (hin : εs / 2 ≤ inSum) (hE : inSum ^ 2 * αB * δB ≤ E) :
    αB ^ 2 * δB * εs ^ 2 / 4 ≤ αB * E := by
  have hsq : εs ^ 2 / 4 ≤ inSum ^ 2 := by
    have h : (εs / 2) ^ 2 ≤ inSum ^ 2 :=
      pow_le_pow_left₀ (by linarith [hε]) hin 2
    have heq : (εs / 2) ^ 2 = εs ^ 2 / 4 := by ring
    rwa [heq] at h
  have hnn : (0 : ℝ) ≤ αB ^ 2 * δB := mul_nonneg (sq_nonneg αB) hδ
  calc αB ^ 2 * δB * εs ^ 2 / 4 = (αB ^ 2 * δB) * (εs ^ 2 / 4) := by ring
    _ ≤ (αB ^ 2 * δB) * inSum ^ 2 := mul_le_mul_of_nonneg_left hsq hnn
    _ = αB * (inSum ^ 2 * αB * δB) := by ring
    _ ≤ αB * E := mul_le_mul_of_nonneg_left hE hα

theorem alphaBfloor476_sq (k : ℕ) :
    (alphaBfloor476 k) ^ 2 = Real.exp (-(40002 * (H442 k) ^ 2)) := by
  unfold alphaBfloor476
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem cGainCoset476_pos : 0 < cGainCoset476 := by
  unfold cGainCoset476; positivity

/-- (G2) exp-floor gain: `= cGainCoset·exp(-40002H²)·k^{-7}`. -/
theorem gainCoset476_eq {k : ℕ} (hk : 1 ≤ k) :
    gainCoset476 k =
      cGainCoset476 * Real.exp (-(40002 * (H442 k) ^ 2)) * ((k : ℝ) ^ 7)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : gainCoset476 k =
      (alphaBfloor476 k) ^ 2 * ((eps452 k) ^ 2 * deltac452 k) / 4 := by
    unfold gainCoset476; ring
  rw [h1, alphaBfloor476_sq, eps452_sq_mul_deltac452_eq hk]
  unfold cGainCoset476
  field_simp [hkpos.ne']

/-- Steps scale (G2): `(16000/cGainCoset)·exp(40002H²)·k^7·H`. -/
theorem stepsScale_coset476_eq {k : ℕ} (hk : 1 ≤ k) :
    stepsScale476 (gainCoset476 k) k =
      (16000 / cGainCoset476) * Real.exp (40002 * (H442 k) ^ 2) *
        (k : ℝ) ^ 7 * H442 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold stepsScale476
  rw [gainCoset476_eq hk, Real.exp_neg]
  field_simp [cGainCoset476_pos.ne', (Real.exp_pos _).ne',
    (pow_pos hkpos 7).ne']

/-- **(ii) Stated bound:** `exp(20001H²)·k^{1448} ≤ stepsScale`
for (G2) at *every* `k≥1` (`exp(20001H²)` absorbs `k^{1441}`). -/
theorem stepsScale_coset_ge_exp1448 {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (20001 * (H442 k) ^ 2) * (k : ℝ) ^ 1448 ≤
      stepsScale476 (gainCoset476 k) k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hc1 : cGainCoset476 ≤ 1 := by
    unfold cGainCoset476
    rw [div_le_one (by positivity : (0 : ℝ) < 4 * (9216 : ℝ) ^ 2 * 92160000)]
    norm_num
  have hA3 : (1 : ℝ) ≤ 16000 / cGainCoset476 := by
    rw [le_div_iff₀ cGainCoset476_pos]
    linarith [hc1]
  have hkexp : (k : ℝ) ^ 1441 ≤
      Real.exp (20001 * (H442 k) ^ 2) * H442 k := by
    have hkexpH : (k : ℝ) ≤ Real.exp (H442 k) := by
      calc (k : ℝ) = Real.exp (Real.log (k : ℝ)) :=
            (Real.exp_log hkpos).symm
        _ ≤ Real.exp (H442 k) :=
            Real.exp_le_exp.mpr (log_le_H442 hk)
    have h1 : (k : ℝ) ^ 1441 ≤ Real.exp (1441 * H442 k) := by
      calc (k : ℝ) ^ 1441 ≤ (Real.exp (H442 k)) ^ 1441 :=
            pow_le_pow_left₀ hkpos.le hkexpH 1441
        _ = Real.exp (1441 * H442 k) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : (1441 : ℝ) * H442 k ≤ 20001 * (H442 k) ^ 2 := by
      have hge : (0 : ℝ) ≤ H442 k * (20001 * H442 k - 1441) := by
        apply mul_nonneg hHnn
        linarith [hH1]
      nlinarith [hge]
    calc (k : ℝ) ^ 1441 ≤ Real.exp (1441 * H442 k) := h1
      _ ≤ Real.exp (20001 * (H442 k) ^ 2) := Real.exp_le_exp.mpr h2
      _ ≤ Real.exp (20001 * (H442 k) ^ 2) * H442 k :=
          le_mul_of_one_le_right (Real.exp_pos _).le hH1
  have hexpsplit : Real.exp (40002 * (H442 k) ^ 2) =
      Real.exp (20001 * (H442 k) ^ 2) * Real.exp (20001 * (H442 k) ^ 2) := by
    rw [show (40002 : ℝ) * (H442 k) ^ 2 =
        20001 * (H442 k) ^ 2 + 20001 * (H442 k) ^ 2 by ring, Real.exp_add]
  have hk1448 : (k : ℝ) ^ 1448 = (k : ℝ) ^ 7 * (k : ℝ) ^ 1441 := by
    rw [← pow_add]
  calc Real.exp (20001 * (H442 k) ^ 2) * (k : ℝ) ^ 1448
      = Real.exp (20001 * (H442 k) ^ 2) *
          ((k : ℝ) ^ 7 * (k : ℝ) ^ 1441) := by rw [hk1448]
    _ ≤ Real.exp (20001 * (H442 k) ^ 2) *
          ((k : ℝ) ^ 7 * (Real.exp (20001 * (H442 k) ^ 2) * H442 k)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hkexp (pow_nonneg hkpos.le 7)
    _ = Real.exp (40002 * (H442 k) ^ 2) * (k : ℝ) ^ 7 * H442 k := by
        rw [hexpsplit]; ring
    _ ≤ (16000 / cGainCoset476) * Real.exp (40002 * (H442 k) ^ 2) *
          (k : ℝ) ^ 7 * H442 k := by
        have hnn : (0 : ℝ) ≤ Real.exp (40002 * (H442 k) ^ 2) *
            (k : ℝ) ^ 7 * H442 k := by positivity
        calc Real.exp (40002 * (H442 k) ^ 2) * (k : ℝ) ^ 7 * H442 k
            = 1 * (Real.exp (40002 * (H442 k) ^ 2) * (k : ℝ) ^ 7 * H442 k) :=
              (one_mul _).symm
          _ ≤ (16000 / cGainCoset476) *
                (Real.exp (40002 * (H442 k) ^ 2) * (k : ℝ) ^ 7 * H442 k) :=
              mul_le_mul_of_nonneg_right hA3 hnn
          _ = (16000 / cGainCoset476) * Real.exp (40002 * (H442 k) ^ 2) *
                (k : ℝ) ^ 7 * H442 k := by ring
    _ = stepsScale476 (gainCoset476 k) k := (stepsScale_coset476_eq hk).symm

/-- **(ii) Fatality, exp floor:** budget `<` steps·H² eventually. -/
theorem budget_lt_cost_coset476 {C : ℝ} (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      budget476 C k < stepsScale476 (gainCoset476 k) k * (H442 k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := budget_lt_pow_mul hC
    (A := 1) (E := 1448) (m := 2) one_pos (by norm_num)
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have h := hk0 k (le_trans (le_max_left k0 1) hk)
  have hexpge1 : (1 : ℝ) ≤ Real.exp (20001 * (H442 k) ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hge : (k : ℝ) ^ 1448 * (H442 k) ^ 2 ≤
      stepsScale476 (gainCoset476 k) k * (H442 k) ^ 2 := by
    have h1 : Real.exp (20001 * (H442 k) ^ 2) * (k : ℝ) ^ 1448 ≤
        stepsScale476 (gainCoset476 k) k := stepsScale_coset_ge_exp1448 hk1
    have h2 : (k : ℝ) ^ 1448 ≤
        Real.exp (20001 * (H442 k) ^ 2) * (k : ℝ) ^ 1448 := by
      calc (k : ℝ) ^ 1448 = 1 * (k : ℝ) ^ 1448 := (one_mul _).symm
        _ ≤ Real.exp (20001 * (H442 k) ^ 2) * (k : ℝ) ^ 1448 :=
            mul_le_mul_of_nonneg_right hexpge1 (by positivity)
    exact mul_le_mul_of_nonneg_right (le_trans h2 h1)
      (pow_nonneg (H442_pos k).le 2)
  unfold budget476 at h ⊢
  refine lt_of_lt_of_le ?_ hge
  simpa using h

theorem cGainCosetPoly476_pos : 0 < cGainCosetPoly476 := by
  unfold cGainCosetPoly476
  exact div_pos (pow_pos cA476_pos 2) (by positivity)

/-- (G2) poly-floor gain: `alphaPoly²·deltac·eps²/4 = c·k^{-1455}`. -/
theorem gainCosetPoly476_eq {k : ℕ} (hk : 1 ≤ k) :
    gainCosetPoly476 k = cGainCosetPoly476 * ((k : ℝ) ^ 1455)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold gainCosetPoly476 cGainCosetPoly476 alphaPoly476
  rw [eps452_sq_eq hk]
  unfold deltac452
  have hpow : (k : ℝ) ^ 4 * ((k : ℝ) ^ 724) ^ 2 * (k : ℝ) ^ 3 =
      (k : ℝ) ^ 1455 := by
    rw [← pow_mul, ← pow_add, ← pow_add]
  field_simp [hkpos.ne', hpow]

theorem stepsScale_cosetPoly476_eq {k : ℕ} (hk : 1 ≤ k) :
    stepsScale476 (gainCosetPoly476 k) k =
      (16000 / cGainCosetPoly476) * (k : ℝ) ^ 1455 * H442 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < gainCosetPoly476 k := by
    rw [gainCosetPoly476_eq hk]
    exact mul_pos cGainCosetPoly476_pos (inv_pos.mpr (pow_pos hkpos 1455))
  unfold stepsScale476
  rw [gainCosetPoly476_eq hk]
  field_simp [cGainCosetPoly476_pos.ne', (pow_pos hkpos 1455).ne']

/-- **Fatality, poly coset (e=1455):** budget `<` steps·H² eventually. -/
theorem budget_lt_cost_cosetPoly476 {C : ℝ} (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      budget476 C k < stepsScale476 (gainCosetPoly476 k) k * (H442 k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := budget_lt_pow_mul hC
    (A := 16000 / cGainCosetPoly476) (E := 1455) (m := 3)
    (by exact div_pos (by norm_num) cGainCosetPoly476_pos) (by norm_num)
  refine ⟨max k0 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have h := hk0 k (le_trans (le_max_left k0 1) hk)
  have heq : stepsScale476 (gainCosetPoly476 k) k * (H442 k) ^ 2 =
      (16000 / cGainCosetPoly476) * (k : ℝ) ^ 1455 * (H442 k) ^ 3 := by
    rw [stepsScale_cosetPoly476_eq hk1]; ring
  unfold budget476 at h ⊢
  rw [heq]
  exact h

/-! ## §5. Per-step costs (cited) and (G3) TauE460 benchmark -/

/-- **Per-step log-radius increment** (Sub462 `floor_step_log_inv_le460`
verbatim): `log ρ'⁻¹ ≤ log ρ⁻¹ + 2log τ⁻¹ + 2log|Γ| + log(1+T) + 21`. -/
theorem floor_step_log_inv_le_cited476 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρ ρ' τ : ℝ} {X : Finset G}
    (hρ : 0 < ρ) (hρ'pos : 0 < ρ') (hdpos : 0 < (Γ.card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ)
    (hge : Erdos787Analytic.Sub300RelTransfer.floor265 Γ ρ τ X ≤ ρ') :
    Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 2 * Real.log τ⁻¹ +
      2 * Real.log (Γ.card : ℝ) +
      Real.log (1 + Erdos787Analytic.Sub462Final.T460 Γ ρ X) + 21 :=
  Erdos787Analytic.Sub462Final.floor_step_log_inv_le460
    hρ hρ'pos hdpos hτ hτ4 hX hXB hge

/-- **Row volume shrink `/2`** (Sub474 `volStep471_proved`; `/10` false). -/
theorem volStep471_cited476 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    Erdos787Analytic.Sub474Vol.VolStep471 (G := G) :=
  Erdos787Analytic.Sub474Vol.volStep471_proved

/-- **Corrected coset gain** (Sub473 `exists_cosetDens_ge471`, modulo
its named `ParsevalCentred471`): density `γd·(1+α_B·E)`. -/
theorem coset_cited476 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hParseval : Erdos787Analytic.Sub473Coset.ParsevalCentred471 γ (ρ := ρ) W) :
    ∃ c ∈ bohrSet (Finset.univ.image γ) ρ,
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (Fintype.card G : ℝ)) *
            Erdos787Analytic.Sub473Coset.centredEnergy471 γ W
              (bohrSet (Finset.univ.image γ) ρ)) ≤
        Erdos787Analytic.Sub473Coset.cosetDens471 γ W c :=
  Erdos787Analytic.Sub473Coset.exists_cosetDens_ge471 γ hρ hW hWsub hParseval

/-- Per-step `O(H)` bound is `≤ H²` eventually: `A·H ≤ H²` once `H ≥ A`.
Instantiated with `A` from `2log(1/τ)+2log|Γ|+log(1+T)+21` bounds
(`log(1/τ) = (1/2)log(1/gain)`, `log(1/α) ≤ 4000H`, `log|Γ| = O(H)`),
this is the per-step `H²` in the cost model `steps·H²`. -/
theorem linear_le_H442_sq_eventually (A : ℝ) (_hA : 0 ≤ A) :
    ∃ k0 : ℕ, ∀ k ≥ k0, A * H442 k ≤ (H442 k) ^ 2 := by
  obtain ⟨k0, hk0⟩ := H442_unbounded (max A 1)
  refine ⟨k0, fun k hk => ?_⟩
  have hHge : max A 1 ≤ H442 k := hk0 k hk
  have hHA : A ≤ H442 k := le_trans (le_max_left A 1) hHge
  calc A * H442 k ≤ H442 k * H442 k :=
        mul_le_mul_of_nonneg_right hHA (H442_pos k).le
    _ = (H442 k) ^ 2 := by rw [pow_two]

/-- **(G3) row count cited** (Sub462 `row_count460` verbatim):
`n ≤ Csteps460·k⁴·H` per coordinate under `TauE460` +
comparability `γd ≤ 2α`. -/
theorem tauE_row_count_cited476 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq γdseq : ℕ → ℝ} {n : ℕ}
    (hαpos : ∀ m, 0 < αseq m) (hαle1 : ∀ m, αseq m ≤ 1)
    (hVpos : ∀ m, 0 < Vseq m) (hVle1 : ∀ m, Vseq m ≤ 1)
    (hγdpos : ∀ m, 0 < γdseq m) (hγcomp : ∀ m, γdseq m ≤ 2 * αseq m)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hgn : ∀ s, s < n → αseq s * (1 +
      min (1 / 16) (c460 * (eps452 k) ^ 2 * (((αseq s / Vseq s)) / γdseq s)) / 2) ≤
      αseq (s + 1)) :
    (n : ℝ) ≤ Csteps460 * (k : ℝ) ^ 4 * H442 k :=
  row_count460 hk hαpos hαle1 hVpos hVle1 hγdpos hγcomp hα0 hgn

/-- TauE gain exponent: `c460·ε² = (1024·9216²)⁻¹·k^{-4}` (`e=4`). -/
theorem tauE_gain_eq476 {k : ℕ} (hk : 1 ≤ k) :
    c460 * (eps452 k) ^ 2 = (1 / (1024 * (9216 : ℝ) ^ 2)) * ((k : ℝ) ^ 4)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold c460
  rw [eps452_sq_eq hk]
  field_simp [hkpos.ne']

theorem Csteps460_pos476 : 0 < Csteps460 := by
  unfold Csteps460; norm_num

/-- **(iii) TauE460-form WOULD fit:** total steps `O(k^5H)`
(per-coordinate `k⁴H` × `k` coordinates), cost
`steps·H² = O(k^5H³) ≤ C·k^13H^9` eventually for every `C>0`
(`e=4 ≤ 13 = e_max`).  Conditional benchmark: `TauE460` itself
is false (Sub475 `not_tauE471`). -/
theorem tauE_cost_fits476 {C : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      (Csteps460 * (k : ℝ) ^ 5 * H442 k) * (H442 k) ^ 2 ≤ budget476 C k := by
  obtain ⟨k0, hk0⟩ := fits_pow_le_budget (A := Csteps460) (e := 5)
    Csteps460_pos476.le hC (by norm_num)
  refine ⟨k0, fun k hk => ?_⟩
  have h := hk0 k hk
  unfold budget476
  calc (Csteps460 * (k : ℝ) ^ 5 * H442 k) * (H442 k) ^ 2
      = Csteps460 * (k : ℝ) ^ 5 * (H442 k) ^ 3 := by ring
    _ ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := h

/-- Per-coordinate TauE fit (`k⁴H·H²`, `e=4`). -/
theorem tauE_cost_fits_percoord476 {C : ℝ} (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      (Csteps460 * (k : ℝ) ^ 4 * H442 k) * (H442 k) ^ 2 ≤ budget476 C k := by
  obtain ⟨k0, hk0⟩ := fits_pow_le_budget (A := Csteps460) (e := 4)
    Csteps460_pos476.le hC (by norm_num)
  refine ⟨k0, fun k hk => ?_⟩
  have h := hk0 k hk
  unfold budget476
  calc (Csteps460 * (k : ℝ) ^ 4 * H442 k) * (H442 k) ^ 2
      = Csteps460 * (k : ℝ) ^ 4 * (H442 k) ^ 3 := by ring
    _ ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 := h

/-! ## §6. Config verdict -/

/-- `oneThirteenthThreshold C k = exp(budget476 C k)` (definitions). -/
theorem oneThirteenthThreshold_eq476 (C : ℝ) (k : ℕ) :
    oneThirteenthThreshold C k = Real.exp (budget476 C k) := by
  unfold oneThirteenthThreshold budget476 H442
  rfl

/-- **Main verdict:** under the available gains (G1) (both floors)
and (G2), `Config C k` (Sub437, threshold `exp(C·k^13H^9)`,
density `1/(17Dd^4)`) is **NOT reachable by the 435 iterator**:
for every `k0` there is `k ≥ k0` at which every available-gain
steps·H² cost scale exceeds the budget.  Required gain exponent
`e ≤ e_max = 13` (§2); available `e = 731` (G1-deltac), `1452`
(G1-α²), `1455` (G2-poly), `∞` superpolynomial (G2-exp). -/
theorem config_not_reachable476 {C : ℝ} (hC : 0 ≤ C) (k0 : ℕ) :
    ∃ k ≥ k0,
      budget476 C k < stepsScale476 (gainAlphaDelta476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainAlphaSq476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainCoset476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainCosetPoly476 k) k * (H442 k) ^ 2 := by
  obtain ⟨k1, hk1⟩ := budget_lt_cost_alphaDelta476 hC
  obtain ⟨k2, hk2⟩ := budget_lt_cost_alphaSq476 hC
  obtain ⟨k3, hk3⟩ := budget_lt_cost_coset476 hC
  obtain ⟨k4, hk4⟩ := budget_lt_cost_cosetPoly476 hC
  refine ⟨max k0 (max (max k1 k2) (max k3 k4)), ?_, ?_, ?_, ?_, ?_⟩
  · exact le_max_left _ _
  · exact hk1 _ (by omega)
  · exact hk2 _ (by omega)
  · exact hk3 _ (by omega)
  · exact hk4 _ (by omega)

#print axioms Dd_le_const_pow181
#print axioms pow181_le_Dd
#print axioms Dd_le_pow200_eventually
#print axioms alphaPoly476_le_config
#print axioms emax13_476
#print axioms budget_lt_cost_alphaDelta476
#print axioms stepsScale_alphaSq_ge_1448
#print axioms budget_lt_cost_coset476
#print axioms stepsScale_coset_ge_exp1448
#print axioms tauE_cost_fits476
#print axioms config_not_reachable476
#print axioms row_steps_alphaDelta476
#print axioms steps_ge_of_gain_le476

end

end Erdos787Analytic.Sub481Ledger
