import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub331Prop810V3
import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub337PrimeEff

/-!
# Sub273: exponent-12 instantiation for the strong threshold (scratch)

Scratch only: `C:\Temp\opencode\sub273_d12.lean` (+ report
`C:\Temp\opencode\sub273_d12.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub273_d12.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim inputs audited

* Sub335 `final_arith271_strong12` (Sub335Exponent.lean:918-928):
  hypothesis, verbatim,
  `(hTboundS : ∀ r : ℕ, Real.log (T271 r) ≤ C_T * Real.log ((r : ℝ) + 2))`
  about Sub331's `T271 r = ∑_{k≤r} (X0fam271 k + 1)`; conclusion
  `totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12`.
  Its proof (lines 923-928) does **not** use `hTboundS`: the inequality
  is pure arithmetic on the upper-bound expression `totalLossS272`
  (built from `cpUBS272`/`csUBS272` at `Rmax272 K63 (d0+2)`);
  `hTboundS` is what *justifies* those UBs for the actual
  `Cp271 r (T271 r)` (Sub335 `cp271_le_cpUBS272`/`cs271_le_csUBS272`,
  §4). Consequently Sub335's theorem cannot be "instantiated" at a
  different threshold function in Lean (`T271` is a fixed def, not a
  variable): §4 below reproves the same 6-line arithmetic for the
  Strong alias and supplies the per-rank justification for the Strong
  threshold separately. The consumed hypothesis form is exactly the
  verbatim one above with `T271 r` replaced by the Strong threshold
  `T271Strong272 r` (§2), resp. an arbitrary `Tfun r` (§1, §4 gen).
* Sub331 `Cp271 r T = Cp810 (1/512) + 2·log₂(1024·r·T) + 1`,
  `Cs271 r T = Cs810 (1/512) + log₂(1024·r·T) + 1` (§3);
  `hProp810_v3_of_le271` consumption (lines 850-867):
  `(hCp : ∀ r, Cp271 r (T271 r) ≤ CpR)`, `(hCs : ∀ r, Cs271 r (T271 r) ≤ CsR)`
  for FIXED record constants — unsatisfiable for the old `T271`
  (Sub335 `cp271_unbounded272`/`cs271_unbounded272`, §7; and likewise
  for any threshold sum with `T r ≳ r`). The `d0`-dependent UB route
  (`cpUBS272` at `R = Rmax272 K63 (d0+2)`, absorbed into
  `(d0+2)^12`) is the replacement formalized here.
* Sub335 explicit constants (verbatim):
  `CpCoefS272 K63 C_T = 49 + 2·Lb272 K63 + (2·C_T/log 2)·(Acoef272 K63 + 11)`,
  `CsCoefS272 K63 C_T = 44 + 24/log 2 + Lb272 K63 + (C_T/log 2)·(Acoef272 K63 + 11)`,
  `CtotalS272 K63 C_T = CpCoefS272·Acoef272·Lb272
    + 2·Cstep265·CsCoefS272·Acoef272·Lb272 + 2`,
  `Acoef272 K63 = 1 + Cstep265·K63`, `Lb272 K63 = (Acoef272 K63 + 9)/log 2`,
  `Rmax272 K63 D = Acoef272 K63 · D^9` (= Sub322 `Rbound269 h D`,
  Sub335 `Rmax272_eq_Rbound269`), step bound `n ≤ Cstep265·D`
  (Sub335 `steps_bound272`), rank growth `rn ≤ Rmax272`
  (Sub335 `rankGrowth272`).
* Sub337 `T271272 r = ∑_{k≤r} (X0nat272 k + 1)` with
  `X0nat272 r = ⌈exp(1000(r+2)log(r+2))⌉₊` satisfies only the WEAK
  bound `log (T271272 r) ≤ 4000·(r+2)·log(r+2)`
  (`Sub337PrimeEff.log_T271272_le272`); §6 proves the strong form
  `log (T271272 r) ≤ C_T·log(r+2)` is FALSE for every `C_T`
  (lower bound `log (T271272 r) ≥ 1000·(r+2)·log(r+2)`). So
  Sub337's `T271272` cannot serve as the Strong threshold: it gives
  only the weak `D^21` bound (Sub335 `final_arith271_weak`).
* Sub322 `final_arith269` (lines 1207-1223): conclusion
  `(cardT:ℝ)^2 · exp(-(Cexpl269 h · ℓ^12)) ≤ midn` with
  `ℓ = log(2M/cardT)`, `Cexpl269 h = C0total269 h · 531441/(log 2)^11`
  (lines 428-430), via `D = d0+2 ≤ 3ℓ/log 2` (lines 1249-1253) and
  `C0total269 h · D^12 · log 2 ≤ Cexpl269 h · ℓ^12` (lines 1261-1275).
  Sub302 `KMInput230le265 C` (lines 83-88) is exactly
  `(cardT)^2 · exp(-(C·(log(2M/cardT))^12)) ≤ midRepInt T`.
  Hence a bound `totalLoss ≤ C·(d0+2)^12` feeds the KM input with
  `C_KM = C·531441/(log 2)^11` once `d0+2 ≤ 3ℓ/log 2`; §5 formalizes
  exactly this factor conversion (`exp_neg_Cexpl_le_rpow272`,
  `kmInput_factor12_272`). Re-running Sub322's `final_arith269`
  skeleton with the `d0`-dependent constants `cpUBS272`/`csUBS272`
  in place of the fixed record `Cprog`/`Csize` is the remaining
  integration step (NOT proved here; see report).

## Sibling status

At writing time `C:\Temp\opencode\sub273_primeStrong.lean` /
`sub273_primeStrong.md` did not exist. §1/§4 (`*_gen273`,
`final_arith272_gen`, `kmExponent12_272_gen`) are therefore proved
for an ARBITRARY threshold function `Tfun` under the verbatim strong
hypothesis, so the sibling's Strong threshold (whatever its exact
formula/`C_T`) instantiates them directly. §2 additionally defines
an explicit placeholder Strong threshold
`X0S272 r = 40(r+2)(log(r+2)+1) + 16384`,
`T271Strong272 r = ∑_{k≤r} (X0S272 k + 1)`, and PROVES its strong
log bound with `C_T = 17` (`log_T271Strong272_le17`); the
prime-supply effectiveness of `X0S272` is the sibling's deliverable
and is not claimed here (only the log bound, which is pure
definition arithmetic, is used).
-/

open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub337PrimeEff

namespace Erdos787Analytic.Sub341D12

/-! ## §1. Generic threshold function: strong domination of `Cp271`/`Cs271` -/

theorem logb2_1024_mul_eq_gen273 {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {r : ℕ} (hr1 : 1 ≤ r) :
    Real.logb 2 (1024 * (r : ℝ) * Tfun r)
      = 10 + Real.logb 2 (r : ℝ) + Real.logb 2 (Tfun r) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  calc Real.logb 2 (1024 * (r : ℝ) * Tfun r)
      = Real.logb 2 (1024 * (r : ℝ)) + Real.logb 2 (Tfun r) :=
        Real.logb_mul (mul_ne_zero (by norm_num) hrpos.ne') (hTpos r).ne'
    _ = (Real.logb 2 1024 + Real.logb 2 (r : ℝ)) + Real.logb 2 (Tfun r) := by
        rw [Real.logb_mul (by norm_num) hrpos.ne']
    _ = 10 + Real.logb 2 (r : ℝ) + Real.logb 2 (Tfun r) := by
        rw [logb2_1024_eq272]

/-- Generic domination: any bound `B` on `logb 2 (Tfun r)` bounds
`Cp271 r (Tfun r)` at ranks `r ≤ R`. -/
theorem cp271_le_of_logbT_le_gen273 {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {r : ℕ} {R B : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hB : Real.logb 2 (Tfun r) ≤ B) :
    Cp271 r (Tfun r) ≤ 49 + 2 * Real.logb 2 R + 2 * B := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogbr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 R :=
    logb2_mono265 hrpos hrR
  unfold Cp271
  rw [cp512_eq, logb2_1024_mul_eq_gen273 hTpos hr1]
  linarith [hlogbr, hB]

/-- Generic domination for `Cs271`. -/
theorem cs271_le_of_logbT_le_gen273 {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {r : ℕ} {R B : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hB : Real.logb 2 (Tfun r) ≤ B) :
    Cs271 r (Tfun r) ≤ 44 + Real.logb 2 24 + Real.logb 2 R + B := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogbr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 R :=
    logb2_mono265 hrpos hrR
  unfold Cs271
  rw [cs512_eq, logb2_1024_mul_eq_gen273 hTpos hr1]
  linarith [hlogbr, hB]

/-- Strong `hTboundS` at a single rank, in `logb 2` form. -/
theorem logbT_le_strong_gen273_at {Tfun : ℕ → ℝ} {C_T R : ℝ} {r : ℕ}
    (hC_T : (0 : ℝ) ≤ C_T)
    (hTr : Real.log (Tfun r) ≤ C_T * Real.log ((r : ℝ) + 2))
    (hrR : (r : ℝ) ≤ R) :
    Real.logb 2 (Tfun r) ≤ (C_T / Real.log 2) * Real.log (R + 2) := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlogle : Real.log ((r : ℝ) + 2) ≤ Real.log (R + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hlogle hC_T
  unfold Real.logb
  calc Real.log (Tfun r) / Real.log 2
      ≤ (C_T * Real.log (R + 2)) / Real.log 2 :=
        div_le_div_of_nonneg_right (le_trans hTr h2)
          (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    _ = (C_T / Real.log 2) * Real.log (R + 2) := by ring

theorem cp271T_le_cpUBS272_gen273_at {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTr : Real.log (Tfun r) ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cp271 r (Tfun r) ≤ cpUBS272 C_T R := by
  have hB := logbT_le_strong_gen273_at hC_T hTr hrR
  calc Cp271 r (Tfun r)
      ≤ 49 + 2 * Real.logb 2 R
        + 2 * ((C_T / Real.log 2) * Real.log (R + 2)) :=
        cp271_le_of_logbT_le_gen273 hTpos hr1 hrR hB
    _ = cpUBS272 C_T R := by unfold cpUBS272; ring

theorem cs271T_le_csUBS272_gen273_at {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTr : Real.log (Tfun r) ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cs271 r (Tfun r) ≤ csUBS272 C_T R := by
  have hB := logbT_le_strong_gen273_at hC_T hTr hrR
  calc Cs271 r (Tfun r)
      ≤ 44 + Real.logb 2 24 + Real.logb 2 R
        + ((C_T / Real.log 2) * Real.log (R + 2)) :=
        cs271_le_of_logbT_le_gen273 hTpos hr1 hrR hB
    _ = csUBS272 C_T R := by unfold csUBS272; ring

/-! ## §2. Per-rank losses for a generic threshold -/

/-- Many-progressions loss at rank `r` for threshold function `Tfun`. -/
noncomputable def progLossT273 (Tfun : ℕ → ℝ) (r : ℕ) : ℝ :=
  Cp271 r (Tfun r) * (r : ℝ) * Real.logb 2 (r : ℝ)

/-- Size loss at rank `r` for threshold function `Tfun`. -/
noncomputable def sizeLossT273 (Tfun : ℕ → ℝ) (r : ℕ) : ℝ :=
  Cs271 r (Tfun r) * (r : ℝ) * Real.logb 2 (r : ℝ)

theorem progLossT273_le {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTr : Real.log (Tfun r) ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) (hR1 : (1 : ℝ) ≤ R) :
    progLossT273 Tfun r ≤ cpUBS272 C_T R * R * Real.logb 2 R := by
  have hcp := cp271T_le_cpUBS272_gen273_at hTpos hC_T hTr hr1 hrR
  have hcpbnn : (0 : ℝ) ≤ cpUBS272 C_T R := cpUBS272_nonneg hC_T hR1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlogbrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) hr1R
  have hrr : (r : ℝ) * Real.logb 2 (r : ℝ) ≤ R * Real.logb 2 R :=
    mul_le_mul hrR (logb2_mono265 hrpos hrR) hlogbrnn (by linarith)
  unfold progLossT273
  calc Cp271 r (Tfun r) * (r : ℝ) * Real.logb 2 (r : ℝ)
      = Cp271 r (Tfun r) * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
    _ ≤ cpUBS272 C_T R * (R * Real.logb 2 R) :=
        mul_le_mul hcp hrr (mul_nonneg hrpos.le hlogbrnn) hcpbnn
    _ = cpUBS272 C_T R * R * Real.logb 2 R := by ring

theorem sizeLossT273_le {Tfun : ℕ → ℝ} (hTpos : ∀ r, 0 < Tfun r)
    {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTr : Real.log (Tfun r) ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) (hR1 : (1 : ℝ) ≤ R) :
    sizeLossT273 Tfun r ≤ csUBS272 C_T R * R * Real.logb 2 R := by
  have hcs := cs271T_le_csUBS272_gen273_at hTpos hC_T hTr hr1 hrR
  have hcsbnn : (0 : ℝ) ≤ csUBS272 C_T R := csUBS272_nonneg hC_T hR1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlogbrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) hr1R
  have hrr : (r : ℝ) * Real.logb 2 (r : ℝ) ≤ R * Real.logb 2 R :=
    mul_le_mul hrR (logb2_mono265 hrpos hrR) hlogbrnn (by linarith)
  unfold sizeLossT273
  calc Cs271 r (Tfun r) * (r : ℝ) * Real.logb 2 (r : ℝ)
      = Cs271 r (Tfun r) * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
    _ ≤ csUBS272 C_T R * (R * Real.logb 2 R) :=
        mul_le_mul hcs hrr (mul_nonneg hrpos.le hlogbrnn) hcsbnn
    _ = csUBS272 C_T R * R * Real.logb 2 R := by ring

/-! ## §3. Explicit Strong threshold (placeholder pending sibling) -/

/-- Explicit Strong threshold (sibling interface placeholder):
`X0S272 r = 40(r+2)(log(r+2)+1) + 16384`. Its prime-supply
effectiveness is NOT proved here; only its log growth is. -/
noncomputable def X0S272 (r : ℕ) : ℝ :=
  40 * ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) + 16384

/-- Strong threshold sum, parallel to Sub331 `T271` / Sub337 `T271272`. -/
noncomputable def T271Strong272 (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (X0S272 k + 1)

theorem X0S272_ge_16384 (r : ℕ) : (16384 : ℝ) ≤ X0S272 r := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlognn : (0 : ℝ) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have hterm : (0 : ℝ) ≤ 40 * ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  unfold X0S272
  linarith [hterm]

theorem X0S272_pos (r : ℕ) : (0 : ℝ) < X0S272 r := by
  have h := X0S272_ge_16384 r
  linarith

theorem X0S272_ge_128 (r : ℕ) : (128 : ℝ) ≤ X0S272 r := by
  have h := X0S272_ge_16384 r
  linarith

theorem X0S272_mono {k r : ℕ} (hkr : k ≤ r) : X0S272 k ≤ X0S272 r := by
  have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
  have hT : ((k : ℝ) + 2) ≤ ((r : ℝ) + 2) := by linarith
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlog : Real.log ((k : ℝ) + 2) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_le_log (by linarith) hT
  have hlogknn : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith)
    linarith
  have hprod : ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 1)
      ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) :=
    mul_le_mul hT (by linarith [hlog]) hlogknn (by linarith)
  calc X0S272 k
      = 40 * (((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 1)) + 16384 := by
        unfold X0S272; ring
    _ ≤ 40 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) + 16384 := by
        have h := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 40 by norm_num)
        linarith [h]
    _ = X0S272 r := by unfold X0S272; ring

theorem X0S272_le_T271Strong272 {k r : ℕ} (hk : k ≤ r) :
    X0S272 k ≤ T271Strong272 r := by
  have hterms : ∀ i ∈ Finset.range (r + 1), (0 : ℝ) ≤ X0S272 i + 1 := by
    intro i _
    have h := X0S272_ge_16384 i
    linarith
  have h := Finset.single_le_sum hterms
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  unfold T271Strong272
  linarith [h]

theorem T271Strong272_pos (r : ℕ) : (0 : ℝ) < T271Strong272 r := by
  have h1 := X0S272_le_T271Strong272 (Nat.zero_le r)
  have h2 := X0S272_ge_16384 0
  linarith

theorem T271Strong272_ge_128 (r : ℕ) : (128 : ℝ) ≤ T271Strong272 r := by
  have h1 := X0S272_le_T271Strong272 (Nat.zero_le r)
  have h2 := X0S272_ge_16384 0
  linarith

theorem T271Strong272_le (r : ℕ) :
    T271Strong272 r ≤ ((r : ℝ) + 1) * (X0S272 r + 1) := by
  calc T271Strong272 r
      ≤ ∑ _k ∈ Finset.range (r + 1), (X0S272 r + 1) := by
        unfold T271Strong272
        apply Finset.sum_le_sum
        intro k hk
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h := X0S272_mono hkr
        linarith
    _ = ((r : ℝ) + 1) * (X0S272 r + 1) := by
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]
        ring

/-- `X0S272 r + 1 ≤ (r+2)^16` (crude polynomial bound; `log y ≤ y`). -/
theorem X0S272_add_one_le_pow16 (r : ℕ) :
    X0S272 r + 1 ≤ ((r : ℝ) + 2) ^ 16 := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hy2 : (2 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  have hypos : (0 : ℝ) < (r : ℝ) + 2 := by linarith
  have hlogy : Real.log ((r : ℝ) + 2) ≤ (r : ℝ) + 2 := by
    have h := Real.log_le_sub_one_of_pos hypos
    linarith
  have h1 : 40 * ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)
      ≤ 60 * ((r : ℝ) + 2) ^ 2 := by
    have ha : 40 * ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)
        ≤ 40 * ((r : ℝ) + 2) * (((r : ℝ) + 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hlogy])
        (by linarith [hypos.le] : (0 : ℝ) ≤ 40 * ((r : ℝ) + 2))
    have hb : 40 * ((r : ℝ) + 2) * (((r : ℝ) + 2) + 1)
        ≤ 60 * ((r : ℝ) + 2) ^ 2 := by
      have h : (0 : ℝ) ≤ ((r : ℝ) + 2) * (((r : ℝ) + 2) - 2) :=
        mul_nonneg hypos.le (by linarith)
      nlinarith [h]
    exact le_trans ha hb
  have hy2sq : (4 : ℝ) ≤ ((r : ℝ) + 2) ^ 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ ((r : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hy2 2
  have h2 : (16384 : ℝ) ≤ 4096 * ((r : ℝ) + 2) ^ 2 := by
    nlinarith [hy2sq]
  have h3 : X0S272 r + 1 ≤ 16384 * ((r : ℝ) + 2) ^ 2 := by
    have hsqnn : (0 : ℝ) ≤ ((r : ℝ) + 2) ^ 2 := pow_nonneg hypos.le 2
    have hcoef : 4157 * ((r : ℝ) + 2) ^ 2 ≤ 16384 * ((r : ℝ) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) hsqnn
    have h1sq : (1 : ℝ) ≤ ((r : ℝ) + 2) ^ 2 :=
      le_trans (by norm_num) hy2sq
    unfold X0S272
    linarith [h1, h2, hcoef, h1sq]
  have h4 : 16384 * ((r : ℝ) + 2) ^ 2 ≤ ((r : ℝ) + 2) ^ 16 := by
    have h214 : (16384 : ℝ) ≤ ((r : ℝ) + 2) ^ 14 := by
      calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
        _ ≤ ((r : ℝ) + 2) ^ 14 := pow_le_pow_left₀ (by norm_num) hy2 14
    calc 16384 * ((r : ℝ) + 2) ^ 2
        ≤ ((r : ℝ) + 2) ^ 14 * ((r : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h214 (pow_nonneg hypos.le 2)
      _ = ((r : ℝ) + 2) ^ 16 := (pow_add _ 14 2).symm
  exact le_trans h3 h4

/-- **Strong log bound for the explicit Strong threshold**, with
`C_T = 17`: `log (T271Strong272 r) ≤ 17 · log (r+2)` for all `r`. -/
theorem log_T271Strong272_le17 (r : ℕ) :
    Real.log (T271Strong272 r) ≤ 17 * Real.log ((r : ℝ) + 2) := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hypos : (0 : ℝ) < (r : ℝ) + 2 := by linarith
  have hTle : T271Strong272 r ≤ ((r : ℝ) + 2) ^ 17 := by
    calc T271Strong272 r
        ≤ ((r : ℝ) + 1) * (X0S272 r + 1) := T271Strong272_le r
      _ ≤ ((r : ℝ) + 2) * (((r : ℝ) + 2) ^ 16) :=
          mul_le_mul (by linarith) (X0S272_add_one_le_pow16 r)
            (by have h := X0S272_ge_16384 r; linarith) hypos.le
      _ = ((r : ℝ) + 2) ^ 1 * (((r : ℝ) + 2) ^ 16) := by rw [pow_one]
      _ = ((r : ℝ) + 2) ^ 17 := (pow_add _ 1 16).symm
  calc Real.log (T271Strong272 r)
      ≤ Real.log (((r : ℝ) + 2) ^ 17) :=
        Real.log_le_log (T271Strong272_pos r) hTle
    _ = 17 * Real.log ((r : ℝ) + 2) := by simp [Real.log_pow]

/-- The verbatim Sub335 strong hypothesis form, discharged for the
explicit Strong threshold with `C_T = 17`. -/
theorem hTboundS272_explicit :
    ∀ r : ℕ, Real.log (T271Strong272 r) ≤ 17 * Real.log ((r : ℝ) + 2) :=
  fun r => log_T271Strong272_le17 r

/-! ## §4. Strong enlarged constants and total loss -/

/-- Strong enlarged progression constant at the Strong threshold. -/
noncomputable def Cp271S272 (r : ℕ) : ℝ := Cp271 r (T271Strong272 r)

/-- Strong enlarged size constant at the Strong threshold. -/
noncomputable def Cs271S272 (r : ℕ) : ℝ := Cs271 r (T271Strong272 r)

/-- Strong many-progressions per-rank loss. -/
noncomputable def progLossS272 (r : ℕ) : ℝ := progLossT273 T271Strong272 r

/-- Strong size per-rank loss. -/
noncomputable def sizeLossS272 (r : ℕ) : ℝ := sizeLossT273 T271Strong272 r

theorem cp271S272_le_cpUBS272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cp271S272 r ≤ cpUBS272 C_T R :=
  cp271T_le_cpUBS272_gen273_at (fun r => T271Strong272_pos r) hC_T
    (hTboundS272 r) hr1 hrR

theorem cs271S272_le_csUBS272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cs271S272 r ≤ csUBS272 C_T R :=
  cs271T_le_csUBS272_gen273_at (fun r => T271Strong272_pos r) hC_T
    (hTboundS272 r) hr1 hrR

/-- `≥2`-rank variant of the Strong hypothesis form (consumes only
`hTboundS272` at ranks `≥ 2`, as in Prop 8.10 applications). -/
theorem cp271S272_le_cpUBS272_of_ge_two {C_T R : ℝ} {r : ℕ}
    (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, 2 ≤ r → Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr2 : 2 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cp271S272 r ≤ cpUBS272 C_T R :=
  cp271T_le_cpUBS272_gen273_at (fun r => T271Strong272_pos r) hC_T
    (hTboundS272 r hr2) (by omega) hrR

theorem cs271S272_le_csUBS272_of_ge_two {C_T R : ℝ} {r : ℕ}
    (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, 2 ≤ r → Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr2 : 2 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cs271S272 r ≤ csUBS272 C_T R :=
  cs271T_le_csUBS272_gen273_at (fun r => T271Strong272_pos r) hC_T
    (hTboundS272 r hr2) (by omega) hrR

/-- S-version total loss in this namespace: alias of Sub335
`totalLossS272` (the UB expression at `Rmax272 K63 (d0+2)`). -/
noncomputable def totalLoss272 (K63 : ℕ) (C_T d0 : ℝ) : ℝ :=
  totalLossS272 K63 C_T d0

/-- **Strong final arithmetic** (Strong-threshold form of Sub335
`final_arith271_strong12`): under the verbatim strong hypothesis
for `T271Strong272`, for all `d0 ≥ 0`,
`totalLoss272 K63 C_T d0 ≤ CtotalS272 K63 C_T · (d0+2)^12`.
The inequality itself is the Sub335 UB arithmetic (its proof does
not use `hTboundS272`); the hypothesis justifies the UBs for the
actual Strong losses via `cp271S272_le_cpUBS272` above. -/
theorem final_arith272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) :
    totalLoss272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  show totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12
  unfold totalLossS272 CtotalS272
  exact totalLossGen272_le (CpCoefS272_nonneg hC_T) (CsCoefS272_nonneg hC_T)
    (cpUBS272_nonneg hC_T hR1) (csUBS272_nonneg hC_T hR1) hd0
    (cpUBS272_le hC_T hD1) (csUBS272_le hC_T hD1)

/-- Generic-threshold form (sibling interface): for ANY threshold
function `Tfun` satisfying the verbatim strong hypothesis, the
`D^12` total-loss bound holds and the actual per-rank Strong
constants are dominated by the UBs at `Rmax272`. -/
theorem final_arith272_gen {Tfun : ℕ → ℝ} {K63 : ℕ} {C_T : ℝ}
    (hTpos : ∀ r, 0 < Tfun r) (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (Tfun r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) :
    totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12 ∧
    (∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rmax272 K63 (d0 + 2) →
      Cp271 r (Tfun r) ≤ cpUBS272 C_T (Rmax272 K63 (d0 + 2))) ∧
    (∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rmax272 K63 (d0 + 2) →
      Cs271 r (Tfun r) ≤ csUBS272 C_T (Rmax272 K63 (d0 + 2))) := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  have hmain : totalLossS272 K63 C_T d0
      ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12 := by
    unfold totalLossS272 CtotalS272
    exact totalLossGen272_le (CpCoefS272_nonneg hC_T) (CsCoefS272_nonneg hC_T)
      (cpUBS272_nonneg hC_T hR1) (csUBS272_nonneg hC_T hR1) hd0
      (cpUBS272_le hC_T hD1) (csUBS272_le hC_T hD1)
  refine ⟨hmain, ?_, ?_⟩
  · intro r hr2 hrR
    exact cp271T_le_cpUBS272_gen273_at hTpos hC_T (hTboundS r) (by omega) hrR
  · intro r hr2 hrR
    exact cs271T_le_csUBS272_gen273_at hTpos hC_T (hTboundS r) (by omega) hrR

/-- Per-rank Strong domination at the terminal rank bound. -/
theorem perRank272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) :
    (∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rmax272 K63 (d0 + 2) →
      Cp271S272 r ≤ cpUBS272 C_T (Rmax272 K63 (d0 + 2))) ∧
    (∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rmax272 K63 (d0 + 2) →
      Cs271S272 r ≤ csUBS272 C_T (Rmax272 K63 (d0 + 2))) := by
  constructor
  · intro r hr2 hrR
    exact cp271S272_le_cpUBS272 hC_T hTboundS272 (by omega) hrR
  · intro r hr2 hrR
    exact cs271S272_le_csUBS272 hC_T hTboundS272 (by omega) hrR

theorem cpUBS_term_le_totalLoss272 {K63 : ℕ} {C_T d0 : ℝ}
    (hC_T : (0 : ℝ) ≤ C_T) (hd0 : (0 : ℝ) ≤ d0) :
    cpUBS272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))
      ≤ totalLoss272 K63 C_T d0 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  have hsizenn : (0 : ℝ) ≤ 2 * (Cstep265 * (d0 + 2))
      * (csUBS272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg Cstep265_nonneg (by linarith)))
      (mul_nonneg (mul_nonneg (csUBS272_nonneg hC_T hR1) (Rmax272_nonneg K63 hD1))
        (logb2_Rmax272_nonneg K63 hD1))
  have hDnn : (0 : ℝ) ≤ (d0 + 2) + 1 := by linarith
  show cpUBS272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))
      ≤ totalLossS272 K63 C_T d0
  unfold totalLossS272 totalLossGen272
  linarith [hsizenn, hDnn]

/-- The actual Strong many-progressions per-rank loss is bounded by
the S-version total loss. -/
theorem progLossS272_le_totalLoss272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) {r : ℕ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ Rmax272 K63 (d0 + 2)) :
    progLossS272 r ≤ totalLoss272 K63 C_T d0 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  have h1 : progLossT273 T271Strong272 r
      ≤ cpUBS272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
    progLossT273_le (fun r => T271Strong272_pos r) hC_T (hTboundS272 r)
      hr1 hrR hR1
  exact le_trans h1 (cpUBS_term_le_totalLoss272 hC_T hd0)

/-- Strong size per-rank loss bound (per step). -/
theorem sizeLossS272_le {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) (hR1 : (1 : ℝ) ≤ R) :
    sizeLossS272 r ≤ csUBS272 C_T R * R * Real.logb 2 R :=
  sizeLossT273_le (fun r => T271Strong272_pos r) hC_T (hTboundS272 r)
    hr1 hrR hR1

/-! ## §5. Deliverable: exponent-12 existential -/

/-- **Deliverable**: `∃ C, ∀ d0 ≥ 0, totalLoss272 d0 ≤ C·(d0+2)^12`,
with witness `C = CtotalS272 K63 C_T` (explicit in `K63`, `C_T`
through `CpCoefS272`/`CsCoefS272`/`Acoef272`/`Lb272`/`Cstep265`). -/
theorem kmExponent12_272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2)) :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLoss272 K63 C_T d0 ≤ C * (d0 + 2) ^ 12 :=
  ⟨CtotalS272 K63 C_T,
    fun d0 hd0 => final_arith272 hC_T hTboundS272 hd0⟩

/-- Generic-threshold deliverable (sibling interface). -/
theorem kmExponent12_272_gen {Tfun : ℕ → ℝ} {K63 : ℕ} {C_T : ℝ}
    (hTpos : ∀ r, 0 < Tfun r) (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (Tfun r)
      ≤ C_T * Real.log ((r : ℝ) + 2)) :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLossS272 K63 C_T d0 ≤ C * (d0 + 2) ^ 12 :=
  ⟨CtotalS272 K63 C_T,
    fun d0 hd0 => (final_arith272_gen hTpos hC_T hTboundS hd0).1⟩

/-- Unconditional explicit deliverable for the placeholder Strong
threshold, with `C_T = 17` and `C = CtotalS272 K63 17`. -/
theorem kmExponent12_272_explicit {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLoss272 K63 17 d0 ≤ C * (d0 + 2) ^ 12 :=
  kmExponent12_272 (by norm_num) hTboundS272_explicit

/-! ## §6. KM factor conversion: what `totalLoss ≤ C·(d0+2)^12` feeds -/

/-- The KM constant obtained from `C` by the Sub322 conversion
`Cexpl = C · 3^12/(log 2)^11` (cf. `Cexpl269`). -/
noncomputable def Cexpl272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  CtotalS272 K63 C_T * 531441 / (Real.log 2) ^ 11

/-- Factor conversion: if `TL ≤ C·(d0+2)^12` and `d0+2 ≤ 3ℓ/log 2`
(the Sub322 `hDle` relation with `ℓ = log(2M/cardT)`), then
`exp(-(C·531441/(log 2)^11)·ℓ^12) ≤ 2^(-TL)`. -/
theorem exp_neg_Cexpl_le_rpow272 {C TL d0 ℓ : ℝ} (hC : (0 : ℝ) ≤ C)
    (hTL : TL ≤ C * (d0 + 2) ^ 12) (hd0 : (0 : ℝ) ≤ d0) (hℓ : (0 : ℝ) ≤ ℓ)
    (hle : d0 + 2 ≤ 3 * ℓ / Real.log 2) :
    Real.exp (-((C * 531441 / (Real.log 2) ^ 11) * ℓ ^ 12))
      ≤ (2 : ℝ) ^ (-TL) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := hlog2pos.le
  have hlog2ne : Real.log 2 ≠ 0 := hlog2pos.ne'
  have hpow : (d0 + 2) ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
    pow_le_pow_left₀ (by linarith) hle 12
  have heq : (C * (3 * ℓ / Real.log 2) ^ 12) * Real.log 2
      = (C * 531441 / (Real.log 2) ^ 11) * ℓ ^ 12 := by
    have h3 : (3 : ℝ) ^ 12 = 531441 := by norm_num
    rw [div_pow, mul_pow, h3]
    field_simp
  have hmul : TL * Real.log 2 ≤ (C * 531441 / (Real.log 2) ^ 11) * ℓ ^ 12 := by
    calc TL * Real.log 2
        ≤ (C * (d0 + 2) ^ 12) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hTL hlog2nn
      _ ≤ (C * (3 * ℓ / Real.log 2) ^ 12) * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hC) hlog2nn
      _ = (C * 531441 / (Real.log 2) ^ 11) * ℓ ^ 12 := heq
  have hrpow : (2 : ℝ) ^ (-TL) = Real.exp (-(TL * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hrpow]
  exact Real.exp_le_exp.mpr (by linarith [hmul])

/-- KM-input factor form: `exp(-(Cexpl272·ℓ^12)) ≤ 2^(-totalLoss272)`,
the factor appearing in `KMInput230le265 (Cexpl272 K63 C_T)` after
the Sub322 `final_arith269` skeleton is rerun with the
`d0`-dependent Strong constants. -/
theorem kmInput_factor12_272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS272 : ∀ r : ℕ, Real.log (T271Strong272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 ℓ : ℝ} (hd0 : (0 : ℝ) ≤ d0) (hℓ : (0 : ℝ) ≤ ℓ)
    (hle : d0 + 2 ≤ 3 * ℓ / Real.log 2) :
    Real.exp (-(Cexpl272 K63 C_T * ℓ ^ 12))
      ≤ (2 : ℝ) ^ (-(totalLoss272 K63 C_T d0)) :=
  exp_neg_Cexpl_le_rpow272 (CtotalS272_nonneg hC_T)
    (final_arith272 hC_T hTboundS272 hd0) hd0 hℓ hle

/-! ## §7. Threshold alignment: monotonicity, and Sub337 failure -/

/-- `Cp271` is monotone in the threshold argument. -/
theorem Cp271_mono273 {r : ℕ} {T1 T2 : ℝ} (hr1 : 1 ≤ r) (hT1 : 0 < T1)
    (hle : T1 ≤ T2) : Cp271 r T1 ≤ Cp271 r T2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hpos : (0 : ℝ) < 1024 * (r : ℝ) * T1 := by
    apply mul_pos _ hT1
    positivity
  have hmono : Real.logb 2 (1024 * (r : ℝ) * T1)
      ≤ Real.logb 2 (1024 * (r : ℝ) * T2) :=
    Real.logb_le_logb_of_le (by norm_num) hpos
      (mul_le_mul_of_nonneg_left hle (by positivity))
  unfold Cp271
  linarith [hmono]

/-- `Cs271` is monotone in the threshold argument. -/
theorem Cs271_mono273 {r : ℕ} {T1 T2 : ℝ} (hr1 : 1 ≤ r) (hT1 : 0 < T1)
    (hle : T1 ≤ T2) : Cs271 r T1 ≤ Cs271 r T2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hpos : (0 : ℝ) < 1024 * (r : ℝ) * T1 := by
    apply mul_pos _ hT1
    positivity
  have hmono : Real.logb 2 (1024 * (r : ℝ) * T1)
      ≤ Real.logb 2 (1024 * (r : ℝ) * T2) :=
    Real.logb_le_logb_of_le (by norm_num) hpos
      (mul_le_mul_of_nonneg_left hle (by positivity))
  unfold Cs271
  linarith [hmono]

/-- IF the Strong threshold were `≤` Sub331's old `T271`, the Strong
constants would be `≤` the old ones. Neither inequality between
`T271Strong272` and `T271` is derivable (see report: `X0fam271_spec`
gives only `≥128` + prime supply, an upward-closed spec with no
upper bound, so `Classical.choose` could be either side); hence the
condition in `hProp810_v3_of_le271` must be restated with the Strong
threshold, as done in §1/§4. -/
theorem Cp271S272_le_Cp271_old_of_le {r : ℕ} (hr1 : 1 ≤ r)
    (hle : T271Strong272 r ≤ T271 r) :
    Cp271S272 r ≤ Cp271 r (T271 r) :=
  Cp271_mono273 hr1 (T271Strong272_pos r) hle

/-- Sub337's `T271272` does NOT satisfy the strong hypothesis for
any `C_T`: `log (T271272 r) ≥ 1000·(r+2)·log(r+2)`. -/
theorem not_hTboundS_for_T271272 :
    ∀ C_T : ℝ, ∃ r : ℕ, ¬ (Real.log (T271272 r)
      ≤ C_T * Real.log ((r : ℝ) + 2)) := by
  intro C_T
  obtain ⟨r, hr⟩ := exists_nat_gt C_T
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlogpos : (0 : ℝ) < Real.log ((r : ℝ) + 2) :=
    Real.log_pos (by linarith)
  have hcoefpos : (0 : ℝ) < 1000 * ((r : ℝ) + 2) - C_T := by linarith [hr, hrnn]
  have hterm : (X0nat272 r : ℝ) + 1 ≤ T271272 r := by
    have hterms : ∀ i ∈ Finset.range (r + 1),
        (0 : ℝ) ≤ (X0nat272 i : ℝ) + 1 := by
      intro i _
      have h : (0 : ℝ) ≤ (X0nat272 i : ℝ) := Nat.cast_nonneg _
      linarith
    have h := Finset.single_le_sum hterms
      (Finset.mem_range.mpr (Nat.lt_succ_self r))
    unfold T271272
    exact h
  have hX : X0exp272 r ≤ (X0nat272 r : ℝ) + 1 := by
    have h1 := X0exp272_le_X0nat272 r
    have h2 : (0 : ℝ) ≤ (X0nat272 r : ℝ) := Nat.cast_nonneg _
    linarith
  have hge : 1000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      ≤ Real.log (T271272 r) := by
    calc 1000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
        = Real.log (X0exp272 r) := by
          unfold X0exp272 L272
          rw [Real.log_exp]
      _ ≤ Real.log ((X0nat272 r : ℝ) + 1) :=
          Real.log_le_log (Real.exp_pos _) hX
      _ ≤ Real.log (T271272 r) :=
          Real.log_le_log (by
            have h : (0 : ℝ) ≤ (X0nat272 r : ℝ) := Nat.cast_nonneg _
            linarith) hterm
  refine ⟨r, fun hle => ?_⟩
  have hpos := mul_pos hcoefpos hlogpos
  nlinarith [hge, hle, hpos]

end Erdos787Analytic.Sub341D12

#print axioms Erdos787Analytic.Sub341D12.final_arith272
#print axioms Erdos787Analytic.Sub341D12.kmExponent12_272
#print axioms Erdos787Analytic.Sub341D12.kmExponent12_272_explicit
#print axioms Erdos787Analytic.Sub341D12.log_T271Strong272_le17
#print axioms Erdos787Analytic.Sub341D12.kmInput_factor12_272
#print axioms Erdos787Analytic.Sub341D12.not_hTboundS_for_T271272
