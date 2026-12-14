import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub242InitFirst
import Erdos787Analytic.Sub234CliqueSq
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub244 (scratch): KMInput230 consumption audit + TraceAlt242 replacement of hp1

Scratch only: `C:\Temp\opencode\sub244_kmaudit.lean` (+ report
`C:\Temp\opencode\sub244_kmaudit.md`). No edits to `proofs/`,
`verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub244_kmaudit.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved here

* `hp1_prime209minus2_of_traceAlt242`: Sub209's strengthened prime lemma
  (budget `363kf-2`, denominator `8·exp(363kf-2)`) modulo `TraceAlt242`
  (Sub242) instead of `InitFirstOrWeak196` (Sub196). Proof: diagonal case;
  else `init160` package + `TraceAlt242`; first form via
  `Sub209Hp1Prod.budget162_209`; trace-weak via
  `hp1_of_trace_weak242minus2` (§2, Sub242 §3 with the `363kf-2` budget
  `budget_trace242minus2`, via Sub209 `budget149_ineq209minus2`).
  Sub209's `InitFirstOrWeak196` uses (grep: lines 313, 379-381 in
  `hp1_prime209minus2`, threaded at 627/776 and 831/838) are thereby
  replaced: `iteration162` is not needed at all, since `TraceAlt242`
  already gives first-or-trace-weak at the init package.
* `hp1_prod209_of_TraceAlt244` / `hP1prod209_of_TraceAlt244`: Sub209's
  `hp1_prod209`/`hP1prod209` proof verbatim, with the single prime-lemma
  application (Sub209:776) replaced by the lemma above. Conclusion:
  `|X''.image f|²/(8·exp(363kf)) ≤ midRepSum44 (X''.image f)` at a produced
  tuple, modulo `TraceAlt242` only (no `KMInput230`, no
  `InitFirstOrWeak196`, no KM budget hypothesis; `hk88`/`hk2` are derived
  from `ThresholdData.hkbig` inside the proof, as in Sub209).
* `pair0_ge_hp1_244`: `|S|²/(8·exp(363kf)) ≤ pairEnergy38 S 0` at produced
  `S = X''.image f` (odd `N` from `ProducedTuple209`), via
  `midRepSum44_le_pairEnergy38` — the `TraceAlt242` replacement of
  Sub234 `pair0_ge_KM234` at produced tuples.
* `sum_sq_pi_ge_hp1_244`: Sub234 `sum_sq_pi_ge_KM234` at produced tuples
  with `L_KM` replaced by `L_hp1 = 1/(8·exp(363kf))` (same Jensen step).
* `tau1Canon_ge_hp1_244`: `|S|/(2·8·exp(363kf)) ≤ tau1Canon S` at produced
  `S` (the hp1 replacement of Sub237 `tau1Canon_ge237`, with the weaker
  hp1 loss; see report for why downstream uses do not close with it).
* `card_le_midRepSum44_244`: diagonal `|U| ≤ midRepSum44 U` for any
  `U ⊆ ZMod N` (triples `a=b=z`).
* `midRep_ge_hybrid_prime244`: prime-modulus hybrid
  `max(|U|, |U|²/(8·exp(363kf))) ≤ midRepSum44 U` for `U ⊆ ZMod p` prime,
  `α_U ≤ 1/2`, `α_U ≥ 1/(34·(Mdbl kf)⁴)`, `2^88 ≤ kf`, modulo `TraceAlt242`
  (via Sub242 `hp1_prime169_of_traceAlt242` + `(P40 : ℝ) = midRepSum44`,
  `Sub152FinalAssembly.P40_cast_eq_midRepSum44_152`). This is the *prime*
  hybrid; for composite `U ⊆ ZMod N` (Sub235 fibres `Tfin`) the hp1 term
  is *not* available at the canonical density floor — see report.

Not proved (flagged in report with exact remaining KM need): per-pair KM
for `Tfin`/fibres below the hp1 density floor (Sub235 `midRep_ge_KM235`,
Sub237 `pair_div_ge237`, `Scale236_of_big237` budgets), and the general
canonical-density composite hp1 (Sub234 `midRep_ge_KM234` for arbitrary
`S`, Sub241 `hp1_km241` for arbitrary `T`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open scoped Pointwise

namespace Erdos787Analytic.Sub244KMAudit

/-! ## §1. Trace budget with `363k-2` (Sub242 §2, budget sharpened by 2) -/

/-- **Trace budget minus 2**: `2·Loss161 ℓ + (ℓ+2s) + 75·(502ℓ²)² ≤ 363k-2`
under exactly Sub242 `budget_trace242`'s hypotheses. Proof verbatim from
Sub242, with the final step `budget149_ineq` replaced by Sub209's
`budget149_ineq209minus2` (same coefficient bound, conclusion `363k-2`). -/
theorem budget_trace242minus2 {α0 Mdbl k s : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2)
    (_hs0 : 0 ≤ s) (hsle : s ≤ 1000 * (Real.log (2 / α0) + 1) ^ 2) :
    2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 (Real.log (2 / α0))
      + (Real.log (2 / α0) + 2 * s)
      + 75 * (502 * (Real.log (2 / α0)) ^ 2) ^ 2 ≤ 363 * k - 2 := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 2 := by
    have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
    nlinarith [h1]
  have hℓ2le4 : ℓ ^ 2 ≤ ℓ ^ 4 :=
    pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
  have hℓle4 : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hLossle : Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
      ≤ 33600000 * ℓ ^ 4 := by
    unfold Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4]
  have hsle' : s ≤ 4000 * ℓ ^ 2 := by linarith [hsle, hsq]
  have hsumle : 2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
        + (ℓ + 2 * s) + 75 * (502 * ℓ ^ 2) ^ 2
      ≤ 86108301 * ℓ ^ 4 := by
    have h1 : ℓ + 2 * s ≤ 8001 * ℓ ^ 4 := by linarith [hsle', hℓle4, hℓ2le4]
    have h2 : (75 : ℝ) * (502 * ℓ ^ 2) ^ 2 = 18900300 * ℓ ^ 4 := by ring
    linarith [hLossle, h1, h2.le]
  refine le_trans hsumle ?_
  exact Erdos787Analytic.Sub209Hp1Prod.budget149_ineq209minus2
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

/-! ## §2. Trace weak ⇒ hp1 with denominator `8·exp(363kf-2)` -/

/-- **Trace-weak transfer, minus-2 form** (`hp1_of_trace_weak242minus2`):
verbatim Sub242 `hp1_of_trace_weak242` with the budget sharpened to
`363kf-2` (§1), so the conclusion denominator is `8·exp(363kf-2)`. -/
theorem hp1_of_trace_weak242minus2 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    {T0 Tr B : Finset (ZMod p)} {Γ : Finset (AddChar (ZMod p) ℂ)}
    {s : ℕ} {D : ℝ}
    (hT0ne : T0.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hαpos : 0 < (T0.card : ℝ) / (p : ℝ))
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T0.card : ℝ) / (p : ℝ))
    (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hTrT0 : Tr ⊆ T0) (hTrB : Tr ⊆ B) (hTrne : Tr.Nonempty)
    (hΓcard : (Γ.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + (s : ℝ))
    (hs : (s : ℝ)
      ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2)
    (hfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ))
    (hweak : ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        / Dalt196 Γ.card ≤ ((P40 Tr : ℕ) : ℝ)) :
    (T0.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2))
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hTrposR : (0 : ℝ) < (Tr.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTrne
  have hBne : B.Nonempty := hTrne.mono hTrB
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  set ℓ : ℝ := Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 with hℓdef
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl (by omega)
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
  have hDpos : (0 : ℝ) < Dalt196 Γ.card := Dalt196_pos Γ.card
  have hlogDalt : Real.log (Dalt196 Γ.card) ≤ 75 * (502 * ℓ ^ 2) ^ 2 :=
    Erdos787Analytic.Sub242InitFirst.log_Dalt196_le_trace242 hℓ1 hs hΓcard
  have hlogDalt8 : Real.log (Dalt196 Γ.card / 8)
      ≤ 75 * (502 * ℓ ^ 2) ^ 2 := by
    have hle1 : Real.log (Dalt196 Γ.card / 8)
        ≤ Real.log (Dalt196 Γ.card) :=
      Real.log_le_log (div_pos hDpos (by norm_num)) (by linarith [hDpos])
    linarith [hle1, hlogDalt]
  have hℓeq : ℓ = Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
  have hbudget : 2 * D + (ℓ + 2 * (s : ℝ))
      + Real.log (Dalt196 Γ.card / 8) ≤ 363 * (kf : ℝ) - 2 := by
    have hstrong := budget_trace242minus2 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le (Nat.cast_nonneg s) (by rw [← hℓeq]; exact hs)
    rw [← hℓeq] at hstrong
    linarith [hstrong, hlogDalt8, hDle]
  have hβnn : (0 : ℝ) ≤ (Tr.card : ℝ) / (B.card : ℝ) :=
    div_nonneg hTrposR.le hBposR.le
  have hTr2 : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) ≤ (Tr.card : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hfloor 2
    have e : Real.exp (-(2 * D)) = (Real.exp (-D)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [e, ← mul_pow]
    exact hsq
  have hgeom : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D))
        * Real.exp (-(ℓ + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)) :=
    mul_le_mul hTr2 hβfloor (Real.exp_pos _).le (sq_nonneg _)
  have hlogle : Real.log (Dalt196 Γ.card / 8)
      ≤ 363 * (kf : ℝ) - 2 - (2 * D + (ℓ + 2 * (s : ℝ))) := by linarith [hbudget]
  have hkey : (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
      ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ) - 2)) := by
    have eexp : Real.exp (-(2 * D)) * Real.exp (-(ℓ + 2 * (s : ℝ)))
          * Real.exp (363 * (kf : ℝ) - 2)
        = Real.exp (363 * (kf : ℝ) - 2 - (2 * D + (ℓ + 2 * (s : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
        = (T0.card : ℝ) ^ 2 * (8 * Real.exp (Real.log (Dalt196 Γ.card / 8))) := by
          rw [Real.exp_log (div_pos hDpos (by norm_num))]; ring
      _ ≤ (T0.card : ℝ) ^ 2 * (8
            * Real.exp (363 * (kf : ℝ) - 2 - (2 * D + (ℓ + 2 * (s : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlogle)
              (by norm_num)) (sq_nonneg _)
      _ = ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D))
            * Real.exp (-(ℓ + 2 * (s : ℝ))))
          * (8 * Real.exp (363 * (kf : ℝ) - 2)) := by
          rw [← eexp]; ring
      _ ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
          * (8 * Real.exp (363 * (kf : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
  have hPmono : ((P40 Tr : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTrT0
  refine le_trans ?_ (le_trans hweak hPmono)
  rw [div_le_div_iff₀ (by positivity) hDpos]
  calc (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
      ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ) - 2)) := hkey
    _ = ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ) - 2)) := rfl

/-! ## §3. Strengthened prime lemma modulo `TraceAlt242` (budget `-2`) -/

set_option maxHeartbeats 1600000 in
/-- **`hp1_prime209minus2_of_traceAlt242`**: Sub209's
`hp1_prime209minus2` with `InitFirstOrWeak196` replaced by `TraceAlt242`
(Sub242). Conclusion denominator `8·exp(363·kf-2)` (the `-2` absorbs the
halving loss `exp 2 ≥ 4` in `hp1_prod209_of_TraceAlt244`, §4). Proof:
diagonal case; else `init160` package at `T`, apply `TraceAlt242`;
first form via `hp1_first_363k_166` at real `k = kf-2/363` with Sub209
`budget162_209`; trace weak via §2. No `iteration162` needed (contrast
Sub209, which routes through `iteration162` then `InitFirstOrWeak196`). -/
theorem hp1_prime209minus2_of_traceAlt242 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {T : Finset (ZMod p)} (hTne : T.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (p : ℝ)) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos hTposR hpposR
  by_cases hdiag : (T.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ) - 2)
  · have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
    have hd := Sub166AssemblyScale.hp1_diag_166
      (K := 8 * Real.exp (363 * (kf : ℝ) - 2)) (by positivity) hdiag
    rwa [hcast]
  · push_neg at hdiag
    have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
      Sub69MdblBound.one_le_Mdbl (by omega)
    have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
        ≤ 250 * Real.log (kf : ℝ) + 700 :=
      Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
    have hcardle : (T.card : ℝ) ≤ (p : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card p] at h
      exact_mod_cast h
    have hexpge1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ) - 2) :=
      Real.one_le_exp (by linarith [hk2R])
    have h8lt : (8 : ℝ) < 8 * Real.exp (363 * (kf : ℝ) - 2) := by
      have h1 : (1 : ℝ) < Real.exp (363 * (kf : ℝ) - 2) :=
        Real.one_lt_exp_iff.mpr (by linarith [hk2R])
      linarith [h1]
    have hTgt8 : (8 : ℝ) < (T.card : ℝ) :=
      lt_of_lt_of_le h8lt hdiag.le
    have hpgt2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by linarith) hcardle
    have hpne2 : p ≠ 2 := by
      have h2p : (2 : ℕ) < p := by exact_mod_cast hpgt2
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
    obtain ⟨Γ0, z0, hΓdis, hspec, hmax, hΓ0le, hAlign160, hβinit,
      hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Erdos787Analytic.Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
      (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Erdos787Analytic.Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hEbudget := Erdos787Analytic.Sub209Hp1Prod.budget162_209
      hk88 hk2R hMdbl1 hlogMdbl hαpos hαfloor hα0le
    have hEbudget' : Erdos787Analytic.Sub168Iteration162.E162
          (Sub160AlignedIteration.ℓ160 T)
        ≤ 363 * ((kf : ℝ) - 2 / 363) := by
      have heq : (363 : ℝ) * ((kf : ℝ) - 2 / 363) = 363 * (kf : ℝ) - 2 := by ring
      rw [heq]
      exact hEbudget
    have hfirst_conv : (T.card : ℝ) ^ 2
          * Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Sub160AlignedIteration.ℓ160 T))) / 8 ≤ ((P40 T : ℕ) : ℝ) →
        (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2))
          ≤ ((P40 T : ℕ) : ℝ) := by
      intro hfirst
      have h1 := Sub166AssemblyScale.hp1_first_363k_166
        (k := (kf : ℝ) - 2 / 363) hfirst hEbudget'
      have heq : (363 : ℝ) * ((kf : ℝ) - 2 / 363) = 363 * (kf : ℝ) - 2 := by ring
      rwa [heq] at h1
    obtain hfirst | htrace := hTrace Γ0 z0 T hpodd hTne hα0le hΓdis hspec
      hmax hΓ0le hAlign160 hAlign8 hβinit hαinit hInitFloor
      hTinitB hTinitT0 hTinitne
    · exact hfirst_conv hfirst
    · obtain ⟨Γ, B, Tr, s, D, _hInv, hTrB, hTrT0, hTrne, hΓcardN, hs,
        hfloor, hDle, hβfloor, hweak⟩ := htrace
      have hΓcard : (Γ.card : ℝ)
          ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T + (s : ℝ) := by
        have heq : (Γ.card : ℝ) = (Γ0.card : ℝ) + (s : ℝ) := by
          exact_mod_cast hΓcardN
        linarith [heq, hΓ0le]
      exact hp1_of_trace_weak242minus2 hTne hk88 hk2 hαpos hαfloor hα0le
        hTrT0 hTrB hTrne hΓcard hs hfloor hDle hβfloor hweak

/-! ## §4. hp1 at produced tuples modulo `TraceAlt242` (Sub209 proof, swapped) -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- **`hp1_prod209_of_TraceAlt244`**: `hp1_prod209` (Sub209) with
`InitFirstOrWeak196` replaced by `TraceAlt242` (Sub242). Proof verbatim
from Sub209 `hp1_prod209` (prime modulus at the diffset scale, halved
Freiman subset, density at `P` via Plünnecke, `exp 2 ≥ 4` absorbing the
halving loss against the `-2` budget), with the single prime-lemma
application replaced by `hp1_prime209minus2_of_traceAlt242` (§3).
`hk88`/`hk2` derived from `ThresholdData.hkbig`. -/
theorem hp1_prod209_of_TraceAlt244 {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d)
    (hthrX : oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ))
    (hY0Y : Y0 ⊆ Y) (hY0diag : ∀ y ∈ Y0, y + y ∉ Y)
    (hXpsub : Xp ⊆ Y0 ∩ X)
    (hdouble : ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXpdiag : ∀ a ∈ Xp, a + a ∉ Y) (hXpne : Xp.Nonempty)
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNgt : 4 * (2 • Xp - 2 • Xp).card < N)
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1)
    (hNodd : Odd N) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig⟩ := hdata
  have hC1ge : (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
    le_mul_of_one_le_right (pow_nonneg (by norm_num) _)
      (one_le_pow₀ (by norm_num))
  have hC1sq : ((2 : ℝ) ^ 36) ^ 2
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hC1ge 2
  have h2pow72 : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by
    rw [← pow_mul]
  have hC1sq' : (2 : ℝ) ^ 72
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 := by
    rw [← h2pow72]
    exact hC1sq
  have hkbig' : (115200 : ℝ) * (2 : ℝ) ^ 72 ≤ (kf : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hC1sq' (by norm_num)) hkbig
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
    have h88lt : (2 : ℝ) ^ 88 < 115200 * (2 : ℝ) ^ 72 := by
      have heq : (2 : ℝ) ^ 88 = 65536 * (2 : ℝ) ^ 72 := by
        rw [show (88 : ℕ) = 16 + 72 by norm_num, pow_add]
        norm_num
      rw [heq]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith [hkbig', h88lt.le]
  have hk2 : 2 ≤ kf := by
    have hC1sq1 : (1 : ℝ) ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
      one_le_pow₀ (by linarith [hC1ge, show (1 : ℝ) ≤ (2 : ℝ) ^ 36 from one_le_pow₀ (by norm_num)])
    have h115 : (115200 : ℝ) ≤ (kf : ℝ) := by
      calc (115200 : ℝ) = 115200 * 1 := by ring
        _ ≤ 115200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
            mul_le_mul_of_nonneg_left hC1sq1 (by norm_num)
        _ ≤ (kf : ℝ) := hkbig
    have h2R : (2 : ℝ) ≤ (kf : ℝ) := by linarith
    exact_mod_cast h2R
  have hk1 : 1 ≤ kf := by omega
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := lt_of_lt_of_le (by linarith) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hmpos : (0 : ℝ) < (X''.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX''ne
  set DP : ℕ := (2 • X'' - 2 • X'').card with hDPdef
  have hDPpos : 0 < DP := by
    obtain ⟨a0, ha0⟩ := hX''ne
    have h0mem : (0 : ℤ) ∈ 2 • X'' - 2 • X'' := by
      have h := Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul ha0 ha0 ha0 ha0
      simpa using h
    exact Finset.card_pos.mpr ⟨0, h0mem⟩
  obtain ⟨P, hPprime, hPgt, hPle⟩ := Sub166AssemblyScale.prime_exists_166 DP hDPpos
  haveI : Fact P.Prime := ⟨hPprime⟩
  haveI : NeZero P := ⟨hPprime.pos.ne'⟩
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPprime.pos
  have hPodd : Odd P := hPprime.odd_of_ne_two (by omega)
  obtain ⟨X''', hX'''sub, hX'''card, g, hg⟩ :=
    Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod hX''ne hPodd hPgt
  set T : Finset (ZMod P) := X'''.image g with hTdef
  have hTcard : T.card = X'''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hg (Set.Subset.refl _)
  have hX'''ne : X'''.Nonempty := by
    have hpos : (0 : ℝ) < (X'''.card : ℝ) := lt_of_lt_of_le (by linarith) hX'''card
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]
    exact Finset.card_pos.mpr hX'''ne
  have hdoubleX'' : ((X'' + X'').card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by
    have hsub : X'' + X'' ⊆ Xp + Xp := Finset.add_subset_add hXsub hXsub
    have hcardle : ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hXp_le : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
    calc ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := hcardle
      _ ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) := hdouble
      _ ≤ Sub69MdblBound.Dd kf * (2 * (X''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXp_le hDdpos.le
      _ = (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by ring
  have hDPle : (DP : ℝ) ≤ (2 * Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) :=
    card_two_nsmul_sub_two_nsmul_le_real hX''ne hdoubleX''
  have hPleR : (P : ℝ) ≤ 8 * (DP : ℝ) := by exact_mod_cast hPle
  have hPle128 : (P : ℝ) ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) := by
    have h16 : (2 * Sub69MdblBound.Dd kf) ^ 4
        = 16 * (Sub69MdblBound.Dd kf) ^ 4 := by ring
    rw [h16] at hDPle
    linarith [mul_le_mul_of_nonneg_left hDPle (show (0 : ℝ) ≤ 8 by norm_num)]
  have hm3_le_m : (X'''.card : ℝ) ≤ (X''.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hX'''sub
  have hm_le_DP : (X''.card : ℝ) ≤ (DP : ℝ) := by
    exact_mod_cast Erdos787Analytic.Sub209Hp1Prod.card_le_card_two_nsmul_sub209 hX''ne
  have hαle : (T.card : ℝ) / (P : ℝ) ≤ 1 / 2 := by
    rw [hTcard, div_le_iff₀ hPposR]
    have hPgtR : (4 : ℝ) * (DP : ℝ) < (P : ℝ) := by exact_mod_cast hPgt
    have hDPnn : (0 : ℝ) ≤ (DP : ℝ) := by positivity
    linarith [hm3_le_m, hm_le_DP, hDPnn]
  have hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (P : ℝ) := by
    have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hTcard, hMdblEq, le_div_iff₀ hPposR]
    have hDd4pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 4 := pow_pos hDdpos 4
    have hm_le2m3 : (X''.card : ℝ) ≤ 2 * (X'''.card : ℝ) := by linarith [hX'''card]
    have hPle256 : (P : ℝ)
        ≤ 256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ) := by
      calc (P : ℝ) ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) :=
            hPle128
        _ ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (2 * (X'''.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hm_le2m3
            positivity
        _ = 256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ) := by ring
    have hstep : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4)) * (P : ℝ)
        ≤ (X'''.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hPle256
        (show (0 : ℝ) ≤ 1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4) by positivity)
      refine le_trans hmul ?_
      have heq : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4))
            * (256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ))
          = (256 / 544) * (X'''.card : ℝ) := by
        field_simp
        ring
      rw [heq]
      have hnn : (0 : ℝ) ≤ (X'''.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact hstep
  have hprime := hp1_prime209minus2_of_traceAlt242 hTrace hTne hk88 hk2 hαle hαfloor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  have hTC_T : Sub44Propagation.midRepSum44 T
      = ∑ z ∈ X''', (((X''' ×ˢ X''').filter (fun p => p.1 + p.2 = z + z)).card : ℝ) :=
    Sub166AssemblyScale.midRepSum44_image_freiman_166 hg
  have hTC_S : Sub44Propagation.midRepSum44 (X''.image f)
      = ∑ z ∈ X'', (((X'' ×ˢ X'').filter (fun p => p.1 + p.2 = z + z)).card : ℝ) :=
    Sub166AssemblyScale.midRepSum44_image_freiman_166 hf
  have hTCmono := Erdos787Analytic.Sub209Hp1Prod.triples_mono209 hX'''sub
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hexp2ge4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith [he1, Real.exp_pos 1]
  have hkey : ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2)) := by
    rw [hScard, hTcard]
    have hEpos : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
    have hexp2pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
    have hEdiff : Real.exp (363 * (kf : ℝ) - 2)
        = Real.exp (363 * (kf : ℝ)) / Real.exp 2 := Real.exp_sub _ _
    rw [hEdiff, div_le_div_iff₀ (by positivity : (0 : ℝ)
      < 8 * Real.exp (363 * (kf : ℝ))) (by positivity : (0 : ℝ)
      < 8 * (Real.exp (363 * (kf : ℝ)) / Real.exp 2))]
    have hm2_le : (X''.card : ℝ) ^ 2 / Real.exp 2 ≤ (X'''.card : ℝ) ^ 2 := by
      have h1 : (X''.card : ℝ) ^ 2 ≤ 4 * (X'''.card : ℝ) ^ 2 := by
        have hm_le2m3 : (X''.card : ℝ) ≤ 2 * (X'''.card : ℝ) := by
          linarith [hX'''card]
        have hsq := pow_le_pow_left₀ hmpos.le hm_le2m3 2
        have heq : (2 * (X'''.card : ℝ)) ^ 2 = 4 * (X'''.card : ℝ) ^ 2 := by ring
        rwa [heq] at hsq
      calc (X''.card : ℝ) ^ 2 / Real.exp 2
          ≤ (X''.card : ℝ) ^ 2 / 4 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hexp2ge4
        _ ≤ (X'''.card : ℝ) ^ 2 := by linarith [h1]
    calc (X''.card : ℝ) ^ 2 * (8 * (Real.exp (363 * (kf : ℝ)) / Real.exp 2))
        = (8 * Real.exp (363 * (kf : ℝ))) * ((X''.card : ℝ) ^ 2 / Real.exp 2) := by
          field_simp
      _ ≤ (8 * Real.exp (363 * (kf : ℝ))) * (X'''.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hm2_le (by positivity)
      _ = (X'''.card : ℝ) ^ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by ring
  refine le_trans hkey ?_
  rw [hTC_T] at hprime
  rw [hTC_S]
  exact le_trans hprime hTCmono

/-- **`hP1prod209_of_TraceAlt244`**: `hp1_prod209_of_TraceAlt244` from the
packaged `ProducedTuple209`, modulo `TraceAlt242`. -/
theorem hP1prod209_of_TraceAlt244
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
    hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  exact hp1_prod209_of_TraceAlt244 hTrace hdata hthrX hY0Y hY0diag hXpsub hdouble
    hXpdiag hXpne hthrXp hXsub hhalf hf hNgt hNle hNbound hNodd

/-! ## §5. Produced corollaries: pair level-0, Jensen sum, `tau1Canon` -/

/-- **Produced pair bound modulo `TraceAlt242`**
(`pair0_ge_hp1_244`): `|S|²/(8·exp(363kf)) ≤ pairEnergy38 S 0` at produced
`S = X''.image f` (odd `N`), via §4 + `midRepSum44 ≤ pairEnergy38` at
`r=0`. Replaces Sub234 `pair0_ge_KM234` at produced tuples, with
`L_hp1 = 1/(8·exp(363kf))` in place of `L234 = exp(-C·B¹²)`. -/
theorem pair0_ge_hp1_244
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
  classical
  have hmid := hP1prod209_of_TraceAlt244 hTrace hprod
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hle := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := X''.image f) hNodd 0
    (0 : Fin 0 → ZMod N)
  rw [Sub38ExtensionEnergy.extSet38_zero] at hle
  exact le_trans hmid hle

/-- **Produced Jensen sum modulo `TraceAlt242`**
(`sum_sq_pi_ge_hp1_244`): `|S|^{r+2}·L_hp1^{2r} ≤ Σ_{y∈S^r}|E_y|²`
(`r≥1`, odd `N`, `L_hp1 = 1/(8·exp(363kf))`) at produced `S`. Same proof
as Sub234 `sum_sq_pi_ge_KM234` (Sub227 Jensen + §4), with `L_KM`
replaced by `L_hp1`. -/
theorem sum_sq_pi_ge_hp1_244
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (r : ℕ) (hr : 1 ≤ r) :
    ((X''.image f).card : ℝ) ^ (r + 2)
        * (1 / (8 * Real.exp (363 * (kf : ℝ)))) ^ (2 * r)
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin r => (X''.image f)),
          ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ^ 2 := by
  classical
  have hprod2 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := lt_of_lt_of_le (by linarith) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hSpos : 0 < (X''.image f).card := by
    rw [hScard]; exact Finset.card_pos.mpr hX''ne
  set S : Finset (ZMod N) := X''.image f with hSdef
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hLnn : (0 : ℝ) ≤ 1 / (8 * Real.exp (363 * (kf : ℝ))) := by positivity
  have hmid0 := hP1prod209_of_TraceAlt244 hTrace hprod2
  have hmid : (S.card : ℝ) ^ 2 * (1 / (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub44Propagation.midRepSum44 S := by
    rw [div_eq_mul_one_div] at hmid0
    exact hmid0
  have hJ := Erdos787Analytic.Sub227ProducedScale.sum_sq_pi_ge227 hNodd hSpos r hr
  have hpow : ((S.card : ℝ) ^ 2 * (1 / (8 * Real.exp (363 * (kf : ℝ))))) ^ (2 * r)
      ≤ Sub44Propagation.midRepSum44 S ^ (2 * r) :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hLnn) hmid _
  have hdiv : ((S.card : ℝ) ^ 2 * (1 / (8 * Real.exp (363 * (kf : ℝ))))) ^ (2 * r)
        / (S.card : ℝ) ^ (3 * r - 2)
      ≤ Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2) :=
    (div_le_div_iff_of_pos_right (pow_pos hsposR _)).mpr hpow
  have heq : ((S.card : ℝ) ^ 2 * (1 / (8 * Real.exp (363 * (kf : ℝ))))) ^ (2 * r)
        / (S.card : ℝ) ^ (3 * r - 2)
      = (S.card : ℝ) ^ (r + 2) * (1 / (8 * Real.exp (363 * (kf : ℝ)))) ^ (2 * r) := by
    have hsexp : 2 * (2 * r) = (3 * r - 2) + (r + 2) := by omega
    rw [mul_pow, ← pow_mul, hsexp, pow_add,
      div_eq_iff (pow_ne_zero _ hsposR.ne')]
    ring
  rw [heq] at hdiv
  exact le_trans hdiv hJ

/-- **`tau1Canon` lower bound modulo `TraceAlt242` at produced tuples**
(`tau1Canon_ge_hp1_244`): `|S|/(2·8·exp(363kf)) ≤ tau1Canon S`. The hp1
replacement of Sub237 `tau1Canon_ge237` (which has the stronger KM loss
`exp(-C·B¹²)`); see report §3 for why the weaker loss does not close
Sub237's downstream `log_two_div_le237`/`pair_div_ge237` uses. -/
theorem tau1Canon_ge_hp1_244
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) := by
  classical
  have hmid := hP1prod209_of_TraceAlt244 hTrace hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := lt_of_lt_of_le (by linarith) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    rw [hScard]
    exact_mod_cast Finset.card_pos.mpr hX''ne
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hdef : Sub57FinalAssembly.tau1Canon (X''.image f)
      = Sub44Propagation.midRepSum44 (X''.image f)
        / (2 * ((X''.image f).card : ℝ)) := rfl
  rw [hdef]
  have heq : ((X''.image f).card : ℝ) / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      = (((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ))))
        / (2 * ((X''.image f).card : ℝ)) := by
    field_simp
  rw [heq]
  exact (div_le_div_iff_of_pos_right
    (mul_pos (by norm_num) hsposR)).mpr hmid

/-! ## §6. Diagonal bound and the prime-modulus hybrid -/

/-- **Diagonal bound**: `|U| ≤ midRepSum44 U` for any `U ⊆ ZMod N`
(each `z ∈ U` contributes the diagonal triple `(z,z)` to `rep44`). -/
theorem card_le_midRepSum44_244 {N : ℕ} [NeZero N] (U : Finset (ZMod N)) :
    (U.card : ℝ) ≤ Sub44Propagation.midRepSum44 U := by
  classical
  unfold Sub44Propagation.midRepSum44
  calc (U.card : ℝ) = ∑ _z ∈ U, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ U, ((Sub44Propagation.rep44 U (z + z) : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hmem : (z, z) ∈ (U ×ˢ U).filter (fun p => p.1 + p.2 = z + z) := by
          simp [Finset.mem_filter, Finset.mem_product, hz]
        have hpos : 0 < Sub44Propagation.rep44 U (z + z) :=
          Finset.card_pos.mpr ⟨(z, z), hmem⟩
        exact_mod_cast hpos

/-- **Prime-modulus hybrid** (`midRep_ge_hybrid_prime244`): for prime `p`,
`U ⊆ ZMod p` nonempty with `α_U ≤ 1/2` and the hp1 density floor
`α_U ≥ 1/(34·(Mdbl kf)⁴)`, `2^88 ≤ kf`, modulo `TraceAlt242`:
`max(|U|, |U|²/(8·exp(363kf))) ≤ midRepSum44 U`.
First term is the diagonal bound (any modulus); second is Sub242
`hp1_prime169_of_traceAlt242` (conclusion in `P40`, converted by
`P40_cast_eq_midRepSum44_152`: `(P40 U : ℝ) = midRepSum44 U`).
Note: prime modulus only — for composite `U ⊆ ZMod N` the second term
needs a prime transfer (density loses a factor `8` at `P ∈ (4N,8N]`),
see report. -/
theorem midRep_ge_hybrid_prime244 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {U : Finset (ZMod p)} (hUne : U.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (U.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (U.card : ℝ) / (p : ℝ)) :
    max (U.card : ℝ) ((U.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub44Propagation.midRepSum44 U := by
  have h := Erdos787Analytic.Sub242InitFirst.hp1_prime169_of_traceAlt242
    hTrace hUne hk88 hk2 hα0le hαfloor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at h
  exact max_le (card_le_midRepSum44_244 U) h

end Erdos787Analytic.Sub244KMAudit

#print axioms Erdos787Analytic.Sub244KMAudit.budget_trace242minus2
#print axioms Erdos787Analytic.Sub244KMAudit.hp1_of_trace_weak242minus2
#print axioms Erdos787Analytic.Sub244KMAudit.hp1_prime209minus2_of_traceAlt242
#print axioms Erdos787Analytic.Sub244KMAudit.hp1_prod209_of_TraceAlt244
#print axioms Erdos787Analytic.Sub244KMAudit.hP1prod209_of_TraceAlt244
#print axioms Erdos787Analytic.Sub244KMAudit.pair0_ge_hp1_244
#print axioms Erdos787Analytic.Sub244KMAudit.sum_sq_pi_ge_hp1_244
#print axioms Erdos787Analytic.Sub244KMAudit.tau1Canon_ge_hp1_244
#print axioms Erdos787Analytic.Sub244KMAudit.card_le_midRepSum44_244
#print axioms Erdos787Analytic.Sub244KMAudit.midRep_ge_hybrid_prime244
