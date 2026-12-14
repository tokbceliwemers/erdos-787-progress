import Erdos787Analytic.Sub226CosetClique
import Erdos787Analytic.Sub225Q1Clique
import Erdos787Analytic.Sub224CloseAvg
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub214OffDiag
import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub196InitCases

/-!
# Sub227: produced scale — Engel variant counterexample, `|S|` log-scale bound,
quantitative `η219`, single-`D219` produced `Q₁`, and Task B Jensen reductions

Scratch only: `C:\Temp\opencode\sub227_producedscale.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub227_producedscale.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. Imports Sub226CosetClique/
Sub225Q1Clique/Sub224CloseAvg/Sub223AvgPairEighth/Sub220TripleTau/
Sub219ModelSq/Sub218SignedMain/Sub215FourierPair/Sub214OffDiag/
Sub209Hp1Prod (built oleans present).

## Verdict

**The prompt's Engel variant is false.** The claimed inequality
`(Σn²)² ≤ (Σnt)(Σn²/t)` (for `t_C ≥ n_C²`) fails already for two points:
`n=(1,100)`, `t=n²` gives `(10001)² = 100020001 > 2000002 = (1000001)(2)`
(`engel_variant_sq_false227`, formal). The valid Cauchy variant is
`(Σn²)² ≤ (Σnt)(Σn³/t)` (`Engel_sq227`), and since `Σn³/t ≤ Σn`
(termwise `n³/t ≤ n`), it yields only `Σnt ≥ (Σn)³/|ι|²` — the same
Sub226 unconditional bound `Triple ≥ |S|³/|M|²`, **not** `|S|³/(2|M|)`.
The prompt's chain `(Σn²)²/Σ(n²/t) ≥ |S|⁴/|M|³ ≥ |S|³/(2|M|)` therefore
breaks at the first inequality, and the scale condition `2|S| ≥ |M|²`
cannot rescue it. What is needed is Sub226's sharp Engel hypothesis
`Σn²/t ≤ 2(Σn√n)²|M|/|S|³`, which interval numerics (Sub226) show is
false scale-free.

**The scale bound `2|S| ≥ |M_D219|²` is also not obtainable from the
tree's Chang bound.** `exists_dissociated_span_largeSpectrum_card_le`
(BernsteinChang) gives `|D|·η² ≤ 2log(N/|S|)`, i.e.
`|D| ≤ 2log(1/α)/η²` — not `|D| ≤ 8log(1/(αη))`. With the quantitative
lower bound `η219² ≥ L` proved here (§4, `exists_eta_D_card227`:
`#good_r ≥ 1` via an argmax constant tuple, `τ(r) ≥ τ₁/(2K)^{kf}`),
`log(1/η²) = O(kf·log|S|)` from the `#good_r ≥ 1` bound alone, and even
with the Markov-strengthened `#good_r ≳ |S|^r/e^{O(kf²)}` (using
`InitFirstOrWeak196` via `hp1_prod209`, §4 `tau1Canon_ge_FW227`) one only
gets `log(1/η²) = O(kf²)`, hence `|D| ≤ exp(O(kf²))` and
`log|M_D| ≤ |D|·log N ≤ exp(O(kf²))·log N ≫ kf^13/2048 ≈ log|S|`.
So `|M| ≤ exp(O(kf²))` does **not** follow; the prompt's estimate
conflates `|D| ≤ exp(O(kf²))` with `log|M| = O(kf²)`. What is proved:
the produced-scale lower bound `log|S| ≥ kf^13/2048`
(`log_card_ge_produced227`, from `hthrXp` + halving + `2^88 ≤ kf`),
which makes the failure quantitative: `2|S| ≥ |M|²` would require
`log|M| ≤ kf^13/2048`, four exponentials short of the Chang bound.

**Task A (conditional, single `D219`).** Proved:
`produced_Q1_ge_of_hCoset219227` — at produced tuples, the single
hypothesis `hCoset219` at the `D219` from `exists_eta_D219`
(`|S|³/(2|M_D219|) ≤ Triple_S`, with `η219 ≤ α/4` proved inside as in
Sub225) implies `Q₁ ≥ |S|²/(68(Dd kf)⁴)`, via Sub225
`midRep_ge_of_coset225` at that one `D` (no `∀D` needed). Corollaries:
from Sub226 sharp Engel for all `D` (`produced_Q1_ge_of_sharpEngel227`
via `triple_ge_of_Engel225`), and the quantitative `η219` lower bound +
Chang card bound (`exists_eta_D_card227`). `InitFirstOrWeak196` is used
only in the auxiliary `tau1Canon_ge_FW227`, flagged there.

**Task B (proved reductions, exact remaining inequality).** Proved:
`Σ_{y∈S^r}|E_y| = Σ_t|E_t|^r` and
`Σ_{y∈S^r}|E_y|² ≥ midRep^{2r}/|S|^{3r-2}` (Jensen twice + CS,
`sum_sq_pi_ge227`), the threshold split
`Σ_{good}|E|² ≥ Σ_{GT}|E|² − τ(r)Σ_{GT}|E|` (`sum_good_sq_ge_GT227`),
and `Σ_{good}pair ≥ Σ_{good}|E|²/|S|`. Level-`r` `AvgPairEighth`
follows from the displayed pair of inequalities
(`avgPairEighth_level_of_GT227`):
```
hGT227 : midRep^{2r}/|S|^{3r-2} ≤ Σ_{y∈GT}|E_y|²
hNum227 : (1/8)ατ(r)#good_r|S|² + τ(r)|S|^{r+1} ≤ midRep^{2r}/|S|^{3r-2}
```
`hNum227` is **false at produced scale** for `r ≥ 2`: with
`midRep ≤ |S|²`, `α ≥ 1/(17Dd⁴)`, `τ(r) ≥ τ₁/(2K)^{r-1}` and
`log|S| ≥ kf^13/2048` (§3), `hNum227` would require
`|S| ≲ (α²K)^{r-1}` up to constants, i.e.
`log|S| ≤ (r-1)(363kf + O(log Dd))`, contradicting
`log|S| ≥ kf^13/2048` for `2^88 ≤ kf`. And `hGT227` (non-pairwise
fibres negligible in `Σ|E|²`) is unproved. So the genuine missing
inputs at produced scale are exactly `hGT227`/`hNum227` — equivalently
a clique-count bound `N_r(T) ≫ |T|` — not more Markov/Jensen loss.

So `AvgPairEighth220` remains open, now isolated as: (i) sharp Engel /
`hCoset219` at `D219` (the `(Σn²)²` Engel variant and the `|M|² ≤ 2|S|`
scale rescue are both disproved above), and (ii) `hGT227`+`hNum227` at
`r ≥ 2` (`hNum227` false at produced scale, so the sharp input must be
a direct clique-count/Fourier estimate, not the `Σ|E|²` route).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub226CosetClique
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub227ProducedScale

set_option maxRecDepth 8192

/-! ## §1. The `(Σn²)²`-Engel variant is false -/

/-- Formal counterexample: `(Σn²)² ≤ (Σnt)(Σn²/t)` fails for
`n=(1,100)`, `t=n²` on two points (`10001² > 1000001·2`). -/
theorem engel_variant_sq_false227 :
    ¬ ∀ (n t : Fin 2 → ℝ), (∀ C, 0 ≤ n C) → (∀ C, n C ^ 2 ≤ t C) →
      (∑ C, n C ^ 2) ^ 2 ≤ (∑ C, n C * t C) * ∑ C, n C ^ 2 / t C := by
  intro h
  have hnn : ∀ C : Fin 2, (0 : ℝ) ≤ (![(1 : ℝ), 100] : Fin 2 → ℝ) C := by
    intro C
    fin_cases C <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have htge : ∀ C : Fin 2, ((![(1 : ℝ), 100] : Fin 2 → ℝ) C) ^ 2
      ≤ ((![(1 : ℝ), 100] : Fin 2 → ℝ) C) ^ 2 :=
    fun C => le_refl _
  have hle := h (![(1 : ℝ), 100] : Fin 2 → ℝ)
    (fun C => ((![(1 : ℝ), 100] : Fin 2 → ℝ) C) ^ 2) hnn htge
  norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hle

/-! ## §2. Valid Engel variant `(Σn²)² ≤ (Σnt)(Σn³/t)` and its consequence -/

/-- Valid Engel–Cauchy: `(Σn²)² ≤ (Σnt)(Σn³/t)` for `t_C ≥ n_C² ≥ 0`. -/
theorem Engel_sq227 {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htnn : ∀ C ∈ ι, 0 ≤ t C)
    (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C) :
    (∑ C ∈ ι, n C ^ 2) ^ 2
      ≤ (∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C ^ 3 / t C := by
  classical
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq ι
    (fun C => Real.sqrt (n C * t C)) (fun C => n C * Real.sqrt (n C) / Real.sqrt (t C))
  have hterm : ∀ C ∈ ι, Real.sqrt (n C * t C)
        * (n C * Real.sqrt (n C) / Real.sqrt (t C)) = n C ^ 2 := by
    intro C hC
    by_cases ht0 : t C = 0
    · have hn0 : n C = 0 := by
        have h1 : n C ^ 2 ≤ 0 := by rw [← ht0]; exact htge C hC
        have h2 : n C ^ 2 = 0 := le_antisymm h1 (pow_nonneg (hnn C hC) 2)
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
      simp [hn0, ht0]
    · have htpos : 0 < t C := lt_of_le_of_ne (htnn C hC) (Ne.symm ht0)
      have hsqrtne : Real.sqrt (t C) ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      have heq : Real.sqrt (n C) * Real.sqrt (t C)
            * ((n C * Real.sqrt (n C)) / Real.sqrt (t C))
          = n C * (Real.sqrt (n C) * Real.sqrt (n C))
            * (Real.sqrt (t C) / Real.sqrt (t C)) := by ring
      rw [Real.sqrt_mul (hnn C hC) (t C), heq, Real.mul_self_sqrt (hnn C hC),
        div_self hsqrtne]
      ring
  have hsum1 : (∑ C ∈ ι, Real.sqrt (n C * t C)
        * (n C * Real.sqrt (n C) / Real.sqrt (t C)))
      = ∑ C ∈ ι, n C ^ 2 := Finset.sum_congr rfl hterm
  have hsum2 : (∑ C ∈ ι, (Real.sqrt (n C * t C)) ^ 2)
      = ∑ C ∈ ι, n C * t C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [Real.sq_sqrt (mul_nonneg (hnn C hC) (htnn C hC))]
  have hsum3 : (∑ C ∈ ι, (n C * Real.sqrt (n C) / Real.sqrt (t C)) ^ 2)
      = ∑ C ∈ ι, n C ^ 3 / t C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [div_pow, mul_pow, Real.sq_sqrt (hnn C hC), Real.sq_sqrt (htnn C hC)]
    congr 1
  rw [hsum1, hsum2, hsum3] at hCauchy
  exact hCauchy

/-- Consequence via `Σn³/t ≤ Σn` and CS: `(Σn)³/|ι|² ≤ Σnt`
(the Sub226 unconditional bound; the `|S|⁴/|M|³` form is unavailable). -/
theorem triple_ge_abstract227 {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htnn : ∀ C ∈ ι, 0 ≤ t C)
    (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C) :
    (∑ C ∈ ι, n C) ^ 3 / (ι.card : ℝ) ^ 2 ≤ ∑ C ∈ ι, n C * t C := by
  classical
  have hcardnn : (0 : ℝ) ≤ (ι.card : ℝ) := Nat.cast_nonneg _
  have hTnn : (0 : ℝ) ≤ ∑ C ∈ ι, n C * t C :=
    Finset.sum_nonneg (fun C hC => mul_nonneg (hnn C hC) (htnn C hC))
  have hsumnn : (0 : ℝ) ≤ ∑ C ∈ ι, n C := Finset.sum_nonneg hnn
  have hEng := Engel_sq227 hnn htnn htge
  have hCS : (∑ C ∈ ι, n C) ^ 2 ≤ (ι.card : ℝ) * ∑ C ∈ ι, n C ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq ι (fun _ => (1 : ℝ)) n
    have hsum1 : (∑ C ∈ ι, (1 : ℝ)) = (ι.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [one_pow, one_mul] at h
    rw [hsum1] at h
    exact h
  have hsum3le : (∑ C ∈ ι, n C ^ 3 / t C) ≤ ∑ C ∈ ι, n C := by
    apply Finset.sum_le_sum
    intro C hC
    by_cases hn0 : n C = 0
    · simp [hn0]
    · have hn0pos : 0 < n C := lt_of_le_of_ne (hnn C hC) (Ne.symm hn0)
      have htpos : 0 < t C := lt_of_lt_of_le (pow_pos hn0pos 2) (htge C hC)
      rw [div_le_iff₀ htpos]
      calc n C ^ 3 = n C * n C ^ 2 := by ring
        _ ≤ n C * t C := mul_le_mul_of_nonneg_left (htge C hC) hn0pos.le
  by_cases hS0 : (∑ C ∈ ι, n C) = 0
  · rw [hS0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact hTnn
  · have hSpos : (0 : ℝ) < ∑ C ∈ ι, n C := lt_of_le_of_ne hsumnn (Ne.symm hS0)
    have hιpos : (0 : ℝ) < (ι.card : ℝ) := by
      by_contra hc
      push Not at hc
      have hι0 : ι.card = 0 := by
        have h0 : (0 : ℝ) ≤ (ι.card : ℝ) := Nat.cast_nonneg _
        have heq : ((ι.card : ℝ)) = 0 := le_antisymm hc h0
        exact_mod_cast heq
      have hιempty : ι = ∅ := Finset.card_eq_zero.mp hι0
      rw [hιempty] at hSpos
      simp only [Finset.sum_empty] at hSpos
      exact lt_irrefl _ hSpos
    have h4 : (∑ C ∈ ι, n C) ^ 4
        ≤ ((ι.card : ℝ) ^ 2 * ∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C := by
      calc (∑ C ∈ ι, n C) ^ 4
          = ((∑ C ∈ ι, n C) ^ 2) ^ 2 := by ring
        _ ≤ ((ι.card : ℝ) * ∑ C ∈ ι, n C ^ 2) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hsumnn 2) hCS 2
        _ = (ι.card : ℝ) ^ 2 * (∑ C ∈ ι, n C ^ 2) ^ 2 := by ring
        _ ≤ (ι.card : ℝ) ^ 2 * ((∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C ^ 3 / t C) :=
            mul_le_mul_of_nonneg_left hEng (pow_nonneg hcardnn 2)
        _ ≤ (ι.card : ℝ) ^ 2 * ((∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hcardnn 2)
            exact mul_le_mul_of_nonneg_left hsum3le hTnn
        _ = ((ι.card : ℝ) ^ 2 * ∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C := by ring
    rw [div_le_iff₀ (pow_pos hιpos 2)]
    refine le_of_mul_le_mul_right ?_ hSpos
    calc (∑ C ∈ ι, n C) ^ 3 * ∑ C ∈ ι, n C
        = (∑ C ∈ ι, n C) ^ 4 := by ring
      _ ≤ ((ι.card : ℝ) ^ 2 * ∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C := h4
      _ = (∑ C ∈ ι, n C * t C) * (ι.card : ℝ) ^ 2 * ∑ C ∈ ι, n C := by ring

/-! ## §3. Produced-scale lower bound `log|S| ≥ kf^13/2048` -/

/-- At produced tuples, `log|S| ≥ kf^13/2048` (from `hthrXp`, halving,
`|S|=|X''|`, `2^88 ≤ kf`, and crude log bounds). -/
theorem log_card_ge_produced227 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (kf : ℝ) ^ 13 / 2048 ≤ Real.log ((X''.image f).card : ℝ) := by
  classical
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hdata
  have hkposR : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 88 := by positivity
    linarith [hk88, h2]
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by linarith [hkposR, (by exact_mod_cast hk2 : (2 : ℝ) ≤ kf)]
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hScardR : ((X''.image f).card : ℝ) = (X''.card : ℝ) := by exact_mod_cast hScard
  set C1 : ℝ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 with hC1def
  have hC1pos : (0 : ℝ) < C1 := by rw [hC1def]; positivity
  set den : ℝ := 2 * 691200 * C1 ^ 2 * (kf : ℝ) ^ 29 with hdendef
  have hdenpos : (0 : ℝ) < den := by
    rw [hdendef]
    positivity
  have hXple : (Xp.card : ℝ) ≤ 2 * ((X''.image f).card : ℝ) := by
    rw [hScardR]
    linarith [hhalf]
  have hSge : oneThirteenthThreshold (1 / 1024) kf / den
      ≤ ((X''.image f).card : ℝ) := by
    rw [div_le_iff₀ hdenpos]
    calc oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * C1 ^ 2 * (kf : ℝ) ^ 29 * (Xp.card : ℝ) := hthrXp
      _ ≤ 691200 * C1 ^ 2 * (kf : ℝ) ^ 29 * (2 * ((X''.image f).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXple (by positivity)
      _ = ((X''.image f).card : ℝ) * den := by rw [hdendef]; ring
  have hthrpos : (0 : ℝ) < oneThirteenthThreshold (1 / 1024) kf := by
    unfold oneThirteenthThreshold
    positivity
  have hlogS : Real.log (oneThirteenthThreshold (1 / 1024) kf / den)
      ≤ Real.log ((X''.image f).card : ℝ) :=
    Real.log_le_log (div_pos hthrpos hdenpos) hSge
  have hlogthr : Real.log (oneThirteenthThreshold (1 / 1024) kf)
      = (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 := by
    unfold oneThirteenthThreshold
    rw [Real.log_exp]
  have hlogthr_ge : (kf : ℝ) ^ 13 / 1024
      ≤ Real.log (oneThirteenthThreshold (1 / 1024) kf) := by
    rw [hlogthr]
    have h1 : (0 : ℝ) ≤ Real.log (2 * (kf : ℝ)) :=
      Real.log_nonneg (by linarith [hk1R])
    have hpow1 : (1 : ℝ) ≤ (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
      one_le_pow₀ (by linarith [h1])
    calc (kf : ℝ) ^ 13 / 1024 = (1 / 1024) * (kf : ℝ) ^ 13 * 1 := by ring
      _ ≤ (1 / 1024) * (kf : ℝ) ^ 13 * (Real.log (2 * (kf : ℝ)) + 1) ^ 9 :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have hlogden : Real.log den ≤ 119 + 29 * (kf : ℝ) := by
    have hC1le : C1 ^ 2 ≤ (2 : ℝ) ^ 98 := by
      have h1 : (3 : ℝ) / 2 ≤ 2 := by norm_num
      have h2 : C1 ≤ (2 : ℝ) ^ 49 := by
        rw [hC1def]
        calc (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13
            ≤ (2 : ℝ) ^ 36 * (2 : ℝ) ^ 13 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) h1 13) (by positivity)
          _ = (2 : ℝ) ^ 49 := by rw [← pow_add]
      calc C1 ^ 2 ≤ ((2 : ℝ) ^ 49) ^ 2 :=
            pow_le_pow_left₀ hC1pos.le h2 2
        _ = (2 : ℝ) ^ 98 := by rw [← pow_mul]
    have hdenle : den ≤ (2 : ℝ) ^ 119 * (kf : ℝ) ^ 29 := by
      have h691 : (691200 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      have hcoeff : 2 * 691200 * C1 ^ 2 ≤ (2 : ℝ) ^ 119 := by
        have h2eq : (2 : ℝ) * (2 : ℝ) ^ 20 * (2 : ℝ) ^ 98 = (2 : ℝ) ^ 119 := by
          norm_num
        calc 2 * 691200 * C1 ^ 2 = (2 * 691200) * C1 ^ 2 := by ring
          _ ≤ (2 * (2 : ℝ) ^ 20) * (2 : ℝ) ^ 98 :=
              mul_le_mul (by linarith [h691]) hC1le
                (pow_nonneg hC1pos.le 2) (by positivity)
          _ = (2 : ℝ) ^ 119 := h2eq
      calc den = (2 * 691200 * C1 ^ 2) * (kf : ℝ) ^ 29 := by rw [hdendef]
        _ ≤ (2 : ℝ) ^ 119 * (kf : ℝ) ^ 29 :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hkposR.le 29)
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith [h]
    have hlogkf : Real.log (kf : ℝ) ≤ (kf : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hkposR
      linarith [h]
    calc Real.log den ≤ Real.log ((2 : ℝ) ^ 119 * (kf : ℝ) ^ 29) :=
          Real.log_le_log hdenpos hdenle
      _ = 119 * Real.log 2 + 29 * Real.log (kf : ℝ) := by
          simp only [Real.log_mul (show ((2 : ℝ) ^ 119) ≠ 0 by positivity)
            (pow_ne_zero 29 hkposR.ne'), Real.log_pow, Nat.cast_ofNat]
      _ ≤ 119 + 29 * (kf : ℝ) := by linarith [hlog2, hlogkf]
  have hkf12 : (2 : ℝ) ^ 1056 ≤ (kf : ℝ) ^ 12 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ 88 by positivity) hk88 12
    rwa [← pow_mul] at h
  have h148 : (148 : ℝ) ≤ (kf : ℝ) ^ 12 / 2048 := by
    have h1 : (148 : ℝ) ≤ (2 : ℝ) ^ 1045 :=
      le_trans (by norm_num : (148 : ℝ) ≤ (2 : ℝ) ^ 8)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (8 : ℕ) ≤ 1045))
    have h2 : (2 : ℝ) ^ 1045 ≤ (kf : ℝ) ^ 12 / 2048 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (2 : ℝ) ^ 1045 * 2048 = (2 : ℝ) ^ 1056 := by
            rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, ← pow_add]
        _ ≤ (kf : ℝ) ^ 12 := hkf12
    exact le_trans h1 h2
  have h13ge : 29 * (kf : ℝ) + 119 ≤ (kf : ℝ) ^ 13 / 2048 := by
    calc 29 * (kf : ℝ) + 119 ≤ 148 * (kf : ℝ) := by linarith [hk1R]
      _ = (kf : ℝ) * 148 := by ring
      _ ≤ (kf : ℝ) * ((kf : ℝ) ^ 12 / 2048) :=
          mul_le_mul_of_nonneg_left h148 hkposR.le
      _ = (kf : ℝ) ^ 13 / 2048 := by ring
  have hlogdiv : Real.log (oneThirteenthThreshold (1 / 1024) kf / den)
      = Real.log (oneThirteenthThreshold (1 / 1024) kf) - Real.log den :=
    Real.log_div hthrpos.ne' hdenpos.ne'
  linarith [hlogS, hlogdiv, hlogthr_ge, hlogden, h13ge]

/-! ## §4. Quantitative `η219`: `#good_r ≥ 1`, term lower bound, Chang card bound -/

/-- Some level-1 fibre has `|E_s| ≥ τ₁ = tau1Canon S` (argmax vs average),
hence a constant good tuple exists at every level `1 ≤ r`. -/
theorem goodPrefixes_card_pos227 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K)
    (h2K : (1 : ℝ) ≤ 2 * K) (r : ℕ) (hr : 1 ≤ r) :
    0 < (goodPrefixes S (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) r).card := by
  classical
  obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  obtain ⟨s, hsS, hsmax⟩ := Finset.exists_max_image S
    (fun t => (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card)
    (Finset.card_pos.mp hSpos)
  have hsumle : (∑ t ∈ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ (S.card : ℝ)
        * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) := by
    calc (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        ≤ ∑ _t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          exact_mod_cast hsmax t ht
      _ = (S.card : ℝ)
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [sum_card_Efib_eq_midRep223 hNodd S] at hsumle
  have hτdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  have hτle : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (s0 + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) := by
    have hr1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (s0 + 1)
        ≤ Sub57FinalAssembly.tau1Canon S := by
      unfold Sub44Propagation.tau44
      exact div_le_self hτpos.le (one_le_pow₀ h2K)
    have hhalf : Sub57FinalAssembly.tau1Canon S
        ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) := by
      rw [hτdef, div_le_iff₀ (mul_pos (by norm_num) hsposR)]
      have hnn : (0 : ℝ) ≤ (S.card : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)).card : ℝ) :=
        mul_nonneg hsposR.le (Nat.cast_nonneg _)
      linarith [hsumle, hnn]
    exact le_trans hr1 hhalf
  have hymem : (fun _ : Fin (s0 + 1) => s)
      ∈ goodPrefixes S (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) (s0 + 1) := by
    rw [goodPrefixes_succ, Finset.mem_filter]
    refine ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => hsS) (fun i j _ => ⟨s, hsS, rfl⟩), ?_⟩
    rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38,
      extSet38_const223 S s0 s]
    exact hτle
  exact Finset.card_pos.mpr ⟨_, hymem⟩

/-- `term219(r)` lower bound from `#good_r ≥ 1`. -/
theorem term219_ge227 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ)
    (hgoodpos : 0 < (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card) :
    (Sub44Propagation.tau44 τ₁ K r) ^ 3
        / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1))
      ≤ term219 S τ₁ K r := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hdenpos : (0 : ℝ) < 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1) := by
    positivity
  have hcard1 : (1 : ℝ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    exact_mod_cast hgoodpos
  unfold term219
  calc (Sub44Propagation.tau44 τ₁ K r) ^ 3
        / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1))
      = (Sub44Propagation.tau44 τ₁ K r) ^ 3 * 1
          / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) := by ring
    _ ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 3
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) :=
        (div_le_div_iff_of_pos_right hdenpos).mpr
          (mul_le_mul_of_nonneg_left hcard1
            (pow_nonneg (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le 3))

/-- `exists_eta_D219` with the Chang card bound and a quantitative
`η² ≥ L` retained (replication of Sub219 §5 keeping `_hcard`). -/
theorem exists_eta_D_card227 {kf N : ℕ} [NeZero N] (_hNodd : Odd N) (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (τ₁ K : ℝ) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hkf : 2 ≤ kf)
    (hτle : ∀ r : ℕ, Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ))
    (h2K : (1 : ℝ) ≤ 2 * K)
    (hgood1 : ∀ r : ℕ, 1 ≤ r → r < kf →
      0 < (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (densityOfSubset S) χ‖ ≤ η)
      ∧ (∀ χ : AddChar (ZMod N) ℂ,
          η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf → η ^ 2 ≤ term219 S τ₁ K r)
      ∧ (D.card : ℝ) * η ^ 2 ≤ 2 * Real.log ((N : ℝ) / (S.card : ℝ))
      ∧ (τ₁ / (2 * K) ^ kf) ^ 3
          / (16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1)) ≤ η ^ 2 := by
  classical
  set Tset : Finset ℕ := (Finset.range kf).filter (fun r => 1 ≤ r) with hTsetdef
  have h1mem : 1 ∈ Tset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_refl 1⟩
  have hTne : Tset.Nonempty := ⟨1, h1mem⟩
  set terms : Finset ℝ := Tset.image (term219 S τ₁ K) with htermsdef
  have htermsne : terms.Nonempty := hTne.image _
  set m : ℝ := terms.min' htermsne with hmdef
  have hmnn : 0 ≤ m := by
    have hmem : m ∈ terms := Finset.min'_mem _ _
    obtain ⟨r0, _, hr0eq⟩ := Finset.mem_image.mp hmem
    have hnn : (0 : ℝ) ≤ term219 S τ₁ K r0 := term219_nonneg219 hτ₁pos hKpos r0
    rwa [hr0eq] at hnn
  have hmle : ∀ r : ℕ, 1 ≤ r → r < kf → m ≤ term219 S τ₁ K r := by
    intro r hr1 hrk
    have hmem : term219 S τ₁ K r ∈ terms :=
      Finset.mem_image.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hr1⟩, rfl⟩
    exact Finset.min'_le _ _ hmem
  set η : ℝ := Real.sqrt m with hηdef
  have hηnn : 0 ≤ η := Real.sqrt_nonneg m
  have hηsq : η ^ 2 = m := Real.sq_sqrt hmnn
  have hηle : η ≤ 1 / 2 := by
    by_contra hc
    push Not at hc
    have hlt : (1 / 2 : ℝ) ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have hmle1 := hmle 1 (le_refl 1) (by omega)
    have hterm1 := term219_le219 hSpos hτ₁pos hKpos (hτle 1) hSleN (r := 1)
    nlinarith [hlt, hmle1, hterm1, hηsq]
  obtain ⟨D, _hDsub, hDdis, hspanD, hcard⟩ :=
    exists_dissociated_span_largeSpectrum_card_le (Finset.card_pos.mp hSpos) hηnn
  rw [ZMod.card] at hcard
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hs1R : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
  have hLle : (τ₁ / (2 * K) ^ kf) ^ 3
        / (16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1)) ≤ m := by
    apply Finset.le_min'
    intro b hb
    obtain ⟨r, hrT, rfl⟩ := Finset.mem_image.mp hb
    have hr1 : 1 ≤ r := (Finset.mem_filter.mp hrT).2
    have hrk : r < kf := Finset.mem_range.mp (Finset.mem_filter.mp hrT).1
    have hτlower : τ₁ / (2 * K) ^ kf ≤ Sub44Propagation.tau44 τ₁ K r := by
      unfold Sub44Propagation.tau44
      exact div_le_div_of_nonneg_left hτ₁pos.le
        (pow_pos (mul_pos (by norm_num) hKpos) _)
        (pow_le_pow_right₀ h2K (by omega))
    have hdenr : (0 : ℝ)
        < 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1) := by positivity
    have hdenkf : (0 : ℝ)
        < 16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1) := by positivity
    have hdenle : 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)
        ≤ 16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1) := by
      have h1 : ((r : ℝ) + 1) ≤ (kf : ℝ) + 1 := by
        have hrkR : (r : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hrk.le
        linarith [hrkR]
      have h2 : (S.card : ℝ) ^ (r + 1) ≤ (S.card : ℝ) ^ (kf + 1) :=
        pow_le_pow_right₀ hs1R (by omega)
      calc 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)
          ≤ 16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num)) (pow_nonneg hNpos.le 2)
        _ ≤ 16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (τ₁ / (2 * K) ^ kf) ^ 3
          / (16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1))
        ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 3
            / (16 * ((kf : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (kf + 1)) :=
          (div_le_div_iff_of_pos_right hdenkf).mpr
            (pow_le_pow_left₀
              (div_nonneg hτ₁pos.le (pow_nonneg (mul_pos (by norm_num) hKpos).le _))
              hτlower 3)
      _ ≤ (Sub44Propagation.tau44 τ₁ K r) ^ 3
            / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) :=
          div_le_div_of_nonneg_left
            (pow_nonneg (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le 3) hdenr hdenle
      _ ≤ term219 S τ₁ K r := term219_ge227 hSpos hτ₁pos hKpos r (hgood1 r hr1 hrk)
  refine ⟨η, D, hηnn, hηle, hDdis, ?_, ?_, ?_, hcard, ?_⟩
  · intro χ hχ
    by_contra hc
    push Not at hc
    exact hχ (hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hc.le⟩))
  · intro χ hχle
    exact hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχle⟩)
  · intro r hr1 hrk
    rw [hηsq]
    exact hmle r hr1 hrk
  · rw [hηsq]
    exact hLle

/-- **`InitFirstOrWeak196`-flagged** `τ₁` lower bound at produced scale:
`τ₁ ≥ |S|/(16·exp(363kf))` from `hp1_prod209`'s `midRep` bound. -/
theorem tau1Canon_ge_FW227 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) / (16 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
    hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  have hmid := Sub209Hp1Prod.hp1_prod209 hFW hdata hthrX hY0Y hY0diag hXpsub
    hdouble hXpdiag hXpne hthrXp hXsub hhalf hf hNgt hNle hNbound hNodd
  have hdens := density_of_produced215 hprod2
  have hkpos : 0 < kf := hdata.1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkpos)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNposR
    linarith [hpos, hdens]
  have hτdef : Sub57FinalAssembly.tau1Canon (X''.image f)
      = Sub44Propagation.midRepSum44 (X''.image f)
        / (2 * ((X''.image f).card : ℝ)) := rfl
  rw [hτdef]
  have hle := (div_le_div_iff_of_pos_right
    (mul_pos (show (0 : ℝ) < 2 by norm_num) hsposR)).mpr hmid
  have heq : ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        / (2 * ((X''.image f).card : ℝ))
      = ((X''.image f).card : ℝ) / (16 * Real.exp (363 * (kf : ℝ))) := by
    field_simp
    ring
  rw [heq] at hle
  exact hle

/-! ## §5. Task A assembly at the single `D219` -/

/-- **Produced `Q₁` from `hCoset219` at the specific `D219`** (Sub225
`produced_Q1_ge_of_coset225` proof with the `∀D` hypothesis replaced by
the single-`D` hypothesis at the `D` from `exists_eta_D219`). -/
theorem produced_Q1_ge_of_hCoset219227 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hCoset219 : ∀ (D : Finset (AddChar (ZMod N) ℂ)) (η : ℝ), 0 ≤ η → η ≤ 1 / 2 →
      DissociatedSet D →
      (∀ χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (densityOfSubset (X''.image f)) χ‖ ≤ η) →
      (∀ χ : AddChar (ZMod N) ℂ,
        η ≤ ‖fourierCoeff (densityOfSubset (X''.image f)) χ‖ →
          χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) →
      (∀ r : ℕ, 1 ≤ r → r < kf →
        η ^ 2 ≤ term219 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r) →
      ((X''.image f).card : ℝ) ^ 3 / (2 * ((mainSet215 D).card : ℝ))
        ≤ tripleCount218 (X''.image f) (X''.image f) D) :
    ((X''.image f).card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ∑ t ∈ X''.image f,
          ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 (fun _ => t) : ℕ) : ℝ) := by
  classical
  have hdens := density_of_produced215 hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hdata
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNposR
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  set S := X''.image f with hSdef
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have h1le2K : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith [hexp1, Real.exp_pos (363 * (kf : ℝ))]
  have hτle : ∀ r : ℕ,
      Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ))) r ≤ (S.card : ℝ) := by
    intro r
    have h1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ))) r
        ≤ Sub57FinalAssembly.tau1Canon S := by
      unfold Sub44Propagation.tau44
      exact div_le_self hτpos.le (one_le_pow₀ h1le2K)
    exact le_trans h1 Sub57FinalAssembly.tau1Canon_le_card
  have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  obtain ⟨η, D, hηnn, _hηhalf, _hDdis, hμout, _hmem, hη2le⟩ :=
    exists_eta_D219 hNodd S hSpos (Sub57FinalAssembly.tau1Canon S)
      (8 * Real.exp (363 * (kf : ℝ))) hτpos hKpos hk2 hτle hSleN
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg hsposR.le hNposR.le
  have hDtail : ∀ ψ : AddChar (ZMod N) ℂ,
      ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) →
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) * η := by
    intro ψ hψ
    rw [Sub215FourierPair.norm_fourierCoeff_ind215_eq]
    exact mul_le_mul_of_nonneg_left (hμout ψ hψ) hαnn
  have hτ1eq : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ))) 1
      = Sub57FinalAssembly.tau1Canon S := by
    simp [Sub44Propagation.tau44]
  have hgood1le : ((goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
          (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ) ≤ (S.card : ℝ) := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ)))) 1
    simp only [pow_one] at h
    exact_mod_cast h
  have hη2term : η ^ 2
      ≤ (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2) := by
    have hη2 := hη2le 1 (le_refl 1) (by omega)
    unfold Sub219ModelSq.term219 at hη2
    rw [hτ1eq] at hη2
    have hdenpos : (0 : ℝ) < 16 * (((1 : ℕ) : ℝ) + 1) * (N : ℝ) ^ 2
        * (S.card : ℝ) ^ (1 + 1) := by positivity
    have hnum : (Sub57FinalAssembly.tau1Canon S) ^ 3
          * ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
        ≤ (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hgood1le (pow_nonneg hτpos.le 3)
    have hle := le_trans hη2
      ((div_le_div_iff_of_pos_right hdenpos).mpr hnum)
    refine le_trans hle (le_of_eq ?_)
    push_cast
    ring_nf
  have hηle4 : η ≤ ((S.card : ℝ) / (N : ℝ)) / 4 := by
    by_contra hgt
    push Not at hgt
    have hsq : (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have htermle : (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2)
        ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by
      have hτle2 : Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) :=
        Sub57FinalAssembly.tau1Canon_le_card
      have hnum : (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
          ≤ (S.card : ℝ) ^ 4 := by
        calc (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
            ≤ (S.card : ℝ) ^ 3 * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hτpos.le hτle2 3) hsposR.le
          _ = (S.card : ℝ) ^ 4 := by ring
      have hdenpos : (0 : ℝ) < 32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2 := by positivity
      calc (Sub57FinalAssembly.tau1Canon S) ^ 3 * (S.card : ℝ)
            / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2)
          ≤ (S.card : ℝ) ^ 4 / (32 * (N : ℝ) ^ 2 * (S.card : ℝ) ^ 2) :=
            (div_le_div_iff_of_pos_right hdenpos).mpr hnum
        _ = (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 / 2 := by
            field_simp
            ring
        _ ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by
            have hnn : (0 : ℝ) ≤ (((S.card : ℝ) / (N : ℝ)) / 4) ^ 2 := by positivity
            linarith [hnn]
    linarith [hη2term, htermle, hsq]
  have hmid := midRep_ge_of_coset225 hNodd hSpos hηnn hDtail hηle4
    (hCoset219 D η hηnn _hηhalf _hDdis hμout _hmem hη2le)
  have hQ1 := Q1_ge_midRep225 hNodd S
  have hαge : (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (S.card : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNposR]
    exact hdens
  have hfinal : (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hαge
      (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 / 4)
    have heq : (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) * ((S.card : ℝ) ^ 2 / 4)
        = (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4) := by
      field_simp
      ring
    rw [heq] at hmul
    calc (S.card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ ((S.card : ℝ) / (N : ℝ)) * ((S.card : ℝ) ^ 2 / 4) := hmul
      _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2 / 4 := by ring
  linarith [hmid, hQ1, hfinal]

/-- Produced `Q₁` from Sub226 sharp Engel for all `D` (via `hCoset219`). -/
theorem produced_Q1_ge_of_sharpEngel227 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hSpos : 0 < (X''.image f).card)
    (hSharp : ∀ D : Finset (AddChar (ZMod N) ℂ),
      ∑ C ∈ cosetsAll225 D,
          n223225 (X''.image f) C ^ 2 / t223225 (X''.image f) D C
        ≤ 2 * (∑ C ∈ cosetsAll225 D,
            n223225 (X''.image f) C * Real.sqrt (n223225 (X''.image f) C)) ^ 2
          * ((cosetsAll225 D).card : ℝ)
          / (∑ C ∈ cosetsAll225 D, n223225 (X''.image f) C) ^ 3) :
    ((X''.image f).card : ℝ) ^ 2 / (68 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ ∑ t ∈ X''.image f,
          ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 (fun _ => t) : ℕ) : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  apply produced_Q1_ge_of_hCoset219227 hprod2
  intro D η _hηnn _hηhalf _hDdis _hμout _hmem _hη2le
  exact triple_ge_of_Engel225 hNodd hSpos D (hSharp D)

/-! ## §6. Task B: `Σ|E_y|` / `Σ|E_y|²` identities over `S^r` and Jensen -/

/-- `Σ_{y∈S^r}|E_y|² = Σ_{s,t∈S}|E_s ∩ E_t|^r` (level-1 fibres). -/
theorem sum_sq_pi227 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      = ∑ s ∈ S, ∑ t ∈ S,
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r := by
  classical
  have hcard1 : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S r y)
        = Sub38ExtensionEnergy.extSet38 S r y := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h =>
        ⟨Sub38ExtensionEnergy.extSet38_subset S r y h, h⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = (((S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  have hcard2 : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        = ∑ s ∈ S, ∑ t ∈ S,
            (if (s ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
              then (1 : ℝ) else 0) := by
    intro y
    rw [pow_two, hcard1 y, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs : s ∈ Sub38ExtensionEnergy.extSet38 S r y <;>
      by_cases ht : t ∈ Sub38ExtensionEnergy.extSet38 S r y <;> simp [hs, ht]
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      = ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S), ∑ s ∈ S, ∑ t ∈ S,
          (if (s ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hcard2 y)
    _ = ∑ s ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S), ∑ t ∈ S,
          (if (s ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
            then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          (if (s ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
            then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        exact Finset.sum_comm
    _ = ∑ s ∈ S, ∑ t ∈ S,
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r := by
        apply Finset.sum_congr rfl
        intro s hsS
        apply Finset.sum_congr rfl
        intro t htS
        have hfiltereq : (Fintype.piFinset (fun _ : Fin r => S)).filter
              (fun y => s ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
            = Fintype.piFinset
              (fun _ : Fin r => Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)) := by
          ext y
          simp only [Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hyS, hsE, htE⟩
            rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at hsE htE
            intro j
            exact Finset.mem_inter.mpr
              ⟨(mem_Efib223 S s (y j)).mpr ⟨hyS j, by rw [add_comm]; exact hsE.2 j⟩,
                (mem_Efib223 S t (y j)).mpr ⟨hyS j, by rw [add_comm]; exact htE.2 j⟩⟩
          · intro hy
            have hyS : ∀ j, y j ∈ S := fun j =>
              (mem_Efib223 S s (y j)).mp (Finset.mem_inter.mp (hy j)).1 |>.1
            refine ⟨hyS, ?_, ?_⟩
            · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
              exact ⟨hsS, fun j => by rw [add_comm]; exact ((mem_Efib223 S s (y j)).mp (Finset.mem_inter.mp (hy j)).1).2⟩
            · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
              exact ⟨htS, fun j => by rw [add_comm]; exact ((mem_Efib223 S t (y j)).mp (Finset.mem_inter.mp (hy j)).2).2⟩
        calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
              (if (s ∈ Sub38ExtensionEnergy.extSet38 S r y
                    ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)
                then (1 : ℝ) else 0))
            = (((Fintype.piFinset (fun _ : Fin r => S)).filter
                (fun y => s ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ t ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
              rw [Finset.card_filter]
              push_cast
              rfl
          _ = (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r := by
              rw [hfiltereq, Fintype.card_piFinset]
              push_cast
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `Σ_{s,t}|E_s ∩ E_t| = Σ_u|E_u|²`. -/
theorem sum_inter227 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ s ∈ S, ∑ t ∈ S,
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2 := by
  classical
  have hcard1 : ∀ a b : ZMod N,
      (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
        ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)
        = ∑ u ∈ S, (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
              ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
            then (1 : ℝ) else 0) := by
    intro a b
    have hsub : Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) ⊆ S :=
      Finset.inter_subset_left.trans (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    have hfilter : S.filter (fun u => u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
        = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    calc (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)
        = (((S.filter (fun u => u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ u ∈ S, (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
              ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
            then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro u _
          simp only [Finset.mem_inter]
  calc (∑ s ∈ S, ∑ t ∈ S,
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ s ∈ S, ∑ t ∈ S, ∑ u ∈ S,
          (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
                ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => hcard1 s t))
    _ = ∑ s ∈ S, ∑ u ∈ S, ∑ t ∈ S,
          (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
                ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
            then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        exact Finset.sum_comm
    _ = ∑ u ∈ S, ∑ s ∈ S, ∑ t ∈ S,
          (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
                ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
            then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ u ∈ S, ∑ s ∈ S, ∑ t ∈ S,
          (if (s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro u huS
        apply Finset.sum_congr rfl
        intro s hsS
        apply Finset.sum_congr rfl
        intro t htS
        have hiff : (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
                ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
            ↔ (s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)) := by
          simp only [mem_Efib223]
          constructor
          · rintro ⟨⟨-, hsu⟩, ⟨-, htu⟩⟩
            exact ⟨⟨hsS, by rw [add_comm]; exact hsu⟩,
              ⟨htS, by rw [add_comm]; exact htu⟩⟩
          · rintro ⟨⟨-, hus⟩, ⟨-, hut⟩⟩
            exact ⟨⟨huS, by rw [add_comm]; exact hus⟩,
              ⟨huS, by rw [add_comm]; exact hut⟩⟩
        by_cases hcond : u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s)
            ∧ u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]
    _ = ∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        have hcardu : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ)
            = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
                then (1 : ℝ) else 0) := by
          have hfilter : S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
              = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u) := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h =>
              ⟨Sub38ExtensionEnergy.extSet38_subset S 1 _ h, h⟩⟩
          calc ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ)
              = (((S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))).card : ℕ) : ℝ) := by
                rw [hfilter]
            _ = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
                  then (1 : ℝ) else 0) := by
                rw [Finset.card_filter]
                push_cast
                rfl
        rw [pow_two, hcardu, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        by_cases hs : s ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u) <;>
          by_cases ht : t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u) <;> simp [hs, ht]

/-- Jensen bound: `Σ_{y∈S^r}|E_y|² ≥ midRep^{2r}/|S|^{3r-2}` (`1 ≤ r`, odd `N`). -/
theorem sum_sq_pi_ge227 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (r : ℕ) (hr : 1 ≤ r) :
    Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hmidnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 S := by
    rw [← sum_card_Efib_eq_midRep223 hNodd S]
    exact Finset.sum_nonneg (fun t _ => Nat.cast_nonneg _)
  have hCS : Sub44Propagation.midRepSum44 S ^ 2
      ≤ (S.card : ℝ)
        * ∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2 := by
    have h := Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 S
      (fun u => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ))
      (fun u _ => Nat.cast_nonneg _) 1
    rw [sum_card_Efib_eq_midRep223 hNodd S] at h
    simp only [pow_one] at h
    exact h
  have hJ1 : (∑ s ∈ S, ∑ t ∈ S,
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) ^ r
      ≤ ((S.card : ℝ) * (S.card : ℝ)) ^ (r - 1)
        * ∑ s ∈ S, ∑ t ∈ S,
            (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r := by
    have h := Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 (S ×ˢ S)
      (fun p => (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1))
        ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)).card : ℝ))
      (fun p _ => Nat.cast_nonneg _) (r - 1)
    rw [Nat.sub_add_cancel hr] at h
    rw [Finset.card_product, Nat.cast_mul] at h
    rw [Finset.sum_product, Finset.sum_product] at h
    exact h
  have hsuminter : (∑ s ∈ S, ∑ t ∈ S,
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2 :=
    sum_inter227 S
  have hmid2 : Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)
      ≤ ∑ s ∈ S, ∑ t ∈ S,
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hsuminter, div_le_iff₀ hsposR]
    linarith [hCS]
  have hmain : Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)
      ≤ ∑ s ∈ S, ∑ t ∈ S,
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r := by
    have hpow : (Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)) ^ r
        ≤ (∑ s ∈ S, ∑ t ∈ S,
            (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) ^ r :=
      pow_le_pow_left₀ (div_nonneg (pow_nonneg hmidnn 2) hsposR.le) hmid2 r
    have hCpos : (0 : ℝ) < ((S.card : ℝ) * (S.card : ℝ)) ^ (r - 1) :=
      pow_pos (mul_pos hsposR hsposR) _
    have hdiv : ((Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)) ^ r)
          / ((S.card : ℝ) * (S.card : ℝ)) ^ (r - 1)
        ≤ ∑ s ∈ S, ∑ t ∈ S,
            (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ r :=
      le_trans ((div_le_div_iff_of_pos_right hCpos).mpr hpow)
        ((div_le_iff₀ hCpos).mpr (by linarith [hJ1]))
    have heq : ((Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)) ^ r)
          / ((S.card : ℝ) * (S.card : ℝ)) ^ (r - 1)
        = Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2) := by
      rw [div_pow, div_div, ← pow_mul, mul_pow, ← pow_add, ← pow_add,
        show r + ((r - 1) + (r - 1)) = 3 * r - 2 by omega]
    rw [heq] at hdiv
    exact hdiv
  rw [sum_sq_pi227 S r]
  exact hmain

/-- Threshold split over GT: Σ_{good}|E|² ≥ Σ_{GT}|E|² − τ(r)Σ_{GT}|E|. -/
theorem sum_good_sq_ge_GT227 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ) (hr : 1 ≤ r) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      - Sub44Propagation.tau44 τ₁ K r
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
  classical
  obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s0 + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s0 + 1)).le
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s0 + 1) with hGTdef
  have hgood : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s0 + 1)
      = GT.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not GT
    (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) ^ 2)
  have hbad : (∑ y ∈ GT.filter
        (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) ^ 2)
      ≤ Sub44Propagation.tau44 τ₁ K (s0 + 1)
        * ∑ y ∈ GT, ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) := by
    calc (∑ y ∈ GT.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
            ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) ^ 2)
        ≤ ∑ y ∈ GT.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
            Sub44Propagation.tau44 τ₁ K (s0 + 1)
              * ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) := by
          apply Finset.sum_le_sum
          intro y hy
          have hlt : ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)
              < Sub44Propagation.tau44 τ₁ K (s0 + 1) :=
            lt_of_not_ge (Finset.mem_filter.mp hy).2
          calc ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) ^ 2
              = ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)
                  * ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) := by ring
            _ ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)
                  * Sub44Propagation.tau44 τ₁ K (s0 + 1) :=
                mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
            _ = Sub44Propagation.tau44 τ₁ K (s0 + 1)
                  * ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) := by ring
      _ = Sub44Propagation.tau44 τ₁ K (s0 + 1)
            * ∑ y ∈ GT.filter
                (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
                  ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
                ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Sub44Propagation.tau44 τ₁ K (s0 + 1)
            * ∑ y ∈ GT, ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun y _ _ => Nat.cast_nonneg _)) hτnn
  rw [hgood]
  linarith [hsplit, hbad]

/-- Σ_{good}pair ≥ (Σ_{good}|E|²)/|S| (pair ≥ |E|, |E| ≤ |S|). -/
theorem sum_pair_ge_sq227 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (r : ℕ) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 / (S.card : ℝ)
      ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        rw [div_le_iff₀ hsposR]
        calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by ring
          _ ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y)) (Nat.cast_nonneg _)
    _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
        exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S r y

/-- Σ_{y∈GT}|E_y| ≤ |S|^{r+1} (GT ⊆ S^r, |E_y| ≤ |S|). -/
theorem sum_GT227 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ (S.card : ℝ) ^ (r + 1) := by
  classical
  have hsub : goodTuples (Sub31ZModConfig.midpointGoodPred S) r
      ⊆ Fintype.piFinset (fun _ : Fin r => S) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
  have hcardGT : ((goodTuples (Sub31ZModConfig.midpointGoodPred S) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h1 : (goodTuples (Sub31ZModConfig.midpointGoodPred S) r).card
        ≤ (Fintype.piFinset (fun _ : Fin r => S)).card :=
      Finset.card_le_card hsub
    have h2 : (Fintype.piFinset (fun _ : Fin r => S)).card = S.card ^ r := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (((goodTuples (Sub31ZModConfig.midpointGoodPred S) r).card : ℕ) : ℝ)
        ≤ ((S.card ^ r : ℕ) : ℝ) := by exact_mod_cast (le_trans h1 (le_of_eq h2))
    push_cast at h3
    exact h3
  calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ _y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r, (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y)
    _ = ((goodTuples (Sub31ZModConfig.midpointGoodPred S) r).card : ℝ)
          * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) ^ r * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcardGT (Nat.cast_nonneg _)
    _ = (S.card : ℝ) ^ (r + 1) := by rw [pow_succ]

/-- **Conditional level-
 bound** from hGT227 + hNum227
(the exact remaining inequalities; hNum227 is false at produced
scale for 
 ≥ 2 — see header). -/
theorem avgPairEighth_level_of_GT227 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hGT227 : Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
    (hNum227 : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          * (S.card : ℝ) * (S.card : ℝ)
        + Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ (r + 1)
        ≤ Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hsplit := sum_good_sq_ge_GT227 hSpos hτ₁pos hKpos r hr
  have hGTle : Sub44Propagation.tau44 τ₁ K r
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ (r + 1) :=
    mul_le_mul_of_nonneg_left (sum_GT227 S r) hτnn
  have hgoodge : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ) * (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
    linarith [hsplit, hGTle, hGT227, hNum227]
  have hpair := sum_pair_ge_sq227 hSpos (τ₁ := τ₁) (K := K) r
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hstep : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hdiv2 : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ) ^ 2
        = ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ))
          / (S.card : ℝ) := by
      rw [div_div, ← pow_two]
    rw [hdiv2]
    exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hpair) hW
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hgoodge]

end Erdos787Analytic.Sub227ProducedScale

#print axioms Erdos787Analytic.Sub227ProducedScale.engel_variant_sq_false227
#print axioms Erdos787Analytic.Sub227ProducedScale.Engel_sq227
#print axioms Erdos787Analytic.Sub227ProducedScale.triple_ge_abstract227
#print axioms Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227
#print axioms Erdos787Analytic.Sub227ProducedScale.goodPrefixes_card_pos227
#print axioms Erdos787Analytic.Sub227ProducedScale.term219_ge227
#print axioms Erdos787Analytic.Sub227ProducedScale.exists_eta_D_card227
#print axioms Erdos787Analytic.Sub227ProducedScale.tau1Canon_ge_FW227
#print axioms Erdos787Analytic.Sub227ProducedScale.produced_Q1_ge_of_hCoset219227
#print axioms Erdos787Analytic.Sub227ProducedScale.produced_Q1_ge_of_sharpEngel227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_sq_pi227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_inter227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_sq_pi_ge227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_good_sq_ge_GT227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_pair_ge_sq227
#print axioms Erdos787Analytic.Sub227ProducedScale.sum_GT227
#print axioms Erdos787Analytic.Sub227ProducedScale.avgPairEighth_level_of_GT227
