import Erdos787Analytic.Sub225Q1Clique
import Erdos787Analytic.Sub224CloseAvg
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub226: coset Engel inequality (sharp form isolated) and depth-1 clique recursion

Scratch only: `C:\Temp\opencode\sub226_cosetclique.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub226_cosetclique.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub225Q1Clique/Sub224CloseAvg/Sub223AvgPairEighth/
Sub220TripleTau/Sub219ModelSq/Sub218SignedMain/Sub215FourierPair/
Sub214OffDiag (built oleans present).

## Verdict

**Task A.** The Engel sufficient condition `Σ_m n_m²/t_m ≤ 2`
(`t_m = Σ_d n_d n_{2m-d}`) is **false**: numerics
(`sub226_numeric.py` in scratch, exact counts) give
`Σn²/t = 7/3` already for `n = 1_{[0,3)}` on `Z_6`, and
`Σn²/t ≈ 2log k` for uniform interval `n = 1_{[0,k)}` on `Z_{2k}`
(`k=200`: `6.57`, growing unboundedly). Even the sharp Engel form
`Σn²/t ≤ 2(Σn^{3/2})²·|Q|/(Σn)³` needed to conclude
`Triple ≥ |S|³/(2|Q|)` via Cauchy–Engel fails there (`k=200,M=400`:
LHS `6.57 > 4`), while `Triple ≥ |S|³/(2|Q|)` itself holds with factor
`2` margin (`Triple = 20000` vs needed `10000`). So the Engel/Cauchy
route loses a `log` factor and cannot prove `hCoset` as stated.

Proved here instead:
* Abstract Engel framework over any finset index `ι` with
  `t_C ≥ n_C²`: Cauchy `(Σn√n)² ≤ (Σnt)(Σn²/t)` (`Engel223`), power
  mean `(Σn)³ ≤ |ι|(Σn√n)²` (`powermean223`, two sqrt-Cauchys),
  `Σn²/t ≤ |ι|` (`sum_sq_div_le223`), hence unconditionally
  `Σ_C n_C t_C ≥ (Σn)³/|ι|²` (`triple_ge_abstract225`), and
  conditionally
  `Σn²/t ≤ 2(Σn√n)²|ι|/(Σn)³ ⟹ Σnt ≥ (Σn)³/(2|ι|)`
  (`triple_ge_of_Engel225_abstract`) — the exact remaining Engel
  inequality, false for interval-uniform `n` above (so this route
  to `hCoset` is closed off, not just unproved).
* Coset identity (`tripleCount218_eq_sum_coset225`):
  `tripleCount218 S S D = Σ_{C∈cosets} n_C·t_C` over the
  `ann(M_D)`-cosets, `t_C = Σ_E n_E n_{C+C-E}` (using
  `2S = {z+z : z∈S}`, so `|(2S)∩Γ| = Σ_{E+E=Γ} n_E` by doubling
  injectivity), with `|cosets| = |M_D|`
  (`card_cosetsAll225`, via `|ann|·|M_D| = N` from Sub216/Sub219
  orthogonality). Hence `tripleCount218 S S D ≥ |S|³/|M_D|²`
  unconditionally (`triple_ge_coset225`), and `hCoset`
  (`≥ |S|³/(2|M_D|)`) from the sharp Engel hypothesis
  (`triple_ge_of_Engel225`, `produced_Q1_ge_of_Engel225` feeding
  Sub225's `produced_Q1_ge_of_coset225`). Since that hypothesis is
  false in general (interval numerics), **Task A is not closed**:
  the direct inequality `Σ_C n_C t_C ≥ |S|³/(2|M_D|)`
  (equivalently `E(x) ≥ 1/(2|M|)` for the coset distribution,
  supported by random search, min ratio `1.1–1.7`) remains the
  exact missing input, and Sub225's
  `produced_Q1_ge_of_coset225` applies verbatim once it is supplied
  for `D219`.

**Task B.** Depth-1 clique recursion proved:
`Σ_{good_r}pair ≥ midRep³/|S|⁴ − 2τ(r)·midRep·|S|^r`
(`sum_pair_good_ge_Q3225`), where
`Q₃ = Σ_t|E_t|²pair(E_t) ≥ Σ_t|E_t|³ ≥ midRep³/|S|²`, via
Markov-on-cliques for general `U` (`Nr_ge_general225`), the
one-step recursion
`N_r(U) ≥ (Σ_{s∈S}N_r(U∩(2S−s)) − τ(r)|U|^r)/|S|`
(`Nr_recursion225`), and one expansion step
(`sum_T3_eq_Q3225`). Level-`r` `AvgPairEighth` follows from the
displayed `Q₃` inequality (`avgPairEighth_level_of_Q3_ge225`).
This sufficient condition is **false at `r ≥ 2` at produced
scale** (interval `r=2`: `midRep³/|S|⁴ ≈ L²/8` vs bad term
`2τ(2)·midRep·L² ≈ L⁴/(8K)`, `L ≫ K`): depth-1 Markov recursion
loses `|S|²` in the bad terms, and deeper recursion loses more —
the genuine missing input at `r ≥ 2` is a clique-count lower
bound `N_r(T) ≫ |T|`, not Markov iteration.

So: `hCoset` and the `r ≥ 2` clique bound both remain open, now
isolated as (i) the direct coset inequality
`Σ_C n_C t_C ≥ |S|³/(2|M_D|)` (Engel route to it disproved by
counterexample above) and (ii) the `Q₃` inequality (sufficient by
the proved theorem, false at `r≥2` interval scale).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub226CosetClique

set_option maxRecDepth 8192

/-! ## §1. Abstract Engel framework over a finset index -/

/-- Engel–Cauchy: `(Σ_{ι} n√n)² ≤ (Σ_{ι} n·t)(Σ_{ι} n²/t)` for
`t_C ≥ n_C² ≥ 0` on `ι` (junk `0/0 = 0` terms off support). -/
theorem Engel223 {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htnn : ∀ C ∈ ι, 0 ≤ t C)
    (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C) :
    (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
      ≤ (∑ C ∈ ι, n C * t C) * ∑ C ∈ ι, n C ^ 2 / t C := by
  classical
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq ι
    (fun C => Real.sqrt (n C * t C)) (fun C => n C / Real.sqrt (t C))
  have hterm : ∀ C ∈ ι, Real.sqrt (n C * t C) * (n C / Real.sqrt (t C))
      = n C * Real.sqrt (n C) := by
    intro C hC
    by_cases ht0 : t C = 0
    · have hn0 : n C = 0 := by
        have h1 : n C ^ 2 ≤ 0 := by rw [← ht0]; exact htge C hC
        have h2 : n C ^ 2 = 0 := le_antisymm h1 (pow_nonneg (hnn C hC) 2)
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
      simp [hn0, ht0]
    · have htpos : 0 < t C := lt_of_le_of_ne (htnn C hC) (Ne.symm ht0)
      have hsqrtne : Real.sqrt (t C) ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      have heq : Real.sqrt (n C) * Real.sqrt (t C) * (n C / Real.sqrt (t C))
          = Real.sqrt (n C) * n C * (Real.sqrt (t C) / Real.sqrt (t C)) := by
        ring
      rw [Real.sqrt_mul (hnn C hC) (t C), heq, div_self hsqrtne, mul_one, mul_comm]
  have hsum1 : (∑ C ∈ ι, Real.sqrt (n C * t C) * (n C / Real.sqrt (t C)))
      = ∑ C ∈ ι, n C * Real.sqrt (n C) :=
    Finset.sum_congr rfl hterm
  have hsum2 : (∑ C ∈ ι, (Real.sqrt (n C * t C)) ^ 2)
      = ∑ C ∈ ι, n C * t C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [Real.sq_sqrt (mul_nonneg (hnn C hC) (htnn C hC))]
  have hsum3 : (∑ C ∈ ι, (n C / Real.sqrt (t C)) ^ 2)
      = ∑ C ∈ ι, n C ^ 2 / t C := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [div_pow, Real.sq_sqrt (htnn C hC)]
  rw [hsum1, hsum2, hsum3] at hCauchy
  exact hCauchy

/-- Power mean: `(Σ_{ι} n)³ ≤ |ι|·(Σ_{ι} n√n)²` for `n ≥ 0` on `ι`. -/
theorem powermean223 {α : Type*} {ι : Finset α} {n : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) :
    (∑ C ∈ ι, n C) ^ 3 ≤ (ι.card : ℝ) * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 := by
  classical
  have hC1 : (∑ C ∈ ι, n C) ^ 2
      ≤ (∑ C ∈ ι, n C * Real.sqrt (n C)) * ∑ C ∈ ι, Real.sqrt (n C) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq ι
      (fun C => Real.sqrt (n C) * Real.sqrt (Real.sqrt (n C)))
      (fun C => Real.sqrt (Real.sqrt (n C)))
    have hterm : ∀ C ∈ ι,
        (Real.sqrt (n C) * Real.sqrt (Real.sqrt (n C))) * Real.sqrt (Real.sqrt (n C))
        = n C := by
      intro C hC
      rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _),
        Real.mul_self_sqrt (hnn C hC)]
    have hsum1 : (∑ C ∈ ι, (Real.sqrt (n C) * Real.sqrt (Real.sqrt (n C)))
          * Real.sqrt (Real.sqrt (n C)))
        = ∑ C ∈ ι, n C := Finset.sum_congr rfl hterm
    have hsum2 : (∑ C ∈ ι, (Real.sqrt (n C) * Real.sqrt (Real.sqrt (n C))) ^ 2)
        = ∑ C ∈ ι, n C * Real.sqrt (n C) := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [mul_pow, Real.sq_sqrt (hnn C hC),
        Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsum3 : (∑ C ∈ ι, (Real.sqrt (Real.sqrt (n C))) ^ 2)
        = ∑ C ∈ ι, Real.sqrt (n C) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [hsum1, hsum2, hsum3] at h
    exact h
  have hC2 : (∑ C ∈ ι, Real.sqrt (n C)) ^ 2
      ≤ (ι.card : ℝ) * ∑ C ∈ ι, n C := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq ι
      (fun _ => (1 : ℝ)) (fun C => Real.sqrt (n C))
    have hsum1 : (∑ C ∈ ι, (1 : ℝ)) = (ι.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2 : (∑ C ∈ ι, (Real.sqrt (n C)) ^ 2) = ∑ C ∈ ι, n C := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [Real.sq_sqrt (hnn C hC)]
    simp only [one_pow, one_mul] at h
    rw [hsum1, hsum2] at h
    exact h
  have hsumnn : (0 : ℝ) ≤ ∑ C ∈ ι, n C := Finset.sum_nonneg hnn
  have h4 : (∑ C ∈ ι, n C) ^ 4
      ≤ ((ι.card : ℝ) * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2)
        * ∑ C ∈ ι, n C := by
    calc (∑ C ∈ ι, n C) ^ 4
        = ((∑ C ∈ ι, n C) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ C ∈ ι, n C * Real.sqrt (n C)) * ∑ C ∈ ι, Real.sqrt (n C)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hsumnn 2) hC1 2
      _ = (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
            * (∑ C ∈ ι, Real.sqrt (n C)) ^ 2 := by ring
      _ ≤ (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
            * ((ι.card : ℝ) * ∑ C ∈ ι, n C) :=
          mul_le_mul_of_nonneg_left hC2 (sq_nonneg _)
      _ = ((ι.card : ℝ) * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2)
            * ∑ C ∈ ι, n C := by ring
  by_cases hS0 : (∑ C ∈ ι, n C) = 0
  · rw [hS0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne hsumnn (Ne.symm hS0))
    calc (∑ C ∈ ι, n C) ^ 3 * ∑ C ∈ ι, n C
        = (∑ C ∈ ι, n C) ^ 4 := by ring
      _ ≤ ((ι.card : ℝ) * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2)
            * ∑ C ∈ ι, n C := h4

/-- `Σ_{ι} n²/t ≤ |ι|` when `t_C ≥ n_C²`, `n_C ≥ 0` on `ι`. -/
theorem sum_sq_div_le223 {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C) :
    ∑ C ∈ ι, n C ^ 2 / t C ≤ (ι.card : ℝ) := by
  classical
  calc (∑ C ∈ ι, n C ^ 2 / t C)
      ≤ ∑ _C ∈ ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro C hC
        by_cases hn0 : n C = 0
        · simp [hn0]
        · have hn0pos : 0 < n C := lt_of_le_of_ne (hnn C hC) (Ne.symm hn0)
          have htpos : 0 < t C :=
            lt_of_lt_of_le (pow_pos hn0pos 2) (htge C hC)
          exact (div_le_one htpos).mpr (htge C hC)
    _ = (ι.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Unconditional Engel bound: `(Σn)³/|ι|² ≤ Σ_{ι} n·t`. -/
theorem triple_ge_abstract225 {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htnn : ∀ C ∈ ι, 0 ≤ t C)
    (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C) :
    (∑ C ∈ ι, n C) ^ 3 / (ι.card : ℝ) ^ 2 ≤ ∑ C ∈ ι, n C * t C := by
  classical
  have hcardnn : (0 : ℝ) ≤ (ι.card : ℝ) := Nat.cast_nonneg _
  have hTnn : (0 : ℝ) ≤ ∑ C ∈ ι, n C * t C :=
    Finset.sum_nonneg (fun C hC => mul_nonneg (hnn C hC) (htnn C hC))
  have hEng := Engel223 hnn htnn htge
  have hPow := powermean223 hnn
  have hDiv := sum_sq_div_le223 hnn htge
  by_cases hι0 : ι.card = 0
  · have hιempty : ι = ∅ := Finset.card_eq_zero.mp hι0
    rw [hιempty] at hTnn ⊢
    simpa using hTnn
  · have hιpos : (0 : ℝ) < (ι.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hι0
    rw [div_le_iff₀ (pow_pos hιpos 2)]
    calc (∑ C ∈ ι, n C) ^ 3
        ≤ (ι.card : ℝ) * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 := hPow
      _ ≤ (ι.card : ℝ) * ((∑ C ∈ ι, n C * t C)
            * ∑ C ∈ ι, n C ^ 2 / t C) :=
          mul_le_mul_of_nonneg_left hEng hcardnn
      _ ≤ (ι.card : ℝ) * ((∑ C ∈ ι, n C * t C) * (ι.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hcardnn
          exact mul_le_mul_of_nonneg_left hDiv hTnn
      _ = (∑ C ∈ ι, n C * t C) * (ι.card : ℝ) ^ 2 := by ring

/-- Conditional sharp Engel: if `Σn²/t ≤ 2(Σn√n)²|ι|/(Σn)³` then
`(Σn)³/(2|ι|) ≤ Σnt`. (This hypothesis is false in general —
interval-uniform numerics in header — so the conclusion is not
available unconditionally from Engel.) -/
theorem triple_ge_of_Engel225_abstract {α : Type*} {ι : Finset α} {n t : α → ℝ}
    (hnn : ∀ C ∈ ι, 0 ≤ n C) (htnn : ∀ C ∈ ι, 0 ≤ t C)
    (htge : ∀ C ∈ ι, n C ^ 2 ≤ t C)
    (hSpos : 0 < ∑ C ∈ ι, n C)
    (hEngel : ∑ C ∈ ι, n C ^ 2 / t C
      ≤ 2 * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 * (ι.card : ℝ)
        / (∑ C ∈ ι, n C) ^ 3) :
    (∑ C ∈ ι, n C) ^ 3 / (2 * (ι.card : ℝ)) ≤ ∑ C ∈ ι, n C * t C := by
  classical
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
  have hTnn : (0 : ℝ) ≤ ∑ C ∈ ι, n C * t C :=
    Finset.sum_nonneg (fun C hC => mul_nonneg (hnn C hC) (htnn C hC))
  have hAnnpos : 0 < ∑ C ∈ ι, n C * Real.sqrt (n C) := by
    have hex : ∃ C ∈ ι, 0 < n C := by
      by_contra hc
      push Not at hc
      have hzero : ∀ C ∈ ι, n C = 0 :=
        fun C hC => le_antisymm (hc C hC) (hnn C hC)
      rw [Finset.sum_eq_zero hzero] at hSpos
      exact lt_irrefl _ hSpos
    obtain ⟨C0, hC0, hnC0⟩ := hex
    refine lt_of_lt_of_le (mul_pos hnC0 (Real.sqrt_pos.mpr hnC0)) ?_
    exact Finset.single_le_sum (fun C hC =>
      mul_nonneg (hnn C hC) (Real.sqrt_nonneg _)) hC0
  have hEng := Engel223 hnn htnn htge
  have hle2 : (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
      ≤ (∑ C ∈ ι, n C * t C)
        * (2 * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 * (ι.card : ℝ)
          / (∑ C ∈ ι, n C) ^ 3) :=
    le_trans hEng (mul_le_mul_of_nonneg_left hEngel hTnn)
  have hsne3 : ((∑ C ∈ ι, n C) : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hSpos.ne'
  have hmul3 : (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 * (∑ C ∈ ι, n C) ^ 3
      ≤ (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
        * (2 * (ι.card : ℝ) * ∑ C ∈ ι, n C * t C) := by
    have h := mul_le_mul_of_nonneg_right hle2 (pow_nonneg hSpos.le 3)
    have heq : ((∑ C ∈ ι, n C * t C)
          * (2 * (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2 * (ι.card : ℝ)
            / (∑ C ∈ ι, n C) ^ 3)) * (∑ C ∈ ι, n C) ^ 3
        = (∑ C ∈ ι, n C * Real.sqrt (n C)) ^ 2
          * (2 * (ι.card : ℝ) * ∑ C ∈ ι, n C * t C) := by
      field_simp
    rw [heq] at h
    exact h
  have hmain : (∑ C ∈ ι, n C) ^ 3
      ≤ 2 * (ι.card : ℝ) * ∑ C ∈ ι, n C * t C :=
    le_of_mul_le_mul_left hmul3 (pow_pos hAnnpos 2)
  rw [div_le_iff₀ (mul_pos (by norm_num) hιpos)]
  linarith [hmain]

/-! ## §2. Coset identity over `ann(M_D)`-cosets -/

/-- The annihilator subgroup of `mainSet215 D` in `ZMod N`. -/
noncomputable def hann225 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    AddSubgroup (ZMod N) where
  carrier := ↑(annihilator216 D)
  add_mem' := by
    intro x y hx hy
    rw [Finset.mem_coe] at hx hy ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ψ hψ => by
      rw [AddChar.map_add_eq_mul, (Finset.mem_filter.mp hx).2 ψ hψ,
        (Finset.mem_filter.mp hy).2 ψ hψ, mul_one]⟩
  zero_mem' := by
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ψ _ => by simp⟩
  neg_mem' := by
    intro x hx
    rw [Finset.mem_coe] at hx ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ψ hψ => by
      rw [AddChar.map_neg_eq_inv, (Finset.mem_filter.mp hx).2 ψ hψ, inv_one]⟩

theorem mem_hann225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)} {x : ZMod N} :
    x ∈ hann225 D ↔ x ∈ annihilator216 D :=
  Finset.mem_coe

theorem add_mem_ann225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {x y : ZMod N} (hx : x ∈ annihilator216 D) (hy : y ∈ annihilator216 D) :
    x + y ∈ annihilator216 D :=
  mem_hann225.mp (add_mem (mem_hann225.mpr hx) (mem_hann225.mpr hy))

theorem sub_mem_ann225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {x y : ZMod N} (hx : x ∈ annihilator216 D) (hy : y ∈ annihilator216 D) :
    x - y ∈ annihilator216 D :=
  mem_hann225.mp (sub_mem (mem_hann225.mpr hx) (mem_hann225.mpr hy))

theorem neg_mem_ann225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {x : ZMod N} (hx : x ∈ annihilator216 D) :
    -x ∈ annihilator216 D :=
  mem_hann225.mp (neg_mem (mem_hann225.mpr hx))

/-- `|ann(M_D)| · |M_D| = N` (character orthogonality over `M_D`). -/
theorem card_ann_mul_card_mainSet225 {N : ℕ} [NeZero N]
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (annihilator216 D).card * (mainSet215 D).card = N := by
  classical
  have hsum : ((annihilator216 D).card : ℂ) * ((mainSet215 D).card : ℂ)
      = (N : ℂ) := by
    have h1 : ((annihilator216 D).card : ℂ) * ((mainSet215 D).card : ℂ)
        = ∑ z ∈ annihilator216 D, ((mainSet215 D).card : ℂ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : (∑ z ∈ annihilator216 D, ((mainSet215 D).card : ℂ))
        = ∑ ψ ∈ mainSet215 D, ∑ z : ZMod N, ψ z := by
      have hfilter : Finset.univ.filter (fun z => z ∈ annihilator216 D)
          = annihilator216 D := by
        ext z
        simp
      have h2a : (∑ z ∈ annihilator216 D, ((mainSet215 D).card : ℂ))
          = ∑ z : ZMod N, (if z ∈ annihilator216 D
              then ((mainSet215 D).card : ℂ) else 0) := by
        rw [← Finset.sum_filter, hfilter]
      rw [h2a, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [sum_mainSet216]
    have h3 : (∑ ψ ∈ mainSet215 D, ∑ z : ZMod N, ψ z) = (N : ℂ) := by
      rw [Finset.sum_congr rfl (fun ψ _ => sum_char_apply219 ψ)]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro ψ _ hψ
        rw [ite_eq_right hψ]
      · intro h0not
        exact (h0not (zero_mem_mainSet215 D)).elim
    rw [h1, h2, h3]
  have hcast : (((annihilator216 D).card * (mainSet215 D).card : ℕ) : ℂ)
      = ((N : ℕ) : ℂ) := by
    push_cast
    exact hsum
  exact_mod_cast hcast

/-- The coset of `x` under `ann(M_D)`. -/
noncomputable def cosetfun225 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ))
    (x : ZMod N) : Finset (ZMod N) :=
  (annihilator216 D).image (fun h => x + h)

/-- All `ann(M_D)`-cosets as finsets. -/
noncomputable def cosetsAll225 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    Finset (Finset (ZMod N)) :=
  Finset.univ.image (cosetfun225 D)

theorem mem_cosetfun_self225 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ))
    (x : ZMod N) : x ∈ cosetfun225 D x := by
  exact Finset.mem_image.mpr ⟨0, zero_mem_annihilator218 D, by simp⟩

theorem cosetfun_eq_of_mem225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    {Γ : Finset (ZMod N)} {x0 s : ZMod N} (hΓ : Γ = cosetfun225 D x0) (hs : s ∈ Γ) :
    cosetfun225 D s = Γ := by
  rw [hΓ] at hs
  rw [hΓ]
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
  ext z
  simp only [cosetfun225, Finset.mem_image]
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact ⟨h + h', add_mem_ann225 hh hh', by abel⟩
  · rintro ⟨h', hh', rfl⟩
    exact ⟨h' - h, sub_mem_ann225 hh' hh, by abel⟩

theorem cosetfun_add_eq_iff225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    (x y : ZMod N) :
    cosetfun225 D x = cosetfun225 D y ↔ x - y ∈ annihilator216 D := by
  constructor
  · intro h
    have hx : x ∈ cosetfun225 D y := by
      rw [← h]
      exact mem_cosetfun_self225 D x
    obtain ⟨h0, hh0, hh0eq⟩ := Finset.mem_image.mp hx
    have hxy : x - y = h0 := by
      rw [← hh0eq]
      simp
    rw [hxy]
    exact hh0
  · intro h
    ext z
    simp only [cosetfun225, Finset.mem_image]
    constructor
    · rintro ⟨h0, hh0, rfl⟩
      exact ⟨h0 + (x - y), add_mem_ann225 hh0 h, by abel⟩
    · rintro ⟨h0, hh0, rfl⟩
      exact ⟨h0 - (x - y), sub_mem_ann225 hh0 h, by abel⟩

theorem coset_add225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    (x y : ZMod N) :
    cosetfun225 D x + cosetfun225 D y = cosetfun225 D (x + y) := by
  ext z
  simp only [Finset.mem_add, cosetfun225, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨h1, hh1, rfl⟩, q, ⟨h2, hh2, rfl⟩, rfl⟩
    exact ⟨h1 + h2, add_mem_ann225 hh1 hh2, by abel⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨x + h, ⟨h, hh, rfl⟩, y, ⟨0, zero_mem_annihilator218 D, by simp⟩, by abel⟩

theorem coset_sub225 {N : ℕ} [NeZero N] {D : Finset (AddChar (ZMod N) ℂ)}
    (x y : ZMod N) :
    cosetfun225 D x - cosetfun225 D y = cosetfun225 D (x - y) := by
  ext z
  simp only [Finset.mem_sub, cosetfun225, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨h1, hh1, rfl⟩, q, ⟨h2, hh2, rfl⟩, rfl⟩
    exact ⟨h1 - h2, sub_mem_ann225 hh1 hh2, by abel⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨x + h, ⟨h, hh, rfl⟩, y, ⟨0, zero_mem_annihilator218 D, by simp⟩, by abel⟩

theorem card_cosetsAll225 {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ)) :
    (cosetsAll225 D).card = (mainSet215 D).card := by
  classical
  have hannpos : 0 < (annihilator216 D).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_annihilator218 D⟩
  have hfibercard : ∀ Γ ∈ cosetsAll225 D, Γ.card = (annihilator216 D).card := by
    intro Γ hΓ
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hΓ
    exact Finset.card_image_of_injective _ ((Equiv.addLeft x0).injective)
  have hsum : ((cosetsAll225 D).card : ℝ) * ((annihilator216 D).card : ℝ)
      = (N : ℝ) := by
    have h1 : (∑ Γ ∈ cosetsAll225 D, (Γ.card : ℝ)) = (N : ℝ) := by
      have hnat : (∑ Γ ∈ cosetsAll225 D, Γ.card) = N := by
        have hfiber : ∀ Γ ∈ cosetsAll225 D,
            Γ = Finset.univ.filter (fun x => cosetfun225 D x = Γ) := by
          intro Γ hΓ
          obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hΓ
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hxΓ
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hxΓ
            exact (cosetfun_add_eq_iff225 (x0 + h) x0).mpr
              (by rw [add_sub_cancel_left]; exact hh)
          · intro hEq
            have hdiff : x - x0 ∈ annihilator216 D :=
              (cosetfun_add_eq_iff225 x x0).mp hEq
            exact Finset.mem_image.mpr ⟨x - x0, hdiff, by abel⟩
        calc (∑ Γ ∈ cosetsAll225 D, Γ.card)
            = ∑ Γ ∈ cosetsAll225 D,
                (Finset.univ.filter (fun x => cosetfun225 D x = Γ)).card := by
              apply Finset.sum_congr rfl
              intro Γ hΓ
              exact congrArg Finset.card (hfiber Γ hΓ)
          _ = N := by
              have h := Finset.card_eq_sum_card_fiberwise
                (s := (Finset.univ : Finset (ZMod N))) (t := cosetsAll225 D)
                (f := cosetfun225 D) (fun x _ => Finset.mem_image.mpr
                  ⟨x, Finset.mem_univ x, rfl⟩)
              rw [Finset.card_univ, ZMod.card N] at h
              exact h.symm
      have hc : (((∑ Γ ∈ cosetsAll225 D, Γ.card : ℕ)) : ℝ) = ((N : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc
      exact hc
    have h1' : (∑ _Γ ∈ cosetsAll225 D, ((annihilator216 D).card : ℝ)) = (N : ℝ) := by
      rw [← h1]
      apply Finset.sum_congr rfl
      intro Γ hΓ
      rw [hfibercard Γ hΓ]
    rw [Finset.sum_const, nsmul_eq_mul] at h1'
    exact h1'
  have hnat : (cosetsAll225 D).card * (annihilator216 D).card = N := by
    have hc : (((cosetsAll225 D).card * (annihilator216 D).card : ℕ) : ℝ)
        = ((N : ℕ) : ℝ) := by
      push_cast
      exact hsum
    exact_mod_cast hc
  have hmul : (cosetsAll225 D).card * (annihilator216 D).card
      = (mainSet215 D).card * (annihilator216 D).card := by
    calc (cosetsAll225 D).card * (annihilator216 D).card = N := hnat
      _ = (annihilator216 D).card * (mainSet215 D).card :=
          (card_ann_mul_card_mainSet225 D).symm
      _ = (mainSet215 D).card * (annihilator216 D).card := by ring
  exact Nat.mul_right_cancel hannpos hmul

/-- Coset fibre counts `n_Γ = |S ∩ Γ|` as reals. -/
noncomputable def n223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Γ : Finset (ZMod N)) : ℝ :=
  ((S ∩ Γ).card : ℝ)

theorem n223225_nonneg {N : ℕ} [NeZero N] (S Γ : Finset (ZMod N)) :
    0 ≤ n223225 S Γ := by
  unfold n223225
  positivity

/-- Convolution `t_C = Σ_{E∈cosets} n_E · n_{C+C−E}` over all finsets `C`. -/
noncomputable def t223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) (C : Finset (ZMod N)) : ℝ :=
  ∑ E ∈ cosetsAll225 D, n223225 S E * n223225 S (C + C - E)

/-- `t_C ≥ n_C²` for `C` a coset. -/
theorem t223225_ge_sq225 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {D : Finset (AddChar (ZMod N) ℂ)} {C : Finset (ZMod N)} (hC : C ∈ cosetsAll225 D) :
    n223225 S C ^ 2 ≤ t223225 S D C := by
  classical
  obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hC
  have hCC : cosetfun225 D x0 + cosetfun225 D x0 - cosetfun225 D x0
      = cosetfun225 D x0 := by
    rw [coset_add225, coset_sub225]
    congr 1
    abel
  unfold t223225
  calc n223225 S (cosetfun225 D x0) ^ 2
      = n223225 S (cosetfun225 D x0)
          * n223225 S (cosetfun225 D x0 + cosetfun225 D x0 - cosetfun225 D x0) := by
        rw [hCC, pow_two]
    _ ≤ ∑ E ∈ cosetsAll225 D,
          n223225 S E * n223225 S (cosetfun225 D x0 + cosetfun225 D x0 - E) :=
        Finset.single_le_sum (fun E _ => mul_nonneg (n223225_nonneg S E)
          (n223225_nonneg S _))
          (Finset.mem_image.mpr ⟨x0, Finset.mem_univ x0, rfl⟩)

/-- `m_s := |2S ∩ (s + ann)|` as a real card. -/
noncomputable def m223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) (s : ZMod N) : ℝ :=
  (((Sub38ExtensionEnergy.twoS38 S).filter
    (fun t => s - t ∈ annihilator216 D)).card : ℝ)

/-- `tripleCount218 S S D = Σ_{a,b∈S} m_{a+b}`. -/
theorem tripleCount218_eq_sum_m225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    tripleCount218 S S D
      = ∑ a ∈ S, ∑ b ∈ S, m223225 S D (a + b) := by
  classical
  calc tripleCount218 S S D
      = ∑ a ∈ S, ∑ b ∈ S, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
        unfold tripleCount218
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ S, m223225 S D (a + b) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        unfold m223225
        rw [Finset.card_filter]
        push_cast
        rfl

/-- `tripleCount218 S S D = Σ_{C∈cosets} n_C · t_C`. -/
theorem tripleCount218_eq_sum_coset225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    tripleCount218 S S D
      = ∑ C ∈ cosetsAll225 D, n223225 S C * t223225 S D C := by
  classical
  have hmaps : ∀ x ∈ S, cosetfun225 D x ∈ cosetsAll225 D :=
    fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hfiberS : ∀ Γ ∈ cosetsAll225 D,
      S.filter (fun x => cosetfun225 D x = Γ) = S ∩ Γ := by
    intro Γ hΓ
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hΓ
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hxS, hEq⟩
      refine ⟨hxS, ?_⟩
      have hdiff : x - x0 ∈ annihilator216 D :=
        (cosetfun_add_eq_iff225 x x0).mp hEq
      exact Finset.mem_image.mpr ⟨x - x0, hdiff, by abel⟩
    · rintro ⟨hxS, hxΓ⟩
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hxΓ
      refine ⟨hxS, ?_⟩
      exact (cosetfun_add_eq_iff225 (x0 + h) x0).mpr
        (by rw [add_sub_cancel_left]; exact hh)
  have hmC : ∀ s : ZMod N, m223225 S D s
      = (((Sub38ExtensionEnergy.twoS38 S) ∩ cosetfun225 D s).card : ℝ) := by
    intro s
    have hfilter : (Sub38ExtensionEnergy.twoS38 S).filter
          (fun t => s - t ∈ annihilator216 D)
        = Sub38ExtensionEnergy.twoS38 S ∩ cosetfun225 D s := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨ht2, htann⟩
        refine ⟨ht2, ?_⟩
        have hts : t - s ∈ annihilator216 D := by
          have hnn := neg_mem_ann225 htann
          rwa [neg_sub] at hnn
        exact Finset.mem_image.mpr ⟨t - s, hts, by abel⟩
      · rintro ⟨ht2, htcf⟩
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp htcf
        refine ⟨ht2, ?_⟩
        have heq : s - (s + h) = -h := by abel
        rw [heq]
        exact neg_mem_ann225 hh
    unfold m223225
    rw [hfilter]
  have hstep2 : (∑ a ∈ S, ∑ b ∈ S, m223225 S D (a + b))
      = ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
          n223225 S A * n223225 S B
            * (((Sub38ExtensionEnergy.twoS38 S) ∩ (A + B)).card : ℝ) := by
    calc (∑ a ∈ S, ∑ b ∈ S, m223225 S D (a + b))
        = ∑ A ∈ cosetsAll225 D, ∑ a ∈ S ∩ A, ∑ b ∈ S, m223225 S D (a + b) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro A hA
          rw [hfiberS A hA]
      _ = ∑ A ∈ cosetsAll225 D, ∑ a ∈ S ∩ A, ∑ B ∈ cosetsAll225 D,
            ∑ b ∈ S ∩ B, m223225 S D (a + b) := by
          apply Finset.sum_congr rfl
          intro A _
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro B hB
          rw [hfiberS B hB]
      _ = ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
            ∑ a ∈ S ∩ A, ∑ b ∈ S ∩ B, m223225 S D (a + b) := by
          apply Finset.sum_congr rfl
          intro A _
          exact Finset.sum_comm
      _ = ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
            n223225 S A * n223225 S B
              * (((Sub38ExtensionEnergy.twoS38 S) ∩ (A + B)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro A hA
          apply Finset.sum_congr rfl
          intro B hB
          obtain ⟨x0, _, hAeq⟩ := Finset.mem_image.mp hA
          obtain ⟨y0, _, hBeq⟩ := Finset.mem_image.mp hB
          have hconst : ∀ a ∈ S ∩ A, ∀ b ∈ S ∩ B,
              m223225 S D (a + b)
                = (((Sub38ExtensionEnergy.twoS38 S) ∩ (A + B)).card : ℝ) := by
            intro a ha b hb
            have ha_eq : cosetfun225 D a = A :=
              cosetfun_eq_of_mem225 hAeq.symm (Finset.mem_inter.mp ha).2
            have hb_eq : cosetfun225 D b = B :=
              cosetfun_eq_of_mem225 hBeq.symm (Finset.mem_inter.mp hb).2
            have hsum : cosetfun225 D (a + b) = A + B := by
              rw [← coset_add225, ha_eq, hb_eq]
            rw [hmC (a + b), hsum]
          rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl
            (fun b hb => hconst a ha b hb))]
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          unfold n223225
          ring
  have hmC2 : ∀ Γ ∈ cosetsAll225 D,
      (((Sub38ExtensionEnergy.twoS38 S) ∩ Γ).card : ℝ)
        = ∑ E ∈ cosetsAll225 D, (if E + E = Γ then n223225 S E else 0) := by
    intro Γ hΓ
    obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hΓ
    have hbijcard : (((Sub38ExtensionEnergy.twoS38 S) ∩ cosetfun225 D y0).card : ℝ)
        = ∑ s ∈ S, (if s + s ∈ cosetfun225 D y0 then (1 : ℝ) else 0) := by
      have hnat : (S.filter (fun s => s + s ∈ cosetfun225 D y0)).card
          = ((Sub38ExtensionEnergy.twoS38 S) ∩ cosetfun225 D y0).card := by
        apply Finset.card_bij (fun s _ => s + s)
        · intro s hs
          rw [Finset.mem_filter] at hs
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨s, hs.1, rfl⟩, hs.2⟩
        · intro x _ y _ hxy
          exact injective_add_self_of_odd hNodd hxy
        · intro t ht
          obtain ⟨ht2, htΓ⟩ := Finset.mem_inter.mp ht
          obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp ht2
          exact ⟨s, Finset.mem_filter.mpr ⟨hsS, htΓ⟩, rfl⟩
      rw [← hnat, Finset.card_filter]
      push_cast
      rfl
    rw [hbijcard]
    calc (∑ s ∈ S, (if s + s ∈ cosetfun225 D y0 then (1 : ℝ) else 0))
        = ∑ E ∈ cosetsAll225 D, ∑ s ∈ S ∩ E,
            (if s + s ∈ cosetfun225 D y0 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro E hE
          rw [hfiberS E hE]
      _ = ∑ E ∈ cosetsAll225 D, (if E + E = cosetfun225 D y0
            then n223225 S E else 0) := by
          apply Finset.sum_congr rfl
          intro E hE
          have hiff : ∀ s ∈ S ∩ E, (s + s ∈ cosetfun225 D y0) ↔ (E + E = cosetfun225 D y0) := by
            intro s hs
            obtain ⟨x0, _, hEeq⟩ := Finset.mem_image.mp hE
            have hs_eq : cosetfun225 D s = E :=
              cosetfun_eq_of_mem225 hEeq.symm (Finset.mem_inter.mp hs).2
            have hss : cosetfun225 D (s + s) = E + E := by
              rw [← coset_add225, hs_eq]
            constructor
            · intro hmem
              have hEq : cosetfun225 D (s + s) = cosetfun225 D y0 :=
                cosetfun_eq_of_mem225 rfl hmem
              rw [hss] at hEq
              exact hEq
            · intro hEq
              have hEq2 : cosetfun225 D (s + s) = cosetfun225 D y0 := by
                rw [hss, hEq]
              rw [← hEq2]
              exact mem_cosetfun_self225 D (s + s)
          by_cases hEE : E + E = cosetfun225 D y0
          · rw [ite_eq_left hEE]
            have hterm : ∀ s ∈ S ∩ E,
                (if s + s ∈ cosetfun225 D y0 then (1 : ℝ) else 0) = 1 :=
              fun s hs => ite_eq_left ((hiff s hs).mpr hEE)
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
            rfl
          · rw [ite_eq_right hEE]
            apply Finset.sum_eq_zero
            intro s hs
            exact ite_eq_right (fun h => hEE ((hiff s hs).mp h))
  rw [tripleCount218_eq_sum_m225, hstep2]
  calc (∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
          n223225 S A * n223225 S B
            * (((Sub38ExtensionEnergy.twoS38 S) ∩ (A + B)).card : ℝ))
      = ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
          n223225 S A * n223225 S B
            * (∑ E ∈ cosetsAll225 D, (if E + E = A + B then n223225 S E else 0)) := by
        apply Finset.sum_congr rfl
        intro A hA
        apply Finset.sum_congr rfl
        intro B hB
        have hABmem : A + B ∈ cosetsAll225 D := by
          obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hB
          rw [coset_add225]
          exact Finset.mem_image.mpr ⟨x0 + y0, Finset.mem_univ _, rfl⟩
        rw [hmC2 (A + B) hABmem]
    _ = ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D, ∑ E ∈ cosetsAll225 D,
          n223225 S A * n223225 S B * (if E + E = A + B then n223225 S E else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro B _
        rw [Finset.mul_sum]
    _ = ∑ A ∈ cosetsAll225 D, ∑ E ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
          n223225 S A * n223225 S B * (if E + E = A + B then n223225 S E else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        exact Finset.sum_comm
    _ = ∑ E ∈ cosetsAll225 D, ∑ A ∈ cosetsAll225 D, ∑ B ∈ cosetsAll225 D,
          n223225 S A * n223225 S B * (if E + E = A + B then n223225 S E else 0) :=
        Finset.sum_comm
    _ = ∑ C ∈ cosetsAll225 D, n223225 S C * t223225 S D C := by
        apply Finset.sum_congr rfl
        intro C hC
        unfold t223225
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        have hiff : ∀ B ∈ cosetsAll225 D, (C + C = A + B) ↔ B = C + C - A := by
          intro B hB
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
          rw [coset_add225, coset_add225, coset_sub225,
            cosetfun_add_eq_iff225, cosetfun_add_eq_iff225]
          constructor
          · intro h
            have heq : b - (c + c - a) = -((c + c) - (a + b)) := by abel
            rw [heq]
            exact neg_mem_ann225 h
          · intro h
            have heq : (c + c) - (a + b) = -(b - (c + c - a)) := by abel
            rw [heq]
            exact neg_mem_ann225 h
        have hB0mem : C + C - A ∈ cosetsAll225 D := by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
          rw [coset_add225, coset_sub225]
          exact Finset.mem_image.mpr ⟨c + c - a, Finset.mem_univ _, rfl⟩
        calc (∑ B ∈ cosetsAll225 D,
              n223225 S A * n223225 S B * (if C + C = A + B then n223225 S C else 0))
            = n223225 S A * n223225 S (C + C - A) * n223225 S C := by
              rw [Finset.sum_eq_single (C + C - A)]
              · rw [ite_eq_left ((hiff _ hB0mem).mpr rfl)]
              · intro B hB hne
                rw [ite_eq_right (fun hc => hne ((hiff B hB).mp hc)), mul_zero]
              · intro hnot
                exact (hnot hB0mem).elim
          _ = n223225 S C * (n223225 S A * n223225 S (C + C - A)) := by ring

/-- `Σ_{C∈cosets} n_C = |S|`. -/
theorem sum_n223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ C ∈ cosetsAll225 D, n223225 S C) = (S.card : ℝ) := by
  classical
  have hfiberS : ∀ Γ ∈ cosetsAll225 D,
      S.filter (fun x => cosetfun225 D x = Γ) = S ∩ Γ := by
    intro Γ hΓ
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hΓ
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hxS, hEq⟩
      refine ⟨hxS, ?_⟩
      have hdiff : x - x0 ∈ annihilator216 D :=
        (cosetfun_add_eq_iff225 x x0).mp hEq
      exact Finset.mem_image.mpr ⟨x - x0, hdiff, by abel⟩
    · rintro ⟨hxS, hxΓ⟩
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hxΓ
      refine ⟨hxS, ?_⟩
      exact (cosetfun_add_eq_iff225 (x0 + h) x0).mpr
        (by rw [add_sub_cancel_left]; exact hh)
  have hnat : (∑ C ∈ cosetsAll225 D, (S ∩ C).card) = S.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := cosetsAll225 D) (f := cosetfun225 D)
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    rw [h]
    apply Finset.sum_congr rfl
    intro C hC
    rw [hfiberS C hC]
  have hc : (((∑ C ∈ cosetsAll225 D, (S ∩ C).card : ℕ)) : ℝ)
      = ((S.card : ℕ) : ℝ) := by exact_mod_cast hnat
  unfold n223225
  push_cast at hc
  exact hc

/-- Unconditional `Triple_S ≥ |S|³/|M_D|²` (Engel with trivial bound). -/
theorem triple_ge_coset225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    (S.card : ℝ) ^ 3 / ((mainSet215 D).card : ℝ) ^ 2
      ≤ tripleCount218 S S D := by
  classical
  have hnn : ∀ C ∈ cosetsAll225 D, 0 ≤ n223225 S C :=
    fun C _ => n223225_nonneg S C
  have htnn : ∀ C ∈ cosetsAll225 D, 0 ≤ t223225 S D C := by
    intro C _
    unfold t223225
    exact Finset.sum_nonneg (fun E _ => mul_nonneg (n223225_nonneg S E)
      (n223225_nonneg S _))
  have htge : ∀ C ∈ cosetsAll225 D, n223225 S C ^ 2 ≤ t223225 S D C :=
    fun C hC => t223225_ge_sq225 hC
  have hge := triple_ge_abstract225 (ι := cosetsAll225 D)
    (n := n223225 S) (t := t223225 S D) hnn htnn htge
  rw [sum_n223225 S D] at hge
  rw [tripleCount218_eq_sum_coset225 hNodd S D, ← card_cosetsAll225 D]
  exact hge

/-- Conditional sharp Engel ⟹ `hCoset`. -/
theorem triple_ge_of_Engel225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hEngel : ∑ C ∈ cosetsAll225 D,
        n223225 S C ^ 2 / t223225 S D C
      ≤ 2 * (∑ C ∈ cosetsAll225 D, n223225 S C * Real.sqrt (n223225 S C)) ^ 2
        * ((cosetsAll225 D).card : ℝ)
        / (∑ C ∈ cosetsAll225 D, n223225 S C) ^ 3) :
    (S.card : ℝ) ^ 3 / (2 * ((mainSet215 D).card : ℝ))
      ≤ tripleCount218 S S D := by
  classical
  have hnn : ∀ C ∈ cosetsAll225 D, 0 ≤ n223225 S C :=
    fun C _ => n223225_nonneg S C
  have htnn : ∀ C ∈ cosetsAll225 D, 0 ≤ t223225 S D C := by
    intro C _
    unfold t223225
    exact Finset.sum_nonneg (fun E _ => mul_nonneg (n223225_nonneg S E)
      (n223225_nonneg S _))
  have htge : ∀ C ∈ cosetsAll225 D, n223225 S C ^ 2 ≤ t223225 S D C :=
    fun C hC => t223225_ge_sq225 hC
  have hSposR : (0 : ℝ) < ∑ C ∈ cosetsAll225 D, n223225 S C := by
    rw [sum_n223225]
    exact_mod_cast hSpos
  have hge := triple_ge_of_Engel225_abstract (ι := cosetsAll225 D)
    (n := n223225 S) (t := t223225 S D) hnn htnn htge hSposR hEngel
  rw [sum_n223225] at hge
  rw [card_cosetsAll225 D] at hge
  rw [tripleCount218_eq_sum_coset225 hNodd S D]
  exact hge

/-- Produced `Q₁` bound from the Engel hypothesis for all `D`
(via Sub225 `produced_Q1_ge_of_coset225`). -/
theorem produced_Q1_ge_of_Engel225 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hSpos : 0 < (X''.image f).card)
    (hEngelAll : ∀ D : Finset (AddChar (ZMod N) ℂ),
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
  apply produced_Q1_ge_of_coset225 hprod2
  intro D
  exact triple_ge_of_Engel225 hNodd hSpos D (hEngelAll D)

/-! ## §3. Task B: depth-1 clique recursion -/

/-- `N_r(U)`: good `r`-tuples with all coordinates in `U`. -/
noncomputable def N223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ : ℕ → ℝ)
    (r : ℕ) (U : Finset (ZMod N)) : ℝ :=
  (((goodPrefixes S τ r).filter (fun y => ∀ j, y j ∈ U)).card : ℝ)

/-- `F_r(U)`: pairwise-good `r`-tuples with all coordinates in `U`. -/
noncomputable def F223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (U : Finset (ZMod N)) : ℝ :=
  (((goodTuples (Sub31ZModConfig.midpointGoodPred S) r).filter
    (fun y => ∀ j, y j ∈ U)).card : ℝ)

/-- `N_r(U) ≤ F_r(U)` (good ⊆ pairwise). -/
theorem N223225_le_F223225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ : ℕ → ℝ)
    (r : ℕ) (U : Finset (ZMod N)) :
    N223225 S τ r U ≤ F223225 S r U := by
  unfold N223225 F223225
  exact_mod_cast Finset.card_le_card (fun y hy => by
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨goodPrefixes_subset_goodTuples S τ r hy.1, hy.2⟩)

/-- Markov bound for general `U`:
`N_r(U) ≥ (Σ_{t∈U∩S}|E_t| − τ(r)|U|^r)/|S|`. -/
theorem Nr_ge_general225 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) (U : Finset (ZMod N)) :
    ((∑ t ∈ U ∩ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      - Sub44Propagation.tau44 τ₁ K r * (U.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r U := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s + 1)).le
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1) with hGTdef
  set P1 := GT.filter (fun y => ∀ j, y j ∈ U) with hP1def
  have hgood : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)
      = GT.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hN223eq : N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U
      = ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ) := by
    unfold N223225
    congr 2
    ext y
    simp only [hgood, hP1def, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyGT, hτle⟩, hyU⟩
      exact ⟨⟨hyGT, hyU⟩, hτle⟩
    · rintro ⟨⟨hyGT, hyU⟩, hτle⟩
      exact ⟨⟨hyGT, hτle⟩, hyU⟩
  have hSumP1ge : (∑ t ∈ U ∩ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ ∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
    have himage : (∑ t ∈ U ∩ S,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        = ∑ z ∈ (U ∩ S).image (fun t => (fun _ : Fin (s + 1) => t)),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) z).card : ℝ) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro t _
        rw [extSet38_const223 S s t]
      · intro x _ y _ hxy
        have h0 := congrFun hxy (0 : Fin (s + 1))
        simpa using h0
    rw [himage]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      rw [hP1def, Finset.mem_filter]
      have htS : t ∈ S := (Finset.mem_inter.mp ht).2
      have htU : t ∈ U := (Finset.mem_inter.mp ht).1
      exact ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
        (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩), fun _ => htU⟩
    · intro y _ _
      exact Nat.cast_nonneg _
  have hP1card : (P1.card : ℝ) ≤ (U.card : ℝ) ^ (s + 1) := by
    have hsub : P1 ⊆ Fintype.piFinset (fun _ => U) := by
      intro y hy
      rw [hP1def, Finset.mem_filter] at hy
      rw [Fintype.mem_piFinset]
      exact hy.2
    have hle := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle
    have hprod : ∏ _i : Fin (s + 1), U.card = U.card ^ (s + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hle
    exact_mod_cast hle
  have hsplit := Finset.sum_filter_add_sum_filter_not P1
    (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
  have hgoodle : (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
        ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U := by
    rw [hN223eq]
    calc (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
            ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S (s + 1) y)
      _ = (S.card : ℝ)
            * ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
                ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbadle : (∑ y ∈ P1.filter
        (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by
    calc (∑ y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply Finset.sum_le_sum
          intro y hy
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
      _ = (((P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ)
            * Sub44Propagation.tau44 τ₁ K (s + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ (s + 1) * Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply mul_le_mul_of_nonneg_right _ hτnn
          refine le_trans (by exact_mod_cast Finset.card_filter_le P1 _) hP1card
      _ = Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by ring
  rw [div_le_iff₀ hsposR]
  have hSumle : (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U
        + Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by
    linarith [hsplit, hgoodle, hbadle]
  linarith [hSumP1ge, hSumle]

/-- One-step recursion: `N_r(U) ≥ (Σ_{s∈S}N_r(U∩(2S−s)) − τ(r)|U|^r)/|S|`. -/
theorem Nr_recursion225 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) (U : Finset (ZMod N)) :
    ((∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) r
        (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
      - Sub44Propagation.tau44 τ₁ K r * (U.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r U := by
  classical
  obtain ⟨s0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s0 + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s0 + 1)).le
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s0 + 1) with hGTdef
  set P1 := GT.filter (fun y => ∀ j, y j ∈ U) with hP1def
  have hgood : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s0 + 1)
      = GT.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hN223eq : N223225 S (Sub44Propagation.tau44 τ₁ K) (s0 + 1) U
      = ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))).card : ℝ) := by
    unfold N223225
    congr 2
    ext y
    simp only [hgood, hP1def, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyGT, hτle⟩, hyU⟩
      exact ⟨⟨hyGT, hyU⟩, hτle⟩
    · rintro ⟨⟨hyGT, hyU⟩, hτle⟩
      exact ⟨⟨hyGT, hτle⟩, hyU⟩
  have hSumEq : (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
      = ∑ s ∈ S, F223225 S (s0 + 1)
          (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) := by
    have hcardE : ∀ y : Fin (s0 + 1) → ZMod N,
        ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)
          = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y
              then (1 : ℝ) else 0) := by
      intro y
      have hfilter : S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y)
          = Sub38ExtensionEnergy.extSet38 S (s0 + 1) y := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h =>
          ⟨Sub38ExtensionEnergy.extSet38_subset S (s0 + 1) y h, h⟩⟩
      calc ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)
          = (((S.filter (fun s => s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y)).card : ℕ) : ℝ) := by
            rw [hfilter]
        _ = ∑ s ∈ S, (if s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y
              then (1 : ℝ) else 0) := by
            rw [Finset.card_filter]
            push_cast
            rfl
    calc (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
        = ∑ y ∈ P1, ∑ s ∈ S,
            (if s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun y _ => hcardE y)
      _ = ∑ s ∈ S, ∑ y ∈ P1,
            (if s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ s ∈ S, F223225 S (s0 + 1)
            (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) := by
          apply Finset.sum_congr rfl
          intro s hsS
          have hfiltereq : P1.filter (fun y => s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y)
              = GT.filter (fun y => ∀ j, y j ∈
                  U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) := by
            ext y
            simp only [hP1def, Finset.mem_filter, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hyGT, hyU⟩, hsE⟩
              rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at hsE
              refine ⟨hyGT, fun j => ⟨hyU j, ?_⟩⟩
              exact Finset.mem_image.mpr ⟨y j + s, hsE.2 j, by simp⟩
            · rintro ⟨hyGT, hyUimg⟩
              refine ⟨⟨hyGT, fun j => (hyUimg j).1⟩, ?_⟩
              rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
              refine ⟨hsS, fun j => ?_⟩
              obtain ⟨t, ht, htEq⟩ := Finset.mem_image.mp (hyUimg j).2
              rw [← htEq, sub_add_cancel]
              exact ht
          calc (∑ y ∈ P1,
                (if s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y then (1 : ℝ) else 0))
              = (((P1.filter (fun y => s ∈ Sub38ExtensionEnergy.extSet38 S (s0 + 1) y)).card : ℕ) : ℝ) := by
                rw [Finset.card_filter]
                push_cast
                rfl
            _ = (((GT.filter (fun y => ∀ j, y j ∈
                  U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s))).card : ℕ) : ℝ) := by
                rw [hfiltereq]
            _ = F223225 S (s0 + 1)
                  (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) := rfl
  have hP1card : (P1.card : ℝ) ≤ (U.card : ℝ) ^ (s0 + 1) := by
    have hsub : P1 ⊆ Fintype.piFinset (fun _ => U) := by
      intro y hy
      rw [hP1def, Finset.mem_filter] at hy
      rw [Fintype.mem_piFinset]
      exact hy.2
    have hle := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle
    have hprod : ∏ _i : Fin (s0 + 1), U.card = U.card ^ (s0 + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hle
    exact_mod_cast hle
  have hsplit := Finset.sum_filter_add_sum_filter_not P1
    (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
  have hgoodle : (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
        ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s0 + 1) U := by
    rw [hN223eq]
    calc (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
            ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
            (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S (s0 + 1) y)
      _ = (S.card : ℝ)
            * ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s0 + 1)
                ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbadle : (∑ y ∈ P1.filter
        (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K (s0 + 1) * (U.card : ℝ) ^ (s0 + 1) := by
    calc (∑ y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
            ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ)),
            Sub44Propagation.tau44 τ₁ K (s0 + 1) := by
          apply Finset.sum_le_sum
          intro y hy
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
      _ = (((P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s0 + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))).card : ℝ)
            * Sub44Propagation.tau44 τ₁ K (s0 + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ (s0 + 1) * Sub44Propagation.tau44 τ₁ K (s0 + 1) := by
          apply mul_le_mul_of_nonneg_right _ hτnn
          refine le_trans (by exact_mod_cast Finset.card_filter_le P1 _) hP1card
      _ = Sub44Propagation.tau44 τ₁ K (s0 + 1) * (U.card : ℝ) ^ (s0 + 1) := by ring
  have hFge : (∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) (s0 + 1)
        (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
      ≤ ∑ s ∈ S, F223225 S (s0 + 1)
        (U ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) :=
    Finset.sum_le_sum (fun s _ => N223225_le_F223225 S _ _ _)
  rw [div_le_iff₀ hsposR]
  have hSumle : (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s0 + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s0 + 1) U
        + Sub44Propagation.tau44 τ₁ K (s0 + 1) * (U.card : ℝ) ^ (s0 + 1) := by
    linarith [hsplit, hgoodle, hbadle]
  rw [hSumEq] at hSumle
  linarith [hSumle, hFge]

/-- `Q₃ := Σ_t |E_t|²·pair(E_t)`. -/
noncomputable def Q3225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : ℝ :=
  ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
    * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)

/-- `Σ_{good_r}pair = Σ_{(a,b):a+b∈2S} N_r(T_{a,b})`. -/
theorem sum_pair_good_eq_N225 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
      = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          N223225 S τ r (Tfin225 S p.1 p.2) := by
  classical
  rw [sum_pair_good_eq225]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  unfold N223225
  congr 2
  ext y
  simp only [Finset.mem_filter, mem_Tfin225]
  constructor
  · rintro ⟨hygood, haE, hbE⟩
    have hyS : ∀ i, y i ∈ S :=
      (Sub31ZModConfig.mem_goodTuples_midpointGoodPred
        (goodPrefixes_subset_goodTuples S τ r hygood)).1
    rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at haE hbE
    exact ⟨hygood, fun j => ⟨hyS j, by rw [add_comm]; exact haE.2 j,
      by rw [add_comm]; exact hbE.2 j⟩⟩
  · rintro ⟨hygood, hyT⟩
    refine ⟨hygood, ?_, ?_⟩
    · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
      exact ⟨hp1, fun j => by rw [add_comm]; exact (hyT j).2.1⟩
    · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
      exact ⟨hp2, fun j => by rw [add_comm]; exact (hyT j).2.2⟩

/-- `Σ_{s}Σ_{(a,b)}Σ_{t∈E_a∩E_b∩E_s}|E_t| = Q₃`. -/
theorem sum_T3_eq_Q3225 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ u ∈ S, ∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ∑ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = Q3225 S := by
  classical
  have hTsub : ∀ a b : ZMod N, Tfin225 S a b ⊆ S := by
    intro a b x hx
    exact (mem_Tfin225 S a b x).mp hx |>.1
  have htriplesub : ∀ a b u : ZMod N,
      Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u) ⊆ S :=
    fun a b u => (Finset.inter_subset_left.trans Finset.inter_subset_left).trans
      (Sub38ExtensionEnergy.extSet38_subset S 1 _)
  have hext : ∀ a b u : ZMod N,
      (∑ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        = ∑ t ∈ S, (if t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
    intro a b u
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (htriplesub a b u)]
  calc (∑ u ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ∑ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u),
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ u ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ t ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S
        · rw [ite_eq_left hab, hext a b u]
          apply Finset.sum_congr rfl
          intro t _
          have htiff : (t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
                  ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
                  ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
              ↔ (t ∈ Tfin225 S a b
                  ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)) := by
            simp only [Tfin225, Finset.mem_inter, and_assoc]
          by_cases ht : t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
          · rw [ite_eq_left ht, ite_eq_left ⟨hab, htiff.mp ht⟩]
          · rw [ite_eq_right ht, ite_eq_right (fun h => ht (htiff.mpr h.2))]
        · rw [ite_eq_right hab]
          symm
          apply Finset.sum_eq_zero
          intro t _
          rw [ite_eq_right (fun h => hab h.1)]
    _ = ∑ u ∈ S, ∑ a ∈ S, ∑ t ∈ S, ∑ b ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ u ∈ S, ∑ t ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
    _ = ∑ t ∈ S, ∑ u ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ t ∈ S, ∑ u ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro t htS
        apply Finset.sum_congr rfl
        intro u huS
        apply Finset.sum_congr rfl
        intro a haS
        apply Finset.sum_congr rfl
        intro b hbS
        have hiff : (a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
                ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u))
            ↔ (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S) := by
          simp only [mem_Tfin225, mem_Efib223]
          constructor
          · rintro ⟨hab, ⟨-, hat, hbt⟩, ⟨-, hut⟩⟩
            exact ⟨⟨huS, by rw [add_comm]; exact hut⟩,
              ⟨haS, by rw [add_comm]; exact hat⟩,
              ⟨hbS, by rw [add_comm]; exact hbt⟩, hab⟩
          · rintro ⟨⟨-, htu⟩, ⟨-, hta⟩, ⟨-, htb⟩, hab⟩
            exact ⟨hab, ⟨htS, by rw [add_comm]; exact hta,
              by rw [add_comm]; exact htb⟩,
              ⟨htS, by rw [add_comm]; exact htu⟩⟩
        by_cases hcond : a + b ∈ Sub38ExtensionEnergy.twoS38 S ∧ t ∈ Tfin225 S a b
            ∧ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]
    _ = Q3225 S := by
        unfold Q3225
        apply Finset.sum_congr rfl
        intro t htS
        have hterm : ∀ u ∈ S, ∀ a ∈ S, ∀ b ∈ S,
            (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0)
            = (if u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                then (1 : ℝ) else 0)
              * (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                      ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                      ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                  then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
                  else 0) := by
          intro u _ a _ b _
          by_cases hu : u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
          · by_cases h3 : a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S
            · have hC2 : u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S :=
                ⟨hu, h3.1, h3.2.1, h3.2.2⟩
              simp [hC2, hu, h3]
            · have hC2 : ¬ (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S) :=
                fun h => h3 ⟨h.2.1, h.2.2.1, h.2.2.2⟩
              simp [hC2, hu, h3]
          · have hC2 : ¬ (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S) :=
              fun h => hu h.1
            simp [hC2, hu]
        have hcardu : (∑ u ∈ S,
              (if u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                then (1 : ℝ) else 0))
            = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
          have hfilter : S.filter (fun u => u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
              = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t) := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h =>
              ⟨Sub38ExtensionEnergy.extSet38_subset S 1 _ h, h⟩⟩
          have hcast : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
              = (((S.filter (fun u => u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))).card : ℕ) : ℝ) := by
            rw [hfilter]
          rw [hcast, Finset.card_filter]
          push_cast
          rfl
        have hcardpair : (∑ a ∈ S, ∑ b ∈ S,
              (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
                else 0))
            = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
          rw [pair_indicator_S225 S 1 (fun _ => t), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hcond : a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
              ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
            simp [hcond, mul_ite, mul_zero, mul_one]
        calc (∑ u ∈ S, ∑ a ∈ S, ∑ b ∈ S,
              (if (u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) else 0))
            = ∑ u ∈ S, (if u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  then (1 : ℝ) else 0)
                * (∑ a ∈ S, ∑ b ∈ S,
                    (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                          ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                          ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                      then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
                      else 0)) := by
              apply Finset.sum_congr rfl
              intro u huS
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a haS
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b hbS
              exact hterm u huS a haS b hbS
          _ = (∑ u ∈ S, (if u ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  then (1 : ℝ) else 0))
                * (∑ a ∈ S, ∑ b ∈ S,
                    (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                          ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                          ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                      then ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
                      else 0)) :=
              (Finset.sum_mul _ _ _).symm
          _ = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
                * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
              rw [hcardu, hcardpair]
              ring

/-- **Depth-1 bound**: `Σ_{good_r}pair ≥ midRep³/|S|⁴ − 2τ(r)·midRep·|S|^r`. -/
theorem sum_pair_good_ge_Q3225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) :
    Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 4
        - 2 * Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hs1R : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
  have hcne : ((S.card : ℝ)) ≠ 0 := hsposR.ne'
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hmidnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 S := by
    rw [← sum_card_Efib_eq_midRep223 hNodd S]
    exact Finset.sum_nonneg (fun t _ => Nat.cast_nonneg _)
  have hcardpairs : (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      = Sub44Propagation.midRepSum44 S := by
    have hc : (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
        = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
      rw [pairEnergy_zero_eq_card_pairs223]
    rw [hc]
    exact (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
      (y := (0 : Fin 0 → ZMod N))).symm
  have hstep3 : (Q3225 S - Sub44Propagation.tau44 τ₁ K r
        * (S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
        / (S.card : ℝ)
      ≤ ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          N223225 S (Sub44Propagation.tau44 τ₁ K) r
            (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) := by
    have hper : ∀ s ∈ S, ∀ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((∑ t ∈ (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
          - Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r)
          / (S.card : ℝ)
          ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r
              (Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) :=
      fun s _ p _ => Nr_ge_general225 hSpos hτ₁pos hKpos r hr _
    have hsumge := Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (hper s hs))
    simp only [← Finset.sum_div] at hsumge
    have hUeq : ∀ (p : ZMod N × ZMod N) (s : ZMod N),
        (Tfin225 S p.1 p.2
            ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S
          = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s) := by
      intro p s
      ext x
      constructor
      · intro hx
        obtain ⟨hxTimg, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxT, hximg⟩ := Finset.mem_inter.mp hxTimg
        obtain ⟨hxS2, hb1, hb2⟩ := (mem_Tfin225 S p.1 p.2 x).mp hxT
        obtain ⟨t, ht2S, htEq⟩ := Finset.mem_image.mp hximg
        have hsx : s + x ∈ Sub38ExtensionEnergy.twoS38 S := by
          have heq : s + x = t := by
            rw [← htEq]
            abel
          rw [heq]
          exact ht2S
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(mem_Efib223 S p.1 x).mpr ⟨hxS2, hb1⟩,
            (mem_Efib223 S p.2 x).mpr ⟨hxS2, hb2⟩⟩,
          (mem_Efib223 S s x).mpr ⟨hxS2, hsx⟩⟩
      · intro hx
        obtain ⟨hx12, hxs⟩ := Finset.mem_inter.mp hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx12
        obtain ⟨hxS, ha⟩ := (mem_Efib223 S p.1 x).mp hx1
        obtain ⟨-, hb⟩ := (mem_Efib223 S p.2 x).mp hx2
        obtain ⟨-, hsx⟩ := (mem_Efib223 S s x).mp hxs
        refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hxS⟩
        · exact (mem_Tfin225 S p.1 p.2 x).mpr ⟨hxS, ha, hb⟩
        · exact Finset.mem_image.mpr ⟨x + s, by rw [add_comm]; exact hsx, by simp⟩
    have hAeq : (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ∑ t ∈ (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        = Q3225 S := by
      calc (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ∑ t ∈ (Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
              ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
          = ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ∑ t ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)
                  ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)
                  ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s),
                ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro p _
            rw [hUeq p s]
        _ = Q3225 S := sum_T3_eq_Q3225 S
    have hBeq : (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r)
        = Sub44Propagation.tau44 τ₁ K r
          * ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
    have hnum : (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((∑ t ∈ (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
          - Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r))
        = Q3225 S - Sub44Propagation.tau44 τ₁ K r
            * ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
                (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                ((Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r := by
      calc (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((∑ t ∈ (Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
              ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
            - Sub44Propagation.tau44 τ₁ K r
              * ((Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r))
          = ∑ s ∈ S, ((∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ∑ t ∈ (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
                ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
            - (∑ p ∈ (S ×ˢ S).filter
                (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                Sub44Propagation.tau44 τ₁ K r
                  * ((Tfin225 S p.1 p.2
                    ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r)) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.sum_sub_distrib]
        _ = (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ∑ t ∈ (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ∩ S,
                ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
            - (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
                (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                Sub44Propagation.tau44 τ₁ K r
                  * ((Tfin225 S p.1 p.2
                    ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r) := by
            rw [Finset.sum_sub_distrib]
        _ = Q3225 S - Sub44Propagation.tau44 τ₁ K r
              * ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  ((Tfin225 S p.1 p.2
                    ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r := by
            rw [hAeq, hBeq]
    rw [hnum] at hsumge
    have huple : (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2
            ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r)
        ≤ (S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
      have hterm : ∀ s ∈ S, ∀ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2
            ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r
            ≤ (S.card : ℝ) ^ r := by
        intro s _ p _
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        have hsub : (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)) ⊆ S := by
          intro x hx
          exact (mem_Tfin225 S p.1 p.2 x).mp (Finset.mem_inter.mp hx).1 |>.1
        exact_mod_cast Finset.card_le_card hsub
      calc (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r)
          ≤ ∑ s ∈ S, ∑ _p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (S.card : ℝ) ^ r :=
            Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (hterm s hs))
        _ = (S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcardpairs]
            ring
    have hτle : Sub44Propagation.tau44 τ₁ K r
          * ∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)).card : ℝ) ^ r
        ≤ Sub44Propagation.tau44 τ₁ K r
          * ((S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left huple hτnn
    refine le_trans ?_ hsumge
    apply (div_le_div_iff_of_pos_right hsposR).mpr
    linarith [hτle]
  have hstep2 : (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        N223225 S (Sub44Propagation.tau44 τ₁ K) r
          (Tfin225 S p.1 p.2
            ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
      - Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r
      ≤ (S.card : ℝ)
        * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            N223225 S (Sub44Propagation.tau44 τ₁ K) r (Tfin225 S p.1 p.2) := by
    have hper : ∀ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) r
            (Tfin225 S p.1 p.2
              ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
          - Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ)
          ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r (Tfin225 S p.1 p.2) :=
      fun p _ => Nr_recursion225 hSpos hτ₁pos hKpos r hr _
    have hsumge := Finset.sum_le_sum hper
    simp only [← Finset.sum_div] at hsumge
    have hnum2 : (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) r
              (Tfin225 S p.1 p.2
                ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
            - Sub44Propagation.tau44 τ₁ K r
              * ((Tfin225 S p.1 p.2).card : ℝ) ^ r))
        = (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              N223225 S (Sub44Propagation.tau44 τ₁ K) r
                (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
          - Sub44Propagation.tau44 τ₁ K r
            * ∑ p ∈ (S ×ˢ S).filter
                (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                ((Tfin225 S p.1 p.2).card : ℝ) ^ r := by
      calc (∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) r
                (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
              - Sub44Propagation.tau44 τ₁ K r
                * ((Tfin225 S p.1 p.2).card : ℝ) ^ r))
          = (∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ∑ s ∈ S, N223225 S (Sub44Propagation.tau44 τ₁ K) r
                (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
            - Sub44Propagation.tau44 τ₁ K r
              * ∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  ((Tfin225 S p.1 p.2).card : ℝ) ^ r := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (∑ s ∈ S, ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              N223225 S (Sub44Propagation.tau44 τ₁ K) r
                (Tfin225 S p.1 p.2
                  ∩ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - s)))
            - Sub44Propagation.tau44 τ₁ K r
              * ∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  ((Tfin225 S p.1 p.2).card : ℝ) ^ r := by
            rw [Finset.sum_comm]
    rw [hnum2] at hsumge
    have hTle2 : (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
        ≤ Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
      calc (∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
          ≤ ∑ _p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (S.card : ℝ) ^ r := by
            apply Finset.sum_le_sum
            intro p _
            apply pow_le_pow_left₀ (Nat.cast_nonneg _)
            have hsub : Tfin225 S p.1 p.2 ⊆ S := by
              intro x hx
              exact (mem_Tfin225 S p.1 p.2 x).mp hx |>.1
            exact_mod_cast Finset.card_le_card hsub
        _ = Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardpairs, mul_comm]
    have hτle2 : Sub44Propagation.tau44 τ₁ K r
          * ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r
        ≤ Sub44Propagation.tau44 τ₁ K r
          * (Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hTle2 hτnn
    have hle1 := (div_le_iff₀ hsposR).mp hsumge
    linarith [hle1, hτle2]
  have hQ3ge : Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 2
      ≤ Q3225 S := by
    have hpow := Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 S
      (fun t => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      (fun t _ => Nat.cast_nonneg _) 2
    rw [sum_card_Efib_eq_midRep223 hNodd S] at hpow
    have hQ3sum : (∑ t ∈ S,
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 3)
        ≤ Q3225 S := by
      unfold Q3225
      apply Finset.sum_le_sum
      intro t _
      calc ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 3
          = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
              * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by ring
        _ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
              * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S 1 _)
              (pow_nonneg (Nat.cast_nonneg _) 2)
    rw [div_le_iff₀ (pow_pos hsposR 2)]
    calc Sub44Propagation.midRepSum44 S ^ 3
        ≤ (S.card : ℝ) ^ 2
            * ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 3 := hpow
      _ ≤ (S.card : ℝ) ^ 2 * Q3225 S :=
          mul_le_mul_of_nonneg_left hQ3sum (pow_nonneg hsposR.le 2)
      _ = Q3225 S * (S.card : ℝ) ^ 2 := by ring
  have hQ3div : Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 4
      ≤ Q3225 S / (S.card : ℝ) ^ 2 := by
    have heq4 : Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 4
        = (Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 2) / (S.card : ℝ) ^ 2 := by
      rw [div_div]
      congr 1
      ring
    rw [heq4]
    exact (div_le_div_iff_of_pos_right (pow_pos hsposR 2)).mpr hQ3ge
  have hBnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r
      * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r :=
    mul_nonneg (mul_nonneg hτnn hmidnn) (pow_nonneg hsposR.le r)
  have hBdiv : (Sub44Propagation.tau44 τ₁ K r
      * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r :=
    div_le_self hBnn hs1R
  have heq : ((Q3225 S - Sub44Propagation.tau44 τ₁ K r
          * (S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
        / (S.card : ℝ)
      - Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)
      = Q3225 S / (S.card : ℝ) ^ 2
        - 2 * ((Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)) := by
    field_simp
    ring
  have key : Q3225 S / (S.card : ℝ) ^ 2
        - 2 * ((Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ))
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          N223225 S (Sub44Propagation.tau44 τ₁ K) r (Tfin225 S p.1 p.2) := by
    have stepB : ((Q3225 S - Sub44Propagation.tau44 τ₁ K r
            * (S.card : ℝ) * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
          / (S.card : ℝ)
        - Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)
        ≤ ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            N223225 S (Sub44Propagation.tau44 τ₁ K) r (Tfin225 S p.1 p.2) := by
      rw [div_le_iff₀ hsposR]
      linarith [hstep3, hstep2]
    rw [heq] at stepB
    exact stepB
  rw [sum_pair_good_eq_N225 S (Sub44Propagation.tau44 τ₁ K) r]
  linarith [key, hQ3div, hBdiv]

/-- Conditional level-`r` bound from the `Q₃` inequality. -/
theorem avgPairEighth_level_of_Q3_ge225 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hQ3 : 2 * Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r
        + (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ)
        ≤ Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 4) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hred := sum_pair_good_ge_Q3225 hNodd hSpos hτ₁pos hKpos r hr
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hstep : (Sub44Propagation.midRepSum44 S ^ 3 / (S.card : ℝ) ^ 4
        - 2 * Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hred) hW
  refine le_trans ?_ hstep
  rw [le_div_iff₀ hsposR]
  linarith [hQ3]

end Erdos787Analytic.Sub226CosetClique

#print axioms Erdos787Analytic.Sub226CosetClique.Engel223
#print axioms Erdos787Analytic.Sub226CosetClique.powermean223
#print axioms Erdos787Analytic.Sub226CosetClique.sum_sq_div_le223
#print axioms Erdos787Analytic.Sub226CosetClique.triple_ge_abstract225
#print axioms Erdos787Analytic.Sub226CosetClique.triple_ge_of_Engel225_abstract
#print axioms Erdos787Analytic.Sub226CosetClique.card_ann_mul_card_mainSet225
#print axioms Erdos787Analytic.Sub226CosetClique.card_cosetsAll225
#print axioms Erdos787Analytic.Sub226CosetClique.tripleCount218_eq_sum_coset225
#print axioms Erdos787Analytic.Sub226CosetClique.triple_ge_coset225
#print axioms Erdos787Analytic.Sub226CosetClique.triple_ge_of_Engel225
#print axioms Erdos787Analytic.Sub226CosetClique.produced_Q1_ge_of_Engel225
#print axioms Erdos787Analytic.Sub226CosetClique.Nr_ge_general225
#print axioms Erdos787Analytic.Sub226CosetClique.Nr_recursion225
#print axioms Erdos787Analytic.Sub226CosetClique.sum_T3_eq_Q3225
#print axioms Erdos787Analytic.Sub226CosetClique.sum_pair_good_ge_Q3225
#print axioms Erdos787Analytic.Sub226CosetClique.avgPairEighth_level_of_Q3_ge225
