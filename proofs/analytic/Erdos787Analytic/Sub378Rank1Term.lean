import Erdos787Analytic.Sub359Rank1Iter
import Erdos787Analytic.Sub351Rank1Form
import Erdos787Analytic.Sub340Rank1High
import Erdos787Analytic.Sub331Prop810V3

/-!
# Sub282: rank-1 iteration lemma with terminal predicate (KM form)

Scratch only: `C:\Temp\opencode\sub282_rank1term.lean` (+ report
`C:\Temp\opencode\sub282_rank1term.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub282_rank1term.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub378Rank1Term`.

## Verbatim KM target (Sub302KmAssembly.lean:83-88, 1652, 1368-1384)

```lean
def KMInput230le265 (C : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    T.card ≤ M →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt T
```
with (Sub302:1652, initial config §7/§10)
`d0 = Real.logb 2 (((M:ℝ)+1)/(T.card:ℝ))`, `d0 ≤ ℓ/log 2` for
`ℓ = Real.log (2M/|T|)` (Sub302 `final_arith265` `hd0le`), initial
rank-1 config `⟨1, fun _ => M+1, initA0265 T⟩`, `|A₀| = |T|`,
`μ₀ = |T|/(M+1) = 2^{-d0}`, `midCount261 A₀ = midRepInt T`
(`initA0265_midCount`). Note the exact RHS has **no** `μ` factor and
uses `exp (-(C·ℓ¹²))` with natural-log `ℓ = log(2M/|T|) ≥ log 2`.
Consumption in Sub375 (`final_arith277`:3877-3893,
`kmInput230le278`:4524) is through the terminal many bound
`(1/18)·r_n^{-Cprog·r_n}·μ_n·|A_n|² ≤ midn` plus `μ_n ≥ 2^{-(d0+2)}`,
size/rank accounting, `D+5 ≤ 2·D^12`.

## What is proved here

* `seqCfg282`-style iteration (§2): a state sequence
  `Rank1State282` (rank-1 config + its own shifted density parameter
  `d`), successor at each step from Sub359 `exists_succFacts277`
  (prime `p ∈ (2N,4N]`, `N' ≤ 4N`, `|A'| = |A|`,
  `μ/4 ≤ μ' ≤ μ/2`, `StepProps275`, `midCount` monotone), with
  `d_j = d0 + 2j` and `Rank1Chain277 j` to the `j`-th config.
  Modulo record signs `0 ≤ C10, Cd2, Cr` only (the Sub351 weak
  successor `exists_step275_of_config275` / Sub359 strengthened form;
  no Roth input needed for the *weak* steps).
* Diagonal termination transfer (§3, `iter_terminal_diag282`):
  Sub359 `rank1_iter277` gives a chain of length
  `j ≤ logb₂(max (μ₀|A₀|/2) 1) + 1` to an endpoint with
  `ManyProps275` (κ = 1/18 at the endpoint config), card preserved,
  `midCount A_j ≤ midCount A₀`. Hence at the *initial* config:
  (i) diagonal triples give `|A₀| ≤ midCount A₀` (via the endpoint:
  `|A₀| = |A_j| ≤ midCount A_j ≤ midCount A₀`;
  `card_le_midCount271`, Sub331), and
  (ii) `κ_eff`-form `midCount A₀ ≥ (1/18)·(μ₀/4^j)·|A₀|²`.
* Terminal KM predicate (§1, `ManyPropsKM282`):
  `2^{-(C·(ℓ+2)^12)}·μ·|A|² ≤ midCount A` at the initial config.
  Diagonal conversion holds **under the explicit absorption bound**
  `Absorb282 C ℓ Ns A : μ·|A| ≤ 2^{C·(ℓ+2)^12}`
  (`manyKM282_of_absorb282`, equivalently
  `2^{-C(ℓ+2)^12} ≤ 1/(μ|A|)`, `inv_le_of_absorb282`).
  This bound is *false* unconditionally at bounded `ℓ` with large
  `|A|` (`absorb282_false_dense`, §5: `μ = 3/5`, `|A| = 3k`,
  `M = 5k-1`, `ℓ ≤ log 4`, `μ|A| = 9k/5 → ∞`); the earlier hoped-for
  `μ₀|A₀| ≤ 2^{ℓ+d0}` is false e.g. at `|T| = M` large
  (`μ₀|A₀| ≈ M`, `ℓ + d0 ≈ 1`). There the strong route is required.
* Main theorem (§4, `rank1_iter_terminal282`): case split on
  `Absorb282`. Absorb case: weak iteration above + diagonal ⇒
  `ManyPropsKM282` at the initial config. Non-absorb (large) case:
  the named hypothesis `Large282` (stated exactly; no sibling
  `sub282_dominput.lean` exists in `C:\Temp\opencode\` at time of
  writing) gives `ManyPropsKM282 ∨ ∃ c', StepProps270`.
  `Large282` is discharged in `large282_of_strong282` from the exact
  Sub351 strong-route inputs copied verbatim: `RothInput271`
  (Sub329), `W270Span271` ∀-groups (Sub329), `Rank1RealizePack273`
  (Sub340), via Sub359 `rank1_branch_strong277` (endpoint
  `ManyProps275` at the initial config ⇒ `ManyPropsKM282` since
  `2^{-C(ℓ+2)^12} ≤ 1/18` for `C ≥ 1`, `ℓ ≥ 0`).
* Exact-form conversion (§5): `ManyProps275` at the initial rank-1
  config implies the verbatim `KMInput230le265` RHS shape
  `|T|²·exp(-(CKM282·(log (2M/|T|))^12)) ≤ midRepInt T` with explicit
  `CKM282` (using `log((M+1)/|T|) ≤ log(2M/|T|)` and
  `ℓ ≥ log 2`), i.e. the μ-form terminal feeds the exact form at
  `j = 0`; in the greedy chain this conversion is Sub375
  `final_arith277`'s accounting, not reproved here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub342Capstone2
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub331Prop810V3

namespace Erdos787Analytic.Sub378Rank1Term

/-! ## §0. Diagonal triples and the KM terminal predicate -/

/-- Diagonal triples `a = b = z`: `|A| ≤ midCount261 A`
(Sub331 `card_le_midCount271`), cast to `ℝ`. -/
theorem card_le_midCount282 {r : ℕ} (A : Finset (Fin r → ℤ)) :
    (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
  exact_mod_cast Erdos787Analytic.Sub331Prop810V3.card_le_midCount271 A

/-- **Terminal KM predicate at a rank-1 config** (the
`2^{-C·(ℓ+2)^12}·μ·|A|²` form): `midCount261 A ≥ 2^{-C·(ℓ+2)^12}·μ·|A|²`
with `μ = mu277 Ns A` (Sub359 `mu277 = density261 A (box261 Ns)`). -/
def ManyPropsKM282 (C ℓ : ℝ) (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) :
    Prop :=
  (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * mu277 Ns A * (A.card : ℝ) ^ 2
    ≤ ((midCount261 A : ℕ) : ℝ)

/-- **Absorption bound**: `μ·|A| ≤ 2^{C·(ℓ+2)^12}`. This is the
explicit input under which the diagonal terminal bound converts to
`ManyPropsKM282` (§1); it is false unconditionally (§5). -/
def Absorb282 (C ℓ : ℝ) (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : Prop :=
  mu277 Ns A * (A.card : ℝ) ≤ (2 : ℝ) ^ (C * (ℓ + 2) ^ 12)

/-- Absorption in reciprocal form: `2^{-C(ℓ+2)^12} ≤ 1/(μ·|A|)`. -/
theorem inv_le_of_absorb282 {C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hμa : 0 < mu277 Ns A * (A.card : ℝ)) (hAbs : Absorb282 C ℓ Ns A) :
    (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ (mu277 Ns A * (A.card : ℝ))⁻¹ := by
  unfold Absorb282 at hAbs
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [one_div] using one_div_le_one_div_of_le hμa hAbs

/-! ## §1. Diagonal conversion and κ = 1/18 conversion -/

/-- **Diagonal ⇒ KM terminal under absorption.** If
`μ·|A| ≤ 2^{C·(ℓ+2)^12}` then
`2^{-C(ℓ+2)^12}·μ·|A|² ≤ |A| ≤ midCount261 A`
(diagonal triples). Pure arithmetic given the two hypotheses. -/
theorem manyKM282_of_absorb282 {C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hAbs : Absorb282 C ℓ Ns A)
    (hcardle : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ)) :
    ManyPropsKM282 C ℓ Ns A := by
  unfold Absorb282 at hAbs
  have ha : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (C * (ℓ + 2) ^ 12) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hInvLe : mu277 Ns A * (A.card : ℝ)
        * ((2 : ℝ) ^ (C * (ℓ + 2) ^ 12))⁻¹ ≤ 1 := by
    calc mu277 Ns A * (A.card : ℝ) * ((2 : ℝ) ^ (C * (ℓ + 2) ^ 12))⁻¹
        ≤ (2 : ℝ) ^ (C * (ℓ + 2) ^ 12) * ((2 : ℝ) ^ (C * (ℓ + 2) ^ 12))⁻¹ :=
          mul_le_mul_of_nonneg_right hAbs (inv_nonneg.mpr h2pos.le)
      _ = 1 := mul_inv_cancel₀ h2pos.ne'
  have hkey : (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * mu277 Ns A
        * (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    calc (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * mu277 Ns A * (A.card : ℝ) ^ 2
        = (mu277 Ns A * (A.card : ℝ)
            * ((2 : ℝ) ^ (C * (ℓ + 2) ^ 12))⁻¹) * (A.card : ℝ) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          ring
      _ ≤ 1 * (A.card : ℝ) := mul_le_mul_of_nonneg_right hInvLe ha
      _ = (A.card : ℝ) := one_mul _
  unfold ManyPropsKM282
  exact le_trans hkey hcardle

/-- `2^{-C·(ℓ+2)^12} ≤ 1/18` for `C ≥ 1`, `ℓ ≥ 0`
(since `C·(ℓ+2)^12 ≥ 4096 ≥ 5` and `2^{-5} ≤ 1/18`,
Sub340 `two_rpow_neg_five_le273`). -/
theorem two_rpow_neg_le_18_282 {C ℓ : ℝ} (hC : 1 ≤ C) (hℓ : 0 ≤ ℓ) :
    (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ 1 / 18 := by
  have hpow : (4096 : ℝ) ≤ (ℓ + 2) ^ 12 := by
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (ℓ + 2) ^ 12 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 12
  have hge : (ℓ + 2) ^ 12 ≤ C * (ℓ + 2) ^ 12 := by
    calc (ℓ + 2) ^ 12 = 1 * (ℓ + 2) ^ 12 := by ring
      _ ≤ C * (ℓ + 2) ^ 12 :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) 12)
  have h5 : (5 : ℝ) ≤ C * (ℓ + 2) ^ 12 := by linarith
  calc (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ (2 : ℝ) ^ (-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 1 / 18 :=
        Erdos787Analytic.Sub340Rank1High.two_rpow_neg_five_le273

/-- **`ManyProps275` (κ = 1/18) at a rank-1 config ⇒ `ManyPropsKM282`**
whenever `2^{-C·(ℓ+2)^12} ≤ 1/18`. -/
theorem manyKM282_of_many275282 {Cprog C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hfactor : (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ 1 / 18)
    (hmany : ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩) :
    ManyPropsKM282 C ℓ Ns A := by
  have hweak : (1 / 18 : ℝ) * mu277 Ns A * (A.card : ℝ) ^ 2
      ≤ ((midCount261 A : ℕ) : ℝ) :=
    manyProps275_rank1_iff275.mp hmany
  have hnn : (0 : ℝ) ≤ mu277 Ns A * (A.card : ℝ) ^ 2 :=
    mul_nonneg (show (0 : ℝ) ≤ density261 A (box261 Ns) from
      density261_nonneg A _) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hfactor hnn
  unfold ManyPropsKM282
  calc (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * mu277 Ns A * (A.card : ℝ) ^ 2
      = (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * (mu277 Ns A * (A.card : ℝ) ^ 2) := by
        ring
    _ ≤ (1 / 18 : ℝ) * (mu277 Ns A * (A.card : ℝ) ^ 2) := hmul
    _ = (1 / 18 : ℝ) * mu277 Ns A * (A.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := hweak

/-- Corollary: `ManyProps275` at rank 1 ⇒ `ManyPropsKM282`
for `C ≥ 1`, `ℓ ≥ 0`. -/
theorem manyKM282_of_many275_of_le282 {Cprog C ℓ : ℝ}
    (hC : 1 ≤ C) (hℓ : 0 ≤ ℓ) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hmany : ManyProps275 (Cprog := Cprog) ⟨1, Ns, A⟩) :
    ManyPropsKM282 C ℓ Ns A :=
  manyKM282_of_many275282 (two_rpow_neg_le_18_282 hC hℓ) hmany

/-! ## §2. `seqCfg282`-style iteration: state sequence -/

/-- Rank-1 iteration state: config `(Ns, A)` together with its own
shifted density parameter `d` and the bound `2^{-d} ≤ μ`. The
successor shifts `d ↦ d + 2` (Sub359 `chain_density_ge277`). -/
structure Rank1State282 where
  Ns : Fin 1 → ℕ
  A : Finset (Fin 1 → ℤ)
  d : ℝ
  hsub : A ⊆ box261 Ns
  hd0 : 0 ≤ d
  hdens : (2 : ℝ) ^ (-d) ≤ density261 A (box261 Ns)

/-- Iterate a total successor function (the `seqCfg`-style sequence). -/
def seqOfSucc282 {α : Type} (s0 : α) (f : α → α) : ℕ → α
  | 0 => s0
  | (n + 1) => f (seqOfSucc282 s0 f n)

theorem seqOfSucc282_zero282 {α : Type} (s0 : α) (f : α → α) :
    seqOfSucc282 s0 f 0 = s0 := rfl

theorem seqOfSucc282_succ282 {α : Type} (s0 : α) (f : α → α) (n : ℕ) :
    seqOfSucc282 s0 f (n + 1) = f (seqOfSucc282 s0 f n) := rfl

/-- **One state successor** (Sub359 `exists_succFacts277`): prime
`p ∈ (2N, 4N]`, `N' ≤ 4N`, `|A'| = |A|`, `μ/4 ≤ μ' ≤ μ/2`,
`StepProps275` at `d`, `midCount` monotone, new density bound at
`d + 2`. Modulo record signs `0 ≤ C10, Cd2, Cr` only. -/
theorem exists_state_succ282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    (s : Rank1State282) :
    ∃ s' : Rank1State282,
      WeakSucc277 s.Ns s.A s'.Ns s'.A ∧ s'.d = s.d + 2 ∧
      StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) s.d ⟨1, s.Ns, s.A⟩ ⟨1, s'.Ns, s'.A⟩ := by
  obtain ⟨p, Ns', A', _hpprime, hpgt, hple, hp', hsub', hcard, hmid,
    hstep, hlo, _hle, _hlt⟩ :=
    exists_succFacts277 (K63 := K63) (Csize := Csize) hC10 hCd2 hCr
      s.hd0 s.hsub s.hdens
  have hdens' : (2 : ℝ) ^ (-(s.d + 2)) ≤ density261 A' (box261 Ns') := by
    calc (2 : ℝ) ^ (-(s.d + 2)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-s.d) :=
          two_rpow_neg_add_two275 s.d
      _ ≤ (1 / 4 : ℝ) * density261 s.A (box261 s.Ns) :=
          mul_le_mul_of_nonneg_left s.hdens (by norm_num)
      _ ≤ density261 A' (box261 Ns') := hlo
  refine ⟨⟨Ns', A', s.d + 2, hsub', by linarith [s.hd0], hdens'⟩,
    ⟨s.hsub, hsub', hcard,
      by show 2 * s.Ns 0 < Ns' 0; rw [hp']; exact hpgt,
      by show Ns' 0 ≤ 4 * s.Ns 0; rw [hp']; exact hple, hmid⟩, rfl, hstep⟩

/-- **`exists_seq282` (`seqCfg275`-style iteration).** There is a
state sequence `seq` with `seq 0` the initial state at `d0`, each
step a `WeakSucc277` successor (hence `2N_j < N_{j+1} ≤ 4N_j`,
`|A_{j+1}| = |A_j|`, `midCount` monotone) with a `StepProps275`
successor fact at `d_j`, `d_j = d0 + 2j`, and a Sub359 chain
`Rank1Chain277 j` from the initial config to `seq j`. Modulo record
signs only. -/
theorem exists_seq282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, WeakSucc277 (seq j).Ns (seq j).A (seq (j + 1)).Ns (seq (j + 1)).A ∧
        (seq j).d = d0 + 2 * (j : ℝ) ∧
        StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
          (Cd2 := Cd2) (Cr := Cr) (seq j).d
          ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns, (seq (j + 1)).A⟩ ∧
        Rank1Chain277 j Ns A (seq j).Ns (seq j).A := by
  have hex : ∀ s : Rank1State282, ∃ s' : Rank1State282,
      WeakSucc277 s.Ns s.A s'.Ns s'.A ∧ s'.d = s.d + 2 ∧
      StepProps275 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) s.d ⟨1, s.Ns, s.A⟩ ⟨1, s'.Ns, s'.A⟩ :=
    fun s => exists_state_succ282 (K63 := K63) (Csize := Csize)
      hC10 hCd2 hCr s
  choose f hf using hex
  refine ⟨seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f, rfl, ?_⟩
  intro j
  induction j with
  | zero =>
    have hf0 := hf ⟨Ns, A, d0, hsub, hd0, hdens⟩
    refine ⟨hf0.1, ?_, hf0.2.2, ?_⟩
    · show d0 = d0 + 2 * ((0 : ℕ) : ℝ)
      simp
    · exact chain277_zero.mpr ⟨rfl, rfl, hsub⟩
  | succ j ih =>
    obtain ⟨hweakj, hdj, _hstepj, hchainj⟩ := ih
    have hfj := hf (seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f (j + 1))
    rw [← seqOfSucc282_succ282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f (j + 1)] at hfj
    have hd1 : (seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f (j + 1)).d
        = d0 + 2 * (j : ℝ) + 2 := by
      rw [seqOfSucc282_succ282]
      have h2 : (f (seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f j)).d
          = (seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f j).d + 2 :=
        (hf _).2.1
      rw [h2, hdj]
    refine ⟨hfj.1, ?_, hfj.2.2, ?_⟩
    · rw [hd1]
      push_cast
      ring
    · exact chain277_succ.mpr
        ⟨(seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f j).Ns,
          (seqOfSucc282 ⟨Ns, A, d0, hsub, hd0, hdens⟩ f j).A,
          hchainj, hweakj⟩

/-- Successor facts along `seq282` steps: `N' ∈ (2N, 4N]`,
`|A'| = |A|`, `μ/4 ≤ μ' ≤ μ/2` (Sub359 `weakSucc_mu_bounds277`). -/
theorem seq282_succFacts {Ns Ns' : Fin 1 → ℕ} {A A' : Finset (Fin 1 → ℤ)}
    (h : WeakSucc277 Ns A Ns' A') (hN : 0 < Ns 0) :
    2 * Ns 0 < Ns' 0 ∧ Ns' 0 ≤ 4 * Ns 0 ∧ A'.card = A.card ∧
      (1 / 4 : ℝ) * mu277 Ns A ≤ mu277 Ns' A' ∧
      mu277 Ns' A' ≤ (1 / 2 : ℝ) * mu277 Ns A := by
  have hμ := weakSucc_mu_bounds277 h hN
  obtain ⟨_hsub, _hsub', hcard, hgt, hle, _hmid⟩ := h
  exact ⟨hgt, hle, hcard, hμ.1, hμ.2.1⟩

/-! ## §3. Diagonal termination transfer (Sub359 iteration) -/

/-- **Iteration + diagonal termination at the initial config.**
Sub359 `rank1_iter277`: chain of length
`j ≤ logb₂(max (μ₀|A₀|/2) 1) + 1` to `(Nsj, Aj)` with
`ManyProps275` (κ = 1/18) at the endpoint, `|A_j| = |A₀|`,
`μ₀/4^j ≤ μ_j`, `midCount A_j ≤ midCount A₀`. Transfer: diagonal
`|A₀| = |A_j| ≤ midCount A_j ≤ midCount A₀`, and κ_eff form
`midCount A₀ ≥ (1/18)(μ₀/4^j)|A₀|²`. Modulo record signs only. -/
theorem iter_terminal_diag282 {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧ Aj.card = A.card ∧
      midCount261 Aj ≤ midCount261 A ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
      (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Aj.card : ℝ) ≤ ((midCount261 Aj : ℕ) : ℝ) ∧
      (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2
        ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 := by
  obtain ⟨j, Nsj, Aj, hchain, _hsubj, hcard, hmu_ge, _hmu_le, _hNle,
    _hdensj, hmidle, hmany, hjbound⟩ :=
    rank1_iter277 (Cprog := Cprog) (Csize := Csize) hC10 hCd2 hCr hd0
      hsub (show (2 : ℝ) ^ (-d0) ≤ mu277 Ns A from hdens)
  have hdiagAj : (Aj.card : ℝ) ≤ ((midCount261 Aj : ℕ) : ℝ) :=
    card_le_midCount282 Aj
  have hmidR : ((midCount261 Aj : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
    exact_mod_cast hmidle
  have hdiagA : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
    calc (A.card : ℝ) = (Aj.card : ℝ) := by rw [hcard]
      _ ≤ ((midCount261 Aj : ℕ) : ℝ) := hdiagAj
      _ ≤ ((midCount261 A : ℕ) : ℝ) := hmidR
  have hmanyWeak : (1 / 18 : ℝ) * mu277 Nsj Aj * (Aj.card : ℝ) ^ 2
      ≤ ((midCount261 Aj : ℕ) : ℝ) :=
    manyProps275_rank1_iff275.mp hmany
  have hkappa : (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2
      ≤ ((midCount261 A : ℕ) : ℝ) := by
    calc (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2
        = (1 / 18 : ℝ) * ((mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2) := by
          ring
      _ ≤ (1 / 18 : ℝ) * (mu277 Nsj Aj * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmu_ge (sq_nonneg _)) (by norm_num)
      _ = (1 / 18 : ℝ) * mu277 Nsj Aj * (Aj.card : ℝ) ^ 2 := by
          rw [hcard]
          ring
      _ ≤ ((midCount261 Aj : ℕ) : ℝ) := hmanyWeak
      _ ≤ ((midCount261 A : ℕ) : ℝ) := hmidR
  exact ⟨j, Nsj, Aj, hchain, hcard, hmidle, hmany, hmu_ge, hdiagA,
    hdiagAj, hkappa, hjbound⟩

/-! ## §4. Large-regime hypothesis and the main theorem -/

/-- **Large-regime strong branch `Large282`** (named hypothesis; no
sibling `sub282_dominput.lean` was present in `C:\Temp\opencode\`):
whenever the absorption bound fails at a rank-1 config, either the
KM terminal bound holds there or there is a genuine
`StepProps270` successor (Sub342 form). Discharged from the strong
inputs in `large282_of_strong282` below. -/
def Large282 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ} (C ℓ : ℝ) : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ¬ Absorb282 C ℓ Ns A →
    ManyPropsKM282 C ℓ Ns A ∨
    ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'

/-- **`rank1_iter_terminal282` (main theorem).** For a rank-1 config
with `2^{-d0} ≤ μ`: either the weak iteration reaches a
`ManyProps275` endpoint with card preserved and diagonal bound, and
`ManyPropsKM282` holds at the initial config (absorption case), or
there is a strong `StepProps270` successor (large case, modulo
`Large282`). Modulo record signs and `Large282`. -/
theorem rank1_iter_terminal282 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {C ℓ : ℝ}
    (hLarge : Large282 (K63 := K63) (Cprog := Cprog) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr) C ℓ)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    (∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      Aj.card = A.card ∧
      (Aj.card : ℝ) ≤ ((midCount261 Aj : ℕ) : ℝ) ∧
      ManyPropsKM282 C ℓ Ns A) ∨
    (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') := by
  obtain ⟨j, Nsj, Aj, hchain, hcard, _hmidle, hmany, _hmu_ge, hdiagA,
    hdiagAj, _hkappa, _hjbound⟩ :=
    iter_terminal_diag282 (Cprog := Cprog) (Csize := Csize)
      hC10 hCd2 hCr hd0 hsub hdens
  by_cases hAbs : Absorb282 C ℓ Ns A
  · exact Or.inl ⟨j, Nsj, Aj, hchain, hmany, hcard, hdiagAj,
      manyKM282_of_absorb282 hAbs hdiagA⟩
  · rcases hLarge hd0 hsub hdens hAbs with hkm | hstep
    · exact Or.inl ⟨j, Nsj, Aj, hchain, hmany, hcard, hdiagAj, hkm⟩
    · exact Or.inr hstep

/-- Simple form: `ManyPropsKM282` at the initial config or a strong
`StepProps270` successor, modulo `Large282` and record signs. -/
theorem rank1_iter_terminal282_simple {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {C ℓ : ℝ}
    (hLarge : Large282 (K63 := K63) (Cprog := Cprog) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr) C ℓ)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C ℓ Ns A ∨
    ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  rcases rank1_iter_terminal282 (Cprog := Cprog) hC10 hCd2 hCr hLarge hd0
    hsub hdens with h | h
  · obtain ⟨_j, _Nsj, _Aj, _hc, _hm, _hcard, _hdiag, hkm⟩ := h
    exact Or.inl hkm
  · exact Or.inr h

/-- **`Large282` from the strong inputs (exact Sub351/Sub359 forms).**
Hypotheses, verbatim types:
* `hroth`: Sub329 `RothInput271` (regime `μ ≤ 1/2`);
* `hW270`: Sub329 `W270Span271` for every finite abelian group
  (normalised (iii-W270), `c₀ = 1/64`);
* `hRealize`: Sub340 `Rank1RealizePack273` (regime `μ > 1/2`,
  case (b) realisation/packaging).
Via Sub359 `rank1_branch_strong277`: `ManyProps275` at the initial
config (⇒ `ManyPropsKM282` for `C ≥ 1`, `ℓ ≥ 0`) or a genuine
`StepProps270` successor. -/
theorem large282_of_strong282 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr : ℝ}
    {C ℓ : ℝ} (hC : 1 ≤ C) (hℓ : 0 ≤ ℓ)
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)) :
    Large282 (K63 := K63) (Cprog := Cprog) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr) C ℓ := by
  intro d0 hd0 Ns A hsub hdens _hAbs
  rcases rank1_branch_strong277 (Cprog := Cprog) hroth hW270 hRealize hd0
    hsub hdens with hm | hstep
  · exact Or.inl (manyKM282_of_many275_of_le282 (Cprog := Cprog) hC hℓ hm)
  · exact Or.inr hstep

/-- **`rank1_iter_terminal282_of_strong282`.** The main theorem
modulo exactly record signs `0 ≤ C10, Cd2, Cr` and the strong inputs
`RothInput271 + W270Span271 + Rank1RealizePack273` (the
`hRank1Form275_of_strong275` input list of Sub351), for `C ≥ 1`,
`ℓ ≥ 0`. -/
theorem rank1_iter_terminal282_of_strong282 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr : ℝ}
    (hC10 : 0 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {C ℓ : ℝ} (hC : 1 ≤ C) (hℓ : 0 ≤ ℓ)
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271 (K63 := K63)
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    (hW270 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G))
    (hRealize : Erdos787Analytic.Sub340Rank1High.Rank1RealizePack273
      (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    (∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      Aj.card = A.card ∧
      (Aj.card : ℝ) ≤ ((midCount261 Aj : ℕ) : ℝ) ∧
      ManyPropsKM282 C ℓ Ns A) ∨
    (∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') :=
  rank1_iter_terminal282 (Cprog := Cprog) hC10 hCd2 hCr
    (large282_of_strong282 (Cprog := Cprog) hC hℓ hroth hW270 hRealize)
    hd0 hsub hdens

/-! ## §5. Exact KM form conversion and failure of unconditional absorption -/

/-- Explicit constant converting the `κ = 1/18` μ-form at the initial
config to the verbatim `KMInput230le265` RHS
`exp (-(CKM282·(log (2M/|T|))^12))`: `log 18 + log((M+1)/|T|)`
dominated by `CKM282·ℓ^12` for `ℓ ≥ log 2`. -/
noncomputable def CKM282 : ℝ :=
  Real.log 18 / (Real.log 2) ^ 12 + 1 / (Real.log 2) ^ 11

/-- `exp (-(CKM282·ℓ^12)) ≤ μ/18` for `ℓ = log (2M/cardT)`,
`μ = cardT/(M+1)`, `1 ≤ M`, `0 < cardT ≤ M`. -/
theorem exp_neg_CKM282_le {M cardT : ℕ}
    (hM : 1 ≤ M) (hpos : 0 < cardT) (hle : cardT ≤ M) :
    Real.exp (-(CKM282 * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
      ≤ ((cardT : ℝ) / ((M : ℝ) + 1)) / 18 := by
  have hcardR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hpos
  have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2pos : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  have hℓpos : (0 : ℝ) < ℓ := lt_of_lt_of_le hlog2pos hℓge
  have hratle : Real.log (((M : ℝ) + 1) / (cardT : ℝ)) ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (div_pos (by linarith) hcardR)
    rw [div_le_div_iff_of_pos_right hcardR]
    push_cast
    linarith
  have hpow12 : (Real.log 2) ^ 12 ≤ ℓ ^ 12 :=
    pow_le_pow_left₀ hlog2pos.le hℓge 12
  have hpow11 : (Real.log 2) ^ 11 ≤ ℓ ^ 11 :=
    pow_le_pow_left₀ hlog2pos.le hℓge 11
  have htermA : Real.log 18 ≤ Real.log 18 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hratio : (1 : ℝ) ≤ ℓ ^ 12 / (Real.log 2) ^ 12 :=
      (one_le_div (pow_pos hlog2pos 12)).mpr hpow12
    calc Real.log 18 = Real.log 18 * 1 := by ring
      _ ≤ Real.log 18 * (ℓ ^ 12 / (Real.log 2) ^ 12) :=
          mul_le_mul_of_nonneg_left hratio
            (Real.log_pos (show (1 : ℝ) < 18 by norm_num)).le
      _ = Real.log 18 * ℓ ^ 12 / (Real.log 2) ^ 12 := by ring
  have htermB : ℓ ≤ ℓ ^ 12 / (Real.log 2) ^ 11 := by
    have hratio : (1 : ℝ) ≤ ℓ ^ 11 / (Real.log 2) ^ 11 :=
      (one_le_div (pow_pos hlog2pos 11)).mpr hpow11
    have h12 : ℓ ^ 12 = ℓ * ℓ ^ 11 := by ring
    calc ℓ = ℓ * 1 := by ring
      _ ≤ ℓ * (ℓ ^ 11 / (Real.log 2) ^ 11) :=
          mul_le_mul_of_nonneg_left hratio hℓpos.le
      _ = ℓ ^ 12 / (Real.log 2) ^ 11 := by rw [h12]; ring
  have hdom : Real.log 18 + Real.log (((M : ℝ) + 1) / (cardT : ℝ))
      ≤ CKM282 * ℓ ^ 12 := by
    unfold CKM282
    have heq : (Real.log 18 / (Real.log 2) ^ 12
          + 1 / (Real.log 2) ^ 11) * ℓ ^ 12
        = Real.log 18 * ℓ ^ 12 / (Real.log 2) ^ 12
          + ℓ ^ 12 / (Real.log 2) ^ 11 := by ring
    rw [heq]
    linarith [htermA, htermB, hratle]
  calc Real.exp (-(CKM282 * ℓ ^ 12))
      ≤ Real.exp (-(Real.log 18 + Real.log (((M : ℝ) + 1) / (cardT : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith [hdom])
    _ = ((cardT : ℝ) / ((M : ℝ) + 1)) / 18 := by
        rw [← Real.log_mul (by norm_num : (18 : ℝ) ≠ 0)
          (div_ne_zero (by linarith) hcardR.ne'),
          Real.exp_neg, Real.exp_log
            (mul_pos (by norm_num)
              (div_pos (by linarith) hcardR) :
              (0 : ℝ) < 18 * (((M : ℝ) + 1) / (cardT : ℝ))),
          mul_inv, inv_div]
        ring

/-- **κ = 1/18 μ-form ⇒ verbatim KM RHS form** (pure arithmetic):
`(1/18)·μ·cardT² ≤ mid` implies
`cardT²·exp(-(CKM282·(log (2M/cardT))^12)) ≤ mid`. -/
theorem km_exact_of_many282 {M cardT : ℕ} {mid : ℝ}
    (hM : 1 ≤ M) (hpos : 0 < cardT) (hle : cardT ≤ M)
    (hmany : (1 / 18 : ℝ) * ((cardT : ℝ) / ((M : ℝ) + 1)) * (cardT : ℝ) ^ 2
      ≤ mid) :
    (cardT : ℝ) ^ 2
        * Real.exp (-(CKM282 * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
      ≤ mid := by
  calc (cardT : ℝ) ^ 2
        * Real.exp (-(CKM282 * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
      ≤ (cardT : ℝ) ^ 2 * (((cardT : ℝ) / ((M : ℝ) + 1)) / 18) :=
        mul_le_mul_of_nonneg_left (exp_neg_CKM282_le hM hpos hle) (sq_nonneg _)
    _ = (1 / 18 : ℝ) * ((cardT : ℝ) / ((M : ℝ) + 1)) * (cardT : ℝ) ^ 2 := by
        ring
    _ ≤ mid := hmany

/-- **Exact `KMInput230le265` RHS at the initial rank-1 config.**
`ManyProps275` at `⟨1, fun _ => M+1, initA0265 T⟩` implies
`(T.card)^2 * exp(-(CKM282·(log (2M/|T|))^12)) ≤ midRepInt T`
(Sub302 `initA0265_card`, `initA0265_midCount`). -/
theorem kmInput_rank1_of_many275282 {Cprog : ℝ} {M : ℕ} {T : Finset ℤ}
    (hM : 1 ≤ M) (hpos : 0 < T.card) (hle : T.card ≤ M)
    (hmany : ManyProps275 (Cprog := Cprog)
      ⟨1, fun _ => M + 1, initA0265 T⟩) :
    (T.card : ℝ) ^ 2
        * Real.exp (-(CKM282 * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
      ≤ midRepInt T := by
  have hμeq : mu277 (fun _ => M + 1) (initA0265 T)
      = (T.card : ℝ) / ((M : ℝ) + 1) := by
    simpa [initA0265_card] using
      mu277_eq_div277 (fun _ => M + 1) (initA0265 T)
  have hbound : (1 / 18 : ℝ) * ((T.card : ℝ) / ((M : ℝ) + 1))
        * (T.card : ℝ) ^ 2 ≤ midRepInt T := by
    have h1 : (1 / 18 : ℝ) * mu277 (fun _ => M + 1) (initA0265 T)
          * ((initA0265 T).card : ℝ) ^ 2
        ≤ ((midCount261 (initA0265 T) : ℕ) : ℝ) :=
      manyProps275_rank1_iff275.mp hmany
    rw [hμeq, initA0265_card, initA0265_midCount] at h1
    exact h1
  exact km_exact_of_many282 hM hpos hle hbound

/-- **Unconditional absorption is false in the dense regime.**
For every `C ≥ 0` there are `M, cardT` with `μ = cardT/(M+1) = 3/5 ∈
(1/2, 3/4)`, `cardT = 3k`, `M = 5k-1`, `ℓ = log(2M/cardT) ≤ log 4`
bounded, but `μ·cardT = 9k/5 > 2^{C·(ℓ+2)^12}`: the diagonal bound
`|A| ≤ midCount` does **not** convert to `ManyPropsKM282` there;
the strong route (`Large282`) is required. This is the regime of
Sub359's undischarged exponent-absorption input `j ≤ ℓ + d0`. -/
theorem absorb282_false_dense {C : ℝ} (hC : 0 ≤ C) :
    ∃ M cardT : ℕ, 1 ≤ M ∧ 0 < cardT ∧ cardT ≤ M ∧
      (1 / 2 : ℝ) < (cardT : ℝ) / ((M : ℝ) + 1) ∧
      (cardT : ℝ) / ((M : ℝ) + 1) < 3 / 4 ∧
      ¬ ((cardT : ℝ) / ((M : ℝ) + 1) * (cardT : ℝ)
        ≤ (2 : ℝ) ^ (C * (Real.log (2 * (M : ℝ) / (cardT : ℝ)) + 2) ^ 12)) := by
  set K0 : ℝ := (Real.log 4 + 2) ^ 12 with hK0def
  obtain ⟨k, hk⟩ := exists_nat_gt ((5 / 9 : ℝ) * (2 : ℝ) ^ (C * K0))
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ (C * K0) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk, hXpos]
  have hk1 : 1 ≤ k := by exact_mod_cast hkposR
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  refine ⟨5 * k - 1, 3 * k, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hcastM : (((5 * k - 1 : ℕ) : ℝ)) = 5 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 5 * k)]
      push_cast
      ring
    have hμeq : ((3 * k : ℕ) : ℝ) / (((5 * k - 1 : ℕ) : ℝ) + 1) = 3 / 5 := by
      rw [hcastM, Nat.cast_mul, Nat.cast_ofNat,
        div_eq_iff (show (5 * (k : ℝ) - 1 + 1) ≠ 0 by linarith)]
      ring
    rw [hμeq]
    norm_num
  · have hcastM : (((5 * k - 1 : ℕ) : ℝ)) = 5 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 5 * k)]
      push_cast
      ring
    have hμeq : ((3 * k : ℕ) : ℝ) / (((5 * k - 1 : ℕ) : ℝ) + 1) = 3 / 5 := by
      rw [hcastM, Nat.cast_mul, Nat.cast_ofNat,
        div_eq_iff (show (5 * (k : ℝ) - 1 + 1) ≠ 0 by linarith)]
      ring
    rw [hμeq]
    norm_num
  · intro hle2
    have hcastM : (((5 * k - 1 : ℕ) : ℝ)) = 5 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 5 * k), Nat.cast_mul, Nat.cast_one,
        Nat.cast_ofNat]
    have hμeq : ((3 * k : ℕ) : ℝ) / (((5 * k - 1 : ℕ) : ℝ) + 1) = 3 / 5 := by
      rw [hcastM, Nat.cast_mul, Nat.cast_ofNat,
        div_eq_iff (show (5 * (k : ℝ) - 1 + 1) ≠ 0 by linarith)]
      ring
    have hcardR : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    set ℓ : ℝ := Real.log (2 * (((5 * k - 1 : ℕ) : ℝ)) / ((3 * k : ℕ) : ℝ))
      with hℓdef
    have hℓle : ℓ ≤ Real.log 4 := by
      rw [hℓdef, hcastM, hcardR]
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * (k : ℝ))]
      linarith
    have hℓnn : 0 ≤ ℓ := by
      rw [hℓdef, hcastM, hcardR]
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (k : ℝ))]
      linarith
    have hpowle : (ℓ + 2) ^ 12 ≤ K0 := by
      rw [hK0def]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 12
    have hexple : C * (ℓ + 2) ^ 12 ≤ C * K0 :=
      mul_le_mul_of_nonneg_left hpowle hC
    have hrpowle : (2 : ℝ) ^ (C * (ℓ + 2) ^ 12) ≤ (2 : ℝ) ^ (C * K0) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexple
    have hμcard : ((3 * k : ℕ) : ℝ) / (((5 * k - 1 : ℕ) : ℝ) + 1)
        * ((3 * k : ℕ) : ℝ) = 9 * (k : ℝ) / 5 := by
      rw [hμeq, hcardR]
      ring
    have hbig : (2 : ℝ) ^ (C * K0) < 9 * (k : ℝ) / 5 := by linarith [hk]
    rw [hμcard] at hle2
    linarith [hle2, hrpowle, hbig]

end Erdos787Analytic.Sub378Rank1Term

#print axioms Erdos787Analytic.Sub378Rank1Term.card_le_midCount282
#print axioms Erdos787Analytic.Sub378Rank1Term.inv_le_of_absorb282
#print axioms Erdos787Analytic.Sub378Rank1Term.manyKM282_of_absorb282
#print axioms Erdos787Analytic.Sub378Rank1Term.manyKM282_of_many275282
#print axioms Erdos787Analytic.Sub378Rank1Term.exists_state_succ282
#print axioms Erdos787Analytic.Sub378Rank1Term.exists_seq282
#print axioms Erdos787Analytic.Sub378Rank1Term.iter_terminal_diag282
#print axioms Erdos787Analytic.Sub378Rank1Term.rank1_iter_terminal282
#print axioms Erdos787Analytic.Sub378Rank1Term.rank1_iter_terminal282_simple
#print axioms Erdos787Analytic.Sub378Rank1Term.large282_of_strong282
#print axioms Erdos787Analytic.Sub378Rank1Term.rank1_iter_terminal282_of_strong282
#print axioms Erdos787Analytic.Sub378Rank1Term.exp_neg_CKM282_le
#print axioms Erdos787Analytic.Sub378Rank1Term.km_exact_of_many282
#print axioms Erdos787Analytic.Sub378Rank1Term.kmInput_rank1_of_many275282
#print axioms Erdos787Analytic.Sub378Rank1Term.absorb282_false_dense
