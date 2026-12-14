import Erdos787Analytic.Sub342Capstone2
import Erdos787Analytic.Sub316B3
import Erdos787Analytic.Sub321M45

/-!
# Sub274: parameter audit for the η-fit + `Dpar` budget

Scratch only: `C:\Temp\opencode\sub274_etafit.lean` (+ report
`C:\Temp\opencode\sub274_etafit.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub274_etafit.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub344EtaFit`.

## Verbatim parameter relations at the assembly call sites

* Initial exponent (Sub302KmAssembly:1652, fixed throughout the
  iteration, `hinvar` Sub302:1678-1702):
  `d0 := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ))`, `0 ≤ d0`,
  `density265 (seq i) ≥ 2^{-d0}` for all `i`.
* Per-step nice-branch density (Sub342Capstone2 step270:1782-1798):
  `2^{-(d0+1)} ≤ density261 A₀ (box261 Ns')`, hence for
  `A2 := A₀.image (modMap262 Ns')` (Sub342:1891-1895):
  `2^{-(d0+1)} ≤ |A2|/|G|`, `G = ∀ i, ZMod (Ns' i)`.
* Stage-2 density exponent (Sub291Km89Stage:611-613
  `exists_two_rpow_neg_eq263`, consumed Sub312Bridges:873):
  `d := Real.logb 2 (|G|/|A2|)`, i.e. `|A2| = 2^{-d}·|G|` (the exact
  hypothesis `hAcard` of Sub284Km411 `cor413_local_witness262`:849).
  Hence `0 ≤ d ≤ d0+1` (T1 below). `d` does **not** grow per stage:
  `d0` is fixed and the density invariant is `≥ 2^{-d0}`.
* Stage-2 ratios (Sub284:859-862; Sub312 `stage2_ratio267`:868-871;
  Sub321 `Stage2Pair269`:432-435): with stage-2 exponent `k3`,
  `½·2^{-2dk3} ≤ |Y|/|Bδ|`, `½·2^{-2dk3} ≤ |X|/|C|`.
* Stage-2 η (Sub321M45 `eta_ge_of_stage2Pair269`:471):
  `2^{-(2dk3+1)} ≤ |X|/|Y|` given `|Bδ| ≤ |C|`
  (Sub321 `stage1_strong269`:522-524; `Bδ = Bohr(Γ,ηρ)`,
  `η = ε0/(400·#Γ)`, `C` a bijective image of `Bohr(Γ,ρ)`).
* Sub316 fit form (Sub316B3 `exists_Dpar_iff268`:784-786):
  `(∃ D : ℕ, (D:ℝ) ≤ d0 ∧ 2^{-D} ≤ η) ↔ 2^{-⌊d0⌋₊} ≤ η`;
  `exists_Dpar_of_stage2Pair269` (Sub321:492-497) consumes
  `2dk3+1 ≤ ⌊d0⌋₊`. **Verdict: this does not hold at assembly
  parameters** (refutation T5/T10 below).
* Assembly exponents (Sub342 step270:1821-1838):
  `dℕ := ⌈d0+1⌉₊`, `k_in := 4*(dℕ+1)` (even, `≥2`,
  `2^{dℕ+1} ≤ (3/2)^{k_in}`),
  `obtain ⟨k2, hk2pos, -, hnorm⟩ := prop89_bohr_of_niceness34_264 ...`
  — the transport bound `(k2:ℝ) ≤ 22*k_in` (Sub295Km89Avg:522,
  from Sub288Km8 `prop89_transport262`:548 via Sub282Km58
  `lemma59_local_lower261`:1031 `k' ≤ 11k/ε` at `ε = 1/2`) is
  **discarded** (`-`) at Sub342:1836.
* Stage 2 (Sub312 `stage2_ratio267`:888-893): `k3 := max k2 n`,
  `n` from `exists_pow_lt_of_lt_one` at `a = 2^{-(ε/2)}`,
  `ε = ε0/4 = 1/16`, so `a = 2^{-1/32}` and `a^n < ε/16 = 1/256`;
  forced `n ≥ 257`, `k3 ≥ 257` (T2 below). No upper bound on `k3`
  is exported by `stage2_ratio267`/`Stage2Pair269`.
* `k = 2` is not a free choice: `k_in` must satisfy
  `2^{dℕ+1} ≤ (3/2)^{k_in}` (Sub295:513, Sub342:1830-1835);
  `k_in = 2` fails for every `dℕ ≥ 1` (T-k2free below). Even the
  optimal `k_in ≈ 1.71·(dℕ+1)` is `Θ(d0)`, so `2dk3+1 = Θ(d0²)`.
* Budget forms: field form `Dexp ≤ Css·(Dpar+2)^6`
  (Sub302KmAssembly `hB1ss51`:198; Sub318Ss51Forall
  `hB1ss51_of_ss51_unconditional`:257, `Css269 = 49152013`) needs
  `(Dpar+2)^6 ≤ M·(d0+2)^8`, i.e. `Dpar = O(d0^{4/3})` — **false**
  for `Dpar = Θ(d0²)`. Direct fixed-`ε` form
  (Sub330M1aResid `dexp_bound271`:366-371, `ε = 1/512`,
  `kk = Dpar+10`): proof internally bounds by
  `78643200·C0268·D^4` (Sub330:413-415) then weakens `D^4 ≤ D^6`.
  Sharpened `^4` form is T6 below; with it `Dpar = O(d0²)` gives
  `(Dpar+2)^4 = O(d0^8)` — fits the `(d0+2)^8` rank allowance
  (Sub312 `rankBudget267`:785, Sub330 `rank_allowance271`:430)
  and the `(d0+2)^10` sbound exponent. **This is the repair.**
* Distinct ratio warning: Sub342 `hDblEta270` (412-438) and
  Sub330 `h85_package271` consume `η₂ = |Y|/|F|`,
  `F = negSublevel269 A2 (1/16)`, not `η₁ = |X|/|Y|` above.
  No in-tree relation bounds `log(|F|/|Y|)` by `O(d0²)`
  (`hEx73_270` gives no lower bound on `ρ`); see report.

## Contents

* T1 `d_le_of_density274`: `2^{-(d0+1)} ≤ |A2|/|G|` ⟹
  `∃ d, |A2| = 2^{-d}|G| ∧ 0 ≤ d ∧ d ≤ d0+1`.
* T2 `ge_257_of_pow_lt274`: `a^{k3} < 1/256` at `a = 2^{-1/32}`
  forces `257 ≤ k3`.
* T-k2free `k_two_insufficient274`: `2^{dℕ+1} ≤ (3/2)^2` false.
* T3 `Dpar_pow4_le274`: repaired choices
  (`k_in = 4(⌈d0+1⌉₊+1)`, `k2 ≤ 22·k_in` retained,
  `k3 ≤ max k2 257`) give
  `(⌈2dk3+1⌉₊+2)^4 ≤ 525^4·(d0+2)^8`.
* T4 `eta_fit_at_ceil274`: `2^{-⌈2dk3+1⌉₊} ≤ |X|/|Y|`.
* T5 `counterexample_fit274` + T10 `fit_refuted_tight274`:
  `2dk3+1 ≤ ⌊d0⌋₊` is refuted (exported relations, tight case).
* T6 `dexp_bound274`: `^4` sharpening of Sub330 `dexp_bound271`.
* T7 `rank_allowance274`: generalized rank allowance at `^4`.
* T8 `budget_fit274`: `η`-fit + `Dpar^4` bound ⟹ `D263` allowance.
* T9 `budget_fit_stage2_274`: end-to-end conditional assembly form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub318Ss51Forall
open Erdos787Analytic.Sub270Km44

namespace Erdos787Analytic.Sub344EtaFit

/-! ## T1. Stage-2 density exponent: `0 ≤ d ≤ d0+1` -/

/-- **T1**: from `2^{-(d0+1)} ≤ |A2|/|G|` (Sub342 step270 density
at `A2`), the Sub291 exponent `|A2| = 2^{-d}|G|` satisfies
`0 ≤ d ≤ d0+1`. No per-stage growth: `d0` is the fixed initial
exponent of Sub302:1652. -/
theorem d_le_of_density274 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A2 : Finset G} (hA2 : A2.Nonempty) {d0 : ℝ}
    (hdens : (2 : ℝ) ^ (-(d0 + 1))
      ≤ (A2.card : ℝ) / (Fintype.card G : ℝ)) :
    ∃ d : ℝ, (A2.card : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ)
      ∧ 0 ≤ d ∧ d ≤ d0 + 1 := by
  obtain ⟨d, hd⟩ := exists_two_rpow_neg_eq263 hA2
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259
  have hratio : (A2.card : ℝ) / (Fintype.card G : ℝ) = (2 : ℝ) ^ (-d) := by
    rw [hd]
    field_simp
  have hratiole1 : (A2.card : ℝ) / (Fintype.card G : ℝ) ≤ 1 := by
    rw [div_le_one hGpos]
    have h := Finset.card_le_univ A2
    exact_mod_cast h
  have hdnn : 0 ≤ d := by
    by_contra hlt
    push_neg at hlt
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (-d) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    rw [← hratio] at hgt
    linarith [hratiole1, hgt]
  have hdle : d ≤ d0 + 1 := by
    by_contra hlt
    push_neg at hlt
    have hlt2 : (2 : ℝ) ^ (-d) < (2 : ℝ) ^ (-(d0 + 1)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [← hratio] at hlt2
    linarith [hdens, hlt2]
  exact ⟨d, hd, hdnn, hdle⟩

/-! ## T2. Trigger forces `k3 ≥ 257` -/

/-- **T2**: at `ε0 = 1/4` stage 2 (Sub312 `stage2_ratio267`:877-888),
`a = 2^{-(ε/2)}` with `ε = ε0/4 = 1/16`, i.e. `a = 2^{-1/32}`, and
the chosen `n` satisfies `a^n < ε/16 = 1/256`. Hence
`257 ≤ n`, and any `k3 ≥ n` (in particular the tree's
`k3 = max k2 n`) has `257 ≤ k3`. -/
theorem ge_257_of_pow_lt274 {k3 : ℕ}
    (h : ((2 : ℝ) ^ (-(1 / 32 : ℝ))) ^ k3 < 1 / 256) : 257 ≤ k3 := by
  set a : ℝ := (2 : ℝ) ^ (-(1 / 32 : ℝ)) with hadef
  have ha0 : (0 : ℝ) ≤ a := by
    rw [hadef]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 / 32 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have heq : a = (((2 : ℝ) ^ ((1 / 32 : ℝ))))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  have ha256 : a ^ 256 = 1 / 256 := by
    rw [hadef, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e : (-(1 / 32 : ℝ)) * ((256 : ℕ) : ℝ) = -(8 : ℝ) := by norm_num
    rw [e, show (-(8 : ℝ)) = -(((8 : ℕ) : ℝ)) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  by_contra hlt
  push_neg at hlt
  have hk3le : k3 ≤ 256 := by omega
  have hpowle : a ^ 256 ≤ a ^ k3 :=
    pow_le_pow_of_le_one ha0 ha1.le hk3le
  rw [ha256] at hpowle
  linarith [hpowle, h]

/-! ## T-k2free. `k_in = 2` is impossible -/

/-- **T-k2free**: the Prop 8.9 choice condition at Sub342 step270
(Sub295Km89Avg:513 `hchoice`, Sub342:1830-1835) is
`2^{dℕ+1} ≤ (3/2)^{k_in}` with `dℕ = ⌈d0+1⌉₊`. The choice
`k_in = 2` fails for every `dℕ ≥ 1`: `2^{dℕ+1} ≥ 4 > 9/4 = (3/2)^2`.
So `k_in` is forced `Θ(d0)` (tree: `4(dℕ+1)`; optimal:
`≈ 1.71(dℕ+1)`), never free. -/
theorem k_two_insufficient274 {dℕ : ℕ} (h : 1 ≤ dℕ) :
    ¬ ((2 : ℝ) ^ (dℕ + 1) ≤ (3 / 2) ^ 2) := by
  intro hc
  have hge : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (dℕ + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hc hge
  linarith

/-! ## T3. Explicit `Dpar` bound from repaired choices -/

/-- **T3**: with the assembly choices made explicit —
`k_in = 4·(⌈d0+1⌉₊+1)` (Sub342:1821,1834), transport bound
`k2 ≤ 22·k_in` **retained** (Sub295:522; discarded at Sub342:1836),
stage-2 choice `k3 ≤ max k2 257` (Sub312:889 with `n := 257`,
T2) — and `0 ≤ d ≤ d0+1` (T1), the η-fit exponent
`Dpar := ⌈2dk3+1⌉₊` satisfies
`(Dpar+2)^4 ≤ 525^4·(d0+2)^8`. Crude chain:
`k_in ≤ 6(d0+2)`, `k2 ≤ 132(d0+2)`, `k3 ≤ 261(d0+2)`,
`2dk3+1 ≤ 522(d0+2)²`, `Dpar+2 ≤ 525(d0+2)²`. -/
theorem Dpar_pow4_le274 {d0 d : ℝ} {k_in k2 k3 : ℕ}
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3 : k3 ≤ max k2 257) :
    ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 := by
  set X : ℝ := d0 + 2 with hXdef
  have hX : (2 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hX2 : (4 : ℝ) ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hX 2
    norm_num at h
    exact h
  have hceilX : ((Nat.ceil (d0 + 1) : ℕ) : ℝ) ≤ X := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ d0 + 1 by linarith)
    linarith [h]
  have hkincast : (k_in : ℝ) = 4 * (((Nat.ceil (d0 + 1) : ℕ) : ℝ) + 1) := by
    simp only [hkin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hkinR : (k_in : ℝ) ≤ 6 * X := by linarith [hkincast, hceilX, hX]
  have hk2R : (k2 : ℝ) ≤ 132 * X := by linarith [hk2, hkinR]
  have hk3R : (k3 : ℝ) ≤ 261 * X := by
    have h1 : (k3 : ℝ) ≤ (((max k2 257 : ℕ)) : ℝ) := by exact_mod_cast hk3
    push_cast at h1
    refine le_trans h1 (max_le_iff.mpr ⟨by linarith [hk2R, hX], by linarith [hX]⟩)
  have hdk : 2 * d * (k3 : ℝ) ≤ 522 * X ^ 2 := by
    have h2d : 2 * d ≤ 2 * X := by linarith [hdle, hXdef]
    have hmul := mul_le_mul h2d hk3R (Nat.cast_nonneg k3)
      (by linarith [hX] : (0 : ℝ) ≤ 2 * X)
    have heq : (2 * X) * (261 * X) = 522 * X ^ 2 := by ring
    linarith [hmul, heq.le]
  have hDp : ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) ≤ 524 * X ^ 2 := by
    have hnn : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ 2 * d * (k3 : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hdnn) (Nat.cast_nonneg k3)
      linarith
    have h := Nat.ceil_lt_add_one hnn
    linarith [h, hdk, hX2]
  have hDp2 : ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) + 2
      ≤ 525 * X ^ 2 := by linarith [hDp, hX2]
  calc (((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 * X ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hDp2 4
    _ = (525 : ℝ) ^ 4 * X ^ 8 := by ring

/-! ## T4. η-fit at the repaired `Dpar` -/

/-- **T4**: for a stage-2 pair (Sub321 `Stage2Pair269`), the nat
`Dpar := ⌈2dk3+1⌉₊` satisfies the η-fit
`2^{-Dpar} ≤ |X|/|Y|` — the exact fit hypothesis consumed by
Sub316 `stage3_core268` (at `(Mm,Ll) = (X,Y)`) and by Sub330
`h85_package271`, **without** any `Dpar ≤ d0` clause. -/
theorem eta_fit_at_ceil274 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {ε0 : ℝ} {Bδ C X Y : Finset G}
    {d : ℝ} {k3 : ℕ}
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k3)
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ)) :
    (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1))
      ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have heta := eta_ge_of_stage2Pair269 hpair hBC
  have e1 : (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1))
      = (2 : ℝ) ^ (-((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [e1]
  refine le_trans ?_ heta
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := Nat.le_ceil (2 * d * (k3 : ℝ) + 1)
  linarith [h]

/-! ## T5/T10. Refutation of the `Dpar ≤ d0` fit -/

/-- **T5 (counterexample)**: the exported assembly relations —
`0 ≤ d ≤ d0+1` (T1), `k_in = 4(⌈d0+1⌉₊+1)` (Sub342:1821),
`k2 ≤ 22·k_in` (Sub295:522), canonical transport lower bound
`k3 ≥ 8·k_in+24` (Sub282:1075 at `ε = 1/2`: `k' = ⌈4(k+3)/ε⌉₊`),
stage-2 lower bounds `k2 ≤ k3`, `257 ≤ k3` (Sub312:889-891, T2) —
do **not** entail Sub316's fit `2dk3+1 ≤ ⌊d0⌋₊`
(Sub321 `exists_Dpar_of_stage2Pair269` hypothesis). Instance:
`d0 = 8, d = 9, k_in = 40, k2 = k3 = 880`. -/
theorem counterexample_fit274 :
    ∃ d0 d : ℝ, ∃ k_in k2 k3 : ℕ,
      0 ≤ d0 ∧ 0 ≤ d ∧ d ≤ d0 + 1
      ∧ k_in = 4 * (Nat.ceil (d0 + 1) + 1)
      ∧ (k2 : ℝ) ≤ 22 * (k_in : ℝ)
      ∧ 8 * (k_in : ℝ) + 24 ≤ (k3 : ℝ)
      ∧ k2 ≤ k3 ∧ 257 ≤ k3
      ∧ ¬ (2 * d * (k3 : ℝ) + 1 ≤ (Nat.floor d0 : ℝ)) := by
  refine ⟨8, 9, 40, 880, 880, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · have e : ((8 : ℝ) + 1) = 9 := by norm_num
    rw [e]
    have h9 : Nat.ceil (9 : ℝ) = 9 := by
      refine le_antisymm ?_ ?_
      · by_contra hlt
        push_neg at hlt
        have h10 : 10 ≤ Nat.ceil (9 : ℝ) := hlt
        have h10R : (10 : ℝ) ≤ ((Nat.ceil (9 : ℝ) : ℕ) : ℝ) := by
          exact_mod_cast h10
        have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 by norm_num)
        linarith
      · have h := Nat.le_ceil (9 : ℝ)
        exact_mod_cast h
    rw [h9]
  · intro hfit
    have hfloor : ((Nat.floor (8 : ℝ) : ℕ) : ℝ) ≤ 8 :=
      Nat.floor_le (by norm_num)
    push_cast at hfit
    linarith [hfit, hfloor]

/-- **T10 (tight-case parametric refutation)**: whenever the
density exponent is tight (`d0 ≤ d`, e.g. `d = d0+1` allowed by
T1's upper bound) and the stage-2 exponent is at its canonical
transport size (`k3 ≥ 32·d0+56`, from `k3 ≥ k2 = 8·k_in+24`,
`k_in = 4(⌈d0+1⌉₊+1) ≥ 4(d0+1)`), the fit
`2dk3+1 ≤ ⌊d0⌋₊` fails for every `d0 ≥ 1`. I.e. the
`Dpar ≤ d0` hypothesis of Sub316 `stage3_core268` /
Sub330 `h85_package271` cannot be discharged from stage-2 data;
the budget must be taken at `Dpar = Θ(d0²)` (T3). -/
theorem fit_refuted_tight274 {d0 d : ℝ} {k3 : ℕ}
    (hd0 : (1 : ℝ) ≤ d0) (hdl : d0 ≤ d)
    (hk3l : 32 * d0 + 56 ≤ (k3 : ℝ)) :
    ¬ (2 * d * (k3 : ℝ) + 1 ≤ (Nat.floor d0 : ℝ)) := by
  intro hfit
  have hfloor : ((Nat.floor d0 : ℕ) : ℝ) ≤ d0 := Nat.floor_le (by linarith)
  have hmul : d0 * (32 * d0 + 56) ≤ d * (k3 : ℝ) :=
    mul_le_mul hdl hk3l (by linarith) (by linarith)
  have heq : d0 * (32 * d0 + 56) = 32 * d0 ^ 2 + 56 * d0 := by ring
  have hA : d0 < d0 * (32 * d0 + 56) := by
    rw [heq]
    nlinarith [sq_nonneg d0, hd0]
  linarith [hfit, hfloor, hmul, hA]

/-! ## T6. `^4` sharpening of Sub330 `dexp_bound271` -/

/-- **T6**: Sub330 `dexp_bound271` at `^4` (its proof bounds the
numerator by `78643200·C0268·D^4`, Sub330:413-415, then weakens
`D^4 ≤ D^6`). At fixed `ε = 1/512`, `kk = Dpar+10`:
`Dexp267 ≤ Css271·(Dpar+2)^4`. This — not the field `^6` form —
is what makes `Dpar = O(d0²)` fit `(d0+2)^8`. -/
theorem dexp_bound274 {Dpar : ℕ} {η K : ℝ}
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2 + 1
      ≤ Css271 * ((Dpar : ℝ) + 2) ^ 4 := by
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
    have hle : (Dpar : ℝ) + 2 ≤ D := le_rfl
    linarith [hlogηle, hle]
  have hkkcast : (((Dpar + 10 : ℕ)) : ℝ) = (Dpar : ℝ) + 10 := by
    push_cast
    ring
  have hkkle : (Dpar : ℝ) + 10 ≤ 5 * D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hkk2 : (((Dpar + 10 : ℕ)) : ℝ) ^ 2 ≤ 25 * D ^ 2 := by
    rw [hkkcast]
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (Dpar : ℝ) + 10 by positivity)
      hkkle 2
    have heq : (5 * D) ^ 2 = 25 * D ^ 2 := by ring
    rwa [heq] at h
  have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have hnum : C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K)
      ≤ C0268 * (3 * D) * (25 * D ^ 2) * D :=
    prod4_le271 hC0nn le_rfl hp0 hp (by positivity) hkk2 hlogK0
      (by rw [hDdef]; exact hlogKle) hC0nn
      (by linarith [hDpos.le]) (by positivity)
  have hdiv1 : ((((1 / 512 : ℝ)) / 2) ^ 2) = (1 : ℝ) / 1048576 := by norm_num
  have hdiv : C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2
      = (C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
          * Real.log (2 * K)) * 1048576 := by
    rw [hdiv1]
    field_simp
  rw [hdiv]
  have hle := mul_le_mul_of_nonneg_right hnum
    (show (0 : ℝ) ≤ 1048576 by norm_num)
  have hboundeq : (C0268 * (3 * D) * (25 * D ^ 2) * D) * 1048576
      = 78643200 * C0268 * D ^ 4 := by ring
  rw [hboundeq] at hle
  have hD4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD1
  have hCssEq : Css271 * D ^ 4 = 78643200 * C0268 * D ^ 4 + D ^ 4 := by
    unfold Css271
    ring
  linarith [hle, hD4, hCssEq.le]

/-! ## T7. Generalized rank allowance at `^4` -/

/-- **T7**: generalized `rankBudget267` /
`rank_allowance271` at the `^4` budget: if
`(Dpar+2)^4 ≤ M·(d0+2)^8` and `8·M·Css+16 ≤ K63`, then
`4·(2·Css·(Dpar+2)^4 + 4·log 2) + 1 ≤ K63·(d0+2)^8`.
Subsumes Sub318 `rank_allowance269` (`M = 1`, `^6`, `Dpar ≤ d0`)
and Sub326 `rank_allowance269_bigDpar` (`M = 64`, `Dpar ≤ d0+2`)
after the `^6 → ^4` change in `D263`. -/
theorem rank_allowance274 {Css M : ℝ} {K63n : ℕ} {d0 : ℝ} {Dpar : ℕ}
    (hCss : 0 ≤ Css) (hM : 0 ≤ M)
    (hK63ge : 8 * M * Css + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow : ((Dpar : ℝ) + 2) ^ 4 ≤ M * (d0 + 2) ^ 8) :
    4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) + 1
      ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
  set X8 : ℝ := (d0 + 2) ^ 8 with hX8def
  have hD2 : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hXge : (256 : ℝ) ≤ X8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ X8 := by
          rw [hX8def]
          exact pow_le_pow_left₀ (by norm_num) hD2 8
  have hXnn : (0 : ℝ) ≤ X8 := by linarith [hXge]
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one269
  have ha1 : (8 : ℝ) * (Css * ((Dpar : ℝ) + 2) ^ 4) ≤ (8 * M * Css) * X8 := by
    have h := mul_le_mul_of_nonneg_left hpow hCss
    calc (8 : ℝ) * (Css * ((Dpar : ℝ) + 2) ^ 4)
        ≤ 8 * (Css * (M * X8)) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (8 * M * Css) * X8 := by ring
  have ha2 : (8 * M * Css + 16) * X8 ≤ (K63n : ℝ) * X8 :=
    mul_le_mul_of_nonneg_right hK63ge hXnn
  have ha3 : (16 : ℝ) * Real.log 2 + 1 ≤ 16 * X8 := by linarith [hXge, hlog2]
  calc 4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2) + 1
      = 8 * (Css * ((Dpar : ℝ) + 2) ^ 4) + (16 * Real.log 2 + 1) := by ring
    _ ≤ (8 * M * Css) * X8 + 16 * X8 := add_le_add ha1 ha3
    _ = (8 * M * Css + 16) * X8 := by ring
    _ ≤ (K63n : ℝ) * X8 := ha2

/-! ## T8/T9. Budget fit -/

/-- **T8 (`budget_fit274`)**: at fixed `ε = 1/512` scale
(Sub330 direct route), the η-fit `2^{-Dpar} ≤ η ≤ 1` and
doubling `1 ≤ K ≤ 2^{Dpar}` give `Dexp` (Sub317's expression at
`kk = Dpar+10`) with `Dexp ≤ Css271·(Dpar+2)^4`, and under
`(Dpar+2)^4 ≤ M·(d0+2)^8` with `8·M·Css271+16 ≤ K63` the
allowance `D263 := 2·Css271·(Dpar+2)^4 + 4·log 2` satisfies
`2·Dexp + 4·log 2 ≤ D263` and `4·D263 + 1 ≤ K63·(d0+2)^8` —
the `D263` input of Sub292 `exists_km85_budget_fixed263` /
Sub298 `exists_km85_of_ss51_output264` at the unchanged
`(d0+2)^8` rank allowance. -/
theorem budget_fit274 {Dpar : ℕ} {η K d0 M : ℝ} {K63n : ℕ}
    (hM : 0 ≤ M) (hK63ge : 8 * M * Css271 + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0)
    (hpow : ((Dpar : ℝ) + 2) ^ 4 ≤ M * (d0 + 2) ^ 8)
    (hηpos : 0 < η) (hη1 : η ≤ 1)
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    ∃ Dexp D263 : ℝ,
      Dexp = C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
          * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2 + 1
      ∧ Dexp ≤ Css271 * ((Dpar : ℝ) + 2) ^ 4
      ∧ 2 * Dexp + 4 * Real.log 2 ≤ D263
      ∧ 4 * D263 + 1 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
  refine ⟨C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
      * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2 + 1,
    2 * Css271 * ((Dpar : ℝ) + 2) ^ 4 + 4 * Real.log 2, rfl,
    dexp_bound274 hηpos hη1 hηfit hK1 hK, ?_, ?_⟩
  · have h := dexp_bound274 hηpos hη1 hηfit hK1 hK
    linarith [h]
  · exact rank_allowance274 Css271_nonneg271 hM hK63ge hd0 hpow

/-- **T9 (end-to-end conditional)**: at a stage-2 pair with the
repaired exponent choices (T3 hypotheses) and `K63` enlarged to
`8·525^4·Css271+16`, the nat `Dpar := ⌈2dk3+1⌉₊` simultaneously
satisfies the η-fit `2^{-Dpar} ≤ |X|/|Y|` (T4), a doubling
constant `1 ≤ K ≤ 2^{Dpar}` (hypothesis: the `(Dbl)` input,
Sub326 `Dbl269` route at `A2` or Sub321 covering route at `X`),
and the full `D263` budget (T8). Remaining explicit inputs,
unchanged: `(Eta) |X|/|Y| ≤ 1` here (at the Sub330 triple it is
`|Y| ≤ |F|`), the doubling bound, and the `sbound` domination
`logb₂(2πR/ρ') ≤ (d0+2)²` (Sub316 M2). -/
theorem budget_fit_stage2_274 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {ε0 : ℝ} {Bδ C X Y : Finset G}
    {d d0 : ℝ} {k_in k2 k3 : ℕ} {K63n : ℕ}
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k3)
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3 : k3 ≤ max k2 257)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hηle1 : (X.card : ℝ) / (Y.card : ℝ) ≤ 1)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hKex : ∃ K : ℝ, 1 ≤ K
      ∧ K ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1))) :
    ∃ Dexp D263 : ℝ,
      Dexp ≤ Css271 * ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℝ) + 2) ^ 4
      ∧ 2 * Dexp + 4 * Real.log 2 ≤ D263
      ∧ 4 * D263 + 1 ≤ (K63n : ℝ) * (d0 + 2) ^ 8
      ∧ (1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1))
          ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have hηfit := eta_fit_at_ceil274 hpair hBC
  have hpow4 : ((Nat.ceil (2 * d * (k3 : ℝ) + 1) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    Dpar_pow4_le274 hd0 hdnn hdle hkin hk2 hk3
  obtain ⟨K, hK1, hK⟩ := hKex
  have hηpos : (0 : ℝ) < (X.card : ℝ) / (Y.card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hXne)
      (by exact_mod_cast Finset.card_pos.mpr hYne)
  obtain ⟨Dexp, D263, _hDexpEq, hDexpLe, hAllow, hRank⟩ :=
    budget_fit274 (M := (525 : ℝ) ^ 4) (by positivity) hK63ge hd0 hpow4
      hηpos hηle1 hηfit hK1 hK
  exact ⟨Dexp, D263, hDexpLe, hAllow, hRank, hηfit⟩

end Erdos787Analytic.Sub344EtaFit

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub342Capstone2.step270
#check @Erdos787Analytic.Sub342Capstone2.hB3stage3_272
#check @Erdos787Analytic.Sub316B3.exists_Dpar_iff268
#check @Erdos787Analytic.Sub316B3.stage3_core268
#check @Erdos787Analytic.Sub321M45.eta_ge_of_stage2Pair269
#check @Erdos787Analytic.Sub321M45.exists_Dpar_of_stage2Pair269
#check @Erdos787Analytic.Sub318Ss51Forall.hB1ss51_of_ss51_unconditional
#check @Erdos787Analytic.Sub330M1aResid.dichotomy_closed271
#check @Erdos787Analytic.Sub330M1aResid.dexp_bound271
#check @Erdos787Analytic.Sub326DblEta.rank_allowance269_bigDpar
#check @Erdos787Analytic.Sub284Km411.cor413_local_witness262
#check @Erdos787Analytic.Sub330M1aResid.Css271
#check @Erdos787Analytic.Sub295Km89Avg.prop89_bohr_of_niceness34_264
#check @Erdos787Analytic.Sub312Bridges.stage2_ratio267
#check @Erdos787Analytic.Sub312Bridges.rankBudget267

#print axioms Erdos787Analytic.Sub344EtaFit.d_le_of_density274
#print axioms Erdos787Analytic.Sub344EtaFit.ge_257_of_pow_lt274
#print axioms Erdos787Analytic.Sub344EtaFit.k_two_insufficient274
#print axioms Erdos787Analytic.Sub344EtaFit.Dpar_pow4_le274
#print axioms Erdos787Analytic.Sub344EtaFit.eta_fit_at_ceil274
#print axioms Erdos787Analytic.Sub344EtaFit.counterexample_fit274
#print axioms Erdos787Analytic.Sub344EtaFit.fit_refuted_tight274
#print axioms Erdos787Analytic.Sub344EtaFit.dexp_bound274
#print axioms Erdos787Analytic.Sub344EtaFit.rank_allowance274
#print axioms Erdos787Analytic.Sub344EtaFit.budget_fit274
#print axioms Erdos787Analytic.Sub344EtaFit.budget_fit_stage2_274
