import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub505Basis
import Erdos787Analytic.Sub252MainTerm

/-!
# Sub488 — paired Dom438 scales directly from the Bohr model of `S`

Scratch only: `C:\Temp\opencode\sub488_dom.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub515Dom`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub488_dom.lean`. No `lake build`, no `sorry`.

## Setup (verbatim in-tree objects)

* `S ⊆ ZMod N` (application `S = X''.image f`), `α = |S|/N` (`alpha488`),
  `α ≥ 1/(17·Dd k ^4)` (`k` = config size, the `kf` of the task).
* `Γ` = dissociated basis of `Spec_{1/2}(S)` from
  `Sub505Basis.exists_basis486_produced_scale486`, with
  `|Γ| ≤ 8000·log k + 24000` (`exists_gamma488_produced` below;
  `Sub505Basis.lean:491-515`, Chang at `η = 1/2` giving `|Γ| ≤ 8·log(2/α)`).
* `ρ = ρ488 k = (k^10)⁻¹`, `B = bohrSet Γ ρ`,
  `|B| ≥ (ρ/10)^|Γ| · N` (`pow_card_mul_le_card_bohrSet`, `BohrSets.lean:244-247`).

## Corrections to the task sketch (flagged, see `.md`)

1. **`γ_j` is not `ρ`.**  `ρ` is the Bohr *radius*.  In `Dom438`/`Terminal455`
   `γ_j` is the kernel normalisation `1_{W_j}/γ_j`; the natural value is the
   density of `W_j` in its carrier, `γ_j = |W_j|/|B|` (the in-tree
   `gamma442` form, `Sub447Scales`), here `W_j = 2·X'_j`, `|W_j| = |X'_j|`
   for odd `N`.  With `γ_j = ρ` the normalised kernel is `≈ α/ρ` on its
   support and the C2/G2k moment tests fail by orders of magnitude.
   The corrected `γ_j` still satisfies every `γ` field:
   `γ_j ≥ α/2 ≥ exp(-5000·H442 k)` (`C442g = 5000`), `γ_j ≤ 1`,
   `γ_j ≥ α²/2` (the `dom438_arith` hypothesis).  And `ρ` itself does
   satisfy `exp(-5000·H442 k) ≤ ρ` (`exp_neg_C442gH_le_rho488`, all `k ≥ 1`,
   no eventuality needed).
2. **Shifts are in `ZMod N`, not proved in `S`.**  The unconditional
   first-moment/Paley argument (§2) gives `≥ |S|/2` shifts `t` in the whole
   group with `dens ∈ [α/2, 1]`.  It does *not* give shifts in `S`, nor the
   upper bound `dens ≤ 2α` (that is genuine equidistribution content,
   included in `EquipDom488`).  `x_j ∈ S` is not needed for any `Dom438` /
   `Terminal455` field: only `X'_j ⊆ S` is required.
3. **Volume floor constant.**  From `|B| ≥ N(ρ/10)^|Γ|` and
   `|Γ| ≤ 8000·log k + 24000` one gets `m ≥ Nα·exp(-608000·H²)/2`
   (`exp_bound488`), hence the `Vol438` floor with `C1 = 1000000`.  This is
   weaker than `Terminal455`'s `exp(-Cinit452·H²)`, `Cinit452 = 20001`
   (the known Sub460 deficit); the bundle below carries both
   `Vol438 1000000 α k N m` and the `608000·H²` floor.

## What is proved

* §1: `ρ` bounds (`0 < ρ ≤ 2`, `exp(-C442g·H) ≤ ρ`), the Bohr lower bound
  `bohr488_card_ge`, and `exp_bound488`:
  `exp(-(10^6·k^10·H^7)) ≤ (ρ/10)^|Γ|/2` and
  `exp(-(608000·H²)) ≤ (ρ/10)^|Γ|`.
* §2 (unconditional): double counting `∑_t |S ∩ (t+B)| = |S|·|B|`, hence
  `∑_t dens_S(t) = |S|`, hence at least `|S|/2` shifts `t` (in `ZMod N`)
  have `dens_S(t) ∈ [α/2, 1]` (`good488_card_ge`), and if
  `(k:ℝ) ≤ |S|/2` an injective family `x : Fin k → ZMod N` of such shifts
  (`exists_good_family488`).
* §3: `EquipDom488` = density range `[α/2, 2α]` on the pieces **plus** the
  Row/C2/G2k tests of Sub441 `two_sided438` for `kernel455` (stated as
  hypothesis, per the task; the moment bounds are the equidistribution
  content).  Modulo `EquipDom488`, `paired_scales488` builds
  `X'_j = S ∩ (x_j + B)`, `W_j = 2·X'_j`, `γ_j = |W_j|/|B|`,
  `m = min_j |X'_j|` and proves *all* fields: `0 < m ≤ |X'_j|`,
  `0 < γ_j ≤ 1`, `exp(-C442g·H) ≤ γ_j`, `α²/2 ≤ γ_j`, `α/2 ≤ γ_j`,
  `X'_j ⊆ S`, `W_j` doubles from `S`, `Z438 ≥ 2^{-k}` (via Sub457
  `terminal_Z455`), `Dom438` (via Sub440 `dom438_arith` with the proved
  `Vol438`), and both volume floors.  No density iteration is used.
* §4: `config488_of_paired`: the resulting configuration from Sub440
  `config438_of_count`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub457Iter

namespace Erdos787Analytic.Sub515Dom

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Definitions -/

/-- Density `α = |S| / N` of `S ⊆ ZMod N`. -/
noncomputable def alpha488 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : ℝ :=
  (S.card : ℝ) / (N : ℝ)

/-- Bohr radius `ρ = k^{-10}` (`k` = config size). -/
noncomputable def rho488 (k : ℕ) : ℝ := ((k : ℝ) ^ 10)⁻¹

/-- Piece of `S` in the translate `x + B`: `S ∩ (x+B) = {s ∈ S | s - x ∈ B}`. -/
def piece488 {N : ℕ} (S B : Finset (ZMod N)) (x : ZMod N) : Finset (ZMod N) :=
  S.filter (fun s => s - x ∈ B)

/-- Density of `S` in the translate `x + B`. -/
noncomputable def dens488 {N : ℕ} (S B : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  ((piece488 S B x).card : ℝ) / (B.card : ℝ)

/-- Pieces indexed by `Fin k` from a shift family `x`. -/
noncomputable def X488 {k N : ℕ} (S B : Finset (ZMod N)) (x : Fin k → ZMod N) :
    Fin k → Finset (ZMod N) :=
  fun j => piece488 S B (x j)

/-- Doubled pieces `W_j = 2·X'_j` (doubling image). -/
noncomputable def W488 {k N : ℕ} (S B : Finset (ZMod N)) (x : Fin k → ZMod N) :
    Fin k → Finset (ZMod N) :=
  fun j => (X488 S B x j).image (fun z => z + z)

/-- Normalising densities `γ_j = |W_j| / |B|` (corrected form; see header). -/
noncomputable def gamma488 {k N : ℕ} (S B : Finset (ZMod N))
    (x : Fin k → ZMod N) : Fin k → ℝ :=
  fun j => ((W488 S B x j).card : ℝ) / (B.card : ℝ)

/-- Good shifts for the unconditional Paley/first-moment bound (§2):
all `t ∈ ZMod N` with `dens_S(t) ≥ α/2` (no membership in `S` claimed). -/
noncomputable def good488 {N : ℕ} [NeZero N] (S B : Finset (ZMod N)) :
    Finset (ZMod N) :=
  Finset.univ.filter (fun t => alpha488 S / 2 ≤ dens488 S B t)

/-- **EquipDom488** (hypothesis package, per the task): density range
`[α/2, 2α]` on each piece, plus the Row/C2/G2k tests of Sub441
`two_sided438` for `kernel455 X' W γ` at bound `Bnd = 2/α` and some even
`p ≥ 2` with `((4·Bnd)^k)^3 ≤ 2^p`.  This is exactly the input of Sub457
`terminal_Z455` apart from the kernel bound `γ_j⁻¹ ≤ 2/α`, which
`paired_scales488` derives from `γ_j ≥ α/2`. -/
def EquipDom488 {k N : ℕ} (B : Finset (ZMod N)) (α : ℝ)
    (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) : Prop :=
  (∀ j, α / 2 ≤ ((X' j).card : ℝ) / (B.card : ℝ) ∧
    ((X' j).card : ℝ) / (B.card : ℝ) ≤ 2 * α) ∧
  ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
    (∀ i j, i < j → ∀ x : ↥(X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 X' W γ i j x)) ∧
    (∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (p + 1)) ∧
    (∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 X' W γ i j) ≤ (2 : ℝ) ^ (k * p))

/-! ## §1. Radius and Bohr volume -/

theorem rho488_pos {k : ℕ} (hk : 0 < k) : 0 < rho488 k := by
  unfold rho488
  exact inv_pos.mpr (pow_pos (by exact_mod_cast hk) 10)

theorem rho488_le_two {k : ℕ} (hk : 1 ≤ k) : rho488 k ≤ 2 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk1R
  unfold rho488
  exact le_trans (inv_le_one_of_one_le₀ h1) (by norm_num)

theorem rho488_le_one {k : ℕ} (hk : 1 ≤ k) : rho488 k ≤ 1 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk1R
  unfold rho488
  exact inv_le_one_of_one_le₀ h1

/-- `exp (-(C442g·H442 k)) ≤ ρ = k^{-10}` for all `k ≥ 1` (no eventuality
needed): `10·log k ≤ 5000·H442 k` since `log k ≤ H442 k`. -/
theorem exp_neg_C442gH_le_rho488 {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(C442g * H442 k)) ≤ rho488 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogkH : Real.log (k : ℝ) ≤ H442 k := log_le_H442 hk
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hexp_eq : Real.exp (-(10 * Real.log (k : ℝ))) = rho488 k := by
    have e1 : Real.exp (10 * Real.log (k : ℝ)) = (k : ℝ) ^ 10 := by
      have h10 : ((10 : ℕ) : ℝ) * Real.log (k : ℝ) = 10 * Real.log (k : ℝ) := by
        norm_num
      rw [← h10, Real.exp_nat_mul, Real.exp_log hkposR]
    unfold rho488
    rw [← e1, Real.exp_neg]
  have hle : -(5000 * H442 k) ≤ -(10 * Real.log (k : ℝ)) := by
    have h10H : (10 : ℝ) * Real.log (k : ℝ) ≤ 5000 * H442 k := by
      have h1 : (10 : ℝ) * Real.log (k : ℝ) ≤ 10 * H442 k :=
        mul_le_mul_of_nonneg_left hlogkH (by norm_num)
      have h2 : (10 : ℝ) * H442 k ≤ 5000 * H442 k := by
        exact mul_le_mul_of_nonneg_right (by norm_num) hHpos.le
      linarith [h1, h2]
    linarith [h10H]
  have hC : C442g * H442 k = 5000 * H442 k := by unfold C442g; ring
  rw [hC, ← hexp_eq]
  exact Real.exp_le_exp.mpr hle

/-- Bohr lower bound at radius `ρ = k^{-10}`, quoted from
`pow_card_mul_le_card_bohrSet`: `(ρ/10)^|Γ| · N ≤ |Bohr(Γ,ρ)|`. -/
theorem bohr488_card_ge {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {Γ : Finset (AddChar (ZMod N) ℂ)} :
    ((rho488 k / 10) ^ Γ.card) * (N : ℝ) ≤
      ((bohrSet Γ (rho488 k)).card : ℝ) := by
  have h := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := rho488 k)
    (rho488_pos (by omega)).le (rho488_le_two hk)
  rw [ZMod.card N] at h
  exact h

/-- Exponential volume cost of `(ρ/10)^|Γ|` at `ρ = k^{-10}`:
`exp (-(10^6·k^10·H^7)) ≤ (ρ/10)^|Γ|/2` and
`exp (-(608000·H²)) ≤ (ρ/10)^|Γ|`, from
`|Γ| ≤ 8000·log k + 24000 ≤ 32000·H` and `-log(ρ/10) = 10·log k + log 10 ≤ 19·H`. -/
theorem exp_bound488 {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000) :
    Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤
      ((rho488 k / 10) ^ Γ.card) / 2 ∧
    Real.exp (-(608000 * (H442 k) ^ 2)) ≤ (rho488 k / 10) ^ Γ.card := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hlogkH : Real.log (k : ℝ) ≤ H442 k := log_le_H442 hk
  have hlogknn : (0 : ℝ) ≤ Real.log (k : ℝ) := Real.log_nonneg hk1R
  have hcardH : (Γ.card : ℝ) ≤ 32000 * H442 k := by
    have h24000 : (24000 : ℝ) ≤ 24000 * H442 k := by
      have h := mul_le_mul_of_nonneg_left hH1 (show (0 : ℝ) ≤ 24000 by norm_num)
      simpa using h
    have h8000 : (8000 : ℝ) * Real.log (k : ℝ) ≤ 8000 * H442 k :=
      mul_le_mul_of_nonneg_left hlogkH (by norm_num)
    linarith [hΓcard, h24000, h8000]
  have ha_pos : (0 : ℝ) < rho488 k / 10 :=
    div_pos (rho488_pos (by omega)) (by norm_num)
  have hlog_eq : Real.log (rho488 k / 10) = -(10 * Real.log (k : ℝ) + Real.log 10) := by
    unfold rho488
    rw [Real.log_div (inv_ne_zero (pow_ne_zero 10 hkposR.ne')) (by norm_num),
      Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hlog10_le : Real.log (10 : ℝ) ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith [h]
  have hlog_lower : -(10 * Real.log (k : ℝ) + 9) ≤ Real.log (rho488 k / 10) := by
    rw [hlog_eq]
    linarith [hlog10_le]
  have hpow_eq : ((rho488 k / 10) ^ Γ.card) =
      Real.exp ((Γ.card : ℝ) * Real.log (rho488 k / 10)) := by
    rw [Real.exp_nat_mul, Real.exp_log ha_pos]
  have hpow_ge : Real.exp (-((Γ.card : ℝ) * (10 * Real.log (k : ℝ) + 9))) ≤
      (rho488 k / 10) ^ Γ.card := by
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlog_lower
      (show (0 : ℝ) ≤ (Γ.card : ℝ) from Nat.cast_nonneg _)
    have e : -((Γ.card : ℝ) * (10 * Real.log (k : ℝ) + 9)) =
        (Γ.card : ℝ) * (-(10 * Real.log (k : ℝ) + 9)) := by ring
    rw [e]
    exact hmul
  have hprod_le : (Γ.card : ℝ) * (10 * Real.log (k : ℝ) + 9) ≤
      608000 * (H442 k) ^ 2 := by
    have hLnn : (0 : ℝ) ≤ 10 * Real.log (k : ℝ) + 9 := by linarith [hlogknn]
    have hLle : 10 * Real.log (k : ℝ) + 9 ≤ 19 * H442 k := by
      have h9 : (9 : ℝ) ≤ 9 * H442 k := by
        have h := mul_le_mul_of_nonneg_left hH1 (show (0 : ℝ) ≤ 9 by norm_num)
        simpa using h
      linarith [hlogkH, h9]
    have hmul := mul_le_mul hcardH hLle hLnn
      (mul_nonneg (by norm_num) hHpos.le)
    calc (Γ.card : ℝ) * (10 * Real.log (k : ℝ) + 9)
        ≤ (32000 * H442 k) * (19 * H442 k) := hmul
      _ = 608000 * (H442 k) ^ 2 := by ring
  have hexp608_le : Real.exp (-(608000 * (H442 k) ^ 2)) ≤
      (rho488 k / 10) ^ Γ.card :=
    le_trans (Real.exp_le_exp.mpr (neg_le_neg hprod_le)) hpow_ge
  refine ⟨?_, hexp608_le⟩
  have hXge : 608000 * (H442 k) ^ 2 + Real.log 2 ≤
      1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    have hk10ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk1R
    have hH7geH2 : (H442 k) ^ 2 ≤ (H442 k) ^ 7 :=
      pow_le_pow_right₀ hH1 (by norm_num)
    have hH2ge1 : (1 : ℝ) ≤ (H442 k) ^ 2 := one_le_pow₀ hH1
    have hstep1 : (H442 k) ^ 2 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
      le_trans hH7geH2 (le_mul_of_one_le_left (pow_nonneg hHpos.le 7) hk10ge1)
    have hstep2 : (1000000 : ℝ) * (H442 k) ^ 2 ≤
        1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
      have h := mul_le_mul_of_nonneg_left hstep1 (show (0 : ℝ) ≤ 1000000 by norm_num)
      calc (1000000 : ℝ) * (H442 k) ^ 2 ≤ 1000000 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := h
        _ = 1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring
    have hlog2le : Real.log 2 ≤ 1 := log_two_le_one442
    have hH2nn : (0 : ℝ) ≤ (H442 k) ^ 2 := pow_nonneg hHpos.le 2
    nlinarith [hstep2, hlog2le, hH2ge1, hH2nn]
  have h2exp : 2 * Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤
      Real.exp (-(608000 * (H442 k) ^ 2)) := by
    have e : 2 * Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) =
        Real.exp (Real.log 2 + (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [e]
    apply Real.exp_le_exp.mpr
    linarith [hXge]
  linarith [h2exp, hexp608_le]

/-! ## §2. Unconditional shift existence (double counting + first moment) -/

theorem alpha488_pos {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSne : S.Nonempty) :
    0 < alpha488 S := by
  unfold alpha488
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hSne)
    (by exact_mod_cast NeZero.pos N)

theorem alpha488_le_one {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    alpha488 S ≤ 1 := by
  have hScard : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  unfold alpha488
  exact div_le_one_of_le₀ hScard (Nat.cast_nonneg _)

theorem alpha488_mul_N {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    alpha488 S * (N : ℝ) = (S.card : ℝ) := by
  unfold alpha488
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem piece488_subset {N : ℕ} {S B : Finset (ZMod N)} {x : ZMod N} :
    piece488 S B x ⊆ S :=
  Finset.filter_subset _ _

theorem mem_piece488 {N : ℕ} {S B : Finset (ZMod N)} {x s : ZMod N} :
    s ∈ piece488 S B x ↔ s ∈ S ∧ s - x ∈ B := by
  simp [piece488]

theorem piece488_card_le {N : ℕ} {S B : Finset (ZMod N)} {x : ZMod N} :
    (piece488 S B x).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn (fun s => s - x)
  · intro s hs
    exact (mem_piece488.mp hs).2
  · intro a _ b _ hab
    have h := congrArg (· + x) hab
    simpa using h

theorem dens488_nonneg {N : ℕ} {S B : Finset (ZMod N)} {x : ZMod N} :
    0 ≤ dens488 S B x := by
  unfold dens488
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem dens488_le_one {N : ℕ} {S B : Finset (ZMod N)} {x : ZMod N} :
    dens488 S B x ≤ 1 := by
  unfold dens488
  exact div_le_one_of_le₀ (by exact_mod_cast piece488_card_le) (Nat.cast_nonneg _)

/-- Double counting: `∑_t |S ∩ (t+B)| = |S|·|B|`. -/
theorem sum_piece488_card {N : ℕ} [NeZero N] (S B : Finset (ZMod N)) :
    (∑ t : ZMod N, (piece488 S B t).card) = S.card * B.card := by
  classical
  have hinner : ∀ s : ZMod N,
      (∑ t : ZMod N, if s - t ∈ B then (1 : ℕ) else 0) = B.card := by
    intro s
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun t _ => s - t)
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · intro a _ b _ hab
      have h2 := congrArg (fun z => s - z) hab
      have e : ∀ y : ZMod N, s - (s - y) = y := fun y => by abel
      rw [e a, e b] at h2
      exact h2
    · intro b hb
      have e : s - (s - b) = b := by abel
      exact ⟨s - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; exact hb⟩, e⟩
  calc (∑ t : ZMod N, (piece488 S B t).card)
      = ∑ t : ZMod N, ∑ s ∈ S, if s - t ∈ B then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        exact Finset.card_filter _ _
    _ = ∑ s ∈ S, ∑ t : ZMod N, if s - t ∈ B then (1 : ℕ) else 0 :=
        Finset.sum_comm
    _ = ∑ _s ∈ S, B.card :=
        Finset.sum_congr rfl fun s _ => hinner s
    _ = S.card * B.card := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Average density: `∑_t dens_S(t) = |S|`, i.e. `𝔼_t dens = α`. -/
theorem sum_dens488 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hBne : B.Nonempty) :
    (∑ t : ZMod N, dens488 S B t) = (S.card : ℝ) := by
  have hB0 : ((B.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hBne).ne'
  have hsumR : (∑ t : ZMod N, ((piece488 S B t).card : ℝ)) =
      (S.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast sum_piece488_card S B
  unfold dens488
  rw [← Finset.sum_div, hsumR, mul_div_cancel_right₀ _ hB0]

/-- **Unconditional good-shift count:** at least `|S|/2` shifts `t ∈ ZMod N`
have `dens_S(t) ≥ α/2` (and all have `dens ≤ 1`).  First-moment argument:
`∑ dens = |S|`, bad shifts contribute `< α/2` each, good shifts `≤ 1` each.
No Fourier/energy input and no `t ∈ S` conclusion. -/
theorem good488_card_ge {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hSne : S.Nonempty) (hBne : B.Nonempty) :
    ((S.card : ℝ)) / 2 ≤ ((good488 S B).card : ℝ) := by
  classical
  have hαpos : 0 < alpha488 S := alpha488_pos hSne
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun t => alpha488 S / 2 ≤ dens488 S B t)
    (f := fun t => dens488 S B t)
  have hgood_le : (∑ t ∈ Finset.univ.filter
        (fun t => alpha488 S / 2 ≤ dens488 S B t), dens488 S B t) ≤
      ((Finset.univ.filter (fun t => alpha488 S / 2 ≤ dens488 S B t)).card : ℝ) := by
    calc (∑ t ∈ Finset.univ.filter (fun t => alpha488 S / 2 ≤ dens488 S B t),
          dens488 S B t)
        ≤ ∑ _t ∈ Finset.univ.filter (fun t => alpha488 S / 2 ≤ dens488 S B t),
            (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => dens488_le_one
      _ = ((Finset.univ.filter
            (fun t => alpha488 S / 2 ≤ dens488 S B t)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbad_le : (∑ t ∈ Finset.univ.filter
        (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t), dens488 S B t) ≤
      (N : ℝ) * (alpha488 S / 2) := by
    have hcardle : ((Finset.univ.filter
          (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t)).card : ℝ) ≤ (N : ℝ) := by
      have h : (Finset.univ.filter
            (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t)).card ≤
          Fintype.card (ZMod N) :=
        Finset.card_le_univ _
      rw [ZMod.card N] at h
      exact_mod_cast h
    calc (∑ t ∈ Finset.univ.filter (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t),
          dens488 S B t)
        ≤ ∑ _t ∈ Finset.univ.filter (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t),
            alpha488 S / 2 :=
          Finset.sum_le_sum fun t ht =>
            le_of_lt (not_le.mp (Finset.mem_filter.mp ht).2)
      _ = ((Finset.univ.filter
            (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t)).card : ℝ) *
            (alpha488 S / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (alpha488 S / 2) :=
          mul_le_mul_of_nonneg_right hcardle (half_pos hαpos).le
  have htotal := sum_dens488 (S := S) hBne
  have hαN : alpha488 S * (N : ℝ) = (S.card : ℝ) := alpha488_mul_N S
  have hkey : (S.card : ℝ) ≤ ((good488 S B).card : ℝ) +
      (N : ℝ) * (alpha488 S / 2) := by
    calc (S.card : ℝ) = ∑ t : ZMod N, dens488 S B t := htotal.symm
      _ = (∑ t ∈ Finset.univ.filter
            (fun t => alpha488 S / 2 ≤ dens488 S B t), dens488 S B t) +
          (∑ t ∈ Finset.univ.filter
            (fun t => ¬ alpha488 S / 2 ≤ dens488 S B t), dens488 S B t) :=
          hsplit.symm
      _ ≤ ((good488 S B).card : ℝ) + (N : ℝ) * (alpha488 S / 2) :=
          add_le_add hgood_le hbad_le
  have hαN2 : (N : ℝ) * (alpha488 S / 2) = ((S.card : ℝ)) / 2 := by
    linarith [hαN]
  linarith [hkey, hαN2]

theorem good488_spec {N : ℕ} [NeZero N] {S B : Finset (ZMod N)} {t : ZMod N}
    (ht : t ∈ good488 S B) :
    alpha488 S / 2 ≤ dens488 S B t ∧ dens488 S B t ≤ 1 := by
  have h := (Finset.mem_filter.mp ht).2
  exact ⟨h, dens488_le_one⟩

/-- **Unconditional good shift family:** if `(k:ℝ) ≤ |S|/2` there is an
injective `x : Fin k → ZMod N` with every `dens_S(x_j) ∈ [α/2, 1]`.
(At the produced threshold `|S|` is enormous, so `k ≤ |S|/2` is expected;
that arithmetic is not discharged here — it is the explicit hypothesis
`hkS`.) -/
theorem exists_good_family488 {N k : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hSne : S.Nonempty) (hBne : B.Nonempty)
    (hkS : (k : ℝ) ≤ (S.card : ℝ) / 2) :
    ∃ x : Fin k → ZMod N, Function.Injective x ∧
      ∀ j, alpha488 S / 2 ≤ dens488 S B (x j) ∧ dens488 S B (x j) ≤ 1 := by
  classical
  have hkcardR : (k : ℝ) ≤ ((good488 S B).card : ℝ) :=
    le_trans hkS (good488_card_ge hSne hBne)
  have hkcard : k ≤ (good488 S B).card := by exact_mod_cast hkcardR
  have hcard_sub : Fintype.card ↥(good488 S B) = (good488 S B).card :=
    Fintype.card_coe _
  have e : ↥(good488 S B) ≃ Fin (good488 S B).card :=
    Fintype.equivFinOfCardEq hcard_sub
  refine ⟨fun j => ((e.symm (Fin.castLE hkcard j) : ↥(good488 S B)) : ZMod N),
    ?_, ?_⟩
  · intro a b hab
    have hsub : e.symm (Fin.castLE hkcard a) = e.symm (Fin.castLE hkcard b) :=
      Subtype.ext hab
    have hfin : Fin.castLE hkcard a = Fin.castLE hkcard b :=
      e.symm.injective hsub
    have hv := congrArg Fin.val hfin
    exact Fin.ext hv
  · intro j
    exact good488_spec (e.symm (Fin.castLE hkcard j)).2

/-! ## §3. Produced Γ and the conditional paired-scales theorem -/

/-- Produced-scale Γ: the `Spec_{1/2}` dissociated basis of Sub505Basis at
`α ≥ 1/(17·Dd(k)^4)`, with `|Γ| ≤ 8000·log k + 24000`. -/
theorem exists_gamma488_produced {N k : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    (hNodd : Odd N) {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000 := by
  have hk1 : 1 ≤ k := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hk1)
  obtain ⟨Γ, -, -, -, -, -, hΓcard⟩ :=
    Sub505Basis.exists_basis486_produced_scale486 hNodd hSne
      (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (by omega : 0 < k)) hDdpos
      hαlow (Sub252MainTerm.log_Dd_le252 hk2)
  exact ⟨Γ, hΓcard⟩

/-- **Paired Dom438 scales modulo `EquipDom488`** (no iteration):
from a shift family `x` whose pieces satisfy `EquipDom488`, the pieces
`X'_j = S ∩ (x_j+B)`, `W_j = 2·X'_j`, `γ_j = |W_j|/|B|`, `m = min|X'_j|`
satisfy every `Dom438`/`Terminal455`-style field (with the volume floors
of header item 3), and `Dom438 X' γ m` itself via Sub440 `dom438_arith`. -/
theorem paired_scales488 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x : Fin k → ZMod N}
    (hEquip : EquipDom488 (bohrSet Γ (rho488 k)) (alpha488 S)
      (X488 S (bohrSet Γ (rho488 k)) x) (W488 S (bohrSet Γ (rho488 k)) x)
      (gamma488 S (bohrSet Γ (rho488 k)) x)) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) := by
  classical
  set B : Finset (ZMod N) := bohrSet Γ (rho488 k) with hBdef
  set α : ℝ := alpha488 S with hαdef
  have hk1 : 1 ≤ k := by omega
  have hαpos : 0 < α := alpha488_pos hSne
  have hαle1 : α ≤ 1 := alpha488_le_one S
  have hρpos : 0 < rho488 k := rho488_pos (by omega)
  have hρle2 : rho488 k ≤ 2 := rho488_le_two hk1
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  obtain ⟨hdensEquip, p, hp2, hpeven, hpL, hrow, hC2, hG2k⟩ := hEquip
  have hX'card_ge : ∀ j, α * (B.card : ℝ) / 2 ≤
      ((X488 S B x j).card : ℝ) := by
    intro j
    have hlow := (hdensEquip j).1
    have hmul := (le_div_iff₀ hBcardpos).mp hlow
    have e : α * (B.card : ℝ) / 2 = (α / 2) * (B.card : ℝ) := by ring
    rw [e]
    exact hmul
  have hWcard : ∀ j, (W488 S B x j).card = (X488 S B x j).card := by
    intro j
    unfold W488
    exact Finset.card_image_of_injective _ (injective_add_self_of_odd hNodd)
  have hγ_ge : ∀ j, α / 2 ≤ gamma488 S B x j := by
    intro j
    show α / 2 ≤ ((W488 S B x j).card : ℝ) / (B.card : ℝ)
    rw [hWcard j]
    exact (hdensEquip j).1
  have hγpos : ∀ j, 0 < gamma488 S B x j :=
    fun j => lt_of_lt_of_le (half_pos hαpos) (hγ_ge j)
  have hγle1 : ∀ j, gamma488 S B x j ≤ 1 := by
    intro j
    show ((W488 S B x j).card : ℝ) / (B.card : ℝ) ≤ 1
    rw [hWcard j]
    exact div_le_one_of_le₀ (by exact_mod_cast piece488_card_le) (Nat.cast_nonneg _)
  have hγsq : ∀ j, α ^ 2 / 2 ≤ gamma488 S B x j := by
    have hα2le : α ^ 2 ≤ α := by
      have h := mul_le_mul_of_nonneg_left hαle1 hαpos.le
      rw [pow_two]
      simpa using h
    intro j
    have h1 : α ^ 2 / 2 ≤ α / 2 := by linarith [hα2le]
    exact le_trans h1 (hγ_ge j)
  have hγexp : ∀ j, Real.exp (-(C442g * H442 k)) ≤ gamma488 S B x j := by
    have hlogαinv : Real.log α⁻¹ ≤ 4000 * H442 k :=
      log_alpha_inv_le442 hk2 hαlow
    rw [Real.log_inv] at hlogαinv
    have hexp4000 : Real.exp (-(4000 * H442 k)) ≤ α := by
      have h1 : -(4000 * H442 k) ≤ Real.log α := by linarith [hlogαinv]
      calc Real.exp (-(4000 * H442 k)) ≤ Real.exp (Real.log α) :=
            Real.exp_le_exp.mpr h1
        _ = α := Real.exp_log hαpos
    have h5000 : Real.exp (-(5000 * H442 k)) ≤ α / 2 := by
      have e : Real.exp (-(5000 * H442 k)) =
          Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h1000 : Real.exp (-(1000 * H442 k)) ≤ 1 / 2 := by
        have hle : -(1000 * H442 k) ≤ -Real.log 2 := by
          have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
          linarith [log_two_le_one442, hH1]
        calc Real.exp (-(1000 * H442 k)) ≤ Real.exp (-Real.log 2) :=
              Real.exp_le_exp.mpr hle
          _ = 1 / 2 := by
              rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
      calc Real.exp (-(5000 * H442 k))
          = Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := e
        _ ≤ α * (1 / 2) :=
            mul_le_mul hexp4000 h1000 (Real.exp_pos _).le hαpos.le
        _ = α / 2 := by ring
    have hC : C442g * H442 k = 5000 * H442 k := by unfold C442g; ring
    intro j
    rw [hC]
    exact le_trans h5000 (hγ_ge j)
  have hXS : ∀ i, X488 S B x i ⊆ S := fun i => piece488_subset
  have hWS : ∀ j, ∀ w ∈ W488 S B x j, ∃ z ∈ S, w = z + z := by
    intro j w hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
    exact ⟨z, hXS j hz, hzw.symm⟩
  set cardsFin : Finset ℕ := Finset.univ.image (fun j => (X488 S B x j).card)
    with hcardsdef
  have hne : cardsFin.Nonempty := by
    refine ⟨(X488 S B x ⟨0, by omega⟩).card, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  set m : ℕ := cardsFin.min' hne with hmdef
  obtain ⟨j0, -, hj0eq⟩ := Finset.mem_image.mp (Finset.min'_mem cardsFin hne)
  have hm_le : ∀ i, m ≤ (X488 S B x i).card := by
    intro i
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hmpos : 0 < m := by
    have hcardpos : (0 : ℝ) < ((X488 S B x j0).card : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < α * (B.card : ℝ) / 2)
        (hX'card_ge j0)
    have hnat : 0 < (X488 S B x j0).card := by exact_mod_cast hcardpos
    omega
  have hm_ge : α * (B.card : ℝ) / 2 ≤ (m : ℝ) := by
    have hm_eq : m = (X488 S B x j0).card := hmdef.trans hj0eq.symm
    rw [hm_eq]
    exact_mod_cast hX'card_ge j0
  have hBcard_ge : ((rho488 k / 10) ^ Γ.card) * (N : ℝ) ≤ (B.card : ℝ) :=
    bohr488_card_ge hk1
  obtain ⟨hexpBnd, hexp608⟩ := exp_bound488 (N := N) hk1 hΓcard
  have hVol : Vol438 1000000 α k N m := by
    unfold Vol438
    have hexp1 := hexpBnd
    unfold H442 at hexp1
    calc (N : ℝ) * α * Real.exp (-(1000000 * (k : ℝ) ^ 10 *
            (Real.log (2 * (k : ℝ)) + 1) ^ 7))
        ≤ (N : ℝ) * α * (((rho488 k / 10) ^ Γ.card) / 2) :=
          mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
      _ = α * (((rho488 k / 10) ^ Γ.card) * (N : ℝ)) / 2 := by ring
      _ ≤ α * (B.card : ℝ) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBcard_ge hαpos.le) (by norm_num)
      _ ≤ (m : ℝ) := hm_ge
  have hVol608 : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤
      (m : ℝ) := by
    have h2 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤ (B.card : ℝ) := by
      have hle1 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤
          (N : ℝ) * ((rho488 k / 10) ^ Γ.card) :=
        mul_le_mul_of_nonneg_left hexp608 (Nat.cast_nonneg _)
      have hle2 : (N : ℝ) * ((rho488 k / 10) ^ Γ.card) =
          ((rho488 k / 10) ^ Γ.card) * (N : ℝ) := by ring
      exact le_trans hle1 (hle2 ▸ hBcard_ge)
    have hle3 : α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) ≤
        α * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_left h2 hαpos.le
    have e : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 =
        α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2 := by ring
    rw [e]
    calc α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2
        ≤ α * (B.card : ℝ) / 2 :=
          div_le_div_of_nonneg_right hle3 (by norm_num)
      _ ≤ (m : ℝ) := hm_ge
  have hDom : Dom438 (X488 S B x) (gamma488 S B x) m :=
    dom438_arith 1000000 (by norm_num) hk2 hmpos hm_le hVol hαlow hαle1
      hγsq hthr
  have hX'ne : ∀ i, (X488 S B x i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le hmpos (hm_le i))
  have hBnd1 : (1 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]
    linarith [hαle1, hαpos]
  have hγB : ∀ j, (gamma488 S B x j)⁻¹ ≤ 2 / α := by
    intro j
    have h := inv_anti₀ (half_pos hαpos) (hγ_ge j)
    rwa [inv_div] at h
  have hFB : ∀ i j, i < j → ∀ (x_1 : ↥(X488 S B x i)) (y : ↥(X488 S B x j)),
      0 ≤ kernel455 (X488 S B x) (W488 S B x) (gamma488 S B x) i j x_1 y ∧
        kernel455 (X488 S B x) (W488 S B x) (gamma488 S B x) i j x_1 y ≤
          2 / α :=
    kernel455_bounds455 (X' := X488 S B x) (W := W488 S B x) (N := N)
      hBnd1 hγB hγpos
  have hZ : 1 / (2 : ℝ) ^ k ≤ Z438 (X488 S B x) (W488 S B x) (gamma488 S B x) :=
    terminal_Z455 hX'ne hBnd1 hp2 hpeven hpL hFB hrow hC2 hG2k
  refine ⟨X488 S B x, W488 S B x, gamma488 S B x, m, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

/-! ## §4. Configuration corollary -/

/-- Configuration from the paired scales: Sub440 `config438_of_count`
applied to the `paired_scales488` bundle. -/
theorem config488_of_paired {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x : Fin k → ZMod N}
    (hEquip : EquipDom488 (bohrSet Γ (rho488 k)) (alpha488 S)
      (X488 S (bohrSet Γ (rho488 k)) x) (W488 S (bohrSet Γ (rho488 k)) x)
      (gamma488 S (bohrSet Γ (rho488 k)) x)) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z := by
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, -, -, -, hXS, hWS, hZ, hDom, -,
    -, -⟩ :=
    paired_scales488 hk2 hNodd hSne hαlow hthr hΓcard hEquip
  exact config438_of_count hmpos hmle hγpos hXS hWS hZ hDom

#print axioms exp_neg_C442gH_le_rho488
#print axioms exp_bound488
#print axioms sum_piece488_card
#print axioms good488_card_ge
#print axioms exists_good_family488
#print axioms exists_gamma488_produced
#print axioms paired_scales488
#print axioms config488_of_paired

end
end Erdos787Analytic.Sub515Dom
