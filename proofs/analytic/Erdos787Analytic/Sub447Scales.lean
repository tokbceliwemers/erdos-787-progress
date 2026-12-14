import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub285Km7
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BohrRegular

/-!
# Sub442 (scratch): nested paired scales, `γ_j` bounds, corrected volume, Dom442

Scratch only: `C:\Temp\opencode\sub442_scales.lean` (+ report
`C:\Temp\opencode\sub442_scales.md`). No edits to `proofs/`, `verify_all.py`,
`README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`, no `lake build`.
Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub442_scales.lean`.

Sources read: `C:\Temp\Erdos787Handoff435.md` §3–§4;
`Sub440Config` (`Dom438`/`Vol438`/`Gain438`/`ledger438` verbatim, reused below);
`Sub439C2Audit` (`perstep_improved438`, `rank_total_improved438`, and the
`γ_j ≥ α²/2`-form gap — replaced here by the `exp(-C·H)` form `gamma442`);
in-tree regularity `BohrRegular.exists_isRegularBohr_dilate` and
`BohrSets.pow_card_mul_le_card_bohrSet` / `BohrCovering.card_bohrSet_two_mul_le`;
paper `luna_1_15_integrated_proof_2026-12-04.md` §1 (paired scales, eqs. (2)–(5))
and `luna_1_13_proof_2026-12-10.md` §§1–2, 5–6 (nested scales, width accounting).

What is proved here (namespace `Erdos787Analytic.Sub447Scales`):

* `initial442`: the whole-group initial scales (`Γ_i = ∅`, `ρ_i = 1`), which is
  literally the luna §1 construction at the first step (`Γ⁺ = ∅` when the old
  Bohr set is the whole group): nested (equal) regular sets, density `α ≥ α/2`
  in each, rank `0`, volume `N`.
* `initial442_of_data`: the faithful luna §1 form at a general step, *modulo*
  the paired-good translate conclusion (luna eq. (4), weakened to density
  `α/2` in `B_i` and in `Bohr(Γ,ρ_i/2)`): given widths `σ_i` (regular dilates,
  supplied e.g. successively by `exists_regular_dilate442`,
  `BohrRegular.exists_isRegularBohr_dilate`), nestedness is `bohrSet_mono` and
  the volume bound is `pow_card_mul_le_card_bohrSet` with the radius/rank
  hypotheses. The translate-averaging probability step (luna eqs. (2)–(3)) is
  NOT formalized; it is exactly the hypotheses `hdens`/`hdens_half`.
* `gamma442`: `γ_j := |W_j|/|B_j|`, `W_j = 2·(S ∩ (B_j/2))` here
  (`W442`/`gammaVal442`, `B/2 := {x | x+x ∈ B}`), satisfies
  `exp(-C442g·H) ≤ γ_j` and `log γ_j⁻¹ ≤ C442g·H` with `C442g = 5000`,
  from density `≥ α/2` in `Bohr(Γ_j, ρ_j/2)`, the inclusion
  `Bohr(Γ_j, ρ_j/2) ⊆ B_j/2`, injectivity of doubling for odd `N`
  (`injective_add_self_of_odd`, TuranConflict), and the covering ratio
  `|Bohr(Γ,ρ)| ≤ 10^{|Γ|}·|Bohr(Γ,ρ/2)|` (`card_bohrSet_two_mul_le`) with rank
  `|Γ_j| ≤ C442·H`, `C442 = 100`, and `log α⁻¹ ≤ 4000·H` (Sub252
  `log_Dd_le252`). NOTE: `{x | 2x ∈ Bohr(Γ,ρ)}` is *not* equal to
  `Bohr(Γ,ρ/2)` in general (only `⊇`); the proof uses the inclusion plus
  `|B/2| = |B|` (doubling bijection), not equality.
* `vol442`: modulo `RankStep442` (per-step rank increment
  `≤ C2·k^5·H^2`, the bound posited in the assignment; see the report for the
  discrepancy with Sub439's proved `perstep_improved438` bound `C·k^8·H^6`,
  reproduced here as `perstep_improved442`), additive log-volume costs
  `cost_n ≤ rank_n^2`, and the ledger steps bound, the terminal carrier size is
  `≥ N·α·exp(-C442c·k^12·H^5)`. The abstract iteration is `iter_exp442`.
* `dom442`: `Dom438` (Sub440Config, verbatim) from `Vol442` + `gamma442` at
  threshold `oneThirteenthThreshold C442d k`, `C442d = Cvol + Cγ + 10000`;
  `k^12·H^5 + k^2·H + log(1/α)` is absorbed by `k^13·H^9`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub91SamplerGlue

namespace Erdos787Analytic.Sub447Scales

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Constants and `H442` -/

/-- `H = log (2k) + 1` (handoff §4), as in `oneThirteenthThreshold`. -/
noncomputable def H442 (k : ℕ) : ℝ := Real.log (2 * (k : ℝ)) + 1

/-- Rank constant for the initial scales: `|Γ_i| ≤ C442 · H`. -/
def C442 : ℝ := 100

/-- Gamma constant: `γ_j ≥ exp (-C442g · H)`, `log γ_j⁻¹ ≤ C442g · H`. -/
def C442g : ℝ := 5000

/-- Volume constant for the initial Bohr sets: `|B_i| ≥ N · exp (-C442vol · H²)`. -/
def C442vol : ℝ := 20000

theorem H442_ge_one (k : ℕ) : 1 ≤ H442 k := by
  unfold H442
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h0 : 0 ≤ Real.log (2 * (k : ℝ)) :=
      Real.log_nonneg (by linarith)
    linarith

theorem H442_pos (k : ℕ) : 0 < H442 k := lt_of_lt_of_le one_pos (H442_ge_one k)

theorem log_le_H442 {k : ℕ} (hk : 1 ≤ k) : Real.log (k : ℝ) ≤ H442 k := by
  unfold H442
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log hkpos (show (k : ℝ) ≤ 2 * (k : ℝ) by linarith)
  linarith

theorem log_two_le_one442 : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2e
  rwa [Real.log_exp] at h

/-- `log α⁻¹ ≤ 4000·H` from `α ≥ 1/(17·Dd(k)^4)`, via Sub252 `log_Dd_le252`
    (`log Dd ≤ 250·log k + 700`) — same computation as in
    `Sub440Config.dom438_arith`. -/
theorem log_alpha_inv_le442 {k : ℕ} {α : ℝ} (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    Real.log α⁻¹ ≤ 4000 * H442 k := by
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
    Sub69MdblBound.one_le_Dd (by omega)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k := lt_of_lt_of_le one_pos hDd1
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hαlow
  have hlog17 : Real.log 17 ≤ 5 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h17le : (17 : ℝ) ≤ Real.exp 5 := by
      calc (17 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 17) h17le
    rwa [Real.log_exp] at h
  have hlogDd : Real.log (Sub69MdblBound.Dd k) ≤
      250 * Real.log (k : ℝ) + 700 :=
    Sub252MainTerm.log_Dd_le252 hk2
  have hαge : (17 * (Sub69MdblBound.Dd k) ^ 4)⁻¹ ≤ α := by
    rwa [one_div] at hαlow
  have h17pos : (0 : ℝ) < 17 * (Sub69MdblBound.Dd k) ^ 4 := by positivity
  have hlogαge : -Real.log (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ Real.log α := by
    have h := Real.log_le_log (inv_pos.mpr h17pos) hαge
    rwa [Real.log_inv] at h
  have hlog17Dd : Real.log (17 * (Sub69MdblBound.Dd k) ^ 4) =
      Real.log 17 + 4 * Real.log (Sub69MdblBound.Dd k) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
    push_cast
    ring
  have hlogkH : Real.log (k : ℝ) ≤ H442 k := log_le_H442 (by omega)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  rw [Real.log_inv]
  linarith

/-! ## §1. Halving, doubling, and the `γ_j` bound -/

/-- The half-dilate `{x | x + x ∈ B}` (`B/2` in luna §1 notation). -/
def half442 {N : ℕ} [NeZero N] (B : Finset (ZMod N)) : Finset (ZMod N) :=
  Finset.univ.filter (fun x => x + x ∈ B)

theorem mem_half442 {N : ℕ} [NeZero N] {B : Finset (ZMod N)} {x : ZMod N} :
    x ∈ half442 B ↔ x + x ∈ B := by
  simp [half442]

/-- `W_j = 2·(S ∩ (B_j/2))`. -/
def W442 {N : ℕ} [NeZero N] (S B : Finset (ZMod N)) : Finset (ZMod N) :=
  (S ∩ half442 B).image (fun x => x + x)

/-- `γ_j = |W_j| / |B_j|`. -/
noncomputable def gammaVal442 {N : ℕ} [NeZero N] (S B : Finset (ZMod N)) : ℝ :=
  ((W442 S B).card : ℝ) / (B.card : ℝ)

theorem card_W442 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S B : Finset (ZMod N)) :
    (W442 S B).card = (S ∩ half442 B).card := by
  unfold W442
  exact Finset.card_image_of_injective _
    (injective_add_self_of_odd hNodd)

theorem card_half442 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (B : Finset (ZMod N)) :
    (half442 B).card = B.card := by
  have hinj := injective_add_self_of_odd (N := N) hNodd
  have hbij : Function.Bijective (fun z : ZMod N => z + z) :=
    hinj.bijective_of_finite
  refine Finset.card_bij (fun x _ => x + x) ?_ ?_ ?_
  · intro x hx
    exact mem_half442.mp hx
  · intro x _ y _ h
    exact hinj h
  · intro y hy
    obtain ⟨x, hx⟩ := hbij.2 y
    have hx2 : x + x = y := hx
    refine ⟨x, mem_half442.mpr ?_, hx2⟩
    rw [hx2]
    exact hy

/-- `Bohr(Γ, ρ/2) ⊆ {x | 2x ∈ Bohr(Γ, ρ)}`: since
    `‖γ(2x) - 1‖ = ‖γx - 1‖·‖γx + 1‖ ≤ 2‖γx - 1‖`. -/
theorem bohrSet_half_subset_half442 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} :
    bohrSet Γ (ρ / 2) ⊆ half442 (bohrSet Γ ρ) := by
  intro x hx
  rw [mem_bohrSet] at hx
  rw [mem_half442, mem_bohrSet]
  intro γ hγ
  have h := hx γ hγ
  have hρnn : 0 ≤ ρ / 2 := le_trans (norm_nonneg _) h
  have hsum : ‖γ x + 1‖ ≤ 2 := by
    calc ‖γ x + 1‖ ≤ ‖γ x‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  have heq : γ x * γ x - 1 = (γ x - 1) * (γ x + 1) := by ring
  calc ‖γ (x + x) - 1‖ = ‖(γ x - 1) * (γ x + 1)‖ := by
        rw [AddChar.map_add_eq_mul, heq]
    _ = ‖γ x - 1‖ * ‖γ x + 1‖ := norm_mul _ _
    _ ≤ (ρ / 2) * 2 :=
        mul_le_mul h hsum (norm_nonneg _) hρnn
    _ = ρ := by ring

/-- Covering ratio at half width: `|Bohr(Γ,ρ)| ≤ 10^{|Γ|}·|Bohr(Γ,ρ/2)|`
    (`BohrCovering.card_bohrSet_two_mul_le` at `ρ/2`). -/
theorem card_bohr_le_half442 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ((bohrSet Γ ρ).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ) := by
  have h := card_bohrSet_two_mul_le (Γ := Γ) (ρ := ρ / 2)
    (by linarith) (by linarith)
  rwa [show (2 : ℝ) * (ρ / 2) = ρ by ring] at h

/-- Single-scale `γ` bound: density `≥ α/2` in `Bohr(Γ,ρ/2)` gives
    `γ ≥ (α/2)/10^{|Γ|}`. -/
theorem gamma_ge_of_half_density442 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ α : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hα0 : 0 ≤ α)
    (hdens : (α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((S ∩ bohrSet Γ (ρ / 2)).card : ℝ)) :
    (α / 2) / (10 : ℝ) ^ Γ.card ≤ gammaVal442 S (bohrSet Γ ρ) := by
  have hBpos : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hsub : S ∩ bohrSet Γ (ρ / 2) ⊆ S ∩ half442 (bohrSet Γ ρ) :=
    Finset.inter_subset_inter le_rfl bohrSet_half_subset_half442
  have hnum1 : ((S ∩ bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((S ∩ half442 (bohrSet Γ ρ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hnum : (α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((W442 S (bohrSet Γ ρ)).card : ℝ) := by
    rw [card_W442 hNodd]
    exact le_trans hdens hnum1
  have hratio := card_bohr_le_half442 (Γ := Γ) (ρ := ρ) hρ0 hρ2
  unfold gammaVal442
  rw [div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) _) hBpos]
  calc (α / 2) * ((bohrSet Γ ρ).card : ℝ)
      ≤ (α / 2) * ((10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by linarith [hα0])
    _ = (10 : ℝ) ^ Γ.card * ((α / 2) * ((bohrSet Γ (ρ / 2)).card : ℝ)) := by ring
    _ ≤ (10 : ℝ) ^ Γ.card * ((W442 S (bohrSet Γ ρ)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hnum (pow_nonneg (by norm_num) _)
    _ = ((W442 S (bohrSet Γ ρ)).card : ℝ) * (10 : ℝ) ^ Γ.card := by ring

/-! ## §2. Initial nested paired scales -/

/-- Properties of a nested paired initial scale family. -/
def Initial442Props442 {k N : ℕ} [NeZero N] (Γv : Fin k → Finset (AddChar (ZMod N) ℂ))
    (ρv : Fin k → ℝ) (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  (∀ i, 0 < ρv i) ∧ (∀ i, ρv i ≤ 2) ∧
  (∀ i, IsRegularBohr (Γv i) (ρv i)) ∧
  (∀ i, ((Γv i).card : ℝ) ≤ C442 * H442 k) ∧
  (∀ i, Real.exp (-(C442 * H442 k)) ≤ ρv i) ∧
  (∀ i j : Fin k, i ≤ j → bohrSet (Γv i) (ρv i) ⊆ bohrSet (Γv j) (ρv j)) ∧
  (∀ i, (α / 2) * ((bohrSet (Γv i) (ρv i)).card : ℝ) ≤
    ((S ∩ bohrSet (Γv i) (ρv i)).card : ℝ)) ∧
  (∀ i, (α / 2) * ((bohrSet (Γv i) (ρv i / 2)).card : ℝ) ≤
    ((S ∩ bohrSet (Γv i) (ρv i / 2)).card : ℝ)) ∧
  (∀ i, (N : ℝ) * Real.exp (-(C442vol * (H442 k) ^ 2)) ≤
    ((bohrSet (Γv i) (ρv i)).card : ℝ))

/-- `initial442` data: nested regular Bohr sets `B_0 ⊆ … ⊆ B_{k-1}` with
    rank/radius/volume bounds and carrier densities `≥ α/2` in `B_i` and in
    the half-width Bohr set. -/
def Initial442 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
    Initial442Props442 Γv ρv S α

/-- One regular dilate below `lamρ` (in-tree `BohrRegular` Lemma B.10 form):
    `∃ σ ∈ [lamρ/2, lamρ]`, `IsRegularBohr Γ σ`. -/
theorem exists_regular_dilate442 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ lam : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ σ : ℝ, lam * ρ / 2 ≤ σ ∧ σ ≤ lam * ρ ∧ IsRegularBohr Γ σ := by
  have hlamρ0 : 0 < lam * ρ := mul_pos hlam0 hρ0
  have hlamρ2 : lam * ρ ≤ 2 := by
    calc lam * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hlam1 hρ0.le
      _ = ρ := one_mul _
      _ ≤ 2 := hρ2
  obtain ⟨σ, h1, h2, h3⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ) (ρ := lam * ρ) hlamρ0 hlamρ2
  exact ⟨σ, h1, h2, h3⟩

/-- Volume of one initial Bohr set from radius `≥ exp(-C442·H)` and rank
    `≤ C442·H`: `|B| ≥ (σ/10)^{|Γ|}·N ≥ N·exp(-C442vol·H²)`
    (`BohrSets.pow_card_mul_le_card_bohrSet`). -/
theorem vol_bohr_ge442 {k N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2)
    (hσlow : Real.exp (-(C442 * H442 k)) ≤ σ)
    (hrank : (Γ.card : ℝ) ≤ C442 * H442 k) :
    (N : ℝ) * Real.exp (-(C442vol * (H442 k) ^ 2)) ≤
      ((bohrSet Γ σ).card : ℝ) := by
  set H : ℝ := H442 k with hHdef
  have hH1 : 1 ≤ H := H442_ge_one k
  have hHnn : 0 ≤ H := by linarith
  have hσlow100 : Real.exp (-(100 * H)) ≤ σ := hσlow
  have hrank100 : (Γ.card : ℝ) ≤ 100 * H := hrank
  have hcard := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := σ) hσ0 hσ2
  have hNcard : (Fintype.card (ZMod N) : ℝ) = (N : ℝ) := by
    rw [ZMod.card N]
  -- `exp (-103H) ≤ σ/10`, using `log 10 < 5/2` (`BohrRegular.log_ten_lt`).
  have h10le3 : (10 : ℝ) ≤ Real.exp 3 := by
    have hlt : Real.log 10 < 3 :=
      lt_of_lt_of_le log_ten_lt (by norm_num)
    have h10eq : (10 : ℝ) = Real.exp (Real.log 10) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 10)).symm
    rw [h10eq]
    exact (Real.exp_lt_exp.mpr hlt).le
  have h10le : Real.exp (-(103 * H)) ≤ σ / 10 := by
    calc Real.exp (-(103 * H))
        = Real.exp (-(100 * H)) * Real.exp (-(3 * H)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(100 * H)) * Real.exp (-3) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith : -(3 * H) ≤ -3))
            (Real.exp_pos _).le
      _ = Real.exp (-(100 * H)) / Real.exp 3 := by
          rw [Real.exp_neg (100 * H), Real.exp_neg (3 : ℝ), div_eq_mul_inv]
      _ ≤ Real.exp (-(100 * H)) / 10 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h10le3
      _ ≤ σ / 10 := by
          rw [div_eq_mul_inv σ 10,
            div_eq_mul_inv (Real.exp (-(100 * H))) 10]
          exact mul_le_mul_of_nonneg_right hσlow100 (by positivity)
  have hpow : (Real.exp (-(103 * H))) ^ Γ.card ≤ (σ / 10) ^ Γ.card :=
    pow_le_pow_left₀ (Real.exp_pos _).le h10le _
  have hexp_eq : (Real.exp (-(103 * H))) ^ Γ.card =
      Real.exp (-(((Γ.card : ℝ)) * (103 * H))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_ge : Real.exp (-(20000 * H ^ 2)) ≤
      (Real.exp (-(103 * H))) ^ Γ.card := by
    rw [hexp_eq]
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ (100 * H - (Γ.card : ℝ)) * (103 * H) :=
      mul_nonneg (by linarith [hrank100]) (mul_nonneg (by norm_num) hHnn)
    nlinarith [hnn, sq_nonneg H]
  have hexppow : Real.exp (-(20000 * H ^ 2)) ≤ (σ / 10) ^ Γ.card :=
    le_trans hexp_ge hpow
  show (N : ℝ) * Real.exp (-(20000 * H ^ 2)) ≤ ((bohrSet Γ σ).card : ℝ)
  calc (N : ℝ) * Real.exp (-(20000 * H ^ 2))
      ≤ (N : ℝ) * (σ / 10) ^ Γ.card :=
        mul_le_mul_of_nonneg_left hexppow (Nat.cast_nonneg _)
    _ = (σ / 10) ^ Γ.card * (Fintype.card (ZMod N) : ℝ) := by
        rw [hNcard]
        ring
    _ ≤ ((bohrSet Γ σ).card : ℝ) := hcard

/-- Luna §1 paired scales at a general step, modulo the paired-good
    translate densities `hdens`/`hdens_half` (luna eq. (4) weakened to
    `α/2`). Widths `σ` are assumed regular, nested-ordered, with the rank
    and radius bounds; successive regular dilates are supplied by
    `exists_regular_dilate442`. -/
theorem initial442_of_data {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    {Γplus : Finset (AddChar (ZMod N) ℂ)} {σ : Fin k → ℝ}
    (hσpos : ∀ i, 0 < σ i) (hσ2 : ∀ i, σ i ≤ 2)
    (hσmono : ∀ i j : Fin k, i ≤ j → σ i ≤ σ j)
    (hreg : ∀ i, IsRegularBohr Γplus (σ i))
    (hrank : (Γplus.card : ℝ) ≤ C442 * H442 k)
    (hσlow : ∀ i, Real.exp (-(C442 * H442 k)) ≤ σ i)
    (hdens : ∀ i, (α / 2) * ((bohrSet Γplus (σ i)).card : ℝ) ≤
      ((S ∩ bohrSet Γplus (σ i)).card : ℝ))
    (hdens_half : ∀ i, (α / 2) * ((bohrSet Γplus (σ i / 2)).card : ℝ) ≤
      ((S ∩ bohrSet Γplus (σ i / 2)).card : ℝ)) :
    Initial442 (k := k) (N := N) S α := by
  refine ⟨fun _ => Γplus, σ, ?_⟩
  refine ⟨hσpos, hσ2, hreg, fun _ => hrank, hσlow, ?_, hdens, hdens_half, ?_⟩
  · intro i j hij
    exact bohrSet_mono (hσmono i j hij)
  · intro i
    exact vol_bohr_ge442 (hσpos i).le (hσ2 i) (hσlow i) hrank

/-- `initial442` (whole-group form): for `S ⊆ ZMod N` of density
    `α = |S|/N` (any `α`, in particular `α ≥ 1/(17·Dd(k)^4)`), there are
    nested regular Bohr sets `B_0 ⊆ … ⊆ B_{k-1}` — here all equal to the
    whole group (`Γ_i = ∅`, `ρ_i = 1`, the luna §1 case `Γ⁺ = ∅`) — of rank
    `0 ≤ C442·H`, radius `1 ≥ exp(-C442·H)`, carrier density `α ≥ α/2` in
    each `B_i` and in `Bohr(Γ_i, ρ_i/2) = whole group`, and volume `N`. -/
theorem initial442 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hαeq : α = (S.card : ℝ) / (N : ℝ)) :
    Initial442 (k := k) (N := N) S α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hB1 : bohrSet (∅ : Finset (AddChar (ZMod N) ℂ)) 1 = Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hBh : bohrSet (∅ : Finset (AddChar (ZMod N) ℂ)) (1 / 2) = Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hαN : (α / 2) * (N : ℝ) = (S.card : ℝ) / 2 := by
    calc (α / 2) * (N : ℝ) = ((S.card : ℝ) / (N : ℝ)) * (N : ℝ) / 2 := by
          rw [hαeq]; ring
      _ = (S.card : ℝ) / 2 := by
          rw [div_mul_cancel₀ (S.card : ℝ) hNne]
  refine ⟨fun _ => ∅, fun _ => 1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    norm_num
  · intro i
    dsimp only
    norm_num
  · intro i δ hδ0 hδle
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hδle
    exact absurd hδle (not_le.mpr hδ0)
  · intro i
    have hH1 : 1 ≤ H442 k := H442_ge_one k
    unfold C442
    simp
    linarith
  · intro i
    dsimp only
    have hnn : 0 ≤ C442 * H442 k := by
      have hHnn : 0 ≤ H442 k :=
        le_trans zero_le_one (H442_ge_one k)
      unfold C442
      exact mul_nonneg (by norm_num) hHnn
    have hle : Real.exp (-(C442 * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    simpa using hle
  · intro i j _
    dsimp only
    rw [hB1]
  · intro i
    dsimp only
    rw [hB1, Finset.inter_univ, Finset.card_univ, ZMod.card N, hαN]
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  · intro i
    dsimp only
    rw [hBh, Finset.inter_univ,
      Finset.card_univ, ZMod.card N, hαN]
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  · intro i
    dsimp only
    rw [hB1, Finset.card_univ, ZMod.card N]
    have hnn : 0 ≤ C442vol * (H442 k) ^ 2 := by
      unfold C442vol
      positivity
    have hexp1 : Real.exp (-(C442vol * (H442 k) ^ 2)) ≤ 1 := by
      have hle : Real.exp (-(C442vol * (H442 k) ^ 2)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by linarith)
      simpa using hle
    calc (N : ℝ) * Real.exp (-(C442vol * (H442 k) ^ 2))
        ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp1 hNpos.le
      _ = (N : ℝ) := mul_one _

/-! ## §3. `gamma442` -/

/-- `gamma442`: for odd `N`, `k ≥ 2`, `α ≥ 1/(17·Dd(k)^4)`, and initial
    nested paired scales (`initial442`), every
    `γ_j = |W_j|/|B_j|` with `W_j = 2·(S ∩ (B_j/2))` satisfies
    `exp(-C442g·H) ≤ γ_j` and `log γ_j⁻¹ ≤ C442g·H`, `C442g = 5000`.
    Constants: `(α/2)/10^{|Γ_j|} ≤ γ_j` with `|Γ_j| ≤ 100·H`,
    `log α⁻¹ ≤ 4000·H`, `log 10 < 5/2 ≤ 3` (`BohrRegular.log_ten_lt`),
    `log 2 ≤ 1`, whence `log γ_j ≥ -(4000H + 1 + 300H) ≥ -5000H`. -/
theorem gamma442 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hNodd : Odd N) (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α)
    (hα1 : α ≤ 1)
    (hInit : Initial442 (k := k) (N := N) S α) :
    ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
      Initial442Props442 Γv ρv S α ∧
      ∀ j, Real.exp (-(C442g * H442 k)) ≤
          gammaVal442 S (bohrSet (Γv j) (ρv j)) ∧
        Real.log (gammaVal442 S (bohrSet (Γv j) (ρv j)))⁻¹ ≤
          C442g * H442 k := by
  obtain ⟨Γv, ρv, hρ0, hρ2, hreg, hrank, hσlow, hnest, hdens, hdenshalf,
    hvol⟩ := hInit
  refine ⟨Γv, ρv, ⟨hρ0, hρ2, hreg, hrank, hσlow, hnest, hdens, hdenshalf,
    hvol⟩, ?_⟩
  have hCg : C442g = 5000 := rfl
  rw [hCg]
  intro j
  set H : ℝ := H442 k with hHdef
  have hH1 : 1 ≤ H := H442_ge_one k
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
    Sub69MdblBound.one_le_Dd (by omega)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k := lt_of_lt_of_le one_pos hDd1
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hαlow
  have hrankj : ((Γv j).card : ℝ) ≤ 100 * H := hrank j
  have hγge0 := gamma_ge_of_half_density442 hNodd (hρ0 j) (hρ2 j)
    hαpos.le (hdenshalf j)
  have hlogαinv : Real.log α⁻¹ ≤ 4000 * H :=
    log_alpha_inv_le442 hk2 hαlow
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one442
  have hlog10 : Real.log 10 ≤ 3 :=
    le_trans (le_of_lt log_ten_lt) (by norm_num)
  have hrnn : (0 : ℝ) ≤ ((Γv j).card : ℝ) := Nat.cast_nonneg _
  have hterm : ((Γv j).card : ℝ) * Real.log 10 ≤ 300 * H := by
    calc ((Γv j).card : ℝ) * Real.log 10
        ≤ ((Γv j).card : ℝ) * 3 :=
          mul_le_mul_of_nonneg_left hlog10 hrnn
      _ ≤ (100 * H) * 3 :=
          mul_le_mul_of_nonneg_right hrankj (by norm_num)
      _ = 300 * H := by ring
  have hlogα2 : Real.log (α / 2) = -(Real.log 2 + Real.log α⁻¹) := by
    rw [Real.log_div hαpos.ne' (by norm_num), Real.log_inv]
    ring
  have hposRHS : 0 < (α / 2) / (10 : ℝ) ^ ((Γv j).card) := by
    apply div_pos (by linarith [hαpos])
    exact pow_pos (by norm_num) _
  have hlogRHS : -(5000 * H) ≤
      Real.log ((α / 2) / (10 : ℝ) ^ ((Γv j).card)) := by
    rw [Real.log_div (by linarith [hαpos] : (α / 2) ≠ 0)
      (pow_ne_zero _ (by norm_num : (10 : ℝ) ≠ 0)), Real.log_pow, hlogα2]
    push_cast
    linarith [hlogαinv, hlog2le, hterm, hH1]
  have hexple : Real.exp (-(5000 * H)) ≤
      (α / 2) / (10 : ℝ) ^ ((Γv j).card) := by
    rw [← Real.exp_log hposRHS]
    exact Real.exp_le_exp.mpr hlogRHS
  have hγ1 : Real.exp (-(5000 * H)) ≤
      gammaVal442 S (bohrSet (Γv j) (ρv j)) :=
    le_trans hexple hγge0
  refine ⟨hγ1, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hγ1
  rw [Real.log_exp] at hlog
  rw [Real.log_inv]
  linarith [hlog]

/-! ## §4. Volume iteration: `vol442` -/

/-- Sub439 `perstep_improved438` reproduced (in-tree statement, `H` explicit):
    `C·ε⁻¹·p²·H⁴ ≤ C·k⁸·H⁶` for `ε⁻¹ ≤ k²`, `p ≤ k³·H`. NOTE: this is the
    bound actually proved in Sub439; it is `k^8·H^6`, not `k^5·H^2`. -/
theorem perstep_improved442 {C εinv p H k : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ εinv) (he2 : εinv ≤ k ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ k ^ 3 * H) (hH : 0 ≤ H) (hk : 0 ≤ k) :
    C * εinv * p ^ 2 * H ^ 4 ≤ C * k ^ 8 * H ^ 6 := by
  have h1 : εinv * p ^ 2 ≤ k ^ 2 * (k ^ 3 * H) ^ 2 :=
    mul_le_mul he2 (pow_le_pow_left₀ hp0 hp 2) (sq_nonneg p) (sq_nonneg k)
  have h2 : εinv * p ^ 2 * H ^ 4 ≤ k ^ 2 * (k ^ 3 * H) ^ 2 * H ^ 4 :=
    mul_le_mul h1 le_rfl (pow_nonneg hH 4) (by positivity)
  calc C * εinv * p ^ 2 * H ^ 4 = C * (εinv * p ^ 2 * H ^ 4) := by ring
    _ ≤ C * (k ^ 2 * (k ^ 3 * H) ^ 2 * H ^ 4) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = C * k ^ 8 * H ^ 6 := by ring

/-- Per-step rank-increment hypothesis `RankStep442` (assignment form):
    `rankStep ≤ C2·k^5·H^2`. This is STRONGER than Sub439's proved
    `perstep_improved438` bound `C·k^8·H^6` above; `vol442` is modulo this
    hypothesis (see report). -/
def RankStep442 (C2 : ℝ) (k : ℕ) (rankStep : ℝ) : Prop :=
  rankStep ≤ C2 * (k : ℝ) ^ 5 * (H442 k) ^ 2

/-- Corrected volume hypothesis `Vol442` (replacing Sub440 `Vol438`'s
    `k^10·H^7` with `k^12·H^5`): `m ≥ N·α·exp(-Cvol·k^12·H^5)`. -/
def Vol442 (Cvol α : ℝ) (k N m : ℕ) : Prop :=
  (N : ℝ) * α *
      Real.exp (-(Cvol * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
    (m : ℝ)

/-- Abstract exponential iteration: `s_{n+1} ≥ exp(-cost_n)·s_n` gives
    `s_n ≥ s_0·exp(-∑_{i<n} cost_i)`. -/
theorem iter_exp442 {s c : ℕ → ℝ} {s0 : ℝ}
    (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, Real.exp (-(c n)) * s n ≤ s (n + 1))
    (hs0eq : s 0 = s0) :
    ∀ n, s0 * Real.exp (-(∑ i ∈ Finset.range n, c i)) ≤ s n := by
  intro n
  induction n with
  | zero =>
      simp [hs0eq]
  | succ n ih =>
      have hsum : Real.exp (-(∑ i ∈ Finset.range (n + 1), c i)) =
          Real.exp (-(∑ i ∈ Finset.range n, c i)) * Real.exp (-(c n)) := by
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
      calc s0 * Real.exp (-(∑ i ∈ Finset.range (n + 1), c i))
          = (s0 * Real.exp (-(∑ i ∈ Finset.range n, c i))) *
              Real.exp (-(c n)) := by rw [hsum]; ring
        _ ≤ s n * Real.exp (-(c n)) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = Real.exp (-(c n)) * s n := mul_comm _ _
        _ ≤ s (n + 1) := hstep n

theorem sum_cost_le442 {c : ℕ → ℝ} {n : ℕ} {cb : ℝ}
    (hc : ∀ i, c i ≤ cb) :
    ∑ i ∈ Finset.range n, c i ≤ (n : ℝ) * cb := by
  calc ∑ i ∈ Finset.range n, c i
      ≤ ∑ _i ∈ Finset.range n, cb :=
        Finset.sum_le_sum fun i _ => hc i
    _ = (n : ℝ) * cb := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Steps bound from Sub440 `ledger438`: with gain
    `δ = c/(9216·k²)` and `log αmin⁻¹ ≤ Clog·H`,
    `n ≤ (18432·Clog/c)·k²·H`. -/
theorem steps_le_of_ledger442 {k : ℕ} {γseq : ℕ → Fin k → ℝ}
    {c Clog αmin : ℝ}
    (hk2 : 2 ≤ k) (hc : 0 < c) (hc1 : c ≤ 9216 * (k : ℝ) ^ 2)
    (hαpos : 0 < αmin) (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ n, (∏ j, γseq n j) * (1 + c / (9216 * (k : ℝ) ^ 2)) ≤
      ∏ j, γseq (n + 1) j)
    (hlogαmin : Real.log αmin⁻¹ ≤ Clog * H442 k) :
    ∀ n : ℕ, (n : ℝ) ≤ (18432 * Clog / c) * (k : ℝ) ^ 2 * H442 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set δ : ℝ := c / (9216 * (k : ℝ) ^ 2) with hδdef
  have hδpos : 0 < δ := div_pos hc (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity : (0 : ℝ) < 9216 * (k : ℝ) ^ 2)]
    exact hc1
  have hled := ledger438 (γseq := γseq) (rankseq := fun _ => 0)
    (δ := δ) (αmin := αmin) (R438 := 0)
    hδpos hδ1 hαpos hα0 hpos hle1 hstep (fun _ => le_rfl)
  intro n
  have hn : (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := (hled n).2.1
  have h2δ : (2 : ℝ) / δ = 18432 * (k : ℝ) ^ 2 / c := by
    rw [hδdef, div_div_eq_mul_div]
    congr 1
    ring
  calc (n : ℝ) ≤ (2 / δ) * Real.log αmin⁻¹ := hn
    _ ≤ (18432 * (k : ℝ) ^ 2 / c) * (Clog * H442 k) := by
        rw [h2δ]
        exact mul_le_mul_of_nonneg_left hlogαmin
          (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hkposR.le 2))
            hc.le)
    _ = (18432 * Clog / c) * (k : ℝ) ^ 2 * H442 k := by ring

/-- `vol442`: corrected volume bound. Modulo `RankStep442`
    (`rank_n ≤ Crank·k^5·H^2`), per-step log-volume costs
    `cost_n ≤ rank_n²` (from `|B'|/|B| ≥ exp(-O(|Γ_step|·log(1/ρ_step)))` with
    `ρ_step ≥ 2^{-O(|Γ_step|)}`), the ledger steps bound
    `steps ≤ Csteps·k²·H`, and the initial carrier bound
    `msize_0 ≥ N·α·exp(-Cinit·H²)` (from `initial442_of_data`:
    `|X_i| ≥ (α/2)|B_i| ≥ (α/2)·N·exp(-C442vol·H²)`), the terminal carrier
    size satisfies `msize_n ≥ N·α·exp(-C442c·k^12·H^5)` for all `n ≤ steps`,
    with `C442c = Cinit + 1 + Csteps·Crank² + 1`. -/
theorem vol442 (Cinit Csteps Crank : ℝ)
    (hCi : 0 ≤ Cinit) (hCs : 0 ≤ Csteps) (hCr : 0 ≤ Crank) :
    ∃ C442c : ℝ, 0 < C442c ∧
      ∀ {k N : ℕ} [NeZero N] {α : ℝ}
        {msize costseq rankseq : ℕ → ℝ} {steps : ℕ},
        2 ≤ k → 0 < α →
        ((N : ℝ) * α * Real.exp (-(Cinit * (H442 k) ^ 2)) ≤ msize 0) →
        (∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1)) →
        (∀ n, 0 ≤ costseq n) →
        (∀ n, 0 ≤ rankseq n) →
        (∀ n, costseq n ≤ (rankseq n) ^ 2) →
        (∀ n, RankStep442 Crank k (rankseq n)) →
        ((steps : ℝ) ≤ Csteps * (k : ℝ) ^ 2 * H442 k) →
        ∀ n ≤ steps,
          (N : ℝ) * α *
            Real.exp (-(C442c * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤ msize n := by
  refine ⟨Cinit + 1 + Csteps * Crank ^ 2 + 1, ?_, ?_⟩
  · have h1 : 0 ≤ Csteps * Crank ^ 2 :=
      mul_nonneg hCs (sq_nonneg _)
    linarith [hCi, h1]
  · intro k N _ α msize costseq rankseq steps hk2 hαpos hInit hstep
      hcostnn hranknn hcostrank hrank hsteps n hnsteps
    set H : ℝ := H442 k with hHdef
    set K : ℝ := (k : ℝ) with hKdef
    have hk1 : (1 : ℝ) ≤ K := by
      rw [hKdef]
      exact_mod_cast (by omega : 1 ≤ k)
    have hkposR : (0 : ℝ) < K := by linarith
    have hH1 : 1 ≤ H := H442_ge_one k
    have hHnn : 0 ≤ H := by linarith
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hX1 : (1 : ℝ) ≤ K ^ 12 * H ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ hH1)
    have hXnn : (0 : ℝ) ≤ K ^ 12 * H ^ 5 := by linarith [hX1]
    have hH2X : H ^ 2 ≤ K ^ 12 * H ^ 5 := by
      have h1 : H ^ 2 ≤ H ^ 5 :=
        pow_le_pow_right₀ hH1 (by norm_num)
      have h2 : H ^ 5 ≤ K ^ 12 * H ^ 5 :=
        le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1)
      exact le_trans h1 h2
    -- Initial bound in `k^12·H^5` form.
    have hinitX : (N : ℝ) * α * Real.exp (-((Cinit + 1) * (K ^ 12 * H ^ 5))) ≤
        msize 0 := by
      refine le_trans ?_ hInit
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
      apply Real.exp_le_exp.mpr
      have hc1 : Cinit * (H ^ 2) ≤ Cinit * (K ^ 12 * H ^ 5) :=
        mul_le_mul_of_nonneg_left hH2X hCi
      have heq : (Cinit + 1) * (K ^ 12 * H ^ 5) =
          Cinit * (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by ring
      linarith [hc1, hXnn, heq.le]
    have hmsize0nn : 0 ≤ msize 0 :=
      le_trans (mul_nonneg (mul_nonneg hNnn hαpos.le) (Real.exp_pos _).le)
        hInit
    -- Per-step cost bound: `cost ≤ Crank²·k^10·H^4`.
    have hcostb : ∀ i, costseq i ≤ Crank ^ 2 * K ^ 10 * H ^ 4 := by
      intro i
      have hr : rankseq i ≤ Crank * K ^ 5 * H ^ 2 := hrank i
      have hsq : (rankseq i) ^ 2 ≤ (Crank * K ^ 5 * H ^ 2) ^ 2 :=
        pow_le_pow_left₀ (hranknn i) hr 2
      have heq : (Crank * K ^ 5 * H ^ 2) ^ 2 =
          Crank ^ 2 * K ^ 10 * H ^ 4 := by ring
      rw [heq] at hsq
      exact le_trans (hcostrank i) hsq
    have hcbnn : 0 ≤ Crank ^ 2 * K ^ 10 * H ^ 4 := by positivity
    have hsumterm : ∑ i ∈ Finset.range n, costseq i ≤
        (Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5) := by
      calc ∑ i ∈ Finset.range n, costseq i
          ≤ (n : ℝ) * (Crank ^ 2 * K ^ 10 * H ^ 4) :=
            sum_cost_le442 hcostb
        _ ≤ (steps : ℝ) * (Crank ^ 2 * K ^ 10 * H ^ 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnsteps) hcbnn
        _ ≤ (Csteps * K ^ 2 * H) * (Crank ^ 2 * K ^ 10 * H ^ 4) :=
            mul_le_mul_of_nonneg_right hsteps hcbnn
        _ = (Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5) := by ring
    have hiter := iter_exp442 (s := msize) (c := costseq) (s0 := msize 0)
      hcostnn hstep rfl n
    -- Final chain.
    have hC442cX : (Cinit + 1 + Csteps * Crank ^ 2 + 1) * (K ^ 12 * H ^ 5) =
        (Cinit + 1) * (K ^ 12 * H ^ 5) +
          (Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by ring
    calc (N : ℝ) * α *
          Real.exp (-((Cinit + 1 + Csteps * Crank ^ 2 + 1) *
            K ^ 12 * H ^ 5))
        ≤ (N : ℝ) * α *
            Real.exp (-(((Cinit + 1) * (K ^ 12 * H ^ 5)) +
              ((Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
          apply Real.exp_le_exp.mpr
          linarith [hC442cX.le, hXnn]
      _ = ((N : ℝ) * α * Real.exp (-((Cinit + 1) * (K ^ 12 * H ^ 5)))) *
            Real.exp (-((Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5))) := by
          rw [show -(((Cinit + 1) * (K ^ 12 * H ^ 5)) +
                ((Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5))) =
              -((Cinit + 1) * (K ^ 12 * H ^ 5)) +
                -((Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5)) by ring,
            Real.exp_add]
          ring
      _ ≤ msize 0 *
            Real.exp (-((Csteps * Crank ^ 2) * (K ^ 12 * H ^ 5))) :=
          mul_le_mul_of_nonneg_right hinitX (Real.exp_pos _).le
      _ ≤ msize 0 * Real.exp (-(∑ i ∈ Finset.range n, costseq i)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hsumterm])) hmsize0nn
      _ ≤ msize n := hiter

/-! ## §5. `dom442` -/

theorem gammaProd_ge_exp442 {k : ℕ} {γ : Fin k → ℝ} {Cγ : ℝ}
    (hCγ : 0 ≤ Cγ)
    (hγ : ∀ j, Real.exp (-Cγ * H442 k) ≤ γ j) :
    (Real.exp (-Cγ * H442 k)) ^ (k * k) ≤ gammaProd438 γ := by
  set b : ℝ := Real.exp (-Cγ * H442 k) with hbdef
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := by
    have hnn : 0 ≤ Cγ * H442 k :=
      mul_nonneg hCγ (H442_pos k).le
    exact le_trans (Real.exp_le_exp.mpr (by linarith))
      (le_of_eq Real.exp_zero)
  calc b ^ (k * k)
      ≤ b ^ (Fintype.card (CollisionPair k)) :=
        pow_le_pow_of_le_one hb0 hb1 card_collisionPair_le
    _ ≤ gammaProd438 γ := by
        unfold gammaProd438
        calc b ^ (Fintype.card (CollisionPair k))
            = ∏ _p : CollisionPair k, b := by
              rw [Finset.prod_const, Finset.card_univ]
          _ ≤ ∏ p : CollisionPair k, γ p.j :=
              Finset.prod_le_prod₀ (fun p _ => hb0) (fun p _ => hγ p.j)

/-- `dom442`: `Dom438` from corrected `Vol442` + `gamma442` bounds at
    threshold `oneThirteenthThreshold C442d k` with
    `C442d = Cvol + Cγ + 10000`. Log-costs:
    `Cvol·k^12·H^5` (volume) `+ Cγ·k^2·H` (γ-product, `≤ k^2` pairs)
    `+ log α⁻¹ ≤ 4000·H` `+ 2·log k + k·log 2`, all
    `≤ (Cvol + Cγ + 4003)·k^13·H^9 < C442d·k^13·H^9 ≤ log N`. -/
theorem dom442 (Cγ Cvol : ℝ) (hCγ : 0 ≤ Cγ) (hCvol : 0 ≤ Cvol) :
    ∃ C442d : ℝ, 0 < C442d ∧
      ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
        {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
        2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
        Vol442 Cvol α k N m →
        1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
        (∀ j, Real.exp (-Cγ * H442 k) ≤ γ j) →
        oneThirteenthThreshold C442d k ≤ (N : ℝ) →
        Dom438 X' γ m := by
  refine ⟨Cvol + Cγ + 10000, by linarith [hCvol, hCγ], ?_⟩
  intro k N _ X' γ α m hk2 hmpos hm hVol hαlow hα1 hγlow hthr
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
    Sub69MdblBound.one_le_Dd (by omega)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k := lt_of_lt_of_le one_pos hDd1
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hαlow
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set H : ℝ := H442 k with hHdef
  have hH1 : 1 ≤ H := H442_ge_one k
  have hHpos : 0 < H := by linarith
  have hlogkH : Real.log (k : ℝ) ≤ H := log_le_H442 (by omega)
  have hlogαinv : Real.log α⁻¹ ≤ 4000 * H :=
    log_alpha_inv_le442 hk2 hαlow
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one442
  have hVol' : (N : ℝ) * α *
        Real.exp (-(Cvol * (k : ℝ) ^ 12 * H ^ 5)) ≤ (m : ℝ) := hVol
  -- Monomial bounds into `KH := k^13·H^9`.
  have hk13ge : (k : ℝ) ≤ (k : ℝ) ^ 13 := by
    have h := pow_le_pow_right₀ hk1R (show 1 ≤ 13 by norm_num)
    simpa using h
  have hk2le13 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 13 :=
    pow_le_pow_right₀ hk1R (by norm_num)
  have hk12le13 : (k : ℝ) ^ 12 ≤ (k : ℝ) ^ 13 :=
    pow_le_pow_right₀ hk1R (by norm_num)
  have hH9ge : H ≤ H ^ 9 := by
    have h := pow_le_pow_right₀ hH1 (show 1 ≤ 9 by norm_num)
    simpa using h
  have hH5le9 : H ^ 5 ≤ H ^ 9 := pow_le_pow_right₀ hH1 (by norm_num)
  have hKHgeH : H ≤ (k : ℝ) ^ 13 * H ^ 9 :=
    le_trans hH9ge (le_mul_of_one_le_left (pow_nonneg hHpos.le 9)
      (one_le_pow₀ hk1R))
  have hKHgek : (k : ℝ) ≤ (k : ℝ) ^ 13 * H ^ 9 :=
    le_trans hk13ge (le_mul_of_one_le_right (pow_nonneg hkposR.le 13)
      (one_le_pow₀ hH1))
  have hkkH : ((k : ℝ) * (k : ℝ)) * H ≤ (k : ℝ) ^ 13 * H ^ 9 := by
    have h := mul_le_mul hk2le13 hH9ge hHpos.le (pow_nonneg hkposR.le 13)
    rwa [pow_two] at h
  have hk12H5 : (k : ℝ) ^ 12 * H ^ 5 ≤ (k : ℝ) ^ 13 * H ^ 9 :=
    mul_le_mul hk12le13 hH5le9 (pow_nonneg hHpos.le 5)
      (pow_nonneg hkposR.le 13)
  -- The cleared-form quantity `Rr`.
  set Rr : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k * α⁻¹ *
    Real.exp (Cγ * H * (k : ℝ) ^ 2) *
    Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) with hRdef
  have hRpos : 0 < Rr := by
    rw [hRdef]
    positivity
  have hlogR : Real.log Rr = 2 * Real.log (k : ℝ) +
      (k : ℝ) * Real.log 2 + Real.log α⁻¹ +
      Cγ * H * (k : ℝ) ^ 2 + Cvol * (k : ℝ) ^ 12 * H ^ 5 := by
    have h1 : ((k : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hkposR.ne'
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hαi : α⁻¹ ≠ 0 := inv_ne_zero hαpos.ne'
    have hD : Real.exp (Cγ * H * (k : ℝ) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    have hE : Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) ≠ 0 :=
      (Real.exp_pos _).ne'
    rw [hRdef,
      Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hαi) hD) hE,
      Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) hαi) hD,
      Real.log_mul (mul_ne_zero h1 h2) hαi,
      Real.log_mul h1 h2,
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
    push_cast
    ring
  have hlogRle : Real.log Rr ≤
      (Cvol + Cγ + 4003) * ((k : ℝ) ^ 13 * H ^ 9) := by
    have t1 : 2 * Real.log (k : ℝ) ≤ 2 * ((k : ℝ) ^ 13 * H ^ 9) := by
      have hle : Real.log (k : ℝ) ≤ (k : ℝ) ^ 13 * H ^ 9 :=
        le_trans hlogkH hKHgeH
      linarith
    have t2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) ^ 13 * H ^ 9 := by
      calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2le hkposR.le
        _ = (k : ℝ) := mul_one _
        _ ≤ (k : ℝ) ^ 13 * H ^ 9 := hKHgek
    have t3 : Real.log α⁻¹ ≤ 4000 * ((k : ℝ) ^ 13 * H ^ 9) :=
      le_trans hlogαinv
        (mul_le_mul_of_nonneg_left hKHgeH (by norm_num))
    have t4 : Cγ * H * (k : ℝ) ^ 2 ≤ Cγ * ((k : ℝ) ^ 13 * H ^ 9) := by
      have hh : H * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 13 * H ^ 9 := by
        calc H * (k : ℝ) ^ 2 = ((k : ℝ) * (k : ℝ)) * H := by ring
          _ ≤ (k : ℝ) ^ 13 * H ^ 9 := hkkH
      calc Cγ * H * (k : ℝ) ^ 2 = Cγ * (H * (k : ℝ) ^ 2) := by ring
        _ ≤ Cγ * ((k : ℝ) ^ 13 * H ^ 9) :=
            mul_le_mul_of_nonneg_left hh hCγ
    have t5 : Cvol * (k : ℝ) ^ 12 * H ^ 5 ≤
        Cvol * ((k : ℝ) ^ 13 * H ^ 9) := by
      calc Cvol * (k : ℝ) ^ 12 * H ^ 5 =
            Cvol * ((k : ℝ) ^ 12 * H ^ 5) := by ring
        _ ≤ Cvol * ((k : ℝ) ^ 13 * H ^ 9) :=
            mul_le_mul_of_nonneg_left hk12H5 hCvol
    rw [hlogR]
    linarith [t1, t2, t3, t4, t5]
  have hKHpos : (0 : ℝ) < (k : ℝ) ^ 13 * H ^ 9 := by positivity
  have hloglt : Real.log Rr <
      (Cvol + Cγ + 10000) * ((k : ℝ) ^ 13 * H ^ 9) :=
    lt_of_le_of_lt hlogRle
      (mul_lt_mul_of_pos_right (by linarith) hKHpos)
  have hRltExp : Rr <
      Real.exp ((Cvol + Cγ + 10000) * ((k : ℝ) ^ 13 * H ^ 9)) :=
    (Real.log_lt_iff_lt_exp hRpos).mp hloglt
  have hthr2 : Real.exp ((Cvol + Cγ + 10000) * ((k : ℝ) ^ 13 * H ^ 9)) ≤
      (N : ℝ) := by
    have h := hthr
    unfold oneThirteenthThreshold at h
    have heq : (Cvol + Cγ + 10000) * ((k : ℝ) ^ 13 * H ^ 9) =
        (Cvol + Cγ + 10000) * (k : ℝ) ^ 13 *
          (Real.log (2 * (k : ℝ)) + 1) ^ 9 := by
      rw [hHdef]
      unfold H442
      ring
    rwa [heq]
  have hRltN : Rr < (N : ℝ) := lt_of_lt_of_le hRltExp hthr2
  have hbpow : (Real.exp (-Cγ * H)) ^ (k * k) =
      (Real.exp (Cγ * H * (k : ℝ) ^ 2))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hkey : (k : ℝ) ^ 2 * (2 : ℝ) ^ k *
        Real.exp (Cγ * H * (k : ℝ) ^ 2) *
        Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) < (N : ℝ) * α := by
    have hmul := mul_lt_mul_of_pos_right hRltN hαpos
    have heqL : Rr * α = (k : ℝ) ^ 2 * (2 : ℝ) ^ k *
        Real.exp (Cγ * H * (k : ℝ) ^ 2) *
        Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) := by
      rw [hRdef]
      calc ((k : ℝ) ^ 2 * (2 : ℝ) ^ k * α⁻¹ *
              Real.exp (Cγ * H * (k : ℝ) ^ 2) *
              Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5)) * α
          = ((k : ℝ) ^ 2 * (2 : ℝ) ^ k *
              Real.exp (Cγ * H * (k : ℝ) ^ 2) *
              Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5)) * (α⁻¹ * α) := by ring
        _ = (k : ℝ) ^ 2 * (2 : ℝ) ^ k *
              Real.exp (Cγ * H * (k : ℝ) ^ 2) *
              Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) := by
            rw [inv_mul_cancel₀ hαpos.ne']
            ring
    rwa [heqL] at hmul
  have hγge : (Real.exp (-Cγ * H)) ^ (k * k) ≤ gammaProd438 γ :=
    gammaProd_ge_exp442 hCγ hγlow
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hVolPos : (0 : ℝ) < (N : ℝ) * α *
      Real.exp (-(Cvol * (k : ℝ) ^ 12 * H ^ 5)) :=
    mul_pos (mul_pos hNposR hαpos) (Real.exp_pos _)
  have hpairR : (Fintype.card (CollisionPair k) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := card_collisionPair_le (k := k)
    have hcast : (Fintype.card (CollisionPair k) : ℝ) ≤
        ((k * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    rwa [pow_two]
  have hstep : (k : ℝ) ^ 2 /
        ((N : ℝ) * α * Real.exp (-(Cvol * (k : ℝ) ^ 12 * H ^ 5))) <
      (1 / (2 : ℝ) ^ k) * (Real.exp (-Cγ * H)) ^ (k * k) := by
    rw [div_lt_iff₀ hVolPos]
    have heqR : ((1 / (2 : ℝ) ^ k) * (Real.exp (-Cγ * H)) ^ (k * k)) *
          ((N : ℝ) * α * Real.exp (-(Cvol * (k : ℝ) ^ 12 * H ^ 5))) =
        (N : ℝ) * α / ((2 : ℝ) ^ k *
          Real.exp (Cγ * H * (k : ℝ) ^ 2) *
          Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5)) := by
      rw [hbpow, Real.exp_neg]
      field_simp [hαpos.ne', (Real.exp_pos (Cγ * H * (k : ℝ) ^ 2)).ne',
        (Real.exp_pos (Cvol * (k : ℝ) ^ 12 * H ^ 5)).ne',
        pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
    rw [heqR, lt_div_iff₀ (by positivity)]
    calc (k : ℝ) ^ 2 * ((2 : ℝ) ^ k *
          Real.exp (Cγ * H * (k : ℝ) ^ 2) *
          Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5))
        = (k : ℝ) ^ 2 * (2 : ℝ) ^ k *
            Real.exp (Cγ * H * (k : ℝ) ^ 2) *
            Real.exp (Cvol * (k : ℝ) ^ 12 * H ^ 5) := by ring
      _ < (N : ℝ) * α := hkey
  unfold Dom438
  calc (Fintype.card (CollisionPair k) : ℝ) / (m : ℝ)
      ≤ (k : ℝ) ^ 2 / (m : ℝ) :=
        (div_le_div_iff₀ hmR hmR).mpr
          (mul_le_mul_of_nonneg_right hpairR hmR.le)
    _ ≤ (k : ℝ) ^ 2 /
          ((N : ℝ) * α * Real.exp (-(Cvol * (k : ℝ) ^ 12 * H ^ 5))) :=
        div_le_div_of_nonneg_left (by positivity) hVolPos hVol'
    _ < (1 / (2 : ℝ) ^ k) * (Real.exp (-Cγ * H)) ^ (k * k) := hstep
    _ ≤ (1 / (2 : ℝ) ^ k) * gammaProd438 γ :=
        mul_le_mul_of_nonneg_left hγge (by positivity)

#print axioms initial442
#print axioms initial442_of_data
#print axioms gamma442
#print axioms vol442
#print axioms dom442

end
end Erdos787Analytic.Sub447Scales
