import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub452Sampler438
import Erdos787Analytic.Sub448Recentre
import Erdos787Analytic.Sub456OutSpan

/-!
# Sub458 — Terminal455 production modulo OutSpanDev458 / sampler setup / VolStep458 / StepSpec458

Scratch only: `C:\Temp\opencode\sub458_terminal.lean`.
Namespace `Erdos787Analytic.Sub460Terminal`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub458_terminal.lean`. No `lake build`.

## Verbatim forms read in tree

* `Terminal455` (Sub457Iter.lean:630-639): `∀ {k N} [NeZero N] (S) {α},
  Odd N → 1/(17·Dd k⁴) ≤ α → α ≤ 1 → N·α ≤ |S| → ∃ X' W γ m, 0<m ∧
  ∀i, m≤|X' i| ∧ ∀j, 0<γ j ∧ ∀j, exp(-(C442g·H442 k)) ≤ γ j ∧
  ∀i, X' i⊆S ∧ ∀j, ∀w∈W j, ∃z∈S, w=z+z ∧ 1/2^k ≤ Z438 X' W γ ∧
  N·α·exp(-(Cinit452·(H442 k)²)) ≤ m`.
  NOTE: the volume floor is `exp(-Cinit452·H²)` (Cinit452=20001), which is
  *stronger* than Sub454 `vol452`'s `exp(-Cvol452·k¹²·H⁵)` conclusion; `vol452`
  therefore does **not** imply the `Terminal455` floor (Sub457 §5 deficit).
* `hDev` (Sub457Iter.row_successor455:474-475 = Sub454 row_gain452:569-570):
  `εdev ≤ |discNorm442 (bohrSet (univ.image γ) ρ) W X' T -
   ((bohrSet (univ.image γ) ρ).card:ℝ)/(Fintype.card G:ℝ)|`.
* `SamplerDefect455` parts (c)(d) (Sub456OutSpan.lean:318-326), copied verbatim
  in `SamplerDefectCD458` below.
* `sampler438c_proof452` setup hyps (Sub452Sampler438.lean:538-545):
  `0<ρj, ρj≤2, IsRegularBohr Γj ρj, 0<|Γj|, 0<δs, δs≤1, W,T nonempty,
   1≤K, doubling |sumset265 W (bohrSet Γj ρj)| ≤ K·|W|`, and the `kk` decay
  `2·(1/2)^kk ≤ eps452 δs W·√(eta452 T)`, discharged by `exists_kk452`.
* `floor265` (Sub300RelTransfer.lean:185-189):
  `(ρ·½·τ²)/(10⁶·|Γ|²·(1+T))`, `T = 2log(2|Bohr(Γ,ρ)|/|X|)+2log 2`.
* Sub454 `ledger452` / `vol452` statements are re-exported verbatim
  (`ledger452_458`, `vol452_458`) below.

## What is proved here

1. `VolStep458` (the `|B'|≤|B|/10` ratio at a floor265 step, Sub454
   `VolStep452` first conjunct) is stated as a hypothesis-def; the
   *unconditional* in-tree bounds are proved instead: monotonicity
   `|B(insert χ Γ,ρ')|≤|B(Γ,ρ)|` for `ρ'≤ρ`, the lower bound
   `pow_card_mul_le_card_bohrSet`, and `floor265_le455`.  The `/10` ratio
   does **not** follow from `floor265`+`pow_card` (see report: `ZMod 3`,
   `Γ={0}`, `B=G`, `B'={0}` gives `1 ≰ 3/10`): it is kept as `VolStep458`.
2. `OutSpanDev458` := `SamplerDefect455` parts (c)(d) verbatim at every level
   `s` and every step datum.  `inSum_norm_le458` (only (c)+(d), Sub456 proof)
   and `outSpanDev452_of_CD458 : OutSpanDev458 → OutSpanDev452` (Sub456
   `outspanDev455` proof with the `s` chosen by `exists_level452`; the `∀s`
   form is needed for the `ε=0` case, exactly as in Sub456).
3. `cor442_of_CD458` (Sub446 `cor442_proved` factor
   `min((εdev/2)²αδB,1/16)≤τE²` from `hDev`+CD via Sub454
   `outspan452_of_dev452`) and `row_successor458` = Sub457 `row_successor455`
   = Sub454 `row_gain452` verbatim modulo `OutSpanDev458`+`hDev458`, plus its
   `VolStep458` corollary.
4. `SamplerSetup458` := the remaining setup hyps of `sampler438c_proof452`
   verbatim (list above); `sampler438c_of_setup458` discharges `kk` by
   `exists_kk452` (rank bound is then Sub452's `rankBd452`, *not* Sub450's
   `rankBd442` A.5 budget — see report).  Centred gains `c2_gain458`,
   `g2k_gain458` (Sub448 `c2_gain448`/`g2k_gain448` modulo
   `Sampler438c448`) and the grid form `c2_grid_gain458`
   (`grid_to_set` Sub436 → moment → centred gain), plus the Sub457
   transfer-route grid wrappers (`c2_grid_gain458_of_transfer`,
   `g2k_grid_successor458_of_transfer`, modulo Sub454 `SamplerTransfer452`).
5. Step invariant `State458`/`Inv458` (per-coordinate `Γv j, ρv j, cj`,
   `γ j = gamma448 (W j) (Γv j) (ρv j) (cj j)` Sub448 centred form, densities,
   ranks via regularity, and the `Terminal455` volume floor in `Inv458`),
   terminal predicate `Term458` (Sub441 `two_sided438` tests for
   `kernel455`, giving `Z438 ≥ 2^-k` via Sub457 `terminal_Z455` +
   `Z438_eq_Zval455`), and the two-phase termination
   `exists_terminal_from_steps458`: potential
   `Φ = min(a/V²,1)·a·∏γ` gains `(1+δmin458)` at every nonterminal step
   except a possible single Row crossing step `a/V²<1≤a'/V'²` (gain `≥1`);
   Row phase-1 steps gain `×100` in `a/V²` (`pi100_of_row458`, Sub454
   `pi_mul100_452` form), phase-2 Row/C2/G2k steps gain
   `1+ε²δc/2`, `1+(log2/32)/(9216k²)`, `1+(log2/32)/k`.  This is the
   infinite-sequence form of Sub454 `ledger452`'s two-phase Row ledger
   (`row_steps_bound452`: phase 1 `≤1000H+1`, phase 2 via `ledger_fin452`);
   the crossing step is why Sub457 `exists_terminal_seq455`'s uniform-gain
   hypothesis does not apply verbatim.
6. Initial state from Sub454 `Init452` (`exists_initial_state458`, via
   `gamma452_of_init452`), direct `k≤1` terminal fields
   (`terminal_fields_of_k_le_one458`, `Z438=1`), and the main theorem
   `terminal455_production458 : Terminal455` modulo `OutSpanDev458`,
   `Init452`, `VolStep458` (interface; see §3 corollary) and `StepSpec458`.

## Remaining gap (flagged, not hidden)

`StepSpec458`: at every `Inv458` state, a successor `Inv458` state exists
with the per-mode updates (Row: `a`-gain at the ledger parameters
`ε=eps452 k, δc=deltac452 k`, `V↦≤V/10`, `γ` unchanged, rank `+1`;
C2/G2k: `a,V` unchanged, `∏γ` gains) and preservation of the volume floor
`Nα·exp(-Cinit452·H²)≤m` and of the density/coherence fields.  The per-pair
inputs are proved above (`row_successor458`, `c2_gain458`, `g2k_gain458`,
`sampler438c_of_setup458`); assembling them at a full `Fin k` state
(common nested scales, frozen trim targets `Xp`, `hDev458` at the trim
carrier, sampler setup/doubling at each step, monotonicity of the
non-gaining coordinate, volume-floor preservation) is exactly the geometric
coherence gap flagged in Sub457 (`exists_terminal_seq455` StepSpec) and is
**not** discharged here.  Sub454 `vol452` gives only the weaker
`exp(-Cvol452·k¹²H⁵)` floor, so the `Terminal455` floor in `Inv458` is an
assumed invariant, not a consequence of `vol452`/`VolStep458`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub441GraphInd
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub299Ss51

namespace Erdos787Analytic.Sub460Terminal

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Constants -/

theorem Cinit452_nonneg458 : (0 : ℝ) ≤ Cinit452 := by
  unfold Cinit452; norm_num

theorem C442g_nonneg458 : (0 : ℝ) ≤ C442g := by
  unfold C442g; norm_num

theorem eps452_pos458 {k : ℕ} (hk : 1 ≤ k) : 0 < eps452 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold eps452
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hkposR 2))

theorem deltac452_nonneg458 (k : ℕ) : (0 : ℝ) ≤ deltac452 k := by
  unfold deltac452
  positivity

theorem deltac452_pos458 {k : ℕ} (hk : 1 ≤ k) : 0 < deltac452 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold deltac452
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hkposR 3))

/-- `(eps452 k)²·(deltac452 k) ≤ 1/16` (Sub454 `ledger452` computation). -/
theorem eps_deltac_le458 {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * (deltac452 k) ≤ 1 / 16 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have heq : (eps452 k) ^ 2 * (deltac452 k) =
      1 / (9216 ^ 2 * 92160000 * (k : ℝ) ^ 7) := by
    unfold eps452 deltac452
    field_simp [hkposR.ne']
  rw [heq]
  apply one_div_le_one_div_of_le (by norm_num)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 7 := one_le_pow₀ hk1R
  have h2 : (16 : ℝ) ≤ 9216 ^ 2 * 92160000 := by norm_num
  calc (16 : ℝ) ≤ 9216 ^ 2 * 92160000 := h2
    _ = (9216 ^ 2 * 92160000) * 1 := (mul_one _).symm
    _ ≤ (9216 ^ 2 * 92160000) * (k : ℝ) ^ 7 :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 9216 ^ 2 * 92160000 * (k : ℝ) ^ 7 := by ring

/-- Uniform gain constant `δmin458 k = min((log2/32)/(9216k²), (log2/32)/k,
`(eps452 k)²(deltac452 k)/2)`. -/
noncomputable def deltaMin458 (k : ℕ) : ℝ :=
  min (deltaC2452 k) (min (deltaG452 k) (((eps452 k) ^ 2 * (deltac452 k)) / 2))

theorem deltaMin458_pos458 {k : ℕ} (hk : 1 ≤ k) : 0 < deltaMin458 k := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold deltaMin458 deltaC2452 deltaG452
  apply lt_min
  · exact div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hkposR 2))
  · apply lt_min
    · exact div_pos (by linarith) hkposR
    · exact half_pos (mul_pos (pow_pos (eps452_pos458 hk) 2)
        (deltac452_pos458 hk))

theorem deltaMin458_le_deltaC458 (k : ℕ) :
    deltaMin458 k ≤ deltaC2452 k := min_le_left _ _

theorem deltaMin458_le_deltaG458 (k : ℕ) :
    deltaMin458 k ≤ deltaG452 k :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem deltaMin458_le_eps458 (k : ℕ) :
    deltaMin458 k ≤ ((eps452 k) ^ 2 * (deltac452 k)) / 2 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem deltaC2452_le_one458 {k : ℕ} (hk : 1 ≤ k) : deltaC2452 k ≤ 1 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
  have hlog : Real.log 2 / 32 ≤ 1 := by
    have h := log_two_le_one442
    linarith
  unfold deltaC2452
  apply div_le_one_of_le₀ _ (by positivity)
  calc Real.log 2 / 32 ≤ 1 := hlog
    _ ≤ 9216 * (k : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hk2ge (show (0 : ℝ) ≤ 9216 by norm_num)
        simp only [mul_one] at h
        linarith [h]

theorem deltaMin458_le_one458 {k : ℕ} (hk : 1 ≤ k) : deltaMin458 k ≤ 1 :=
  le_trans (deltaMin458_le_deltaC458 k) (deltaC2452_le_one458 hk)

/-! ## §1. VolStep458: statement + unconditional bounds

`VolStep458` is Sub454 `VolStep452`'s first conjunct verbatim (the
`ρ' ≥ 1/(10|Γ'|)` conjunct of `VolStep452` is dropped here; it is the
separate `log_ten_div_rho_le452` input in Sub454).  The `/10` ratio is
*not* proved from `floor265`+`pow_card` (report counterexample); the
unconditional bounds proved are monotonicity and the lower
`pow_card` bound, opposite in direction to `/10`. -/

def VolStep458 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ τ : ℝ},
    0 < ρ → ρ ≤ 2 →
    0 < ((Finset.univ.image γ).card : ℝ) →
    IsRegularBohr (Finset.univ.image γ) ρ →
    ∀ {X : Finset G}, X.Nonempty → X ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < τ → τ ≤ 1 / 4 →
    ∀ {χ : AddChar G ℂ} {ρ' : ℝ},
    floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
    ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
    ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10

/-- Unconditional monotonicity (the correct general volume comparison at a
floor265 step, where `ρ' ≤ ρ`): `|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|`. -/
theorem card_bohr_insert_le458 {Γ Γ' : Finset (AddChar G ℂ)} {ρ ρ' : ℝ}
    (hΓ : Γ ⊆ Γ') (hρ : ρ' ≤ ρ) :
    ((bohrSet Γ' ρ').card : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
  exact_mod_cast Finset.card_le_card (bohrSet_subset438 hΓ hρ)

/-- Lower bound at a step (`pow_card_mul_le_card_bohrSet`, BohrSets): this
goes in the *opposite* direction to `VolStep458`'s `/10` upper ratio, which
is why `floor265`+`pow_card` do not prove `VolStep458`. -/
theorem card_bohr_insert_ge458 {Γ' : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (hρ0 : 0 ≤ ρ') (hρ2 : ρ' ≤ 2) :
    ((ρ' / 10) ^ Γ'.card) * (Fintype.card G : ℝ) ≤
      ((bohrSet Γ' ρ').card : ℝ) :=
  pow_card_mul_le_card_bohrSet hρ0 hρ2

/-- `floor265 Γ ρ τ X ≤ ρ/(32·10⁶·|Γ|²)` (Sub457 `floor265_le455` wrapper). -/
theorem floor265_le458 {Γ : Finset (AddChar G ℂ)} {ρ τ : ℝ} {X : Finset G}
    (hρ : 0 < ρ) (hdpos : 0 < (Γ.card : ℝ)) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hX : X.Nonempty) (hXB : X ⊆ bohrSet Γ ρ) :
    floor265 Γ ρ τ X ≤ ρ / (32000000 * (Γ.card : ℝ) ^ 2) :=
  floor265_le455 hρ hdpos hτ hτ4 hX hXB

/-! ## §2. OutSpanDev458: SamplerDefect455 parts (c)(d) verbatim

`SamplerDefectCD458 γ ρ W X' T s` is exactly conjuncts (c)+(d) of Sub456
`SamplerDefect455` (Sub456OutSpan.lean:318-326) at level `s`.
`OutSpanDev458` is the `∀s` form over all step data (Sub456's `∀s` form;
the chosen `s` in the proof below is via `exists_level452`). -/

def SamplerDefectCD458 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ : ℝ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  (∀ χ ∈ spanChars268 γ, χ ≠ 0 →
    ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹)) ∧
  ‖∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
    (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- **OutSpanDev458**: parts (c)(d) of `SamplerDefect455` verbatim, for every
step datum and every level `s`. -/
def OutSpanDev458 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ} (W X' T : Finset G) (s : ℕ),
    SamplerDefectCD458 γ ρ W X' T s

/-- In-span bound at level `s` from (c)+(d) only (Sub456 `inSum_norm_le455`
proof: `inSum_decomp452` + `inSum_coset_dev452` for (c), hypothesis (d)). -/
theorem inSum_norm_le458 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty) {s : ℕ}
    (hSamp : SamplerDefectCD458 γ ρ W X' T s) :
    ‖inSum448 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  obtain ⟨hdev, hrelB⟩ := hSamp
  have hdevbound := inSum_coset_dev452 (γ := γ)
    (B := bohrSet (Finset.univ.image γ) ρ) hX' hT
    (η := (((2 : ℝ) ^ s)⁻¹))
    (inv_nonneg.mpr (pow_nonneg (by norm_num) s)) hdev
  calc ‖inSum448 γ W X' T‖
      = ‖(∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            (relCoeff264 W χ -
              relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)) +
        (∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)‖ := by
        rw [inSum_decomp452]
    _ ≤ ‖∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            (relCoeff264 W χ -
              relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ)‖ +
        ‖∑ χ ∈ (spanChars268 γ).erase 0,
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ :=
        norm_add_le _ _
    _ ≤ (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) +
        (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        add_le_add hdevbound hrelB
    _ = (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by ring

/-- **OutSpanDev458 ⇒ Sub454 `OutSpanDev452`** (Sub456 `outspanDev455`
proof, with (c)+(d) in place of full `SamplerDefect455`; `s` chosen via
`exists_level452` for `ε>0`, `∀s` forcing `inSum=0` for `ε=0`). -/
theorem outSpanDev452_of_CD458 (hCD : @OutSpanDev458 G _ _ _) :
    @OutSpanDev452 G _ _ _ := by
  intro r γ ρ ε α δB hρ hε hα hδB W X' T hW hX' hT hX'dens hδdens hDev
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hTpos hX'pos)
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    div_pos hNpos hsqrtpos
  have hin452 : ∀ s : ℕ, ‖inSum452 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
    intro s
    rw [inSum452_eq_inSum448455]
    exact inSum_norm_le458 (ρ := ρ) hX' hT (hCD (ρ := ρ) γ W X' T s)
  rcases hε.eq_or_lt with hε0 | hεpos
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · have hεz : ε = 0 := hε0.symm
      rw [hεz]
      simp
    · have hnorm0 : ‖inSum452 γ W X' T‖ ≤ 0 := by
        by_contra hcon
        have hpos : 0 < ‖inSum452 γ W X' T‖ := not_le.mp hcon
        obtain ⟨s, hs⟩ := exists_pow_inv_lt448
          (show (0 : ℝ) < ‖inSum452 γ W X' T‖ /
            (2 * ((Fintype.card G : ℝ) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
            from div_pos hpos (mul_pos (by norm_num) hMpos))
        have hlt : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) <
            ‖inSum452 γ W X' T‖ := by
          have hmul := mul_lt_mul_of_pos_right hs hMpos
          have heq : (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) =
              2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) := by ring
          rw [heq]
          calc 2 * ((((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
                  Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
              < 2 * ((‖inSum452 γ W X' T‖ /
                    (2 * ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))) *
                    ((Fintype.card G : ℝ) /
                      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) :=
                mul_lt_mul_of_pos_left hmul (by norm_num)
            _ = ‖inSum452 γ W X' T‖ := by
                field_simp [hMpos.ne']
        exact absurd (hin452 s) (not_le_of_gt hlt)
      simpa using hnorm0
  · have htpos : (0 : ℝ) < (ε / 2) * Real.sqrt (α * δB) :=
      mul_pos (half_pos hεpos)
        (Real.sqrt_pos.mpr (mul_pos hα hδB))
    obtain ⟨s, hs⟩ := exists_level452 (Cγ := 2) (t := (ε / 2) * Real.sqrt (α * δB))
      (by norm_num) htpos
    exact ⟨2 * (((2 : ℝ) ^ s)⁻¹),
      mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg (by norm_num) s)),
      hs, hin452 s⟩

/-- **Row correlation modulo OutSpanDev458** (Sub446 `cor442_proved` at
`εdev/2`, via Sub454 `outspan452_of_dev452` from `OutSpanDev452` above):
active `χ` with `min((εdev/2)²·α·δB,1/16) ≤ τE²`.  This is the downstream
Row gain factor of Sub446Cor. -/
theorem cor442_of_CD458 (hCD : @OutSpanDev458 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      W.Nonempty ∧ W ⊆ bohrSet (Finset.univ.image γ) ρ := by
  have hOut := outspan452_of_dev452 (outSpanDev452_of_CD458 hCD) γ hρ0 hε.le
    hα hδB hW hX' hT hX'dens hδdens hDev
  exact cor442_proved hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα (half_pos hε) hδB hWdens hX'dens hδdens hsout hOut

/-- **Row successor modulo OutSpanDev458 + hDev458** (verbatim Sub457
`row_successor455` = Sub454 `row_gain452` conclusion; `hDev` verbatim). -/
theorem row_successor458 (hCD : @OutSpanDev458 G _ _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' :=
  row_successor455 (outSpanDev452_of_CD458 hCD) γ hρ0 hρ2 hreg hdpos hW hX' hT
    hWsub hX'sub hTsub hα hε hδB hWdens hX'dens hδdens hsout hDev

/-- Row successor + `VolStep458` volume ratio at the floor265 radius. -/
theorem row_successor458_vol (hCD : @OutSpanDev458 G _ _ _)
    (hVol : @VolStep458 G _ _) {r : ℕ}
    (γ : Fin r → AddChar G ℂ) {ρ εdev α δB : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      ((bohrSet (insert χ (Finset.univ.image γ)) ρ').card : ℝ) ≤
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10 := by
  obtain ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos, hρ'le,
    hρ'ge, hρ'le2, hreg', hrank, hdense⟩ :=
    row_successor458 hCD γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
      hα hε hδB hWdens hX'dens hδdens hsout hDev
  have hvol := hVol (χ := χ) γ hρ0 hρ2 hdpos hreg hW hWsub hτpos hτ14
    hρ'ge hρ'le2
  exact ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos, hρ'le,
    hρ'ge, hρ'le2, hreg', hrank, hdense, hvol⟩

/-! ## §3. Sampler setup458: sampler438c_proof452 hyps verbatim minus `kk` -/

/-- Remaining setup hypotheses of Sub452 `sampler438c_proof452` verbatim
(`kk` decay excluded, discharged by `exists_kk452` below):
`0<ρj ∧ ρj≤2 ∧ IsRegularBohr Γj ρj ∧ 0<|Γj| ∧ 0<δs ∧ δs≤1 ∧
 W.Nonempty ∧ T.Nonempty ∧ (1:ℝ)≤K ∧ |sumset265 W (bohrSet Γj ρj)| ≤ K·|W|`. -/
def SamplerSetup458 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T : Finset G} {δs K : ℝ} : Prop :=
  0 < ρj ∧ ρj ≤ 2 ∧ IsRegularBohr Γj ρj ∧ 0 < (Γj.card : ℝ) ∧
  0 < δs ∧ δs ≤ 1 ∧ W.Nonempty ∧ T.Nonempty ∧ (1 : ℝ) ≤ K ∧
  (((Erdos787Analytic.Sub299Ss51.sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤
    K * (W.card : ℝ))

/-- Centred sampler from the setup: `kk` discharged by
`Sub452Sampler438.exists_kk452`; rank bound is Sub452's explicit
`rankBd452 δs W T K kk` (formula `rankBd452_eq452`:
`32·C0268·p452 T·kk²·log(2K)/(eps452 δs W)² + (8+16·log2)`), **not**
Sub450's `rankBd442` A.5 budget `Crank452·k⁵H²` (different def, see report). -/
theorem sampler438c_of_setup458 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs K : ℝ}
    (hsetup : @SamplerSetup458 G _ _ _ Γj ρj W T δs K) :
    ∃ kk : ℕ, Sampler438c448 Γj ρj W T X δs
      (Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) := by
  obtain ⟨hρj0, hρj2, hreg, hdpos, hδs, hδs1, hW, hT, hK1, hdbl⟩ := hsetup
  obtain ⟨kk, hkk⟩ := Erdos787Analytic.Sub452Sampler438.exists_kk452 hδs hW hT
  exact ⟨kk, Erdos787Analytic.Sub452Sampler438.sampler438c_proof452
    hρj0 hρj2 hreg hdpos hδs hδs1 hW hT hK1 hdbl hkk⟩

/-- **C2 gain modulo sampler setup** (Sub448 `c2_gain448` at a centre,
factor `1+(log2/32)/(9216k²)`; `γ_W` in dens127/gamma448 form). -/
theorem c2_gain458 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs K : ℝ} {p k : ℕ}
    (hk : 0 < k)
    (hX : X.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hsetup : @SamplerSetup458 G _ _ _ Γj ρj W T δs K)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ kk : ℕ, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) +
        Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        dens127 W (bohrSet Γ' ρ') c := by
  have hT : T.Nonempty := by
    have h := hsetup
    unfold SamplerSetup458 at h
    exact h.2.2.2.2.2.2.2.1
  obtain ⟨kk, hsamp⟩ := sampler438c_of_setup458 (X := X) hsetup
  obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    c2_gain448 hk hX hT hγpos hγ1 hp16 hmom hsamp hδs
  exact ⟨kk, Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩

/-- **G2k gain modulo sampler setup** (Sub448 `g2k_gain448`, factor
`1+(log2/32)/k`). -/
theorem g2k_gain458 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs K : ℝ} {p k : ℕ}
    (hk : 1 ≤ k)
    (hX : X.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hsetup : @SamplerSetup458 G _ _ _ Γj ρj W T δs K)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    ∃ kk : ℕ, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) +
        Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        dens127 W (bohrSet Γ' ρ') c := by
  have hT : T.Nonempty := by
    have h := hsetup
    unfold SamplerSetup458 at h
    exact h.2.2.2.2.2.2.2.1
  obtain ⟨kk, hsamp⟩ := sampler438c_of_setup458 (X := X) hsetup
  obtain ⟨Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    g2k_gain448 hk hX hT hγpos hγ1 hp16 hmom hsamp hδs
  exact ⟨kk, Γ', ρ', c, h1, h2, h3, h4, h5, h6, h7⟩

/-- **C2 grid gain, centred** (Sub457 `c2_grid_gain455` proof with Sub448
`c2_gain448` + `sampler438c_of_setup458` in place of Sub454 `c2_gain452`):
grid moment `> 2^(p+1)` ⇒ `grid_to_set` (Sub436 at `R=2`, `L=2^(p/2)-1`)
thin endpoint `T`, moment, regular sub-Bohr, gain
`γ·(1+(log2/32)/(9216k²)) ≤ dens127 W (bohrSet Γ' ρ') c`.  Sampler setup
hyps are the `sampler438c_proof452` list for `(Γj,ρj,W)` (the produced `T`
supplies `T.Nonempty` inside the proof). -/
theorem c2_grid_gain458 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W Xi Xj : Finset G}
    {γ δs K : ℝ} {k p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (p + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδsbound : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * ((((9216 * k ^ 2) * (p + 1) : ℕ)) : ℝ)))
    (hρj0 : 0 < ρj) (hρj2 : ρj ≤ 2) (hreg : IsRegularBohr Γj ρj)
    (hdpos : 0 < (Γj.card : ℝ))
    (hδspos : 0 < δs) (hδs1 : δs ≤ 1) (hWne : W.Nonempty)
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : (((Erdos787Analytic.Sub299Ss51.sumset265 W
      (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ))) :
    ∃ kk : ℕ, ∃ r < 2, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) +
          Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) ∧
        γ * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
          dens127 W (bohrSet Γ' ρ') c := by
  classical
  have hXi0 := hXi
  have hXj0 := hXj
  obtain ⟨x0, hx0⟩ := hXi
  obtain ⟨y0, hy0⟩ := hXj
  haveI : Nonempty ↥Xi := ⟨⟨x0, hx0⟩⟩
  haveI : Nonempty ↥Xj := ⟨⟨y0, hy0⟩⟩
  have hB : (0 : ℝ) < γ⁻¹ := inv_pos.mpr hγpos
  have hthr : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 = (2 : ℝ) ^ p := by
    have h1 : (1 : ℝ) + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1) =
        (2 : ℝ) ^ ((p : ℝ) / 2) := by ring
    rw [h1, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) p]
    congr 1
    push_cast
    ring
  have hgrid' : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹) := by
    rw [hthr]
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
    exact lt_of_le_of_lt h2p hgrid
  obtain ⟨r, hr, xs, hcard, hmom⟩ :=
    Sub436Prefix435.grid_to_set (R := 2) (s := (9216 * k ^ 2) * (p + 1))
      (Sub445G2k.Edge442 W Xi Xj) hB Sub445G2k.lprefix_nonneg442 hgrid'
  set boxf := Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs with hboxdef
  have hboxpos : (0 : ℝ) < (boxf.card : ℝ) :=
    pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (Fintype.card ↥Xj : ℝ)) hcard)
      (pow_pos hB _).le
  have hboxne : boxf.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hboxpos)
  set T : Finset G := boxf.image Subtype.val with hTdef
  have hTsub : T ⊆ Xj := by
    intro y hy
    obtain ⟨⟨y, hyXj⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact hyXj
  have hTne : T.Nonempty := hboxne.image _
  have hTcard : ((T.card : ℝ)) = (boxf.card : ℝ) := by
    rw [hTdef, Finset.card_image_of_injective boxf Subtype.val_injective]
  have hXjpos : (0 : ℝ) < (Xj.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXj0
  have hcard' : (Xj.card : ℝ) ≤ (γ⁻¹) ^ (r + 1) * (T.card : ℝ) := by
    rw [Fintype.card_coe] at hcard
    rwa [hTcard]
  have hratio1 : γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    Sub439C2Audit.audit_grid_ratio438 hγpos hγ1 hXjpos
      (Nat.cast_nonneg _) hcard' le_rfl
  have hratio2 : γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    Sub439C2Audit.audit_grid_ratio438 hγpos hγ1 hXjpos
      (Nat.cast_nonneg _) hcard' (by omega)
  have hmomavg : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) := by
    have h := hmom
    simp_rw [Sub445G2k.rowOn_subtype442 hγpos hboxne] at h
    rwa [Sub445G2k.uniformExpect_subtype442
      (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1)))] at h
  have hsetupT : @SamplerSetup458 G _ _ _ Γj ρj W T δs K :=
    ⟨hρj0, hρj2, hreg, hdpos, hδspos, hδs1, hWne, hTne, hK1, hdbl⟩
  obtain ⟨kk, hsamp⟩ := sampler438c_of_setup458 (X := Xi) hsetupT
  obtain ⟨Γ', ρ', c, hΓsub, hρpos, hρle, hreg', hBsub, hrank, hdens⟩ :=
    c2_gain448 hk hXi0 hTne hγpos hγ1 hp16 hmomavg hsamp hδsbound
  refine ⟨kk, r, hr, xs, T, Γ', ρ', c, rfl, hTsub, hTne, ?_, hratio1, hratio2,
    hmomavg, hΓsub, hρpos, hρle, hreg', hBsub, hrank, hdens⟩
  intro y hy i
  obtain ⟨y', hybox, rfl⟩ := Finset.mem_image.mp hy
  rw [hboxdef] at hybox
  simp only [Sub436Prefix435.box, Finset.mem_filter, Finset.mem_univ,
    true_and] at hybox
  exact hybox i

/-- C2 grid gain, transfer route (verbatim Sub457 `c2_grid_gain455`, modulo
Sub454 `SamplerTransfer452` = verbatim `Sampler438` at centre `0`). -/
theorem c2_grid_gain458_of_transfer (hSamp : @SamplerTransfer452 G _ _ _)
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (p + 1) <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * ((((9216 * k ^ 2) * (p + 1) : ℕ)) : ℝ))) :
    ∃ r < 2, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ 2 ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ ((9216 * k ^ 2) * (p + 1))) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        γ * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
          dens127 W (bohrSet Γ' ρ') c :=
  c2_grid_gain455 hSamp hk hp16 hXi hXj hγpos hγ1 hgrid hδs

/-- G2k grid successor, transfer route (verbatim Sub457
`g2k_grid_successor455` = Sub454 `g2k_gain442_452`). -/
theorem g2k_grid_successor458_of_transfer (h : @SamplerTransfer452 G _ _ _)
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W Xi Xj : Finset G}
    {γ δs rankBd : ℝ} {k p : ℕ}
    (hk : 1 ≤ k) (hp16 : 16 ≤ p)
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hgrid : (2 : ℝ) ^ (k * p) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Sub445G2k.Edge442 W Xi Xj) γ⁻¹))
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (((k * p : ℕ) : ℝ)))) :
    ∃ r < 2 * k, ∃ xs : Fin r → ↥Xi,
      ∃ T : Finset G, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        T = (Sub436Prefix435.box (Sub445G2k.Edge442 W Xi Xj) xs).image
          Subtype.val ∧
        T ⊆ Xj ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ i, (xs i : G) + y ∈ W) ∧
        γ ^ (2 * k) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        γ ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 Xi (fun x => (rowAvg438 W T x / γ) ^ (k * p)) ∧
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 + Real.log 2 / (32 * (k : ℝ))) * γ ≤
          density438 W (bohrSet Γ' ρ') :=
  g2k_grid_successor455 h hk hp16 hXi hXj hγpos hγ1 hgrid hδs

/-! ## §4. Sub454 ledger / volume re-exports (verbatim statements) -/

/-- Sub454 `ledger452` verbatim (two-phase Row count
`nR ≤ 1000H+1+(16/(ε²δc))·4000H`, C2/G2k counts, rank total
`≤ Ctot452·k¹⁰H⁷`).  The termination proof in §6 is the
infinite-sequence/two-phase form of this ledger (see `phi_gain458`). -/
theorem ledger452_458 {k : ℕ} (hk : 2 ≤ k)
    {αseq Vseq : ℕ → ℝ} {γC γG : ℕ → Fin k → ℝ} {nR nC nG n0 : ℕ}
    {Δrank : ℕ → ℝ}
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hVpos : ∀ n, 0 < Vseq n) (hVle1 : ∀ n, Vseq n ≤ 1)
    (hαmono : ∀ n, αseq n ≤ αseq (n + 1))
    (hVstep : ∀ n, Vseq (n + 1) ≤ Vseq n / 10)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hRowGain : ∀ s, s < nR → αseq s * (1 +
      min ((eps452 k) ^ 2 * (deltac452 k) * (αseq s / (Vseq s) ^ 2))
        (1 / 16) / 2) ≤ αseq (s + 1))
    (hC2Gain : ∀ s, s < nC → (∏ j, γC s j) * (1 + deltaC2452 k) ≤
      ∏ j, γC (s + 1) j)
    (hγCpos : ∀ s j, 0 < γC s j) (hγCle1 : ∀ s j, γC s j ≤ 1)
    (hγC0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γC 0 j)
    (hG2kGain : ∀ s, s < nG → (∏ j, γG s j) * (1 + deltaG452 k) ≤
      ∏ j, γG (s + 1) j)
    (hγGpos : ∀ s j, 0 < γG s j) (hγGle1 : ∀ s j, γG s j ≤ 1)
    (hγG0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γG 0 j)
    (hΔsched : ∑ i ∈ Finset.range n0, Δrank i ≤ (nR : ℝ) +
      (nC : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) +
      (nG : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2)) :
    (nR : ℝ) ≤ 1000 * H442 k + 1 +
        (16 / ((eps452 k) ^ 2 * (deltac452 k))) * (4000 * H442 k) ∧
      (nC : ℝ) ≤ (2 / ((Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (nG : ℝ) ≤ (2 / ((Real.log 2 / 32) / (k : ℝ))) *
        (5000 * (k : ℝ) * H442 k) ∧
      (∑ i ∈ Finset.range n0, Δrank i) ≤
        Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
  ledger452 hk hαpos hαle1 hVpos hVle1 hαmono hVstep hα0 hRowGain hC2Gain
    hγCpos hγCle1 hγC0 hG2kGain hγGpos hγGle1 hγG0 hΔsched

/-- Sub454 `vol452` verbatim: terminal size
`≥ Nα·exp(-Cvol452·k¹²H⁵)`.  NOTE: this is *weaker* than `Terminal455`'s
floor `Nα·exp(-Cinit452·H²)` (since `H² ≤ k¹²H⁵` up to the large constant),
so `vol452` does not discharge the `Terminal455` volume field; see report. -/
theorem vol452_458 {k N : ℕ} [NeZero N] {α : ℝ} (hk2 : 2 ≤ k) (hαpos : 0 < α)
    {msize costseq Δrank : ℕ → ℝ} {steps : ℕ}
    (hInit : (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n) (hΔnn : ∀ n, 0 ≤ Δrank n)
    (hcost : ∀ n, costseq n ≤ Δrank n *
      (Real.log (100 * (Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) +
        100 * H442 k))
    (hSum452 : ∑ i ∈ Finset.range steps, Δrank i ≤
      Ctot452 * (k : ℝ) ^ 10 * (H442 k) ^ 7) :
    (N : ℝ) * α * Real.exp (-(Cvol452 * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤
      msize steps :=
  vol452 hk2 hαpos hInit hstep hcostnn hΔnn hcost hSum452

/-! ## §5. Step state, invariant, terminal predicate, mode gains -/

/-- One density-iteration state at fixed `k, N`: parts `X'`, endpoint sets
`W`, densities `γ`, common size floor `m`, per-coordinate Bohr data
`Γv j, ρv j` with centres `cj` (Sub448 `gamma448` form), Row density `a`
and volume ratio `V` (Sub454 `αseq`/`Vseq` scalars). -/
structure State458 (k N : ℕ) where
  X' : Fin k → Finset (ZMod N)
  W : Fin k → Finset (ZMod N)
  γ : Fin k → ℝ
  m : ℕ
  Γv : Fin k → Finset (AddChar (ZMod N) ℂ)
  ρv : Fin k → ℝ
  cj : Fin k → ZMod N
  a : ℝ
  V : ℝ

/-- Step invariant: all `Terminal455` fields except the `Z438` bound
(supplied by `Term458` via `two_sided438`), plus centred `γ` form,
regular per-coordinate Bohr sets, densities `a`, and the `Terminal455`
volume floor `Nα·exp(-Cinit452·H²) ≤ m` (assumed preserved by
`StepSpec458`; not a consequence of `vol452`, see header). -/
structure Inv458 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ)
    (s : State458 k N) : Prop where
  mpos : 0 < s.m
  mcards : ∀ i, s.m ≤ (s.X' i).card
  gamma_pos : ∀ j, 0 < s.γ j
  gamma_le_one : ∀ j, s.γ j ≤ 1
  gamma_low : ∀ j, Real.exp (-(C442g * H442 k)) ≤ s.γ j
  XsubS : ∀ i, s.X' i ⊆ S
  Wdouble : ∀ j, ∀ w ∈ s.W j, ∃ z ∈ S, w = z + z
  vol_floor : (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (s.m : ℝ)
  gamma_def : ∀ j, s.γ j = gamma448 (s.W j) (s.Γv j) (s.ρv j) (s.cj j)
  rho_pos : ∀ j, 0 < s.ρv j
  rho_le_two : ∀ j, s.ρv j ≤ 2
  reg : ∀ j, IsRegularBohr (s.Γv j) (s.ρv j)
  XsubB : ∀ j, s.X' j ⊆ bohrSet (s.Γv j) (s.ρv j)
  WsubB : ∀ j, s.W j ⊆ bohrSet (s.Γv j) (s.ρv j)
  a_pos : 0 < s.a
  a_le_one : s.a ≤ 1
  V_pos : 0 < s.V
  V_le_one : s.V ≤ 1
  a_dens_W : ∀ j, s.a ≤ ((s.W j).card : ℝ) /
    (((bohrSet (s.Γv j) (s.ρv j)).card : ℝ))
  a_dens_X : ∀ j, s.a ≤ ((s.X' j).card : ℝ) /
    (((bohrSet (s.Γv j) (s.ρv j)).card : ℝ))

/-- Terminal predicate: Sub441 `two_sided438` tests for `kernel455`
(Sub457) at some bound `B` and even `p ≥ 2` with `((4B)^k)³ ≤ 2^p`
(Row/C2/G2k forms verbatim from `terminal_Z455`). -/
def Term458 {k N : ℕ} (s : State458 k N) : Prop :=
  ∃ (B : ℝ) (p : ℕ), 1 ≤ B ∧ 2 ≤ p ∧ Even p ∧
    ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
    (∀ i j, i < j → ∀ (x : ↥(s.X' i)) (y : ↥(s.X' j)),
      0 ≤ kernel455 s.X' s.W s.γ i j x y ∧
        kernel455 s.X' s.W s.γ i j x y ≤ B) ∧
    (∀ i j, i < j → ∀ x : ↥(s.X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (kernel455 s.X' s.W s.γ i j x)) ∧
    (∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (p + 1)) ∧
    (∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 s.X' s.W s.γ i j) ≤ (2 : ℝ) ^ (k * p))

/-- Row-mode gain (Sub454 ledger form at `ε=eps452 k, δc=deltac452 k`):
`a` gains `1+min(ε²δc·(a/V²),1/16)/2`, `V` shrinks by `/10`
(`VolStep458`/`Vseq` form), `γ` unchanged. -/
def RowGain458 {k N : ℕ} (s t : State458 k N) : Prop :=
  s.a * (1 + min ((eps452 k) ^ 2 * (deltac452 k) * (s.a / (s.V) ^ 2))
      (1 / 16) / 2) ≤ t.a ∧
  t.V ≤ s.V / 10 ∧ t.γ = s.γ

/-- C2-mode gain: `a,V` unchanged, `∏γ` gains `1+deltaC2452 k`
(Sub454 `c2_gain452` factor `(log2/32)/(9216k²)`). -/
def C2Gain458 {k N : ℕ} (s t : State458 k N) : Prop :=
  t.a = s.a ∧ t.V = s.V ∧
  (∏ j, s.γ j) * (1 + deltaC2452 k) ≤ ∏ j, t.γ j

/-- G2k-mode gain: `a,V` unchanged, `∏γ` gains `1+deltaG452 k`
(factor `(log2/32)/k`). -/
def G2kGain458 {k N : ℕ} (s t : State458 k N) : Prop :=
  t.a = s.a ∧ t.V = s.V ∧
  (∏ j, s.γ j) * (1 + deltaG452 k) ≤ ∏ j, t.γ j

/-- **StepSpec458** (remaining geometric hypothesis, flagged): at every
`Inv458` state there is an `Inv458` successor, stuttering at terminal
states, otherwise Row/C2/G2k-mode gains as above.  The per-pair inputs
(`row_successor458`, `c2_gain458`, `g2k_gain458`,
`sampler438c_of_setup458`, trim `trim438_spec438`/`row_trim455`) are proved
in §2–§3; the coherence assembly (common scales, frozen targets, `hDev458`
at the carrier, sampler setup/doubling per step, volume-floor preservation)
is not discharged here. -/
def StepSpec458 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  ∀ s : State458 k N, Inv458 S α s → ∃ t : State458 k N,
    Inv458 S α t ∧ (Term458 s → t = s) ∧
    (¬ Term458 s → RowGain458 s t ∨ C2Gain458 s t ∨ G2kGain458 s t)

/-- Terminal `Z` datum: `Term458` + `Inv458` ⇒ `2^-k ≤ Z438`
(Sub457 `terminal_Z455` via `Z438_eq_Zval455` + Sub441 `two_sided438`). -/
theorem Z_ge_of_term458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State458 k N} (hs : Inv458 S α s) (hTerm : Term458 s) :
    1 / (2 : ℝ) ^ k ≤ Z438 s.X' s.W s.γ := by
  obtain ⟨B, p, hB1, hp2, heven, hpL, hFB, hrow, hC2, hG2k⟩ := hTerm
  have hX'ne : ∀ i, (s.X' i).Nonempty := by
    intro i
    have hcard : 0 < (s.X' i).card := lt_of_lt_of_le hs.mpos (hs.mcards i)
    exact Finset.card_pos.mp hcard
  exact terminal_Z455 hX'ne hB1 hp2 heven hpL hFB hrow hC2 hG2k

/-! ## §6. Potential, two-phase gains, termination -/

/-- Potential `Φ(s) = min(a/V²,1)·a·∏γ`. -/
noncomputable def Phi458 {k N : ℕ} (s : State458 k N) : ℝ :=
  min (s.a / s.V ^ 2) 1 * s.a * ∏ j, s.γ j

theorem phi_pos458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State458 k N} (hs : Inv458 S α s) : 0 < Phi458 s := by
  unfold Phi458
  have hPi : (0 : ℝ) < s.a / s.V ^ 2 :=
    div_pos hs.a_pos (pow_pos hs.V_pos 2)
  exact mul_pos (mul_pos (lt_min hPi one_pos) hs.a_pos)
    (Finset.prod_pos fun j _ => hs.gamma_pos j)

theorem phi_le_one458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State458 k N} (hs : Inv458 S α s) : Phi458 s ≤ 1 := by
  unfold Phi458
  have hP0 : (0 : ℝ) ≤ ∏ j, s.γ j :=
    Finset.prod_nonneg fun j _ => (hs.gamma_pos j).le
  have hP1 : (∏ j, s.γ j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hs.gamma_pos j).le)
      (fun j _ => hs.gamma_le_one j)
  have hmin1 : min (s.a / s.V ^ 2) 1 ≤ 1 := min_le_right _ _
  have hmin0 : (0 : ℝ) ≤ min (s.a / s.V ^ 2) 1 :=
    le_min (div_nonneg hs.a_pos.le (pow_nonneg hs.V_pos.le 2)) zero_le_one
  calc min (s.a / s.V ^ 2) 1 * s.a * (∏ j, s.γ j)
      ≤ (1 * 1) * (∏ j, s.γ j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hmin1 hs.a_le_one hs.a_pos.le zero_le_one) hP0
    _ ≤ 1 := by simpa using hP1

theorem pi_nonneg458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s : State458 k N} (hs : Inv458 S α s) : (0 : ℝ) ≤ s.a / s.V ^ 2 :=
  div_nonneg hs.a_pos.le (pow_nonneg hs.V_pos.le 2)

/-- Row phase-1/ledger step: `a` mono and `Π=a/V²` gains `×100`
(Sub454 `pi_mul100_452` form, using `V'≤V/10` and `a'≥a`). -/
theorem pi100_of_row458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    {s t : State458 k N} (hs : Inv458 S α s) (ht : Inv458 S α t)
    (hRow : RowGain458 s t) :
    s.a ≤ t.a ∧ 100 * (s.a / s.V ^ 2) ≤ t.a / t.V ^ 2 := by
  obtain ⟨hag, hVstep, -⟩ := hRow
  have hfactor : (0 : ℝ) ≤
      min ((eps452 k) ^ 2 * (deltac452 k) * (s.a / s.V ^ 2)) (1 / 16) :=
    le_min (mul_nonneg (mul_nonneg (sq_nonneg _) (deltac452_nonneg458 k))
      (pi_nonneg458 hs)) (by norm_num)
  have ha_le : s.a ≤ t.a := by
    calc s.a = s.a * 1 := (mul_one _).symm
      _ ≤ s.a * (1 + min ((eps452 k) ^ 2 * (deltac452 k) *
            (s.a / s.V ^ 2)) (1 / 16) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hfactor]) hs.a_pos.le
      _ ≤ t.a := hag
  have hV2 : t.V ^ 2 ≤ (s.V / 10) ^ 2 :=
    pow_le_pow_left₀ ht.V_pos.le hVstep 2
  have heq : s.a / (s.V / 10) ^ 2 = 100 * (s.a / s.V ^ 2) := by
    have h10 : (s.V / 10) ^ 2 = s.V ^ 2 / 100 := by ring
    rw [h10]
    field_simp [hs.V_pos.ne']
  refine ⟨ha_le, le_trans (le_of_eq heq.symm) ?_⟩
  calc s.a / (s.V / 10) ^ 2 ≤ s.a / t.V ^ 2 :=
        div_le_div_of_nonneg_left hs.a_pos.le (pow_pos ht.V_pos 2) hV2
    _ ≤ t.a / t.V ^ 2 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right ha_le
          (inv_nonneg.mpr (pow_pos ht.V_pos 2).le)

/-- **One-step potential gain (two-phase).**  At a Row/C2/G2k step,
`Φ` gains `(1+deltaMin458 k)`, except possibly at a single Row crossing
step `a/V² < 1 ≤ a'/V'²`, where `Φ` still gains `≥1`.  Row phase 2
(`Π≥1`) uses `min(ε²δcΠ,1/16) ≥ ε²δc` (`eps_deltac_le458`); Row phase 1
(`Π<1`, `Π'<1`) uses `Π'≥100Π`; C2/G2k use `deltaC2452`/`deltaG452`. -/
theorem phi_gain458 {k N : ℕ} [NeZero N] {S : Finset (ZMod N)} {α : ℝ}
    (hk : 1 ≤ k) {s t : State458 k N}
    (hs : Inv458 S α s) (ht : Inv458 S α t)
    (hmode : RowGain458 s t ∨ C2Gain458 s t ∨ G2kGain458 s t) :
    Phi458 s * (1 + deltaMin458 k) ≤ Phi458 t ∨
      ((s.a / s.V ^ 2 < 1 ∧ 1 ≤ t.a / t.V ^ 2) ∧ Phi458 s ≤ Phi458 t) := by
  have hδpos : 0 < deltaMin458 k := deltaMin458_pos458 hk
  have hδ1 : deltaMin458 k ≤ 1 := deltaMin458_le_one458 hk
  have hPs0 : (0 : ℝ) ≤ ∏ j, s.γ j :=
    Finset.prod_nonneg fun j _ => (hs.gamma_pos j).le
  have hΦs0 : (0 : ℝ) ≤ Phi458 s := (phi_pos458 hs).le
  rcases hmode with hRow | hC2 | hG2k
  · obtain ⟨ha_le, hPi100⟩ := pi100_of_row458 hs ht hRow
    obtain ⟨hag, -, hγeq⟩ := hRow
    have hPeq : (∏ j, t.γ j) = ∏ j, s.γ j := by rw [hγeq]
    have hPisnn : (0 : ℝ) ≤ s.a / s.V ^ 2 := pi_nonneg458 hs
    have hPitnn : (0 : ℝ) ≤ t.a / t.V ^ 2 := pi_nonneg458 ht
    by_cases hcase1 : 1 ≤ s.a / s.V ^ 2
    · left
      have hPitge : 1 ≤ t.a / t.V ^ 2 := le_trans hcase1 (by linarith [hPi100, hPisnn])
      have hmin_gain : (eps452 k) ^ 2 * (deltac452 k) ≤
          min ((eps452 k) ^ 2 * (deltac452 k) * (s.a / s.V ^ 2)) (1 / 16) := by
        have hge : (eps452 k) ^ 2 * (deltac452 k) * 1 ≤
            (eps452 k) ^ 2 * (deltac452 k) * (s.a / s.V ^ 2) :=
          mul_le_mul_of_nonneg_left hcase1
            (mul_nonneg (sq_nonneg _) (deltac452_nonneg458 k))
        have hmin : min ((eps452 k) ^ 2 * (deltac452 k)) (1 / 16 : ℝ) ≤
            min ((eps452 k) ^ 2 * (deltac452 k) * (s.a / s.V ^ 2)) (1 / 16) :=
          min_le_min (by simpa using hge) le_rfl
        rwa [min_eq_left (eps_deltac_le458 hk)] at hmin
      have ha_gain : s.a * (1 + ((eps452 k) ^ 2 * (deltac452 k)) / 2) ≤ t.a :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [hmin_gain])
          hs.a_pos.le) hag
      have ha_gainδ : s.a * (1 + deltaMin458 k) ≤ t.a :=
        le_trans (mul_le_mul_of_nonneg_left
          (by linarith [deltaMin458_le_eps458 k]) hs.a_pos.le) ha_gain
      calc Phi458 s * (1 + deltaMin458 k)
          = (s.a * (1 + deltaMin458 k)) * (∏ j, s.γ j) := by
            unfold Phi458
            rw [min_eq_right hcase1]
            ring
        _ ≤ t.a * (∏ j, s.γ j) :=
            mul_le_mul_of_nonneg_right ha_gainδ hPs0
        _ = Phi458 t := by
            unfold Phi458
            rw [min_eq_right hPitge, hPeq]
            ring
    · have hPislt : s.a / s.V ^ 2 < 1 := lt_of_not_ge hcase1
      by_cases hcase2 : 1 ≤ t.a / t.V ^ 2
      · right
        refine ⟨⟨hPislt, hcase2⟩, ?_⟩
        calc Phi458 s = (s.a / s.V ^ 2) * s.a * (∏ j, s.γ j) := by
              unfold Phi458
              rw [min_eq_left hPislt.le]
          _ ≤ 1 * t.a * (∏ j, s.γ j) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hPislt.le ha_le hs.a_pos.le zero_le_one) hPs0
          _ ≤ Phi458 t := by
              simp only [Phi458, min_eq_right hcase2, hPeq]
              exact le_rfl
      · left
        have hPitlt : t.a / t.V ^ 2 < 1 := lt_of_not_ge hcase2
        have h100 : 100 * ((s.a / s.V ^ 2) * s.a * (∏ j, s.γ j)) ≤
            (t.a / t.V ^ 2) * t.a * (∏ j, s.γ j) := by
          have h1 : (100 * (s.a / s.V ^ 2)) * s.a ≤ (t.a / t.V ^ 2) * t.a :=
            mul_le_mul hPi100 ha_le hs.a_pos.le hPitnn
          calc 100 * ((s.a / s.V ^ 2) * s.a * (∏ j, s.γ j))
              = ((100 * (s.a / s.V ^ 2)) * s.a) * (∏ j, s.γ j) := by ring
            _ ≤ ((t.a / t.V ^ 2) * t.a) * (∏ j, s.γ j) :=
                mul_le_mul_of_nonneg_right h1 hPs0
            _ = (t.a / t.V ^ 2) * t.a * (∏ j, s.γ j) := by ring
        calc Phi458 s * (1 + deltaMin458 k)
            ≤ Phi458 s * 100 :=
              mul_le_mul_of_nonneg_left (by linarith [hδ1]) hΦs0
          _ = 100 * ((s.a / s.V ^ 2) * s.a * (∏ j, s.γ j)) := by
              unfold Phi458
              rw [min_eq_left hPislt.le]
              ring
          _ ≤ (t.a / t.V ^ 2) * t.a * (∏ j, s.γ j) := h100
          _ = Phi458 t := by
              unfold Phi458
              rw [min_eq_left hPitlt.le, hPeq]
  · obtain ⟨haeq, hVeq, hgain⟩ := hC2
    left
    have hPieq : t.a / t.V ^ 2 = s.a / s.V ^ 2 := by rw [← haeq, ← hVeq]
    have hminnn : (0 : ℝ) ≤ min (s.a / s.V ^ 2) 1 * s.a :=
      mul_nonneg (le_min (pi_nonneg458 hs) zero_le_one) hs.a_pos.le
    have hstep : (∏ j, s.γ j) * (1 + deltaMin458 k) ≤ ∏ j, t.γ j :=
      le_trans (mul_le_mul_of_nonneg_left
        (by linarith [deltaMin458_le_deltaC458 k]) hPs0) hgain
    calc Phi458 s * (1 + deltaMin458 k)
        = (min (s.a / s.V ^ 2) 1 * s.a) * ((∏ j, s.γ j) * (1 + deltaMin458 k)) := by
          unfold Phi458; ring
      _ ≤ (min (s.a / s.V ^ 2) 1 * s.a) * (∏ j, t.γ j) :=
          mul_le_mul_of_nonneg_left hstep hminnn
      _ = Phi458 t := by
          unfold Phi458
          rw [← hPieq, ← haeq]
  · obtain ⟨haeq, hVeq, hgain⟩ := hG2k
    left
    have hPieq : t.a / t.V ^ 2 = s.a / s.V ^ 2 := by rw [← haeq, ← hVeq]
    have hminnn : (0 : ℝ) ≤ min (s.a / s.V ^ 2) 1 * s.a :=
      mul_nonneg (le_min (pi_nonneg458 hs) zero_le_one) hs.a_pos.le
    have hstep : (∏ j, s.γ j) * (1 + deltaMin458 k) ≤ ∏ j, t.γ j :=
      le_trans (mul_le_mul_of_nonneg_left
        (by linarith [deltaMin458_le_deltaG458 k]) hPs0) hgain
    calc Phi458 s * (1 + deltaMin458 k)
        = (min (s.a / s.V ^ 2) 1 * s.a) * ((∏ j, s.γ j) * (1 + deltaMin458 k)) := by
          unfold Phi458; ring
      _ ≤ (min (s.a / s.V ^ 2) 1 * s.a) * (∏ j, t.γ j) :=
          mul_le_mul_of_nonneg_left hstep hminnn
      _ = Phi458 t := by
          unfold Phi458
          rw [← hPieq, ← haeq]

/-- **Termination from steps (two-phase).**  From `StepSpec458` and an
initial `Inv458` state, some `seq n` is `Term458`.  Proof: dependent-choice
sequence (Sub457 `exists_seq_of_step455`); if never terminal, `Π` is monotone
(`pi100_of_row458` / unchanged `a,V`), so at most one Row crossing step;
`phi_gain458` then gives `(1+δ)^n·Φ₀ ≤ Φₙ·(1+δ)^(B n)` with `B n ≤ 1`,
contradicting `Φ ≤ 1` for large `n` (`pow_unbounded_of_one_lt`).  This is
the `exists_terminal_from_steps458` of the assignment: `ledger452` bounds
(`row_steps_bound452` phase 1 `Π<1` via `×100`, phase 2/C2/G2k via
`ledger_fin452`) in infinite-sequence form. -/
theorem exists_terminal_from_steps458 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} (hk : 1 ≤ k)
    (hstep : StepSpec458 (k := k) S α) {s0 : State458 k N}
    (h0 : Inv458 S α s0) :
    ∃ s : State458 k N, Inv458 S α s ∧ Term458 s := by
  classical
  obtain ⟨seq, hseq0, hInvSeq, hStepSeq⟩ := exists_seq_of_step455
    (Inv := Inv458 S α)
    (Step := fun s t : State458 k N => (Term458 s → t = s) ∧
      (¬ Term458 s → RowGain458 s t ∨ C2Gain458 s t ∨ G2kGain458 s t)) h0
    (fun s hs => by
      obtain ⟨t, ht1, ht2, ht3⟩ := hstep s hs
      exact ⟨t, ⟨ht2, ht3⟩, ht1⟩)
  have hδpos : 0 < deltaMin458 k := deltaMin458_pos458 hk
  have hδ1 : deltaMin458 k ≤ 1 := deltaMin458_le_one458 hk
  set Pi : ℕ → ℝ := fun n => (seq n).a / (seq n).V ^ 2 with hPidef
  set Φ : ℕ → ℝ := fun n => Phi458 (seq n) with hΦdef
  have hPinn : ∀ n, (0 : ℝ) ≤ Pi n := by
    intro n
    have h := hInvSeq n
    exact div_nonneg h.a_pos.le (pow_nonneg h.V_pos.le 2)
  have hmode : ∀ n, ¬ Term458 (seq n) →
      RowGain458 (seq n) (seq (n + 1)) ∨ C2Gain458 (seq n) (seq (n + 1)) ∨
        G2kGain458 (seq n) (seq (n + 1)) :=
    fun n hn => (hStepSeq n).2 hn
  have hPi_step : ∀ n, Pi n ≤ Pi (n + 1) := by
    intro n
    by_cases hTn : Term458 (seq n)
    · have heq : seq (n + 1) = seq n := (hStepSeq n).1 hTn
      show Pi n ≤ Pi (n + 1)
      have h2 : Pi (n + 1) = (seq (n + 1)).a / (seq (n + 1)).V ^ 2 := rfl
      have h1 : Pi n = (seq n).a / (seq n).V ^ 2 := rfl
      rw [h1, h2, heq]
    · rcases hmode n hTn with hRow | hC2 | hG2k
      · obtain ⟨-, h100⟩ := pi100_of_row458 (hInvSeq n) (hInvSeq (n + 1)) hRow
        have hnn := hPinn n
        show Pi n ≤ Pi (n + 1)
        have h2 : Pi (n + 1) = (seq (n + 1)).a / (seq (n + 1)).V ^ 2 := rfl
        have h1 : Pi n = (seq n).a / (seq n).V ^ 2 := rfl
        rw [h1, h2]
        linarith [h100, hnn]
      · obtain ⟨haeq, hVeq, -⟩ := hC2
        show Pi n ≤ Pi (n + 1)
        have h2 : Pi (n + 1) = (seq (n + 1)).a / (seq (n + 1)).V ^ 2 := rfl
        have h1 : Pi n = (seq n).a / (seq n).V ^ 2 := rfl
        rw [h1, h2, haeq, hVeq]
      · obtain ⟨haeq, hVeq, -⟩ := hG2k
        show Pi n ≤ Pi (n + 1)
        have h2 : Pi (n + 1) = (seq (n + 1)).a / (seq (n + 1)).V ^ 2 := rfl
        have h1 : Pi n = (seq n).a / (seq n).V ^ 2 := rfl
        rw [h1, h2, haeq, hVeq]
  have hPi_mono : Monotone Pi := monotone_nat_of_le_succ hPi_step
  have hbad_unique : ∀ i j, (Pi i < 1 ∧ 1 ≤ Pi (i + 1)) →
      (Pi j < 1 ∧ 1 ≤ Pi (j + 1)) → i = j := by
    intro i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : Pi (i + 1) ≤ Pi j := hPi_mono (by omega)
      linarith [hi.2, hj.1, hle]
    · have hle : Pi (j + 1) ≤ Pi i := hPi_mono (by omega)
      linarith [hj.2, hi.1, hle]
  set B : ℕ → ℕ := fun n =>
    if ∃ i, i < n ∧ (Pi i < 1 ∧ 1 ≤ Pi (i + 1)) then 1 else 0 with hBdef
  have hBapply : ∀ n, B n =
      (if ∃ i, i < n ∧ (Pi i < 1 ∧ 1 ≤ Pi (i + 1)) then 1 else 0) :=
    fun n => rfl
  have hB_le : ∀ n, B n ≤ 1 := by
    intro n
    rw [hBapply n]
    split_ifs <;> omega
  have hΦ0pos : 0 < Φ 0 := by
    have h : Φ 0 = Phi458 (seq 0) := rfl
    rw [h]
    exact phi_pos458 (hInvSeq 0)
  have hΦle : ∀ n, Φ n ≤ 1 := by
    intro n
    have h : Φ n = Phi458 (seq n) := rfl
    rw [h]
    exact phi_le_one458 (hInvSeq n)
  have hΦnn : ∀ n, (0 : ℝ) ≤ Φ n := fun n => (phi_pos458 (hInvSeq n)).le
  have hgain_or : ∀ n, ¬ Term458 (seq n) →
      Φ n * (1 + deltaMin458 k) ≤ Φ (n + 1) ∨
        ((Pi n < 1 ∧ 1 ≤ Pi (n + 1)) ∧ Φ n ≤ Φ (n + 1)) := by
    intro n hn
    have h := phi_gain458 hk (hInvSeq n) (hInvSeq (n + 1)) (hmode n hn)
    have hΦn : Φ n = Phi458 (seq n) := rfl
    have hΦn1 : Φ (n + 1) = Phi458 (seq (n + 1)) := rfl
    have hPin : Pi n = (seq n).a / (seq n).V ^ 2 := rfl
    have hPin1 : Pi (n + 1) = (seq (n + 1)).a / (seq (n + 1)).V ^ 2 := rfl
    rw [hΦn, hΦn1, hPin, hPin1]
    exact h
  suffices hex : ∃ n, Term458 (seq n) by
    obtain ⟨n, hn⟩ := hex
    exact ⟨seq n, hInvSeq n, hn⟩
  by_contra hcon
  push_neg at hcon
  have hgrow : ∀ n, (1 + deltaMin458 k) ^ n * Φ 0 ≤
      Φ n * (1 + deltaMin458 k) ^ (B n) := by
    intro n
    induction n with
    | zero =>
      have hB0 : B 0 = 0 := by
        rw [hBapply 0]
        exact if_neg (by rintro ⟨i, hi, -⟩; omega)
      rw [hB0]
      simp
    | succ n ih =>
      have h1δ : (0 : ℝ) ≤ 1 + deltaMin458 k := by linarith [hδpos]
      have hpow1 : (1 : ℝ) ≤ 1 + deltaMin458 k := by linarith [hδpos]
      rcases hgain_or n (hcon n) with hgain | hbad
      · -- gain step: B monotone
        have hBmono : B n ≤ B (n + 1) := by
          rw [hBapply n, hBapply (n + 1)]
          by_cases hex1 : ∃ i, i < n ∧ (Pi i < 1 ∧ 1 ≤ Pi (i + 1))
          · rw [if_pos hex1]
            obtain ⟨i, hi, hib⟩ := hex1
            rw [if_pos ⟨i, by omega, hib⟩]
          · rw [if_neg hex1]
            exact Nat.zero_le _
        calc (1 + deltaMin458 k) ^ (n + 1) * Φ 0
            = (1 + deltaMin458 k) * ((1 + deltaMin458 k) ^ n * Φ 0) := by
              rw [pow_succ]; ring
          _ ≤ (1 + deltaMin458 k) * (Φ n * (1 + deltaMin458 k) ^ (B n)) :=
              mul_le_mul_of_nonneg_left ih h1δ
          _ = (Φ n * (1 + deltaMin458 k)) * (1 + deltaMin458 k) ^ (B n) := by
              ring
          _ ≤ Φ (n + 1) * (1 + deltaMin458 k) ^ (B n) :=
              mul_le_mul_of_nonneg_right hgain
                (pow_nonneg h1δ _)
          _ ≤ Φ (n + 1) * (1 + deltaMin458 k) ^ (B (n + 1)) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hpow1 hBmono) (hΦnn (n + 1))
      · -- crossing step: gain ≥1, B becomes 1, at most one crossing
        obtain ⟨hbadpair, hΦstep⟩ := hbad
        have hBsn1 : B (n + 1) = 1 := by
          rw [hBapply (n + 1)]
          exact if_pos ⟨n, Nat.lt_succ_self n, hbadpair⟩
        by_cases hexn : ∃ i, i < n ∧ (Pi i < 1 ∧ 1 ≤ Pi (i + 1))
        · obtain ⟨i, hi_lt, hi_bad⟩ := hexn
          have hEq : i = n := hbad_unique i n hi_bad hbadpair
          exfalso
          omega
        · have hBn0 : B n = 0 := by
            rw [hBapply n]
            exact if_neg hexn
          calc (1 + deltaMin458 k) ^ (n + 1) * Φ 0
              = (1 + deltaMin458 k) * ((1 + deltaMin458 k) ^ n * Φ 0) := by
                rw [pow_succ]; ring
            _ ≤ (1 + deltaMin458 k) * (Φ n * (1 + deltaMin458 k) ^ (B n)) :=
                mul_le_mul_of_nonneg_left ih h1δ
            _ = Φ n * (1 + deltaMin458 k) := by
                rw [hBn0, pow_zero, mul_one]; ring
            _ ≤ Φ (n + 1) * (1 + deltaMin458 k) := by
                have h := mul_le_mul_of_nonneg_right hΦstep h1δ
                simpa using h
            _ = Φ (n + 1) * (1 + deltaMin458 k) ^ (B (n + 1)) := by
                rw [hBsn1]; simp
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ((1 + deltaMin458 k) / Φ 0)
    (show (1 : ℝ) < 1 + deltaMin458 k by linarith [hδpos])
  have hgt : (1 + deltaMin458 k) < (1 + deltaMin458 k) ^ s * Φ 0 :=
    (div_lt_iff₀ hΦ0pos).mp hs
  have hle1 : (1 + deltaMin458 k) ^ s * Φ 0 ≤ 1 + deltaMin458 k := by
    refine le_trans (hgrow s) ?_
    have hpowB : (1 + deltaMin458 k) ^ (B s) ≤ (1 + deltaMin458 k) ^ 1 :=
      pow_le_pow_right₀ (by linarith [hδpos]) (hB_le s)
    calc Φ s * (1 + deltaMin458 k) ^ (B s)
        ≤ 1 * (1 + deltaMin458 k) ^ 1 :=
          mul_le_mul (hΦle s) hpowB (pow_nonneg (by linarith [hδpos]) _)
            zero_le_one
      _ = 1 + deltaMin458 k := by simp
  linarith [hgt, hle1]

/-! ## §7. Initial state from Init452 -/

/-- Initial `Inv458` state from Sub454 `Init452` (via `gamma452_of_init452`):
`X' j = S ∩ B_j`, `W j = W442 S B_j` (Sub447 doubled form),
`γ j = gammaVal442 S B_j = gamma448 … 0`, `m = ⌈Nα·exp(-Cinit452·H²)⌉₊`,
`a = (α/2)·exp(-300H)` (≤ both densities, via `gamma_ge_of_half_density442`
and rank `≤100H`), `V=1`, centres `0`.  Requires `2≤k` (for `gamma442`'s
`log α⁻¹ ≤ 4000H`; the `a`-floor here is the weaker `exp(-300H)`-scaled
density, not `exp(-4000H)` — see report). -/
theorem exists_initial_state458 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    (hInit : Init452) {S : Finset (ZMod N)} {α : ℝ} (hNodd : Odd N)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1) :
    ∃ s0 : State458 k N, Inv458 S α s0 := by
  classical
  obtain ⟨Γv, ρv, hprops, hγlow442⟩ :=
    gamma452_of_init452 (S := S) hInit hNodd hk2 hαlow hα1
  obtain ⟨hρpos, hρ2, hreg, hrank, hσlow, hnest, hdens, hdenshalf, hvol⟩ :=
    hprops
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
    Sub69MdblBound.one_le_Dd (by omega)
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
    lt_of_lt_of_le one_pos hDd1
  have hαpos : 0 < α :=
    lt_of_lt_of_le (one_div_pos.mpr
      (mul_pos (by norm_num) (pow_pos hDdpos 4))) hαlow
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  set a0 : ℝ := (α / 2) * Real.exp (-(300 * H442 k)) with ha0def
  have ha0pos : 0 < a0 := mul_pos (by linarith [hαpos]) (Real.exp_pos _)
  have hexp300le1 : Real.exp (-(300 * H442 k)) ≤ 1 := by
    have hle : Real.exp (-(300 * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr
        (mul_nonneg (by norm_num) hHpos.le))
    simpa using hle
  have ha0_le_half : a0 ≤ α / 2 := by
    rw [ha0def]
    calc (α / 2) * Real.exp (-(300 * H442 k))
        ≤ (α / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp300le1 (by linarith [hαpos])
      _ = α / 2 := mul_one _
  have ha01 : a0 ≤ 1 := le_trans ha0_le_half (by linarith [hα1])
  have hBpos : ∀ j, (0 : ℝ) < ((bohrSet (Γv j) (ρv j)).card : ℝ) := by
    intro j
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet (hρpos j).le⟩
  have hWsubB : ∀ j, W442 S (bohrSet (Γv j) (ρv j)) ⊆
      bohrSet (Γv j) (ρv j) := by
    intro j w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact mem_half442.mp (Finset.mem_inter.mp hz).2
  have hγdef : ∀ j, gammaVal442 S (bohrSet (Γv j) (ρv j)) =
      gamma448 (W442 S (bohrSet (Γv j) (ρv j))) (Γv j) (ρv j) 0 := by
    intro j
    unfold gammaVal442 gamma448
    rw [dens127_zero_eq_density442]
    unfold density438
    rw [Finset.inter_eq_left.mpr (hWsubB j)]
  have hγle1 : ∀ j, gammaVal442 S (bohrSet (Γv j) (ρv j)) ≤ 1 := by
    intro j
    unfold gammaVal442
    rw [div_le_one (hBpos j)]
    exact_mod_cast Finset.card_le_card (hWsubB j)
  have hγdensW : ∀ j, a0 ≤ gammaVal442 S (bohrSet (Γv j) (ρv j)) := by
    intro j
    have hge := gamma_ge_of_half_density442 hNodd (hρpos j) (hρ2 j)
      hαpos.le (hdenshalf j)
    have hrankj : ((Γv j).card : ℝ) ≤ 100 * H442 k := by
      have h := hrank j
      rw [show C442 = (100 : ℝ) from rfl] at h
      exact h
    have hlog10 : Real.log 10 ≤ 3 :=
      le_trans (le_of_lt log_ten_lt) (by norm_num)
    have h10le : ((10 : ℝ) ^ ((Γv j).card)) ≤ Real.exp (300 * H442 k) := by
      calc ((10 : ℝ) ^ ((Γv j).card))
          = (Real.exp (Real.log 10)) ^ ((Γv j).card) := by
            rw [Real.exp_log (show (0 : ℝ) < 10 by norm_num)]
        _ = Real.exp (((Γv j).card : ℝ) * Real.log 10) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (300 * H442 k) := by
            apply Real.exp_le_exp.mpr
            calc ((Γv j).card : ℝ) * Real.log 10
                ≤ (100 * H442 k) * 3 :=
                  mul_le_mul hrankj hlog10
                    (Real.log_nonneg (by norm_num))
                    (mul_nonneg (by norm_num) hHpos.le)
              _ = 300 * H442 k := by ring
    have hinvle : (Real.exp (300 * H442 k))⁻¹ ≤
        (((10 : ℝ) ^ ((Γv j).card)))⁻¹ :=
      inv_anti₀ (pow_pos (by norm_num) _) h10le
    have hapos2 : (0 : ℝ) ≤ α / 2 := by linarith [hαpos]
    calc a0 = (α / 2) * (Real.exp (300 * H442 k))⁻¹ := by
          rw [ha0def, Real.exp_neg]
      _ ≤ (α / 2) * (((10 : ℝ) ^ ((Γv j).card)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinvle hapos2
      _ = (α / 2) / (10 : ℝ) ^ ((Γv j).card) := by
          simp only [div_eq_mul_inv]
      _ ≤ gammaVal442 S (bohrSet (Γv j) (ρv j)) := hge
  have hXdens : ∀ j, a0 ≤ ((S ∩ bohrSet (Γv j) (ρv j)).card : ℝ) /
      ((bohrSet (Γv j) (ρv j)).card : ℝ) := by
    intro j
    rw [le_div_iff₀ (hBpos j)]
    exact le_trans (mul_le_mul_of_nonneg_right ha0_le_half (hBpos j).le)
      (hdens j)
  -- Size floor `m0 = ⌈Nα·exp(-Cinit452·H²)⌉₊ ≤ |S ∩ B_j|`.
  set bound : ℝ := (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2))
    with hbdef
  have hbpos : 0 < bound :=
    mul_pos (mul_pos (by exact_mod_cast NeZero.pos N) hαpos) (Real.exp_pos _)
  set m0 : ℕ := ⌈bound⌉₊ with hm0def
  have hm0pos : 0 < m0 := Nat.ceil_pos.mpr hbpos
  have hexpH2half : Real.exp (-(H442 k) ^ 2) ≤ 1 / 2 := by
    have hH2ge : (1 : ℝ) ≤ (H442 k) ^ 2 := by
      have h := pow_le_pow_left₀ (zero_le_one) hH1 2
      simpa using h
    have h1 : Real.exp (-(H442 k) ^ 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith [hH2ge])
    have h2 : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have hle : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h := inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hle
      have h3 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rwa [h3] at h
    exact le_trans h1 h2
  have hm0le : ∀ j, m0 ≤ (S ∩ bohrSet (Γv j) (ρv j)).card := by
    intro j
    rw [hm0def, Nat.ceil_le]
    have hvolj : (N : ℝ) * Real.exp (-(20000 * (H442 k) ^ 2)) ≤
        ((bohrSet (Γv j) (ρv j)).card : ℝ) := by
      have h := hvol j
      rw [show C442vol = (20000 : ℝ) from rfl] at h
      exact h
    have hexpfac : Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤
        Real.exp (-(20000 * (H442 k) ^ 2)) / 2 := by
      calc Real.exp (-(Cinit452 * (H442 k) ^ 2))
          = Real.exp (-(20000 * (H442 k) ^ 2)) * Real.exp (-(H442 k) ^ 2) := by
            have hC : Cinit452 = 20001 := rfl
            rw [hC, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-(20000 * (H442 k) ^ 2)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hexpH2half (Real.exp_pos _).le
        _ = Real.exp (-(20000 * (H442 k) ^ 2)) / 2 := by ring
    have hboundle : bound ≤ (α / 2) * ((bohrSet (Γv j) (ρv j)).card : ℝ) := by
      calc bound = ((N : ℝ) * α) * Real.exp (-(Cinit452 * (H442 k) ^ 2)) := by
            rw [hbdef]
        _ ≤ ((N : ℝ) * α) * (Real.exp (-(20000 * (H442 k) ^ 2)) / 2) :=
            mul_le_mul_of_nonneg_left hexpfac
              (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
        _ = (α / 2) * ((N : ℝ) * Real.exp (-(20000 * (H442 k) ^ 2))) := by ring
        _ ≤ (α / 2) * ((bohrSet (Γv j) (ρv j)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hvolj (by linarith [hαpos])
    exact le_trans hboundle (hdens j)
  refine ⟨⟨fun j => S ∩ bohrSet (Γv j) (ρv j),
    fun j => W442 S (bohrSet (Γv j) (ρv j)),
    fun j => gammaVal442 S (bohrSet (Γv j) (ρv j)), m0, Γv, ρv,
    fun _ => 0, a0, 1⟩, ?_⟩
  refine ⟨hm0pos, hm0le, fun j => lt_of_lt_of_le (Real.exp_pos _) (hγlow442 j).1,
    hγle1, fun j => (hγlow442 j).1, fun i => Finset.inter_subset_left, ?_,
    ?_, hγdef, hρpos, hρ2, hreg,
    fun j => Finset.inter_subset_right, hWsubB, ha0pos, ha01,
    one_pos, le_rfl, fun j => hγdensW j, hXdens⟩
  · intro j w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨z, (Finset.mem_inter.mp hz).1, rfl⟩
  · exact Nat.le_ceil _

/-! ## §8. Small `k≤1`: direct terminal fields, and the main theorem -/

/-- For `k ≤ 1` there are no collision pairs, so `Z438 = 1 ≥ 2^-k`. -/
theorem Z438_eq_one_of_k_le_one458 {k N : ℕ} [NeZero N] (hk : k ≤ 1)
    {X' : Fin k → Finset (ZMod N)} (hX' : ∀ i, (X' i).Nonempty)
    (W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) :
    Z438 X' W γ = 1 := by
  classical
  haveI : IsEmpty (CollisionPair k) := by
    refine ⟨fun p => ?_⟩
    have h1 := p.i.2
    have h2 := p.j.2
    have h3 : p.i.val < p.j.val := p.hij
    omega
  haveI : Nonempty (Ω438 X') :=
    ⟨⟨fun i => Classical.choose (hX' i),
      Fintype.mem_piFinset.mpr (fun i => Classical.choose_spec (hX' i))⟩⟩
  unfold Z438
  have hprod : (fun x : Ω438 X' => ∏ p : CollisionPair k,
      kernel438 W γ x.val p) = fun _ => 1 := by
    funext x
    simp
  rw [hprod]
  exact weightedExpect_const _ uniformWeight_sum_eq_one 1

/-- `Terminal455` fields directly for `k ≤ 1` (`X'=S`, `W=S+S`, `γ≡1`,
`m=⌈bound⌉₊` resp. `+1` at `k=0` where `α` may be `0` since `Dd 0 = 0`). -/
theorem terminal_fields_of_k_le_one458 {k N : ℕ} [NeZero N] (hk : k ≤ 1)
    {S : Finset (ZMod N)} {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
      (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (m : ℝ) := by
  classical
  have hexpγle1 : Real.exp (-(C442g * H442 k)) ≤ 1 := by
    have hle : Real.exp (-(C442g * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (neg_nonpos.mpr
        (mul_nonneg C442g_nonneg458 (H442_pos k).le))
    simpa using hle
  have hWS : ∀ (W : Fin k → Finset (ZMod N)) (j : Fin k) (w : ZMod N),
      w ∈ (fun _ => S.image (fun z : ZMod N => z + z)) j →
      ∃ z ∈ S, w = z + z := by
    intro W j w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨z, hz, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ => S, fun _ => S.image (fun z : ZMod N => z + z),
      fun _ => 1, ⌈(N : ℝ) * α *
        Real.exp (-(Cinit452 * (H442 0) ^ 2))⌉₊ + 1,
      by omega, fun i => Fin.elim0 i, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun i => Fin.elim0 i,
      fun j => Fin.elim0 j, ?_, ?_⟩
    · have hZ := Z438_eq_one_of_k_le_one458 (k := 0) (by norm_num)
        (X' := fun _ : Fin 0 => S) (fun i => Fin.elim0 i)
        (fun _ => S.image (fun z : ZMod N => z + z)) (fun _ => 1)
      rw [hZ]
      norm_num
    · have h := Nat.le_ceil ((N : ℝ) * α *
        Real.exp (-(Cinit452 * (H442 0) ^ 2)))
      have hcast : ((⌈(N : ℝ) * α *
          Real.exp (-(Cinit452 * (H442 0) ^ 2))⌉₊ : ℝ)) ≤
          ((⌈(N : ℝ) * α * Real.exp (-(Cinit452 * (H442 0) ^ 2))⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact le_trans h hcast
  · have hk1 : 1 ≤ k := by omega
    have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd k :=
      Sub69MdblBound.one_le_Dd hk1
    have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd k :=
      lt_of_lt_of_le one_pos hDd1
    have hαpos : 0 < α :=
      lt_of_lt_of_le (one_div_pos.mpr
        (mul_pos (by norm_num) (pow_pos hDdpos 4))) hαlow
    have hbpos : (0 : ℝ) < (N : ℝ) * α *
        Real.exp (-(Cinit452 * (H442 k) ^ 2)) :=
      mul_pos (mul_pos (by exact_mod_cast NeZero.pos N) hαpos)
        (Real.exp_pos _)
    have hexple1 : Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ 1 := by
      have hle : Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (neg_nonpos.mpr
          (mul_nonneg Cinit452_nonneg458 (pow_nonneg (H442_pos k).le 2)))
      simpa using hle
    have hboundS : (N : ℝ) * α *
        Real.exp (-(Cinit452 * (H442 k) ^ 2)) ≤ (S.card : ℝ) := by
      calc (N : ℝ) * α * Real.exp (-(Cinit452 * (H442 k) ^ 2))
          ≤ (N : ℝ) * α * 1 :=
            mul_le_mul_of_nonneg_left hexple1
              (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
        _ ≤ (S.card : ℝ) := by simpa using hαN
    have hSne : ∀ i : Fin k, (S : Finset (ZMod N)).Nonempty := by
      intro i
      have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hbpos hboundS
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    refine ⟨fun _ => S, fun _ => S.image (fun z : ZMod N => z + z),
      fun _ => 1, ⌈(N : ℝ) * α *
        Real.exp (-(Cinit452 * (H442 k) ^ 2))⌉₊,
      Nat.ceil_pos.mpr hbpos, ?_, fun j => one_pos, fun j => hexpγle1,
      fun i => Finset.Subset.refl S,
      fun j w hw => hWS (fun _ => S.image (fun z : ZMod N => z + z)) j w hw,
      ?_, ?_⟩
    · intro i
      rw [Nat.ceil_le]
      exact hboundS
    · have hZ := Z438_eq_one_of_k_le_one458 hk hSne
        (fun _ => S.image (fun z : ZMod N => z + z)) (fun _ => 1)
      rw [hZ, one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · exact Nat.le_ceil _

/-- **Terminal455 production.**  `Terminal455` verbatim, modulo exactly:
`OutSpanDev458` (parts (c)(d) of `SamplerDefect455` at every level datum,
§2 — feeding `OutSpanDev452`/`row_successor458`), `Init452` (Sub454, for
the initial state §7), `VolStep458` (§1, the `/10` ratio feeding
`row_successor458_vol`; the potential uses its `V↦V/10` form in
`StepSpec458`), and `StepSpec458` (§5, the geometric step assembly, flagged
in the header/report).  For `k≥2` the proof is: initial state
(`exists_initial_state458`) → two-phase termination
(`exists_terminal_from_steps458`) → terminal fields with `Z` from
`two_sided438` (`Z_ge_of_term458`, Sub457 `terminal_Z455`); for `k≤1`
direct (`terminal_fields_of_k_le_one458`). -/
theorem terminal455_production458
    (hCD : ∀ (N : ℕ) [NeZero N], @OutSpanDev458 (ZMod N) _ _ _)
    (hInit : Init452)
    (hVol : ∀ (N : ℕ) [NeZero N], @VolStep458 (ZMod N) _ _)
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec458 (k := k) (N := N) S α) :
    Terminal455 := by
  intro k N _ S α hNodd hαlow hα1 hαN
  by_cases hk2 : 2 ≤ k
  · obtain ⟨s0, hs0⟩ := exists_initial_state458 hk2 hInit hNodd hαlow hα1
    obtain ⟨sT, hsTinv, hsTterm⟩ := exists_terminal_from_steps458
      (k := k) (N := N) (S := S) (α := α) (by omega) (hStep S) hs0
    refine ⟨sT.X', sT.W, sT.γ, sT.m, hsTinv.mpos, hsTinv.mcards,
      hsTinv.gamma_pos, hsTinv.gamma_low, hsTinv.XsubS, hsTinv.Wdouble,
      Z_ge_of_term458 hsTinv hsTterm, hsTinv.vol_floor⟩
  · have hk : k ≤ 1 := by omega
    exact terminal_fields_of_k_le_one458 hk hαlow hα1 hαN

end

#print axioms inSum_norm_le458
#print axioms outSpanDev452_of_CD458
#print axioms cor442_of_CD458
#print axioms row_successor458
#print axioms row_successor458_vol
#print axioms sampler438c_of_setup458
#print axioms c2_gain458
#print axioms g2k_gain458
#print axioms c2_grid_gain458
#print axioms phi_gain458
#print axioms exists_terminal_from_steps458
#print axioms exists_initial_state458
#print axioms terminal455_production458

end Erdos787Analytic.Sub460Terminal

