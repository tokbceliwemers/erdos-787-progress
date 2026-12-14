import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub300RelTransfer
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BohrCovering
import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub355DblEta2

/-!
# Sub464 — `VolStep460` modulo `CardRatio464`, empty-Γ step, `Terminal455` assembly

Scratch only: `C:\Temp\opencode\sub464_terminal.lean`.
Namespace `Erdos787Analytic.Sub467Terminal`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_terminal.lean`. No `lake build`,
no edits under `proofs/`.

Sibling check at start: `C:\Temp\opencode\sub464_layercake.md` is **absent**
(only `sub460_layercake.*` present), so the fallback form is used:
`hDev464` := Sub463 `scaledDev460_of_trim460` sufficient-condition form
verbatim (Sub463LayerCake.lean:945-950).  That form is a proved theorem,
so the `hDev464` component of `OutSpanDev464` is discharged in-file
(`hDev464_proved`); the remaining content of `OutSpanDev464` is exactly
Sub460 `OutSpanDev458` = `SamplerDefect455` parts (c)(d) verbatim, ∀s.

## Verbatim forms read in tree

* `Terminal455` (Sub457Iter.lean:630-639): `∀ {k N} [NeZero N] (S) {α},
  Odd N → 1/(17·Dd k⁴) ≤ α → α ≤ 1 → N·α ≤ |S| → ∃ X' W γ m, 0<m ∧
  ∀i, m≤|X' i| ∧ ∀j, 0<γ j ∧ ∀j, exp(-(C442g·H442 k)) ≤ γ j ∧
  ∀i, X' i⊆S ∧ ∀j, ∀w∈W j, ∃z∈S, w=z+z ∧ 1/2^k ≤ Z438 X' W γ ∧
  N·α·exp(-(Cinit452·(H442 k)²)) ≤ m`.  Volume-floor field:
  `(N:ℝ)·α·exp(-(Cinit452·(H442 k)^2)) ≤ (m:ℝ)`.
* `VolStep460` (Sub462Final.lean:347-358) = `VolStep458`
  (Sub460Terminal.lean:232-243) verbatim (same body, different name):
  `∀ {r} (γ) {ρ τ}, 0<ρ → ρ≤2 → 0<|univ.image γ| → IsRegularBohr _ ρ →
   ∀ {X}, X.Nonempty → X⊆Bohr _ ρ → 0<τ → τ≤1/4 → ∀ {χ ρ'},
   floor265 _ ρ τ X ≤ ρ' → ρ' ≤ 2·floor265 _ ρ τ X →
   |Bohr(insert χ _,ρ')| ≤ |Bohr _ ρ|/10`.
* `volStep460_proved_parts` (Sub462Final.lean:366-388): from the
  `VolStep460` antecedents (no shrink): `0<ρ' ∧ ρ'≤1/2 ∧ ρ'≤ρ ∧
  |B'|≤|B| ∧ log ρ⁻¹+2+2log|Γ| ≤ log ρ'⁻¹`.  Used here for `0<ρ'`, `ρ'≤ρ`.
* `floor265` (Sub300RelTransfer.lean:185-189):
  `(ρ·½·τ²)/(10⁶·|Γ|²·(1+T))`, `T=2log(2|Bohr(Γ,ρ)|/|X|)+2log 2`;
  `exists_regular_ge_floor265` (:199-205): `∃ρ', floor≤ρ' ∧ ρ'≤2floor ∧
  ρ'≤ρ ∧ 0<ρ' ∧ IsRegularBohr (insert χ Γ) ρ'`.
* `floor265_le455` (Sub457Iter.lean:711-715; wrapper `floor265_le458`
  Sub460Terminal:262-266): `floor265 Γ ρ τ X ≤ ρ/(32000000·|Γ|²)`.
* `terminal455_production458` (Sub460Terminal.lean:1605-1611):
  `Terminal455` modulo `(hCD : ∀N [NeZero N], OutSpanDev458)`,
  `(hInit : Init452)`, `(hVol : ∀N [NeZero N], VolStep458)`,
  `(hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec458 S α)`, where
  `StepSpec458` (:931-934) is `∀ s, Inv458 S α s → ∃ t, Inv458 S α t ∧
  (Term458 s → t=s) ∧ (¬Term458 s → RowGain458 s t ∨ C2Gain458 s t ∨
  G2kGain458 s t)`.
* `OutSpanDev458` (Sub460Terminal.lean:289-291) := `SamplerDefectCD458`
  (:275-285) = conjuncts (c)(d) of Sub456 `SamplerDefect455` verbatim:
  (c) `∀χ∈spanChars γ, χ≠0 → ‖relCoeff W χ − relCoeff B χ‖ ≤ (2^s)⁻¹`;
  (d) `‖∑χ∈spanΓ∖0, conj(rel_Tχ·rel_X'χ)·rel_Bχ‖ ≤ (2^s)⁻¹·(|G|/√(|T||X'|))`.

## Bohr card bounds in tree (BohrSets.lean read in full)

* `BohrSets.lean:244-247` `pow_card_mul_le_card_bohrSet`
  (`0≤ρ≤2`): `((ρ/10)^Γ.card)·(Fintype.card G) ≤ ((bohrSet Γ ρ).card:ℝ)`.
  This is the **only** `(card, bohrSet)` lemma in `BohrSets.lean`
  (grep `card_bohrSet|bohrSet.*card`: one hit, this one).  There is **no**
  upper bound `|B(Γ,ρ)| ≤ N·(2ρ+1)^|Γ|` (nor any `le_card_bohrSet`) in
  `BohrSets.lean`.
* `BohrCovering.lean:85-88` `card_bohrSet_two_mul_le` (`0<ρ≤1`):
  `|Bohr(Γ,2ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ)|`; `:496-499`
  `card_bohrSet_le_mul_card_bohrSet_half`: `|Bohr(Γ,ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ/2)|`
  (`0<ρ≤2`) — a **lower** bound on the smaller Bohr set (wrong direction
  for shrink); `:450-455` dilate bound under a ratio-maximizer hypothesis.
* `Sub355DblEta2.lean:164-169` `card_bohrSet_le_half276` (`t≤1/2`, one
  nontrivial `γ∈Γ`): `|Bohr(Γ,t)| ≤ |G|/2` (used for the empty-Γ step).

Why these do not prove the shrink: the absolute lower bound
`|B| ≥ (ρ/10)^d·N` and the trivial `|B'| ≤ N` give only
`|B'|/|B| ≤ (10/ρ)^d ≫ 1/` (and the doubling bound gives lower bounds on
`|B(Γ,ρ')|`, opposite direction).  The heuristic ratio
`|B(Γ,ρ')|/|B(Γ,ρ)| ≈ (ρ'/ρ)^d` is **not** an in-tree lemma in that form.
Hence `CardRatio464` below is a genuine remaining hypothesis, in exactly
the form needed at a floor265 step.

## Remaining hypotheses of `terminal464` (exact)

* `OutSpanDev464` (§3): `OutSpanDev458` (c)(d) ∀s verbatim **and**
  `hDev464` (Sub463 scaled-deviation sufficient condition).  The second
  conjunct is proved (`hDev464_proved`); the first is remaining.
* `CardRatio464` (§1): `∀{Γ ρ ρ'}, 0<ρ → 0<ρ' → ρ'≤ρ →
  |Bohr(Γ,ρ')| ≤ (3ρ'/ρ)^|Γ|·|Bohr(Γ,ρ)|`.  **False in this universal
  generality, proved in-file** (`not_cardRatio464_universal`: `ZMod 2`,
  `Γ={psi455}`, `ρ=1`, `ρ'=1/10`, both Bohr sets `{0}`, `1 ≰ 0.3`; same
  small-Bohr obstruction as Sub462 header for `VolStep460` itself).  A
  non-vacuous form needs extra size/regularity antecedents not present
  in `VolStep460`; the pointwise form actually consumed is isolated as
  `card_insert_le_div_ten464_of_pointwise`.
* `Init452` (Sub454Final:221), fed verbatim to
  `terminal455_production458`.
* `StepSpec464` (§4) := `StepSpec458` verbatim (full-state successor
  coherence, Sub460Terminal:931-934).  Per-pair successors are proved
  wrappers (`stepSpec464_row_successor464`, `_c2_grid464`, `_g2k464`,
  citing Sub460 `row_successor458_vol`/`c2_grid_gain458`/`g2k_gain458`);
  the full `Fin k`-state assembly (common scales, frozen trim targets,
  `hDev` at the trim carrier, sampler setup/doubling per step,
  volume-floor preservation) is exactly the Sub460 coherence gap and is
  **not** discharged.  Note every per-pair input requires `0<|Γ|`
  (`SamplerSetup458` / explicit `hdpos`): the `Γ=∅` initial step is
  covered only by the separate §2 lemmas (shrink `≤1/2`, **not** `≤1/10`).

The empty-Γ step (§2): `floor265 ∅ ρ τ X = 0` (denominator `10⁶·0²·(1+T)=0`),
so the floor interval forces `ρ'=0`; `Bohr(∅,ρ)=univ`; for `χ≠0`,
`|Bohr({χ},0)| ≤ N/2` (`card_bohrSet_le_half276` at `t=0`), i.e. one
halving (`log 2 ≤ log(N/|B'|)`) — **not** the `/10` shrink of
`VolStep460` (whose antecedent `0<|Γ|` already excludes `Γ=∅`).
`IsRegularBohr {χ} 0` is proved directly.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub460Terminal
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub467Terminal

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. `CardRatio464` + `VolStep460` from literal `floor265` -/

/-- **CardRatio464** (remaining Bohr-ratio hypothesis, exact form needed):
at the *same* frequency set `Γ`, the Bohr set shrinks polynomially in the
radius ratio: `|Bohr(Γ,ρ')| ≤ (3ρ'/ρ)^|Γ| · |Bohr(Γ,ρ)|` for `0<ρ'≤ρ`.
No `insert χ` factor is needed in the application: monotonicity in `Γ`
(`bohrSet_subset438`) absorbs the inserted character.  This is **not** an
in-tree lemma (see header: `BohrSets.lean` has only the lower bound
`pow_card_mul_le_card_bohrSet`; `BohrCovering` doubling bounds go the
wrong way), and in this fully universal form it is false (report
counterexample) — it is the hypothesis `volStep464` is modulo, exactly as
`VolStep460` itself is kept as a hypothesis in Sub462. -/
def CardRatio464 : Prop :=
  ∀ {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ},
    0 < ρ → 0 < ρ' → ρ' ≤ ρ →
    ((bohrSet Γ ρ').card : ℝ) ≤
      (3 * ρ' / ρ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ)

/-- `(3ρ'/ρ)^d ≤ 1/10` when `d ≥ 1` and `3ρ'/ρ ≤ 1/10` (write `d=e+1`,
`base^{e+1} = base^e·base ≤ 1·base`). -/
theorem pow_three_mul_div_le_ten464 {d : ℕ} {ρ ρ' : ℝ}
    (hρ0 : 0 < ρ) (hρ'pos : 0 < ρ') (hd : 1 ≤ d)
    (hbase : 3 * ρ' / ρ ≤ 1 / 10) :
    (3 * ρ' / ρ) ^ d ≤ 1 / 10 := by
  have hbase0 : (0 : ℝ) ≤ 3 * ρ' / ρ :=
    div_nonneg (mul_nonneg (by norm_num) hρ'pos.le) hρ0.le
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [pow_succ]
  calc (3 * ρ' / ρ) ^ e * (3 * ρ' / ρ)
      ≤ 1 * (3 * ρ' / ρ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_one₀ hbase0 (le_trans hbase (by norm_num))) hbase0
    _ = 3 * ρ' / ρ := one_mul _
    _ ≤ 1 / 10 := hbase

/-- Floor ratio bound: at a literal `floor265` step
(`ρ' ≤ 2·floor265 Γ ρ τ X`), `3ρ'/ρ ≤ 1/10`.  From
`floor265_le455` (Sub457Iter:711-715): `floor ≤ ρ/(32000000·|Γ|²)`, so
`ρ' ≤ ρ/(16000000·|Γ|²)` and `3ρ'/ρ ≤ 3/(16000000·|Γ|²) ≤ 3/16000000`. -/
theorem three_mul_div_le_of_floor464 {Γ : Finset (AddChar G ℂ)}
    {ρ τ ρ' : ℝ} {X : Finset G}
    (hρ0 : 0 < ρ) (hdpos : 0 < (Γ.card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ)
    (hle : ρ' ≤ 2 * floor265 Γ ρ τ X) :
    3 * ρ' / ρ ≤ 1 / 10 := by
  classical
  have hdposN : 0 < Γ.card := Nat.cast_pos.mp hdpos
  have hd1R : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hdposN
  have hd2ge : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 := one_le_pow₀ hd1R
  have hfloor := floor265_le455 hρ0 hdpos hτ hτ4 hX hXB
  have hdenpos : (0 : ℝ) < 16000000 * (Γ.card : ℝ) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hdpos 2)
  have hρ'bound : ρ' ≤ ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
    have h1 : ρ' ≤ 2 * (ρ / (32000000 * (Γ.card : ℝ) ^ 2)) :=
      le_trans hle (mul_le_mul_of_nonneg_left hfloor (by norm_num))
    have h2 : 2 * (ρ / (32000000 * (Γ.card : ℝ) ^ 2)) =
        ρ / (16000000 * (Γ.card : ℝ) ^ 2) := by
      field_simp [hdpos.ne']
      ring
    rwa [h2] at h1
  have hdiv : ρ' / ρ ≤ 1 / (16000000 * (Γ.card : ℝ) ^ 2) := by
    have h1 : ρ' / ρ ≤ (ρ / (16000000 * (Γ.card : ℝ) ^ 2)) / ρ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hρ'bound
        (inv_nonneg.mpr hρ0.le)
    have h2 : (ρ / (16000000 * (Γ.card : ℝ) ^ 2)) / ρ =
        1 / (16000000 * (Γ.card : ℝ) ^ 2) := by
      field_simp [hρ0.ne', hdenpos.ne']
    rwa [h2] at h1
  have hle16 : (1 : ℝ) / (16000000 * (Γ.card : ℝ) ^ 2) ≤ 1 / 16000000 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16000000)
    calc (16000000 : ℝ) = 16000000 * 1 := (mul_one _).symm
      _ ≤ 16000000 * (Γ.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hd2ge (by norm_num)
  calc 3 * ρ' / ρ = 3 * (ρ' / ρ) := by ring
    _ ≤ 3 * (1 / (16000000 * (Γ.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ 3 * (1 / 16000000 : ℝ) :=
        mul_le_mul_of_nonneg_left hle16 (by norm_num)
    _ ≤ 1 / 10 := by norm_num

/-- Pointwise shrink step (the exact form consumed at a floor265 step):
monotonicity in `Γ` + a pointwise ratio bound at `(Γ,ρ,ρ')` + the floor
ratio `3ρ'/ρ ≤ 1/10` give `|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|/10`. -/
theorem card_insert_le_div_ten464_of_pointwise
    {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} {ρ ρ' : ℝ}
    (hρ0 : 0 < ρ) (hρ'pos : 0 < ρ') (hd : 1 ≤ Γ.card)
    (hbase : 3 * ρ' / ρ ≤ 1 / 10)
    (hratio : ((bohrSet Γ ρ').card : ℝ) ≤
      (3 * ρ' / ρ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ)) :
    ((bohrSet (insert χ Γ) ρ').card : ℝ) ≤
      ((bohrSet Γ ρ).card : ℝ) / 10 := by
  have hmono : ((bohrSet (insert χ Γ) ρ').card : ℝ) ≤
      ((bohrSet Γ ρ').card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (bohrSet_subset438 (Finset.subset_insert χ Γ) le_rfl)
  have hpow := pow_three_mul_div_le_ten464 hρ0 hρ'pos hd hbase
  calc ((bohrSet (insert χ Γ) ρ').card : ℝ)
      ≤ ((bohrSet Γ ρ').card : ℝ) := hmono
    _ ≤ (3 * ρ' / ρ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) := hratio
    _ ≤ (1 / 10 : ℝ) * ((bohrSet Γ ρ).card : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = ((bohrSet Γ ρ).card : ℝ) / 10 := by ring

/-- **volStep464**: `VolStep460` (Sub462Final:347-358 verbatim) modulo
`CardRatio464`.  `0<ρ'` and `ρ'≤ρ` are the proved parts of
`volStep460_proved_parts` (Sub462Final:366-388, via
`floor_interval_bounds270`); the ratio `3ρ'/ρ ≤ 1/10` is
`three_mul_div_le_of_floor464` (from `floor265_le455`); the shrink is
`card_insert_le_div_ten464_of_pointwise` at the pointwise ratio supplied
by `CardRatio464`. -/
theorem volStep464_of_cardRatio464
    (hCard : CardRatio464 (G := G)) :
    Erdos787Analytic.Sub462Final.VolStep460 (G := G) := by
  intro r γ ρ τ hρ0 hρ2 hdpos _hreg X hX hXB hτ hτ4 χ ρ' hge hle
  obtain ⟨hρ'pos, -, hρ'leρ, -, -⟩ :=
    Erdos787Analytic.Sub462Final.volStep460_proved_parts (χ := χ) γ hρ0 hρ2 hdpos
      hτ hτ4 hX hXB hge hle
  have hd : 1 ≤ (Finset.univ.image γ).card :=
    Nat.cast_pos.mp hdpos
  have hbase := three_mul_div_le_of_floor464 (Γ := Finset.univ.image γ)
    hρ0 hdpos hτ hτ4 hX hXB hle
  have hratio := hCard (Γ := Finset.univ.image γ) (ρ := ρ) (ρ' := ρ')
    hρ0 hρ'pos hρ'leρ
  exact card_insert_le_div_ten464_of_pointwise hρ0 hρ'pos hd hbase hratio

/-- `VolStep458` (Sub460Terminal:232-243) from `VolStep460`: the two
definitions have identical bodies; this is the hypothesis-match check
feeding `terminal455_production458`. -/
theorem volStep458_of_volStep460464
    (h : Erdos787Analytic.Sub462Final.VolStep460 (G := G)) :
    Erdos787Analytic.Sub460Terminal.VolStep458 (G := G) := by
  intro r γ ρ τ hρ0 hρ2 hdpos hreg X hX hXB hτ hτ4 χ ρ' hge hle
  exact h γ hρ0 hρ2 hdpos hreg hX hXB hτ hτ4 hge hle

/-- **Regular floor step + shrink, modulo `CardRatio464`**: the radius
`ρ'` supplied by `exists_regular_ge_floor265` (Sub300RelTransfer:199-205)
in `[floor265, 2·floor265]` is regular for `insert χ Γ`, lies `≤ρ`, is
positive, and (modulo `CardRatio464`) shrinks the Bohr set by `/10`. -/
theorem exists_regular_step464
    (hCard : CardRatio464 (G := G))
    {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} {ρ τ : ℝ} {X : Finset G}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hdpos : 0 < (Γ.card : ℝ))
    (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ) :
    ∃ ρ', floor265 Γ ρ τ X ≤ ρ' ∧ ρ' ≤ 2 * floor265 Γ ρ τ X ∧ ρ' ≤ ρ ∧
      0 < ρ' ∧ IsRegularBohr (insert χ Γ) ρ' ∧
      ((bohrSet (insert χ Γ) ρ').card : ℝ) ≤
        ((bohrSet Γ ρ).card : ℝ) / 10 := by
  obtain ⟨ρ', hge, hle, hleρ, hρ'pos, hreg⟩ :=
    Erdos787Analytic.Sub300RelTransfer.exists_regular_ge_floor265
      (Γ := Γ) (χ := χ) hρ0 hρ2 hdpos hτ hτ4 hX hXB
  have hd : 1 ≤ Γ.card := Nat.cast_pos.mp hdpos
  have hbase := three_mul_div_le_of_floor464 hρ0 hdpos hτ hτ4 hX hXB hle
  have hratio := hCard (Γ := Γ) (ρ := ρ) (ρ' := ρ') hρ0 hρ'pos hleρ
  exact ⟨ρ', hge, hle, hleρ, hρ'pos, hreg,
    card_insert_le_div_ten464_of_pointwise hρ0 hρ'pos hd hbase hratio⟩

/-- `Bohr({psi455}, t) = {0}` on `ZMod 2` for `0 ≤ t < 2`
(`psi455 1 = -1`, `‖-1-1‖ = 2`). -/
theorem bohrSet_psi455_eq_singleton464 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2) :
    bohrSet {psi455} t = {0} := by
  ext x
  rw [mem_bohrSet, Finset.mem_singleton]
  constructor
  · intro hx
    rcases zmod2_cases455 x with rfl | rfl
    · rfl
    · have h1 := hx psi455 (Finset.mem_singleton_self psi455)
      rw [psi455_one455] at h1
      have hn : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
      rw [hn] at h1
      linarith
  · intro hx γ hγ
    have hγeq : γ = psi455 := Finset.mem_singleton.mp hγ
    subst hx
    rw [hγeq, psi455_zero455]
    simpa using ht0

/-- **Flag (proved): `CardRatio464` is false in fully universal form.**
On `ZMod 2` with `Γ={psi455}`, `ρ=1`, `ρ'=1/10`: both Bohr sets are
`{0}` (card `1`), but `(3ρ'/ρ)^|Γ|·|B| = 3/10 < 1`.  Hence
`volStep464_of_cardRatio464` is modulo a hypothesis that no proof can
supply universally; a non-vacuous ratio theorem needs extra
size/regularity antecedents (absent from `VolStep460`), exactly the
small-Bohr obstruction already flagged for `VolStep460` in Sub462
(header: `|B'|≥1` while `|B|/10<1` possible).  The pointwise lemma
`card_insert_le_div_ten464_of_pointwise` is the non-vacuous form
consumed at a step. -/
theorem not_cardRatio464_universal : ¬ CardRatio464 (G := ZMod 2) := by
  intro h
  have hspec := h (Γ := {psi455}) (ρ := 1) (ρ' := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  rw [bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 / 10 : ℝ) < 2),
    bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 : ℝ) < 2)] at hspec
  simp at hspec
  norm_num at hspec

/-! ## §2. The `Γ = ∅` initial step: `floor265 = 0`, shrink `≤ 1/2` -/

/-- `floor265 ∅ ρ τ X = 0`: the denominator `10⁶·|∅|²·(1+T)` is `0`. -/
theorem floor265_empty464 {ρ τ : ℝ} {X : Finset G} :
    floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X = 0 := by
  unfold floor265
  simp

/-- `Bohr(∅,ρ) = univ`. -/
theorem bohrSet_empty464 {ρ : ℝ} :
    bohrSet (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- `|Bohr(∅,ρ)| = |G|`. -/
theorem card_bohrSet_empty464 {ρ : ℝ} :
    ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) =
      (Fintype.card G : ℝ) := by
  rw [bohrSet_empty464]
  simp

/-- `IsRegularBohr {χ} 0` directly from the definition
(`BohrSets.lean:98-103`): both dilates of `0` are `0`, and
`1−100δ·1 ≤ 1 ≤ 1+100δ·1` since `δ ≤ 1/(100·1)`. -/
theorem isRegularBohr_singleton_zero464 {χ : AddChar G ℂ} :
    IsRegularBohr {χ} (0 : ℝ) := by
  intro δ hδ0 _hδle
  have hc : (0 : ℝ) ≤ ((bohrSet {χ} (0 : ℝ)).card : ℝ) :=
    Nat.cast_nonneg _
  have hδnn : (0 : ℝ) ≤ 100 * δ := mul_nonneg (by norm_num) hδ0.le
  simp only [Finset.card_singleton, Nat.cast_one, mul_zero]
  constructor <;> nlinarith [mul_nonneg hδnn hc]

/-- **Empty-Γ step (volStep464_empty)**: at `Γ=∅` the floor interval
forces `ρ'=0`, and for nontrivial `χ` (`χ≠0` as an `AddChar`, i.e. not
the trivial character),
`|Bohr({χ},0)| ≤ |Bohr(∅,ρ)|/2 = |G|/2` — one halving, i.e.
`log 2 ≤ log(|G|/|Bohr({χ},0)|)`.  This is **not** the `/10` shrink of
`VolStep460` (whose `0<|Γ|` antecedent excludes `Γ=∅`); it is the
initial-step volume cost.  The bound is
`Sub355DblEta2.card_bohrSet_le_half276` (`t=0≤1/2`, one nontrivial
member), general-`G` form of `MidpointCount`'s
`card_bohrSet_singleton_half_le_half142`. -/
theorem volStep464_empty {χ : AddChar G ℂ} (hχ : χ ≠ 0)
    {ρ τ ρ' : ℝ} {X : Finset G}
    (hge : floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X) :
    ρ' = 0 ∧
    ((bohrSet (insert χ (∅ : Finset (AddChar G ℂ))) ρ').card : ℝ) ≤
      ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) / 2 ∧
    ((bohrSet (insert χ (∅ : Finset (AddChar G ℂ))) ρ').card : ℝ) ≤
      (Fintype.card G : ℝ) / 2 ∧
    Real.log 2 ≤
      Real.log (((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) /
        ((bohrSet (insert χ (∅ : Finset (AddChar G ℂ))) ρ').card : ℝ)) := by
  have hf0 := floor265_empty464 (ρ := ρ) (τ := τ) (X := X)
  rw [hf0] at hge hle
  have hρ'0 : ρ' = 0 := le_antisymm (by linarith) hge
  have hins : insert χ (∅ : Finset (AddChar G ℂ)) = {χ} := by simp
  have hhalf : ((bohrSet {χ} (0 : ℝ)).card : ℝ) ≤
      (Fintype.card G : ℝ) / 2 :=
    Erdos787Analytic.Sub355DblEta2.card_bohrSet_le_half276 (by norm_num)
      ⟨χ, Finset.mem_singleton_self χ, hχ⟩
  have hB'pos : (0 : ℝ) <
      ((bohrSet (insert χ (∅ : Finset (AddChar G ℂ))) ρ').card : ℝ) := by
    rw [hρ'0, hins]
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_bohrSet (le_refl 0)⟩
  have hcardB : ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) =
      (Fintype.card G : ℝ) := card_bohrSet_empty464
  refine ⟨hρ'0, ?_, ?_, ?_⟩
  · rw [hρ'0, hins, hcardB]; exact hhalf
  · rw [hρ'0, hins]; exact hhalf
  · have hratio2 : (2 : ℝ) ≤
        ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) /
          ((bohrSet (insert χ (∅ : Finset (AddChar G ℂ))) ρ').card : ℝ) := by
      rw [le_div_iff₀ hB'pos, hcardB, hρ'0, hins]
      linarith [hhalf]
    exact Real.log_le_log (by norm_num) hratio2

/-- Trivial-config datum at `S = univ` (the `Γ=∅`, `B=univ`, `α=1`
endpoint): an injective tuple exists as soon as `k ≤ N`.  This is the
separate handling of the sampler setup's `0<|Γj|` antecedent at the
initial step; it is **not** used inside `terminal464` (whose
`StepSpec464` hypothesis covers the initial state), recorded here as
the formal empty-case content. -/
theorem exists_injective_univ464 {k N : ℕ} [NeZero N] (hk : k ≤ N) :
    ∃ a : Fin k → ZMod N, Function.Injective a := by
  classical
  obtain ⟨T, _hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (ZMod N))) (n := k) (by
      simpa [Finset.card_univ, ZMod.card N] using hk)
  have hcardT : Fintype.card T = k := by
    rw [Fintype.card_coe, hTcard]
  let e := Fintype.equivFinOfCardEq hcardT
  refine ⟨fun i => ((e.symm i : T) : ZMod N), ?_⟩
  intro i j hij
  have h1 : e.symm i = e.symm j := Subtype.ext hij
  exact e.symm.injective h1

/-! ## §3. `OutSpanDev464` = (c)(d) verbatim + `hDev464` (discharged) -/

/-- **hDev464** (Sub463 `scaledDev460_of_trim460` sufficient-condition
form verbatim, Sub463LayerCake.lean:945-950): trim
`discNorm442 B W X' T ≤ 1−eps` gives scaled deviation `epss` only under
the extra scale condition `(|G|/|B|)(1−eps) ≤ 1−epss`. -/
def hDev464 : Prop :=
  ∀ {B W X' T : Finset G} {eps epss : ℝ},
    B.Nonempty →
    discNorm442 B W X' T ≤ 1 - eps →
    ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - eps) ≤ 1 - epss →
    epss ≤ |scaledDisc455 B W X' T - 1|

/-- `hDev464` is discharged: it is exactly Sub463
`scaledDev460_of_trim460`. -/
theorem hDev464_proved : hDev464 (G := G) := by
  intro B W X' T eps epss hB htrim hscale
  exact Erdos787Analytic.Sub463LayerCake.scaledDev460_of_trim460
    hB htrim hscale

/-- **OutSpanDev464**: Sub460 `OutSpanDev458` (parts (c)(d) of
`SamplerDefect455` verbatim, ∀ level `s` and step datum,
Sub460Terminal.lean:275-291) **and** `hDev464` (above). -/
def OutSpanDev464 : Prop :=
  Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G) ∧
    hDev464 (G := G)

/-- `OutSpanDev464` from `OutSpanDev458` (second conjunct proved). -/
theorem outSpanDev464_of_outSpanDev458
    (hCD : Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G)) :
    @OutSpanDev464 G _ _ _ :=
  ⟨hCD, hDev464_proved⟩

/-- `OutSpanDev464` is equivalent to `OutSpanDev458` (the `hDev464`
conjunct carries no remaining content). -/
theorem outSpanDev458_of_outSpanDev464
    (h : @OutSpanDev464 G _ _ _) :
    Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G) := h.1

/-! ## §4. `StepSpec464` := `StepSpec458` verbatim + per-pair successors -/

/-- **StepSpec464** := `StepSpec458` verbatim (Sub460Terminal.lean:931-934):
at every `Inv458` state an `Inv458` successor exists, stuttering at
terminal states, otherwise a Row/C2/G2k gain.  Hypothesis-match check:
`StepSpec458` already is the full-state successor-coherence statement;
the `RowFail/C2Fail/G2kFail` predicates of Sub440 `Gain438`
(:79-85) are *not* its form (they are graph-test failures on density
vectors, with successors supplied per-pair below).  The assembly of the
per-pair successors into a full `Fin k` state (common nested scales,
frozen trim targets, `hDev458` at the trim carrier, sampler
setup/doubling at each step, volume-floor preservation) is the Sub460
coherence gap (Sub460Terminal header §:92-105) and remains inside this
hypothesis. -/
def StepSpec464 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  @Erdos787Analytic.Sub460Terminal.StepSpec458 k N _ S α

/-- `StepSpec464 ↔ StepSpec458` (definitional). -/
theorem stepSpec464_iff458 {k N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (α : ℝ) :
    StepSpec464 (k := k) (N := N) S α ↔
      @Erdos787Analytic.Sub460Terminal.StepSpec458 k N _ S α :=
  Iff.rfl

/-- **Row successor at a step, modulo `OutSpanDev458` + `CardRatio464`**
(= Sub460 `row_successor458_vol` with `VolStep458` discharged by
`volStep464_of_cardRatio464`): the `RowFail`-side per-pair input to
`StepSpec464`.  Requires `0<|univ.image γ|` (sampler/row setup); the
`Γ=∅` case is §2, not this wrapper. -/
theorem stepSpec464_row_successor464
    (hCD : Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G))
    (hCard : CardRatio464 (G := G)) {r : ℕ}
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
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / 10 :=
  Erdos787Analytic.Sub460Terminal.row_successor458_vol hCD
    (volStep458_of_volStep460464 (volStep464_of_cardRatio464 hCard))
    γ hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα hε hδB hWdens hX'dens hδdens hsout hDev

/-- **C2 grid successor at a step, modulo sampler setup** (= Sub460
`c2_grid_gain458` verbatim): the `C2Fail`-side per-pair input.  The
hypothesis list includes `hdpos : 0<|Γj|` — the `sampler438c_proof452`
setup antecedent — so `Γj=∅` is excluded here (see §2). -/
theorem stepSpec464_c2_grid464
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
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
          dens127 W (bohrSet Γ' ρ') c :=
  Erdos787Analytic.Sub460Terminal.c2_grid_gain458 hk hp16 hXi hXj
    hγpos hγ1 hgrid hδsbound hρj0 hρj2 hreg hdpos hδspos hδs1 hWne hK1 hdbl

/-- **G2k successor at a step, modulo sampler setup** (= Sub460
`g2k_gain458` verbatim, centred form): the `G2kFail`-side per-pair
input.  `SamplerSetup458` contains `0<|Γj|`, excluding `Γj=∅`. -/
theorem stepSpec464_g2k464
    {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs K : ℝ} {p k : ℕ}
    (hk : 1 ≤ k)
    (hX : X.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hsetup : @Erdos787Analytic.Sub460Terminal.SamplerSetup458 G _ _ _ Γj ρj W T δs K)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    ∃ kk : ℕ, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (c : G),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) +
        Erdos787Analytic.Sub452Sampler438.rankBd452 δs W T K kk) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        dens127 W (bohrSet Γ' ρ') c :=
  Erdos787Analytic.Sub460Terminal.g2k_gain458 hk hX hγpos hγ1 hp16 hmom
    hsetup hδs

/-! ## §5. `terminal464`: `Terminal455` modulo the exact hypotheses -/

/-- **Terminal455 production (Sub464 form).**  `Terminal455` verbatim
(Sub457Iter:630-639, including the volume-floor field
`N·α·exp(-(Cinit452·(H442 k)^2)) ≤ m`), modulo exactly:

* `hCD : ∀N [NeZero N], OutSpanDev464` (§3: `SamplerDefect455` (c)(d)
  ∀s verbatim + `hDev464`, the latter discharged);
* `hInit : Init452` (Sub454Final:221);
* `hCard : ∀N [NeZero N], CardRatio464` (§1; false universally, see
  header/report — discharged into `VolStep458` by
  `volStep464_of_cardRatio464` + `volStep458_of_volStep460464`);
* `hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec464 S α` (§4 :=
  `StepSpec458` verbatim, the full-state coherence hypothesis).

Proof: `Sub460Terminal.terminal455_production458` with the components
extracted/supplied as above. -/
theorem terminal464
    (hCD : ∀ (N : ℕ) [NeZero N], OutSpanDev464 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N], CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec464 (k := k) (N := N) S α) :
    Terminal455 := by
  apply Erdos787Analytic.Sub460Terminal.terminal455_production458
  · intro N _
    exact outSpanDev458_of_outSpanDev464 (hCD N)
  · exact hInit
  · intro N _
    exact volStep458_of_volStep460464
      (volStep464_of_cardRatio464 (hCard N))
  · intro k N _ S α
    exact hStep S

/-- `terminal464` variant taking `OutSpanDev458` directly (the
`hDev464` conjunct of `OutSpanDev464` is proved, so nothing is lost):
`Terminal455` modulo `OutSpanDev458` + `Init452` + `CardRatio464` +
`StepSpec464`. -/
theorem terminal464_of_CD458_card464
    (hCD : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N], CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec464 (k := k) (N := N) S α) :
    Terminal455 :=
  terminal464
    (fun N _ => outSpanDev464_of_outSpanDev458 (hCD N))
    hInit hCard hStep

end

end Erdos787Analytic.Sub467Terminal

#print axioms Erdos787Analytic.Sub467Terminal.volStep464_of_cardRatio464
#print axioms Erdos787Analytic.Sub467Terminal.exists_regular_step464
#print axioms Erdos787Analytic.Sub467Terminal.volStep464_empty
#print axioms Erdos787Analytic.Sub467Terminal.hDev464_proved
#print axioms Erdos787Analytic.Sub467Terminal.stepSpec464_row_successor464
#print axioms Erdos787Analytic.Sub467Terminal.stepSpec464_c2_grid464
#print axioms Erdos787Analytic.Sub467Terminal.stepSpec464_g2k464
#print axioms Erdos787Analytic.Sub467Terminal.terminal464
#print axioms Erdos787Analytic.Sub467Terminal.not_cardRatio464_universal
