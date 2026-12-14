import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub300RelTransfer
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BohrCovering
import Erdos787Analytic.Sub458OutSpan
import Erdos787Analytic.Sub455Init
import Erdos787Analytic.Sub325Iiiv2
import Erdos787Analytic.Sub310FibreLemma2
import Erdos787Analytic.Sub355DblEta2

/-!
# Sub464 — `VolStep460` modulo pointwise `CardRatio464`, empty-Γ step,
`Terminal455` assembly (`terminal464`)

Scratch only: `C:\Temp\opencode\sub464_terminal.lean`.
Namespace `Erdos787Analytic.Sub469Terminal`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_terminal.lean`. No `lake build`,
no edits under `proofs/`.

## Verbatim forms read in tree

* `Terminal455` (Sub457Iter.lean:630-639): `∀ {k N} [NeZero N] (S) {α},
  Odd N → 1/(17·Dd k⁴) ≤ α → α ≤ 1 → N·α ≤ |S| → ∃ X' W γ m, 0<m ∧
  ∀i, m≤|X' i| ∧ ∀j, 0<γ j ∧ ∀j, exp(-(C442g·H442 k)) ≤ γ j ∧
  ∀i, X' i⊆S ∧ ∀j, ∀w∈W j, ∃z∈S, w=z+z ∧ 1/2^k ≤ Z438 X' W γ ∧
  N·α·exp(-(Cinit452·(H442 k)²)) ≤ m`. Volume-floor field (exact):
  `(N:ℝ)*α*Real.exp (-(Cinit452 * (H442 k)^2)) ≤ (m:ℝ)`.
* `terminal455_production458` (Sub460Terminal.lean:1605-1611):
  `Terminal455` modulo `(hCD : ∀N [NeZero N], OutSpanDev458)`,
  `(hInit : Init452)`, `(hVol : ∀N [NeZero N], VolStep458)`,
  `(hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec458 S α)`.
  `OutSpanDev458` (:289-291) := `SamplerDefectCD458` (:275-285) =
  Sub456 `SamplerDefect455` parts (c)(d) verbatim, ∀ stage data and
  every level `s`. `VolStep458` (:232-243) = `VolStep460`
  (Sub462Final.lean:347-358) verbatim (same body):
  `∀ {r} (γ) {ρ τ}, 0<ρ → ρ≤2 → 0<|univ.image γ| → IsRegularBohr _ ρ →
   ∀ {X}, X.Nonempty → X⊆Bohr _ ρ → 0<τ → τ≤1/4 → ∀ {χ ρ'},
   floor265 _ ρ τ X ≤ ρ' → ρ' ≤ 2·floor265 _ ρ τ X →
   |Bohr(insert χ _,ρ')| ≤ |Bohr _ ρ|/10`.
  `StepSpec458` (:931-934): `∀ s, Inv458 S α s → ∃ t, Inv458 S α t ∧
  (Term458 s → t=s) ∧ (¬Term458 s → RowGain458 s t ∨ C2Gain458 s t ∨
  G2kGain458 s t)` (per-step successor coherence; copied in §5).
  `volStep460_proved_parts` (Sub462Final:366-388): from the
  `VolStep460` antecedents (no shrink): `0<ρ' ∧ ρ'≤1/2 ∧ ρ'≤ρ ∧
  |B'|≤|B| ∧ log ρ⁻¹+2+2log|Γ| ≤ log ρ'⁻¹`, via
  `floor_interval_bounds270` (Sub325Iiiv2:361-370: `0<ρ' ∧ ρ'≤1/2`)
  and `floor265_bounds267` (Sub310FibreLemma2:66-70:
  `0<floor265 ∧ floor265 ≤ ρ/32`; since the `floor265` denominator
  `10⁶·|Γ|²·(1+T) ≥ 10⁶`, `2·floor ≤ ρ`).
* `floor265` (Sub300RelTransfer.lean:185-189):
  `(ρ·½·τ²)/(10⁶·|Γ|²·(1+T))`, `T = 2log(2|Bohr(Γ,ρ)|/|X|)+2log 2`;
  `exists_regular_ge_floor265` (:199-205): `∃ρ', floor≤ρ' ∧ ρ'≤2floor ∧
  ρ'≤ρ ∧ 0<ρ' ∧ IsRegularBohr (insert χ Γ) ρ'`.
* `SamplerDefect458` (Sub458OutSpan.lean:267-278) = Sub456 parts
  (b)+(c)+(d) at level `s` (`PlainHDefect458` :248-258 = (b));
  `outspanDev458` (:391-397): `OutSpanDev452` modulo
  `SamplerDefect458` at every `s`.
* `Init452` (Sub454Final.lean:221-233) is **false** universally
  (`Sub455Init.not_init452`: `k=1,N=1,S=∅,α=1`); the density-linked
  form is proved: `init452_proof455` (Sub455Init:121-124):
  `1/(17·Dd k⁴) ≤ α → α ≤ 1 → (N:ℝ)*α ≤ |S| →
  Init452Body455 S α` (body :92-103 verbatim = `Init452`'s
  existential), whole-group witness `Γplus=∅, σ≡1`;
  `init452_of_alpha_eq455` (:169-173): `_hNodd → S → hαlow → hα1 →
  α = |S|/N → Init452Body455` (Config call site, equality link).
* `card_insert_le_div_ten464_of_pointwise`
  (Sub467Terminal.lean:229-236) verbatim in §2 below: from
  `0<ρ, 0<ρ', 1≤|Γ|, 3ρ'/ρ≤1/10`, and the same-Γ ratio hypothesis
  `|Bohr(Γ,ρ')| ≤ (3ρ'/ρ)^|Γ|·|Bohr(Γ,ρ)|`, conclude
  `|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|/10`.
  `not_cardRatio464_universal` (:334-341): `ZMod 2`, `Γ={psi455}`,
  `ρ=1`, `ρ'=1/10`: both Bohr sets `{0}`, ratio `1 ≰ 3/10`.

## Bohr card bounds in tree (complete inventory)

* `BohrSets.lean:244-247` `pow_card_mul_le_card_bohrSet` (`0≤ρ≤2`):
  `((ρ/10)^Γ.card)·(Fintype.card G) ≤ ((bohrSet Γ ρ).card:ℝ)` — the
  **only** `(card, bohrSet)` lemma in `BohrSets.lean`
  (grep `card_bohrSet`: one hit). There is **no upper bound**
  `|B(Γ,ρ)| ≤ N·(2ρ+1)^|Γ|` (nor any `le_card_bohrSet`) in
  `BohrSets.lean`.
* `BohrCovering.lean:85-88` `card_bohrSet_two_mul_le` (`0<ρ≤1`):
  `|Bohr(Γ,2ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ)|`; `:496-499`
  `card_bohrSet_le_mul_card_bohrSet_half` (`0<ρ≤2`):
  `|Bohr(Γ,ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ/2)|` — a lower bound on the
  smaller Bohr set (wrong direction for shrink);
  `:450-455` `card_bohrSet_dilate_le_of_ratio_max`: dilate bound
  under a ratio-maximizer hypothesis.
* `Sub355DblEta2.lean:164-169` `card_bohrSet_le_half276` (`t≤1/2`,
  one nontrivial `γ∈Γ`): `|Bohr(Γ,t)| ≤ |G|/2`.

Why these do not prove the shrink: the absolute lower bound
`|B| ≥ (ρ/10)^d·N` and `|B'| ≤ N` give only `|B'|/|B| ≤ (10/ρ)^d`;
doubling bounds lower-bound the smaller Bohr set, opposite
direction. The heuristic `|B(Γ,ρ')|/|B(Γ,ρ)| ≈ (ρ'/ρ)^d` is not an
in-tree lemma. Hence `CardRatio464pointwise` (§2) is a genuine
remaining hypothesis, in the exact form consumed at a floor265
step; its universal hratio ancestor `CardRatio464` (Sub467:156-160)
is refuted in-file (§2, same small-Bohr obstruction).

## Remaining hypotheses of `terminal464` (exact; main form)

* `hSamp : ∀N [NeZero N], OutSpanDev464` (§4):
  `SamplerDefect464` = Sub458 `SamplerDefect458` (b)(c)(d) verbatim
  at every level `s` and step datum. Bridged in-file to Sub460
  `OutSpanDev458` (c)(d) by projection and to Sub454
  `OutSpanDev452` via Sub458 `outspanDev458`.
* `hCard : ∀N [NeZero N], CardRatio464pointwise` (§2): at produced
  floor265 step data (`|Γ|≥1`, `0<ρ≤2`, `0<τ≤1/4`, `X` nonempty
  `⊆ Bohr(Γ,ρ)`, `0<ρ'∈[floor265,2·floor265]`):
  `|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|/10`. Also refuted
  universally (§2, `ZMod 2` datum) — a genuine remaining
  hypothesis exactly as `VolStep460` itself in Sub462; it fails
  only through the small-Bohr obstruction `|B'|≥1 > |B|/10`.
* `hStep : ∀{k N} [NeZero N] (S) {α}, StepSpec464 S α` (§5) :=
  Sub460 `StepSpec458` verbatim (full-state successor coherence).
  Per-pair successors are **not** assembled here; the empty-Γ
  initial step is covered separately in §3 (halving `≤1/2`, not
  `/10`; `VolStep460`'s `0<|Γ|` antecedent excludes `Γ=∅`).
* `Init452` is **discharged** in the main form: at each
  `Terminal455` site the density link `(N:ℝ)·α ≤ |S|` is an
  antecedent, so `init452_proof455` supplies `Init452Body455`
  and the localized initial state `exists_initial_state464`
  (§6, Sub460 `exists_initial_state458` proof with the first
  obtain replaced by the density-linked gamma bounds) replaces
  the false universal `Init452` hypothesis of
  `terminal455_production458`. The literal production route
  (with `Init452` as a hypothesis) is also given:
  `terminal464_of_production458` (§7).

The empty-Γ step (§3): `floor265 ∅ ρ τ X = 0` (denominator
`10⁶·0²·(1+T)=0`, Lean `x/0=0`), so the floor interval forces
`ρ'=0`; `Bohr(∅,ρ)=univ`; `Bohr({χ},0) = ker χ` as a finset
(`{x | χ x = 1}`), and for `χ≠0` a translate by `a` with
`χ a ≠ 1` (from `exists_re_neg276`, `Re χa < 0`) is disjoint
from `ker χ`, so `|ker χ| ≤ |G|/2` (the `ord χ ≥ 2` coset
pairing) — one halving, not the `/10` shrink.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub355DblEta2
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub441GraphInd
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub455Init
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub458OutSpan
open Erdos787Analytic.Sub460Terminal
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub469Terminal

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Bohr card bounds in tree (wrappers; complete inventory) -/

/-- Lower bound (`BohrSets.lean:244-247`, the only `(card, bohrSet)`
lemma in that file): `((ρ/10)^|Γ|)·|G| ≤ |Bohr(Γ,ρ)|`. No upper
bound `|B| ≤ |G|·(2ρ+1)^|Γ|` exists in `BohrSets.lean`. -/
theorem card_bohrSet_ge_pow464 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ((ρ / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
      ((bohrSet Γ ρ).card : ℝ) :=
  pow_card_mul_le_card_bohrSet hρ0 hρ2

/-- Doubling bound (`BohrCovering.lean:85-88`): for `0<ρ≤1`,
`|Bohr(Γ,2ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ)|` (upper bound on the larger set
in terms of the smaller — lower-bounds the smaller set, wrong
direction for the `/10` shrink). -/
theorem card_bohrSet_two_mul_le464 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((bohrSet Γ (2 * ρ)).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) :=
  card_bohrSet_two_mul_le hρ0 hρ1

/-- Half-radius form (`BohrCovering.lean:496-499`): for `0<ρ≤2`,
`|Bohr(Γ,ρ)| ≤ 10^|Γ|·|Bohr(Γ,ρ/2)|`. -/
theorem card_bohrSet_le_mul_card_bohrSet_half464
    {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ((bohrSet Γ ρ).card : ℝ) ≤
      (10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ) :=
  card_bohrSet_le_mul_card_bohrSet_half hρ0 hρ2

/-- Dilate bound under a ratio maximizer (`BohrCovering.lean:450-455`). -/
theorem card_bohrSet_dilate_le_of_ratio_max464 {Γ : Finset (AddChar G ℂ)}
    {ρ' δ : ℝ}
    (hρ'pos : 0 < ρ') (hδ0 : 0 < δ) (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hratio : ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) / ((1 + δ) * ρ') ^ Γ.card ≤
      ((bohrSet Γ ρ').card : ℝ) / ρ' ^ Γ.card) :
    ((bohrSet Γ ((1 + δ) * ρ')).card : ℝ) ≤
      (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ').card : ℝ) :=
  card_bohrSet_dilate_le_of_ratio_max hρ'pos hδ0 hδle hratio

/-! ## §2. `CardRatio464pointwise` + `VolStep460` at a floor265 step -/

/-- **CardRatio464** (Sub467Terminal.lean:156-160 verbatim): the
same-Γ polynomial ratio `|Bohr(Γ,ρ')| ≤ (3ρ'/ρ)^|Γ|·|Bohr(Γ,ρ)|`.
False universally (`not_cardRatio464_universal` below); kept as
the hratio ancestor of the pointwise form. -/
def CardRatio464 : Prop :=
  ∀ {Γ : Finset (AddChar G ℂ)} {ρ ρ' : ℝ},
    0 < ρ → 0 < ρ' → ρ' ≤ ρ →
    ((bohrSet Γ ρ').card : ℝ) ≤
      (3 * ρ' / ρ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ)

/-- **CardRatio464pointwise** (remaining hypothesis, direct `/10`
insert form): at produced floor265 step data (`|Γ|≥1`, `0<ρ≤2`,
`0<τ≤1/4`, `X` nonempty `⊆ Bohr(Γ,ρ)`, `0<ρ'∈[floor265,2·floor265]`),
`|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|/10`. This is exactly the
conclusion consumed by `VolStep460`; derived in-file from
`CardRatio464` via `card_insert_le_div_ten464_of_pointwise`. -/
def CardRatio464pointwise : Prop :=
  ∀ {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} {ρ ρ' τ : ℝ}
    {X : Finset G},
    0 < ρ → ρ ≤ 2 → 1 ≤ Γ.card → 0 < τ → τ ≤ 1 / 4 →
    X.Nonempty → X ⊆ bohrSet Γ ρ → 0 < ρ' →
    floor265 Γ ρ τ X ≤ ρ' → ρ' ≤ 2 * floor265 Γ ρ τ X →
    ((bohrSet (insert χ Γ) ρ').card : ℝ) ≤
      ((bohrSet Γ ρ).card : ℝ) / 10

/-- `(3ρ'/ρ)^d ≤ 1/10` when `d ≥ 1` and `3ρ'/ρ ≤ 1/10`
(Sub467Terminal:164-177 verbatim). -/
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
(`ρ' ≤ 2·floor265 Γ ρ τ X`), `3ρ'/ρ ≤ 1/10`. From
`floor265_le455` (Sub457Iter:711-715): `floor ≤ ρ/(32000000·|Γ|²)`
(Sub467Terminal:183-224 verbatim). -/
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

/-- Pointwise shrink step (Sub467Terminal:229-236 verbatim
statement): monotonicity in `Γ` + a pointwise ratio bound at
`(Γ,ρ,ρ')` + the floor ratio `3ρ'/ρ ≤ 1/10` give
`|Bohr(insert χ Γ,ρ')| ≤ |Bohr(Γ,ρ)|/10`. -/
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

/-- `CardRatio464` (hratio form) ⇒ `CardRatio464pointwise`
(direct `/10` insert form) at produced floor265 step data.
`ρ' ≤ ρ` from `floor265_bounds267` (`floor ≤ ρ/32`, so
`ρ' ≤ 2·floor ≤ ρ/16 ≤ ρ`); the shrink is
`card_insert_le_div_ten464_of_pointwise`. -/
theorem cardRatio464pointwise_of_cardRatio464
    (hCard : CardRatio464 (G := G)) :
    CardRatio464pointwise (G := G) := by
  intro Γ χ ρ ρ' τ X hρ0 hρ2 hd1 hτ hτ4 hX hXB hρ'pos hge hle
  have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
    have h : 0 < Γ.card := by omega
    exact_mod_cast h
  have hf := floor265_bounds267 hρ0 hdpos hτ hτ4 hX hXB
  have hρ'leρ : ρ' ≤ ρ := by linarith [hf.2, hle, hρ0]
  have hbase := three_mul_div_le_of_floor464 hρ0 hdpos hτ hτ4 hX hXB hle
  have hratio := hCard (Γ := Γ) (ρ := ρ) (ρ' := ρ') hρ0 hρ'pos hρ'leρ
  exact card_insert_le_div_ten464_of_pointwise hρ0 hρ'pos hd1 hbase hratio

/-- **volStep464**: `VolStep460` (Sub462Final:347-358 verbatim)
modulo `CardRatio464pointwise`. `0 < ρ'` (needed for the
pointwise antecedent) is `floor_interval_bounds270`
(Sub325Iiiv2:361-370, the form reused in Sub334/Sub462
`volStep460_proved_parts`); the shrink itself is the pointwise
hypothesis at `Γ = univ.image γ`. `ρ' ≤ ρ` and `|B'| ≤ |B|` are
the proved parts of `volStep460_proved_parts`
(Sub462Final:366-388, not needed for the conclusion). -/
theorem volStep464
    (hCard : CardRatio464pointwise (G := G)) :
    Erdos787Analytic.Sub462Final.VolStep460 (G := G) := by
  intro r γ ρ τ hρ0 hρ2 hdpos _hreg X hX hXB hτ hτ4 χ ρ' hge hle
  obtain ⟨hρ'pos, -⟩ := floor_interval_bounds270 hρ0 hρ2 hdpos hτ hτ4
    hX hXB hge hle
  have hd1 : 1 ≤ (Finset.univ.image γ).card := Nat.cast_pos.mp hdpos
  exact hCard hρ0 hρ2 hd1 hτ hτ4 hX hXB hρ'pos hge hle

/-- `VolStep460` modulo `CardRatio464` (Sub467 hratio form):
via `cardRatio464pointwise_of_cardRatio464` + `volStep464`. -/
theorem volStep464_of_cardRatio464
    (hCard : CardRatio464 (G := G)) :
    Erdos787Analytic.Sub462Final.VolStep460 (G := G) :=
  volStep464 (cardRatio464pointwise_of_cardRatio464 hCard)

/-- `VolStep458` (Sub460Terminal:232-243) from `VolStep460`:
identical bodies (Sub467Terminal:274-278 verbatim). -/
theorem volStep458_of_volStep460464
    (h : Erdos787Analytic.Sub462Final.VolStep460 (G := G)) :
    Erdos787Analytic.Sub460Terminal.VolStep458 (G := G) := by
  intro r γ ρ τ hρ0 hρ2 hdpos hreg X hX hXB hτ hτ4 χ ρ' hge hle
  exact h γ hρ0 hρ2 hdpos hreg hX hXB hτ hτ4 hge hle

/-- **Regular floor step + shrink, modulo `CardRatio464pointwise`**:
the radius `ρ'` supplied by `exists_regular_ge_floor265`
(Sub300RelTransfer:199-205) in `[floor265, 2·floor265]` is
regular for `insert χ Γ`, `≤ ρ`, positive, and (modulo the
pointwise ratio) shrinks the Bohr set by `/10`. -/
theorem exists_regular_step464
    (hCard : CardRatio464pointwise (G := G))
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
  have hd1 : 1 ≤ Γ.card := Nat.cast_pos.mp hdpos
  exact ⟨ρ', hge, hle, hleρ, hρ'pos, hreg,
    hCard hρ0 hρ2 hd1 hτ hτ4 hX hXB hρ'pos hge hle⟩

/-- `Bohr({psi455}, t) = {0}` on `ZMod 2` for `0 ≤ t < 2`
(Sub467Terminal:305-322 verbatim; `psi455 1 = -1`, `‖-1-1‖ = 2`). -/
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

/-- **Flag (proved): `CardRatio464` is false in fully universal
form** (Sub467Terminal:334-341 verbatim). On `ZMod 2` with
`Γ={psi455}`, `ρ=1`, `ρ'=1/10`: both Bohr sets are `{0}` (card
`1`), but `(3ρ'/ρ)^|Γ|·|B| = 3/10 < 1`. -/
theorem not_cardRatio464_universal : ¬ CardRatio464 (G := ZMod 2) := by
  intro h
  have hspec := h (Γ := {psi455}) (ρ := 1) (ρ' := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  rw [bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 / 10 : ℝ) < 2),
    bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 : ℝ) < 2)] at hspec
  simp at hspec
  norm_num at hspec

/-- **Flag (proved): `CardRatio464pointwise` also fails at the
same small-Bohr datum**: `Γ={psi455}`, `ρ=1`, `τ=1/4`, `X={0}`,
`ρ' = floor265 Γ 1 (1/4) {0}` (so `0<ρ'≤1/32<2` by
`floor265_bounds267`): both Bohr sets are `{0}` (card `1`), but
`1 ≰ 1/10`. Hence `volStep464`'s pointwise hypothesis is
genuinely remaining (false in this small case), exactly like
`VolStep460` itself in Sub462. -/
theorem not_cardRatio464pointwise_universal464 :
    ¬ CardRatio464pointwise (G := ZMod 2) := by
  intro h
  have hXsub : ({0} : Finset (ZMod 2)) ⊆ bohrSet {psi455} (1 : ℝ) := by
    rw [bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 : ℝ) < 2)]
  have hf := floor265_bounds267 (Γ := {psi455}) (ρ := (1 : ℝ)) (τ := 1 / 4)
    (X := {0}) (by norm_num) (by simp) (by norm_num) (by norm_num)
    ⟨0, Finset.mem_singleton_self 0⟩ hXsub
  have hspec := h (Γ := {psi455}) (χ := psi455) (ρ := (1 : ℝ))
    (ρ' := floor265 {psi455} 1 (1 / 4) {0}) (τ := 1 / 4) (X := {0})
    (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num)
    ⟨0, Finset.mem_singleton_self 0⟩ hXsub hf.1 le_rfl (by linarith [hf.1.le])
  have hins : insert psi455 ({psi455} : Finset (AddChar (ZMod 2) ℂ)) =
      {psi455} := by simp
  rw [hins,
    bohrSet_psi455_eq_singleton464 hf.1.le (by linarith [hf.2]),
    bohrSet_psi455_eq_singleton464 (by norm_num) (by norm_num : (1 : ℝ) < 2)]
    at hspec
  simp at hspec
  norm_num at hspec

/-! ## §3. The `Γ = ∅` initial step: `floor265 = 0`, `ker χ` halving -/

/-- `floor265 ∅ ρ τ X = 0`: the denominator `10⁶·|∅|²·(1+T)` is
`0` (Lean division by `0`), so the floor interval forces `ρ'=0`
(Sub467Terminal:346-349 verbatim). -/
theorem floor265_empty464 {ρ τ : ℝ} {X : Finset G} :
    floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X = 0 := by
  unfold floor265
  simp

/-- `Bohr(∅,ρ) = univ` (Sub467Terminal:352-355 verbatim). -/
theorem bohrSet_empty464 {ρ : ℝ} :
    bohrSet (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- `|Bohr(∅,ρ)| = |G|` (Sub467Terminal:358-362 verbatim). -/
theorem card_bohrSet_empty464 {ρ : ℝ} :
    ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ) =
      (Fintype.card G : ℝ) := by
  rw [bohrSet_empty464]
  simp

/-- `Bohr({χ},0) = ker χ` as a finset: `{x | χ x = 1}`, since
`‖χ x - 1‖ ≤ 0 ↔ χ x = 1`. -/
theorem bohrSet_singleton_zero_eq_ker464 {χ : AddChar G ℂ} :
    bohrSet {χ} (0 : ℝ) =
      Finset.univ.filter (fun x => χ x = 1) := by
  classical
  ext x
  rw [mem_bohrSet, Finset.mem_filter]
  constructor
  · intro hx
    refine ⟨Finset.mem_univ x, ?_⟩
    have h := hx χ (Finset.mem_singleton_self χ)
    have h0 : ‖χ x - 1‖ = 0 := le_antisymm h (norm_nonneg _)
    have h1 : χ x - 1 = 0 := by
      by_contra hc
      exact absurd h0 (norm_ne_zero_iff.mpr hc)
    exact sub_eq_zero.mp h1
  · intro hx γ hγ
    have hγeq : γ = χ := Finset.mem_singleton.mp hγ
    have hx1 : χ x = 1 := hx.2
    subst hγeq
    rw [hx1]
    simp

/-- `|Bohr({χ},0)| = |ker χ| ≤ |G|/2` for `χ ≠ 0`: since `χ` is
nontrivial, some `a` has `χ a ≠ 1` (from
`Sub355DblEta2.exists_re_neg276`: `Re(χ a) < 0`); the translate
`ker χ + a` is disjoint from `ker χ` (`χ(x+a) = χx·χa = χa ≠ 1`
for `x ∈ ker χ`), so `2|ker χ| ≤ |G|` — the `ord χ ≥ 2` pairing
(a coset of `ker χ` disjoint from `ker χ` itself). This is the
general-`G` form of `Sub355DblEta2.card_bohrSet_le_half276` at
`t=0`, proved here directly on the `ker χ` filter. -/
theorem card_bohrSet_singleton_zero_le_half464 {χ : AddChar G ℂ}
    (hχ : χ ≠ 0) :
    ((bohrSet {χ} (0 : ℝ)).card : ℝ) ≤ (Fintype.card G : ℝ) / 2 := by
  classical
  obtain ⟨a, hare⟩ :=
    Erdos787Analytic.Sub355DblEta2.exists_re_neg276 hχ
  have ha : χ a ≠ 1 := by
    intro h
    rw [h] at hare
    simp at hare
    norm_num at hare
  set K : Finset G := bohrSet {χ} (0 : ℝ) with hKdef
  set Ka : Finset G := K.image (fun x => x + a) with hKadef
  have hcardKa : Ka.card = K.card :=
    Finset.card_image_of_injective K (fun u v huv => by
      have h := congrArg (· - a) huv
      simpa using h)
  have hdisj : Disjoint K Ka := by
    rw [Finset.disjoint_left]
    intro y hyK hyKa
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hyKa
    rw [hKdef, bohrSet_singleton_zero_eq_ker464] at hyK hxK
    have hx1 : χ x = 1 := (Finset.mem_filter.mp hxK).2
    have hy1 : χ (x + a) = 1 := (Finset.mem_filter.mp hyK).2
    have hχa : χ a = 1 := by
      calc χ a = χ x * χ a := by rw [hx1, one_mul]
        _ = χ (x + a) := by rw [AddChar.map_add_eq_mul]
        _ = 1 := hy1
    exact ha hχa
  have hcardle : (K ∪ Ka).card ≤ Fintype.card G :=
    Finset.card_le_univ _
  have hcardunion : (K ∪ Ka).card = 2 * K.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcardKa]; ring
  rw [hcardunion] at hcardle
  have hcast : (2 : ℝ) * (K.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast hcardle
  linarith

/-- **Empty-Γ step (volStep464_empty)**: at `Γ=∅` the floor
interval forces `ρ'=0`, and for nontrivial `χ` (`χ≠0`),
`|Bohr({χ},0)| ≤ |Bohr(∅,ρ)|/2 = |G|/2` — one halving
(`log 2 ≤ log(|G|/|B'|)`) — **not** the `/10` shrink of
`VolStep460` (whose `0<|Γ|` antecedent excludes `Γ=∅`;
`exists_regular_ge_floor265` likewise requires `0<|Γ|`).
Statement verbatim from Sub467Terminal:386-397; proof via
`card_bohrSet_singleton_zero_le_half464`. -/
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
    card_bohrSet_singleton_zero_le_half464 hχ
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

/-! ## §4. `SamplerDefect464` = Sub458 (b)(c)(d) + `OutSpanDev464` -/

/-- **Part (b) alone (`PlainHDefect464`), verbatim** Sub458
`PlainHDefect458` (Sub458OutSpan.lean:248-258) = Sub456
`SamplerDefect455` conjuncts 4-6: for every
`h ∈ coordKerSubgroup γ`, `lpAvgPow267 (1_A(·+h)−1_A) 1 ≤
2^{-s}·(|A|/|G|)` for `A = T, X', W`. -/
noncomputable def PlainHDefect464 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (W X' T : Finset G) (s : ℕ) : Prop :=
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 T (x + h) - ind442 T x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((T.card : ℝ) / (Fintype.card G : ℝ))) ∧
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 X' (x + h) - ind442 X' x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((X'.card : ℝ) / (Fintype.card G : ℝ))) ∧
  (∀ h ∈ coordKerSubgroup γ,
    lpAvgPow267 (fun x => ind442 W (x + h) - ind442 W x) 1 ≤
      (((2 : ℝ) ^ s)⁻¹) * ((W.card : ℝ) / (Fintype.card G : ℝ)))

/-- **`SamplerDefect464` at level `s`** := Sub458 `SamplerDefect458`
(Sub458OutSpan.lean:267-278) verbatim: `PlainHDefect458` (b), plus
(c) `‖rel_Wχ−rel_Bχ‖≤2^{-s}` on `spanΓ∖{0}`, `B=Bohr(Γ,ρ)`, plus
(d) `‖∑_{span∖0}conj(rel_Tχ·rel_{X'}χ)·rel_Bχ‖ ≤
2^{-s}·|G|/√(|T||X'|)`. -/
noncomputable def SamplerDefect464 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (ρ : ℝ) (W X' T : Finset G) (s : ℕ) : Prop :=
  PlainHDefect464 γ W X' T s ∧
  (∀ χ ∈ spanChars268 γ, χ ≠ 0 →
    ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹)) ∧
  ‖∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
    (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- `SamplerDefect464` is definitionally Sub458 `SamplerDefect458`
(verbatim copies with the same body). -/
theorem samplerDefect464_iff458 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W X' T : Finset G} {s : ℕ} :
    SamplerDefect464 γ ρ W X' T s ↔
      Erdos787Analytic.Sub458OutSpan.SamplerDefect458 γ ρ W X' T s :=
  Iff.rfl

/-- **OutSpanDev464**: `SamplerDefect464` (Sub458 (b)(c)(d)
verbatim) at every level `s` and every step datum — the chosen-`s`
form used by Sub458 `outspanDev458` (`OutSpanDev452` modulo
`SamplerDefect458` at every `s`) and, by projection to (c)(d),
Sub460 `OutSpanDev458`. -/
def OutSpanDev464 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ} (W X' T : Finset G) (s : ℕ),
    SamplerDefect464 γ ρ W X' T s

/-- `OutSpanDev464 ⇒ OutSpanDev458` (Sub460Terminal:289-291):
projection to (c)(d) = `SamplerDefectCD458` verbatim. -/
theorem outSpanDev458_of_outSpanDev464
    (h : OutSpanDev464 (G := G)) :
    Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G) := by
  intro r γ ρ W X' T s
  obtain ⟨-, hc, hd⟩ := h γ W X' T s
  exact ⟨hc, hd⟩

/-- `OutSpanDev464 ⇒ OutSpanDev452` (Sub454Final form) via
Sub458 `outspanDev458` (Sub458OutSpan:391-397): `OutSpanDev452`
verbatim modulo `SamplerDefect458` at every `s`. -/
theorem outspanDev452_of_outSpanDev464
    (h : OutSpanDev464 (G := G)) :
    @Erdos787Analytic.Sub454Final.OutSpanDev452 G _ _ _ := by
  apply Erdos787Analytic.Sub458OutSpan.outspanDev458
  intro r γ ρ W X' T s
  exact (samplerDefect464_iff458).mp (h γ W X' T s)

/-! ## §5. `StepSpec464` := `StepSpec458` verbatim -/

/-- **StepSpec464** := `StepSpec458` verbatim
(Sub460Terminal.lean:931-934): at every `Inv458` state an
`Inv458` successor exists, stuttering at terminal states,
otherwise a Row/C2/G2k gain (per-step successor coherence of the
full `Fin k` state). The assembly of the per-pair successors
(`row_successor458`/`c2_gain458`/`g2k_gain458` in Sub460) into a
full state is the Sub460 coherence gap and remains inside this
hypothesis. -/
def StepSpec464 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) : Prop :=
  ∀ s : Erdos787Analytic.Sub460Terminal.State458 k N,
    Erdos787Analytic.Sub460Terminal.Inv458 S α s →
    ∃ t : Erdos787Analytic.Sub460Terminal.State458 k N,
      Erdos787Analytic.Sub460Terminal.Inv458 S α t ∧
      (Erdos787Analytic.Sub460Terminal.Term458 s → t = s) ∧
      (¬ Erdos787Analytic.Sub460Terminal.Term458 s →
        Erdos787Analytic.Sub460Terminal.RowGain458 s t ∨
        Erdos787Analytic.Sub460Terminal.C2Gain458 s t ∨
        Erdos787Analytic.Sub460Terminal.G2kGain458 s t)

/-- `StepSpec464 ↔ StepSpec458` (definitional). -/
theorem stepSpec464_iff458 {k N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (α : ℝ) :
    StepSpec464 (k := k) (N := N) S α ↔
      @Erdos787Analytic.Sub460Terminal.StepSpec458 k N _ S α :=
  Iff.rfl

/-! ## §6. Density-linked `Init452` (discharged) + initial state -/

/-- `Init452Body455 ⇒ Initial442` (Sub454 `initial452_of_init452`
localized to the body; Sub454Final:305-312). -/
theorem initial452_of_initBody464 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ}
    (hBody : Erdos787Analytic.Sub455Init.Init452Body455
      (k := k) (N := N) S α) :
    Initial442 (k := k) (N := N) S α := by
  obtain ⟨Γplus, σ, hσpos, hσ2, hσmono, hreg, hrank, hσlow, hdens,
    hdens_half⟩ := hBody
  exact initial442_of_data hσpos hσ2 hσmono hreg hrank hσlow hdens
    hdens_half

/-- `Init452Body455 ⇒ gamma442 bounds` (Sub454
`gamma452_of_init452` localized; Sub454Final:316-325). -/
theorem gamma452_of_initBody464 {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} (hNodd : Odd N) (hk2 : 2 ≤ k)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hBody : Erdos787Analytic.Sub455Init.Init452Body455
      (k := k) (N := N) S α) :
    ∃ (Γv : Fin k → Finset (AddChar (ZMod N) ℂ)) (ρv : Fin k → ℝ),
      Initial442Props442 Γv ρv S α ∧
      ∀ j, Real.exp (-(C442g * H442 k)) ≤
          gammaVal442 S (bohrSet (Γv j) (ρv j)) ∧
        Real.log (gammaVal442 S (bohrSet (Γv j) (ρv j)))⁻¹ ≤
          C442g * H442 k :=
  gamma442 hNodd hk2 hαlow hα1 (initial452_of_initBody464 hBody)

/-- Density-linked `Init452` at the Config call site `α = |S|/N`
(Sub455 `init452_of_alpha_eq455`, Sub455Init:169-173; the link
`(N:ℝ)·α ≤ |S|` holds with equality). -/
theorem init464_at_config464 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαeq : α = (S.card : ℝ) / (N : ℝ)) :
    Erdos787Analytic.Sub455Init.Init452Body455 (k := k) (N := N) S α :=
  Erdos787Analytic.Sub455Init.init452_of_alpha_eq455 hNodd S hαlow hα1
    hαeq

/-- **Localized initial state** (density-linked form of Sub460
`exists_initial_state458`, Sub460Terminal:1324-1479): from
`2≤k`, `Odd N`, and the density link `(N:ℝ)·α ≤ |S|` only.
First obtain is `gamma452_of_initBody464` applied to Sub455
`init452_proof455` (whole-group witness); the rest of the proof
is Sub460's verbatim (`X' j = S ∩ B_j`, `W j = W442 S B_j`,
`γ j = gammaVal442`, `m = ⌈Nα·exp(-Cinit452·H²)⌉₊`, `a =
(α/2)·exp(-300H)`, `V=1`, centres `0`). -/
theorem exists_initial_state464 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    {S : Finset (ZMod N)} {α : ℝ} (hNodd : Odd N)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαN : (N : ℝ) * α ≤ (S.card : ℝ)) :
    ∃ s0 : State458 k N, Inv458 S α s0 := by
  classical
  obtain ⟨Γv, ρv, hprops, hγlow442⟩ :=
    gamma452_of_initBody464 hNodd hk2 hαlow hα1
      (Erdos787Analytic.Sub455Init.init452_proof455 S hαlow hα1 hαN)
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

/-! ## §7. `terminal464`: `Terminal455` modulo the exact hypotheses -/

/-- **Terminal455 production (Sub464 form, main).**  `Terminal455`
verbatim (Sub457Iter:630-639, including the volume-floor field
`N·α·exp(-(Cinit452·(H442 k)^2)) ≤ m`), modulo exactly:
`OutSpanDev464` (§4, Sub458 (b)(c)(d) ∀s), `CardRatio464pointwise`
(§2, ∀N), and `StepSpec464` (§5 := `StepSpec458` verbatim, ∀
`{k N} S α`). `Init452` is discharged in-file: at each
`Terminal455` site the density link is an antecedent, so the
localized initial state of §6 applies (the universal `Init452`
hypothesis of `terminal455_production458` is false,
`Sub455Init.not_init452`; the literal production route is
`terminal464_of_production458` below). Proof for `k≥2`:
localized initial state → two-phase termination
(`exists_terminal_from_steps458`) → terminal fields with `Z` from
`Z_ge_of_term458`; for `k≤1` direct
(`terminal_fields_of_k_le_one458`) — exactly Sub460's
`terminal455_production458` body with the initial state
localized. Note: as in Sub460's production theorem, the
`OutSpanDev`/`VolStep` hypotheses are consumed upstream inside
`StepSpec464`'s per-step assembly, not in this termination body. -/
theorem terminal464
    (hSamp : ∀ (N : ℕ) [NeZero N], OutSpanDev464 (G := ZMod N))
    (hCard : ∀ (N : ℕ) [NeZero N], CardRatio464pointwise (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec464 (k := k) (N := N) S α) :
    Terminal455 := by
  intro k N _ S α hNodd hαlow hα1 hαN
  by_cases hk2 : 2 ≤ k
  · obtain ⟨s0, hs0⟩ := exists_initial_state464 hk2 hNodd hαlow hα1 hαN
    obtain ⟨sT, hsTinv, hsTterm⟩ :=
      Erdos787Analytic.Sub460Terminal.exists_terminal_from_steps458
        (k := k) (N := N) (S := S) (α := α) (by omega)
        ((stepSpec464_iff458 S α).mp (hStep S)) hs0
    refine ⟨sT.X', sT.W, sT.γ, sT.m, hsTinv.mpos, hsTinv.mcards,
      hsTinv.gamma_pos, hsTinv.gamma_low, hsTinv.XsubS, hsTinv.Wdouble,
      Erdos787Analytic.Sub460Terminal.Z_ge_of_term458 hsTinv hsTterm,
      hsTinv.vol_floor⟩
  · have hk : k ≤ 1 := by omega
    exact Erdos787Analytic.Sub460Terminal.terminal_fields_of_k_le_one458
      hk hαlow hα1 hαN

/-- **Terminal455 production via `terminal455_production458`
(literal route).**  `Terminal455` verbatim modulo
`OutSpanDev464` (§4), `Init452` (Sub454Final:221 — false
universally, see §6; kept here only to match the literal
`terminal455_production458` hypothesis list), `CardRatio464pointwise`
(§2, discharged into `VolStep458` by `volStep464` +
`volStep458_of_volStep460464`), and `StepSpec464` (§5). The
`OutSpanDev458` hypothesis of the production theorem is
`OutSpanDev464` projected to (c)(d). -/
theorem terminal464_of_production458
    (hSamp : ∀ (N : ℕ) [NeZero N], OutSpanDev464 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N], CardRatio464pointwise (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec464 (k := k) (N := N) S α) :
    Terminal455 := by
  apply Erdos787Analytic.Sub460Terminal.terminal455_production458
  · intro N _
    exact outSpanDev458_of_outSpanDev464 (hSamp N)
  · exact hInit
  · intro N _
    exact volStep458_of_volStep460464 (volStep464 (hCard N))
  · intro k N _ S α
    exact (stepSpec464_iff458 S α).mp (hStep S)

/-- `terminal464` variant taking Sub467's hratio-form
`CardRatio464` (verbatim, §2) instead of the pointwise form:
bridged to `CardRatio464pointwise` by
`cardRatio464pointwise_of_cardRatio464`. (The hratio form is
refuted universally in §2, so this variant is kept only as the
verbatim-Sub467 matching form.) -/
theorem terminal464_of_cardRatio464
    (hSamp : ∀ (N : ℕ) [NeZero N], OutSpanDev464 (G := ZMod N))
    (hCard : ∀ (N : ℕ) [NeZero N], CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      StepSpec464 (k := k) (N := N) S α) :
    Terminal455 :=
  terminal464 hSamp
    (fun N _ => cardRatio464pointwise_of_cardRatio464 (hCard N)) hStep

end

end Erdos787Analytic.Sub469Terminal

#print axioms Erdos787Analytic.Sub469Terminal.volStep464
#print axioms Erdos787Analytic.Sub469Terminal.volStep464_of_cardRatio464
#print axioms Erdos787Analytic.Sub469Terminal.exists_regular_step464
#print axioms Erdos787Analytic.Sub469Terminal.volStep464_empty
#print axioms Erdos787Analytic.Sub469Terminal.card_bohrSet_singleton_zero_le_half464
#print axioms Erdos787Analytic.Sub469Terminal.outSpanDev458_of_outSpanDev464
#print axioms Erdos787Analytic.Sub469Terminal.outspanDev452_of_outSpanDev464
#print axioms Erdos787Analytic.Sub469Terminal.exists_initial_state464
#print axioms Erdos787Analytic.Sub469Terminal.terminal464
#print axioms Erdos787Analytic.Sub469Terminal.terminal464_of_production458
#print axioms Erdos787Analytic.Sub469Terminal.not_cardRatio464_universal
#print axioms Erdos787Analytic.Sub469Terminal.not_cardRatio464pointwise_universal464
