import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub449OutSpan
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub453Coset
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub456OutSpan

/-!
# Sub458 — `OutSpanDev452` modulo `SamplerDefect458` = Sub456 (b)+(c)+(d)

Scratch only: `C:\Temp\opencode\sub458_outspan.lean`.
Namespace `Erdos787Analytic.Sub458OutSpan`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub458_outspan.lean`. No `lake build`.

## Verbatim scalings (read in tree, §§1-2 below)

* Sub454Final `OutSpanDev452` (`Sub454Final.lean:168-178`):
  `∀ {r} (γ) {ρ ε α δB}, 0<ρ → 0≤ε → 0<α → 0<δB →
   ∀ {W X' T}, W.Nonempty → X'.Nonempty → T.Nonempty →
   α ≤ |X'|/|Bohr| → δB ≤ |T|/|Bohr| →
   ε ≤ |discNorm442 Bohr W X' T − |Bohr|/|G|| →
   ∃ η, 0≤η ∧ η ≤ (ε/2)·√(α·δB) ∧
     ‖inSum452 γ W X' T‖ ≤ η·(|G|/√(|T|·|X'|))`.
  Note `hDev` is already an **antecedent**; no subset hypotheses.
* Sub446 `discNorm442_eq442` (`Sub446Cor.lean:397-404`):
  `((discNorm442 B W X' T:ℝ):ℂ) = ((B.card:ℂ)/(card G:ℂ))·
   ∑χ, rel_Wχ·conj(rel_Tχ)·conj(rel_{X'}χ)`, with `discNorm442`
  the `T×X'` average of `1_W(x+y)/γ_W`, `γ_W=|W|/|B|`
  (`:334-337`). The `χ=0` term (`relCoeff264_zero`: every factor `1`)
  contributes `|B|/card G` in unscaled units.
* Sub449 `in_add_out_eq448` (`Sub449OutSpan.lean:183-189`):
  `inSum448 + outSum448 =
   ((card G:ℂ)/(B.card:ℂ))·(((discNorm442:ℝ):ℂ) − (B.card:ℂ)/(card G:ℂ))`.
  Scaled units `D̃ := (|G|/|B|)·discNorm442` (`scaledDisc455`,
  Sub456): trivial term `1`, `D̃−1 = inSum+outSum`
  (`scaledDisc455_sub_one_eq455`), and
  `|D̃−1| = (|G|/|B|)·|D−|B|/|G||` (`abs_scaledDisc455_sub_one455`).
* Sub449 `discNorm448_of_trim448` (`:141-145`): trim double average
  `≤1−ε` (Sub438 `trim438_spec438`, `Sub438Trim.lean:320-331`: bad
  carrier double average `≤1−1/d`) is definitionally the **unscaled**
  `discNorm442 ≤ 1−ε`. Hence only `D̃ ≤ (|G|/|B|)(1−ε)`
  (`scaledDisc455_le_of_trim455`). Trim alone does **not** give
  `hDev`: `D=|B|/|G|` has `D̃−1=0` and satisfies `D≤1−ε` whenever
  `|B|/|G|≤1−ε` (the usual Bohr regime `|B|≪|G|`); abstractly
  `D=t=ε=1/2` (`trim455_not_implies_deviation`). Physically
  `D=|B|/|G|` is `avg_{T×X'}1_W = γ_W·|B|/|G| = |W|/|G|`
  (global-density independence), far below the trim threshold `1`.
  Sufficient extras proved here: `1−ε/2≤|B|/|G|`
  (`hDev458_of_trim_and_largeB458`, Sub449 `deviation448_of_disc448`),
  or a **scaled** trim `D̃≤1−εs`, giving unscaled deviation
  `≥εs·|B|/|G|` (`hDev458_of_scaled_trim458`). For `OutSpanDev452`
  itself `hDev` is assumed, so §2 is conversion only:
  `hDev458_scaled_of_hDev458` restates it as `(|G|/|B|)ε≤|D̃−1|`.
* Sub317 `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`)
  at `p=2, epsp=((2:ℝ)^s)⁻¹, kk=1, L={0}` is Sub456
  `tuple455_of_proved268` = part (a) below: tuple shifts
  `∑ⱼ(bⱼ−aⱼ)` for `convExp (indFun263 A)(indFun263 {0})`, not plain
  `1_A` translates by `H=coordKerSubgroup γ`.

## What is proved here

`SamplerDefect458 γ ρ W X' T s` (§3) is **exactly** Sub456
`SamplerDefect455` parts (b)+(c)+(d) at level `s`, verbatim:
(b) plain `H`-translate `L¹` defects `2^{-s}` for `1_T,1_{X'},1_W`
(`lpAvgPow267 (1_A(·+h)−1_A) 1 ≤ 2^{-s}(|A|/|G|)`, `h∈H`);
(c) `‖rel_Wχ−rel_Bχ‖≤2^{-s}` on `spanΓ∖{0}`, `B=Bohr(Γ,ρ)`
(`relCoeff264 A χ = |A|⁻¹∑_{x∈A}conj(χx)`, Sub446
`relCoeff264_apply442`; decomposition Sub453 `inSum_decomp452`);
(d) `‖∑_{span∖0}conj(rel_Tχ·rel_{X'}χ)·rel_Bχ‖ ≤ 2^{-s}|G|/√(|T||X'|)`.
Part (a) (tuple) is proved (`tuple458_of_proved268`) and, as in
Sub456, unused; part (b) is also unused in the in-sum proof.

1. `inSum_norm_le458`: (c)+(d) at `s` give
   `‖inSum452‖ ≤ (2·2^{-s})·|G|/√(|T||X'|)`, via Sub453
   `inSum_coset_dev452` + `inSum_decomp452`.
2. `outspanDev458_at_level`: at a chosen `s` with
   `2·2^{-s}≤(ε/2)√(αδB)`, the `OutSpanDev452` conclusion `∃η…`
   for that datum, with `η=2·2^{-s}`.
3. `outspanDev458`: `OutSpanDev452` verbatim modulo
   `SamplerDefect458` at **every** `s` (needed so the level can be
   chosen after `ε,α,δB`; `s` from Sub453 `exists_level452` at
   `Cγ=2`, i.e. `2^{-s}≤ε√(αδB)/4`). Conversion to Sub456
   `SamplerDefect455` (`samplerDefect455_of_458`, adding proved
   (a)) + Sub456 `outspanDev455`. Corollary `hOut458`: Sub446
   `cor442_proved`'s `hOut` at `ε/2` (via Sub454
   `outspan452_of_dev452`, using the assumed `hDev`).
4. Level arithmetic: `exists_level458` (from `exists_level452`)
   and `exists_level458_le_of_pow_le`: if `2^{-m}≤(ε/2)√(αδB)`
   then `s=m+3` works, so `s≤m+3`. An `s≤C·H` bound follows only
   under the extra parameter hypothesis `2^{-m}≤(ε/2)√(αδB)` with
   `m=O(H)`; `OutSpanDev452` has no `H` and allows arbitrary
   `ε,α,δB>0`, so no unconditional `s≤C·H` is stated.

## Flag: (b) alone does NOT suffice; (c),(d) are NOT derivable from (b)

The assignment's final parenthetical suggested modulo (b) only,
with (c),(d) derived from (b) at a loss. That is false, formalised
in §5 (all over `ZMod 2`, `γ=gamma455` nontrivial, `H={0}`, so
every plain defect in (b) is `0`):

* (b) ⇏ (c): `plain458_not_implies_c458`. Take `ρ=2`, so
  `B=Bohr(Γ,2)=G`, `W={0}`, `χ=γ≠0∈spanΓ`. Then (b) for `W`
  holds (`H={0}`), but `rel_W(γ)=1`, `rel_B(γ)=0`, difference `1
  > 2^{-1}`. Reason: (b) controls within-`H`-coset variation;
  for `χ∈spanΓ`, `rel_W(χ)` is a **between-coset** weighted
  average of `χ` over cosets meeting `W`, `rel_B(χ)` the uniform
  average over cosets in `B` (`B` is `H`-periodic). No density
  rescaling repairs a defect-`0` example.
* (b)+(c) ⇏ (d): `plain_and_c_not_implies_d458`. Take `ρ=1/2`,
  `B=W=X'=T={0}`. (b) holds, (c) holds (`W=B`), but the (d) sum
  is `1` while the bound at `s=2` is `(1/4)·(2/1)=1/2`.
* (b) ⇏ `OutSpanDev452` conclusion: `plain458_counterexample458`.
  Same datum, `α=δB=1`, `ε=1/2`: all `OutSpanDev452` antecedents
  (densities, `hDev` with equality) hold and (b) holds for every
  `s`, but `outSum452=0`, `inSum452=1`, and no admissible `η`
  exists (`1≤2η≤1/2` impossible; Sub456
  `not_exists_eta_of_outSum_eq_zero455`). Hence `OutSpanDev452`
  modulo (b) only is **false**; (c)+(d) must remain isolated
  hypotheses, exactly as in Sub456 `SamplerDefect455`, whose
  `∀s` form fails here (`not_samplerDefect458_zmod2` below).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan

namespace Erdos787Analytic.Sub458OutSpan

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Scalings: unscaled trim vs scaled deviation -/

/-- Trim double average `≤1−ε` is unscaled `discNorm442 ≤ 1−ε`
(Sub449 `discNorm448_of_trim448`; the `≤1−1/d` carrier average of
Sub438 `trim438_spec438` at `ε=1/d`, for
`F_ij(x,y)=1_W(x+y)/γ_W`). -/
theorem disc458_of_trim458 {B W X' T : Finset G} {ε : ℝ}
    (h : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    discNorm442 B W X' T ≤ 1 - ε :=
  discNorm448_of_trim448 h

/-- In scaled units (`scaledDisc455 = (|G|/|B|)·discNorm442`, where
the trivial term is `1`), unscaled trim gives only
`D̃ ≤ (|G|/|B|)(1−ε)` (Sub456 `scaledDisc455_le_of_trim455`). -/
theorem scaledDisc458_le_of_trim458 {B W X' T : Finset G} {ε : ℝ}
    (hB : B.Nonempty)
    (h : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    scaledDisc455 B W X' T ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - ε) :=
  scaledDisc455_le_of_trim455 hB h

/-- `hDev` (unscaled, `OutSpanDev452` antecedent) restated in scaled
units: `(|G|/|B|)·ε ≤ |D̃−1|`, via
`abs_scaledDisc455_sub_one455`. -/
theorem hDev458_scaled_of_hDev458 {B W X' T : Finset G}
    (hB : B.Nonempty) {ε : ℝ}
    (hDev : ε ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|) :
    ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε ≤
      |scaledDisc455 B W X' T - 1| := by
  rw [abs_scaledDisc455_sub_one455 hB]
  exact mul_le_mul_of_nonneg_left hDev
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Unscaled trim alone does not give deviation (abstract form):
`D=t=ε=1/2` satisfies `D≤1−ε` with `|D−t|=0<ε`
(Sub456 `trim455_not_implies_deviation`). -/
theorem trim458_not_implies_hDev458 :
    ∃ D t ε : ℝ, 0 < ε ∧ D ≤ 1 - ε ∧ ¬ ε ≤ |D - t| :=
  trim455_not_implies_deviation

/-- Sufficient extra condition: trim `D≤1−ε` plus
`1−ε/2≤|B|/|G|` gives `hDev` at `ε/2` (Sub449
`deviation448_of_disc448`). Not available when `|B|≪|G|`. -/
theorem hDev458_of_trim_and_largeB458 {B W X' T : Finset G} {ε : ℝ}
    (hε : 0 < ε) (hD : discNorm442 B W X' T ≤ 1 - ε)
    (ht : 1 - ε / 2 ≤ (B.card : ℝ) / (Fintype.card G : ℝ)) :
    ε / 2 ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)| :=
  deviation448_of_disc448 hε hD ht

/-- A **scaled** trim `D̃≤1−εs` does give deviation, at the reduced
unscaled level `εs·|B|/|G|`: `εs·(|B|/|G|) ≤ |D−|B|/|G||`.
(Unscaled trim does not give scaled trim.) -/
theorem hDev458_of_scaled_trim458 {B W X' T : Finset G}
    (hB : B.Nonempty) {εs : ℝ}
    (h : scaledDisc455 B W X' T ≤ 1 - εs) :
    εs * ((B.card : ℝ) / (Fintype.card G : ℝ)) ≤
      |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hscaled : εs ≤ |scaledDisc455 B W X' T - 1| :=
    scaledDev_of_scaledTrim455 h
  rw [abs_scaledDisc455_sub_one455 hB] at hscaled
  have hmul := mul_le_mul_of_nonneg_left hscaled
    (show (0 : ℝ) ≤ (B.card : ℝ) / (Fintype.card G : ℝ) from
      div_nonneg hBpos.le hNpos.le)
  calc εs * ((B.card : ℝ) / (Fintype.card G : ℝ))
      = ((B.card : ℝ) / (Fintype.card G : ℝ)) * εs := by ring
    _ ≤ ((B.card : ℝ) / (Fintype.card G : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) *
            |discNorm442 B W X' T -
              (B.card : ℝ) / (Fintype.card G : ℝ)|) := hmul
    _ = |discNorm442 B W X' T -
          (B.card : ℝ) / (Fintype.card G : ℝ)| := by
        field_simp [hBpos.ne', hNpos.ne']

/-! ## §2. Tuple part (a) is proved (Sub317 via Sub456) -/

/-- Part (a), verbatim Sub317: `LpSampling267 … C0268 (Dexp455 K s) 1`
at `p=2, epsp=((2:ℝ)^s)⁻¹, kk=1, L={0}` is exactly
`lpSampling267_proved268` (Sub456 `tuple455_of_proved268`). Tuple
shifts `∑ⱼ(bⱼ−aⱼ)` for `convExp (indFun263 A)(indFun263 {0})` —
not plain `1_A` translates by `H`. Unused in the in-sum proof. -/
theorem tuple458_of_proved268 (K : ℝ) (s : ℕ) (A : Finset G)
    {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := {0})
      2 (((2 : ℝ) ^ s)⁻¹) K C0268 (Dexp455 K s) 1 :=
  tuple455_of_proved268 K s A

/-! ## §3. `SamplerDefect458` = Sub456 parts (b)+(c)+(d) at level `s` -/

/-- **Part (b) alone (`PlainHDefect458`), verbatim** Sub456
`SamplerDefect455` conjuncts 4-6 (`Sub456OutSpan.lean:309-317`):
for every `h∈H=coordKerSubgroup γ` (=`ann(spanΓ)`, Sub453 §1),
`lpAvgPow267 (1_A(·+h)−1_A) 1 ≤ 2^{-s}·(|A|/|G|)` for
`A=T,X',W`, i.e. counting `∑x|1_A(x+h)−1_A(x)|≤2^{-s}|A|`. -/
noncomputable def PlainHDefect458 {r : ℕ}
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

/-- **`SamplerDefect458` at level `s`:** `PlainHDefect458` (b)
verbatim, plus (c) verbatim (`Sub456OutSpan.lean:318-321`):
`‖rel_Wχ−rel_Bχ‖≤2^{-s}` on `spanΓ∖{0}`, `B=Bohr(Γ,ρ)` (the
hypothesis of Sub453 `inSum_coset_dev452`), plus (d) verbatim
(`:322-326`): `‖∑_{span∖0}conj(rel_Tχ·rel_{X'}χ)·rel_Bχ‖ ≤
2^{-s}·|G|/√(|T||X'|)`. No tuple part (a) (proved above, unused);
no `∀s` inside — the level `s` is chosen in §4. -/
noncomputable def SamplerDefect458 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (ρ : ℝ) (W X' T : Finset G) (s : ℕ) : Prop :=
  PlainHDefect458 γ W X' T s ∧
  (∀ χ ∈ spanChars268 γ, χ ≠ 0 →
    ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹)) ∧
  ‖∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
    (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- `(b)(c)(d)` at every `s` reassembles Sub456 `SamplerDefect455`
(by adding the proved tuple part (a) for `W,X',T` at `K`). -/
theorem samplerDefect455_of_458 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} {W X' T : Finset G}
    (h : ∀ s : ℕ, SamplerDefect458 γ ρ W X' T s) (K : ℝ) :
    SamplerDefect455 γ ρ W X' T K := by
  intro s
  obtain ⟨hplain, hc, hd⟩ := h s
  obtain ⟨hbT, hbX, hbW⟩ := hplain
  exact ⟨tuple458_of_proved268 K s W, tuple458_of_proved268 K s X',
    tuple458_of_proved268 K s T, hbT, hbX, hbW, hc, hd⟩

/-! ## §4. In-sum bound at chosen `s`; level choice; main theorem -/

/-- **In-span bound at level `s`** from (c)+(d) of
`SamplerDefect458` (Sub453 `inSum_decomp452` +
`inSum_coset_dev452`; constant `2`; part (b) unused):
`‖inSum448‖ ≤ (2·2^{-s})·|G|/√(|T||X'|)`. -/
theorem inSum_norm_le458 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty) (s : ℕ)
    (hSamp : SamplerDefect458 γ ρ W X' T s) :
    ‖inSum448 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  obtain ⟨_, hdev, hrelB⟩ := hSamp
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

/-- Level choice (Sub453 `exists_level452` at `Cγ=2`):
`2·2^{-s} ≤ (ε/2)·√(α·δB)`, i.e. `2^{-s} ≤ ε√(αδB)/4`. -/
theorem exists_level458 {ε α δB : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hδB : 0 < δB) :
    ∃ s : ℕ, 2 * (((2 : ℝ) ^ s)⁻¹) ≤ (ε / 2) * Real.sqrt (α * δB) :=
  exists_level452 (Cγ := 2) (t := (ε / 2) * Real.sqrt (α * δB))
    (by norm_num)
    (mul_pos (half_pos hε) (Real.sqrt_pos.mpr (mul_pos hα hδB)))

/-- Explicit level bound: if `2^{-m} ≤ t` then `s=m+3` already
works (`2·2^{-(m+3)} = 2^{-m}/4`), so `s ≤ m+3`. With the extra
parameter hypothesis `2^{-m}≤(ε/2)√(αδB)`, `m=O(H)`, this is
the `s≤C·H` form; no such `m` is available from `OutSpanDev452`
alone (`ε,α,δB` arbitrary `>0`, no `H` parameter). -/
theorem exists_level458_le_of_pow_le {t : ℝ} {m : ℕ}
    (h : (((2 : ℝ) ^ m)⁻¹) ≤ t) :
    ∃ s : ℕ, s ≤ m + 3 ∧ 2 * (((2 : ℝ) ^ s)⁻¹) ≤ t := by
  refine ⟨m + 3, le_rfl, ?_⟩
  have heq : 2 * (((2 : ℝ) ^ (m + 3))⁻¹) = (((2 : ℝ) ^ m)⁻¹) / 4 := by
    have h23 : ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 := by norm_num
    rw [pow_add, mul_inv, h23]
    ring
  have hnn : (0 : ℝ) ≤ (((2 : ℝ) ^ m)⁻¹) :=
    inv_nonneg.mpr (pow_nonneg (by norm_num) m)
  calc 2 * (((2 : ℝ) ^ (m + 3))⁻¹) = (((2 : ℝ) ^ m)⁻¹) / 4 := heq
    _ ≤ (((2 : ℝ) ^ m)⁻¹) := by linarith [hnn]
    _ ≤ t := h

/-- **`outspanDev458_at_level`:** the `OutSpanDev452` conclusion
for one datum, at a chosen level `s` satisfying
`2·2^{-s}≤(ε/2)√(αδB)`, modulo `SamplerDefect458 … s`
(in fact only its (c)+(d)). `η := 2·2^{-s}`. The `hDev` antecedent
of `OutSpanDev452` is not needed for this in-sum bound; it is
consumed downstream (`hOut458` below). -/
theorem outspanDev458_at_level {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ ε α δB : ℝ} {W X' T : Finset G}
    (hX' : X'.Nonempty) (hT : T.Nonempty) {s : ℕ}
    (hs : 2 * (((2 : ℝ) ^ s)⁻¹) ≤ (ε / 2) * Real.sqrt (α * δB))
    (hSamp : SamplerDefect458 γ ρ W X' T s) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  refine ⟨2 * (((2 : ℝ) ^ s)⁻¹),
    mul_nonneg (by norm_num)
      (inv_nonneg.mpr (pow_nonneg (by norm_num) s)), hs, ?_⟩
  rw [inSum452_eq_inSum448455]
  exact inSum_norm_le458 hX' hT s hSamp

/-- **Main theorem `outspanDev458`:** `OutSpanDev452` verbatim
(Sub454Final) modulo `SamplerDefect458` at every level `s` for
all step data. The `∀s` form is what lets `s` be chosen after
`ε,α,δB` (via `exists_level458`); at any such chosen `s` the
hypothesis used is exactly `SamplerDefect458 … s`
(`outspanDev458_at_level`). Proof: conversion to Sub456
`SamplerDefect455` (adding proved tuple part (a)) +
Sub456 `outspanDev455`. -/
theorem outspanDev458
    (hSamp : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G) (s : ℕ), SamplerDefect458 γ ρ W X' T s) :
    @OutSpanDev452 G _ _ _ := by
  apply outspanDev455
  intro r γ ρ W X' T K
  exact samplerDefect455_of_458 (fun s => hSamp γ W X' T s) K

/-- Corollary (verbatim Sub446 `hOut` form at `ε/2`): under the
same modulo, the assumed `hDev` antecedent gives
`cor442_proved`'s out-of-span hypothesis (Sub454
`outspan452_of_dev452`). -/
theorem hOut458
    (hSamp : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G) (s : ℕ), SamplerDefect458 γ ρ W X' T s)
    {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hα : 0 < α) (hδB : 0 < δB)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ :=
  outspan452_of_dev452 (outspanDev458 hSamp) γ hρ hε hα hδB hW hX' hT
    hX'dens hδdens hDev

/-! ## §5. Obstructions: (b) ⇏ (c), (b)+(c) ⇏ (d), (b) ⇏ conclusion

All over `G=ZMod 2`, `γ=gamma455` the nontrivial character (Sub456
§6): `H=coordKerSubgroup γ={0}`, so every plain defect in (b) is
`0 ≤ 2^{-s}(|A|/2)` (`plain455_zmod2`). -/

theorem psi455_ne_zero458 : psi455 ≠ 0 := by
  intro hz
  have h1 : psi455 1 = 1 := by
    rw [hz]; simp
  rw [psi455_one455] at h1
  norm_num at h1

/-- At `ρ=2` the Bohr set is all of `G` (the only nontrivial
character value `-1` has `‖-1-1‖=2≤2`). -/
theorem bohr_gamma455_two458 :
    bohrSet (Finset.univ.image gamma455) (2 : ℝ) = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [mem_bohrSet]
  intro ψ hψ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
  rw [gamma455_apply455]
  rcases zmod2_cases455 x with rfl | rfl
  · rw [psi455_zero455]; norm_num
  · rw [psi455_one455]
    have heq : (-1 : ℂ) - 1 = -(2 : ℂ) := by norm_num
    rw [heq, norm_neg]
    norm_num

theorem relCoeff_singleton_psi458 :
    relCoeff264 ({0} : Finset (ZMod 2)) psi455 = 1 := by
  rw [relCoeff264_apply442
    (show ({0} : Finset (ZMod 2)).Nonempty from ⟨0, by simp⟩)]
  simp

theorem relCoeff_univ_psi458 :
    relCoeff264 (Finset.univ : Finset (ZMod 2)) psi455 = 0 := by
  have hne : (Finset.univ : Finset (ZMod 2)).Nonempty :=
    ⟨0, Finset.mem_univ 0⟩
  rw [relCoeff264_apply442 hne]
  have hsum : (∑ x ∈ (Finset.univ : Finset (ZMod 2)),
      (starRingEnd ℂ) (psi455 x)) = 0 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv,
      Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide),
      psi455_zero455, psi455_one455]
    simp
  rw [hsum, mul_zero]

/-- (b) for `A={0}` over `ZMod 2`, all three sets, every `s`:
`H={0}` makes every translate defect `0`. -/
theorem plain458_zmod2 (s : ℕ) :
    PlainHDefect458 gamma455 {0} {0} {0} s :=
  ⟨plain455_zmod2 s {0}, plain455_zmod2 s {0}, plain455_zmod2 s {0}⟩

/-- **(b) does not imply (c).** `ρ=2`, `B=G`, `W={0}`, `χ=γ`:
(b) holds at `s=1`, but `rel_W(γ)=1`, `rel_B(γ)=0`, so
`‖rel_Wγ−rel_Bγ‖=1 > 2^{-1}`. (b) is within-coset invariance;
(c) is between-coset equidistribution relative to `B`. -/
theorem plain458_not_implies_c458 :
    PlainHDefect458 gamma455 {0} {0} {0} 1 ∧
    ¬ (∀ χ ∈ spanChars268 gamma455, χ ≠ 0 →
      ‖relCoeff264 ({0} : Finset (ZMod 2)) χ -
        relCoeff264 (bohrSet (Finset.univ.image gamma455) (2 : ℝ)) χ‖ ≤
        (((2 : ℝ) ^ 1)⁻¹)) := by
  refine ⟨plain458_zmod2 1, ?_⟩
  intro hall
  have hmem : psi455 ∈ spanChars268 gamma455 := by
    rw [span_gamma455_eq_univ455]; exact Finset.mem_univ _
  have h := hall psi455 hmem psi455_ne_zero458
  rw [bohr_gamma455_two458, relCoeff_singleton_psi458,
    relCoeff_univ_psi458] at h
  norm_num at h

/-- Hence `SamplerDefect458` at `ρ=2` already fails at `s=1`
for this datum, via its (c) conjunct alone. -/
theorem not_samplerDefect458_c_zmod2 :
    ¬ SamplerDefect458 gamma455 (2 : ℝ) {0} {0} {0} 1 := by
  intro hSamp
  exact plain458_not_implies_c458.2 hSamp.2.1

/-- **(b)+(c) do not imply (d).** `ρ=1/2`, `B=W=X'=T={0}`:
(b) holds, (c) holds (`W=B`), but the (d) sum is `1` (Sub456
`relBsum_gamma455`) while its bound at `s=2` is `1/2`. -/
theorem plain_and_c_not_implies_d458 :
    PlainHDefect458 gamma455 {0} {0} {0} 2 ∧
    (∀ χ ∈ spanChars268 gamma455, χ ≠ 0 →
      ‖relCoeff264 ({0} : Finset (ZMod 2)) χ -
        relCoeff264 (bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ)) χ‖ ≤
        (((2 : ℝ) ^ 2)⁻¹)) ∧
    ¬ (‖∑ χ ∈ (spanChars268 gamma455).erase 0,
        (starRingEnd ℂ)
          (relCoeff264 ({0} : Finset (ZMod 2)) χ *
            relCoeff264 ({0} : Finset (ZMod 2)) χ) *
          relCoeff264 (bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ)) χ‖ ≤
        (((2 : ℝ) ^ 2)⁻¹) * ((Fintype.card (ZMod 2) : ℝ) /
          Real.sqrt ((({0} : Finset (ZMod 2)).card : ℝ) *
            (({0} : Finset (ZMod 2)).card : ℝ)))) := by
  refine ⟨plain458_zmod2 2, dev455_zmod2, ?_⟩
  intro hd
  rw [relBsum_gamma455] at hd
  norm_num [ZMod.card] at hd

/-- Hence `SamplerDefect458` at `ρ=1/2` fails at `s=2` for this
datum, via its (d) conjunct alone. -/
theorem not_samplerDefect458_d_zmod2 :
    ¬ SamplerDefect458 gamma455 (1 / 2 : ℝ) {0} {0} {0} 2 := by
  intro hSamp
  exact plain_and_c_not_implies_d458.2.2 hSamp.2.2

/-- **(b) alone does not imply the `OutSpanDev452` conclusion.**
Same datum (`γ=gamma455, ρ=1/2, α=δB=1, ε=1/2, W=X'=T={0}`):
(b) holds for every `s`, the density antecedents hold with
equality, `hDev` holds with equality (`discNorm442=1`,
`|B|/|G|=1/2`), `outSum452=0`, `inSum452=1` — so no admissible
`η` exists (Sub456 `not_exists_eta_of_outSum_eq_zero455`).
Thus `OutSpanDev452` modulo (b) only is false; (c) and (d) are
essential isolated hypotheses in `SamplerDefect458`. -/
theorem plain458_counterexample458 :
    (∀ s : ℕ, PlainHDefect458 gamma455 {0} {0} {0} s) ∧
    (1 : ℝ) ≤ (({0} : Finset (ZMod 2)).card : ℝ) /
      ((bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ)).card : ℝ) ∧
    (1 : ℝ) ≤ (({0} : Finset (ZMod 2)).card : ℝ) /
      ((bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ)).card : ℝ) ∧
    (1 / 2 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ))
        {0} {0} {0} -
        ((bohrSet (Finset.univ.image gamma455) (1 / 2 : ℝ)).card : ℝ) /
          (Fintype.card (ZMod 2) : ℝ)| ∧
    ¬ ∃ η : ℝ, 0 ≤ η ∧ η ≤ ((1 / 2 : ℝ) / 2) * Real.sqrt (1 * 1) ∧
      ‖inSum452 gamma455 {0} {0} {0}‖ ≤
        η * ((Fintype.card (ZMod 2) : ℝ) /
          Real.sqrt ((({0} : Finset (ZMod 2)).card : ℝ) *
            (({0} : Finset (ZMod 2)).card : ℝ))) := by
  refine ⟨plain458_zmod2, ?_, ?_, ?_, ?_⟩
  · rw [bohr_gamma455]; simp
  · rw [bohr_gamma455]; simp
  · rw [disc_gamma455, bohr_gamma455]
    simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
    norm_num
  · exact not_exists_eta_of_outSum_eq_zero455
      (γ := gamma455) (ρ := (1 / 2 : ℝ)) (ε := (1 / 2 : ℝ))
      (α := 1) (δB := 1) (W := {0}) (X' := {0}) (T := {0})
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp) (by simp) (by simp)
      (by rw [bohr_gamma455]; simp) (by rw [bohr_gamma455]; simp)
      (by
        rw [disc_gamma455, bohr_gamma455]
        simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
        norm_num)
      outSum_gamma455

end Erdos787Analytic.Sub458OutSpan

#print axioms Erdos787Analytic.Sub458OutSpan.outspanDev458
#print axioms Erdos787Analytic.Sub458OutSpan.outspanDev458_at_level
#print axioms Erdos787Analytic.Sub458OutSpan.inSum_norm_le458
#print axioms Erdos787Analytic.Sub458OutSpan.samplerDefect455_of_458
#print axioms Erdos787Analytic.Sub458OutSpan.hDev458_of_scaled_trim458
#print axioms Erdos787Analytic.Sub458OutSpan.plain458_not_implies_c458
#print axioms Erdos787Analytic.Sub458OutSpan.plain_and_c_not_implies_d458
#print axioms Erdos787Analytic.Sub458OutSpan.plain458_counterexample458
