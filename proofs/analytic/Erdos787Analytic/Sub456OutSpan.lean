import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub449OutSpan
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub453Coset
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub311SsP

/-!
# Sub455 — `OutSpanDev452` modulo `SamplerDefect455`

Scratch only: `C:\Temp\opencode\sub455_outspan.lean`.
Namespace `Erdos787Analytic.Sub456OutSpan`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub455_outspan.lean`. No `lake build`.

## Verbatim normalisations (read in tree)

* Sub454Final `OutSpanDev452` (`Sub454Final.lean:168-178`):
  `∀ {r} (γ) {ρ ε α δB}, 0<ρ → 0≤ε → 0<α → 0<δB →
   ∀ {W X' T}, W.Nonempty → X'.Nonempty → T.Nonempty →
   α ≤ |X'|/|Bohr| → δB ≤ |T|/|Bohr| →
   ε ≤ |discNorm442 Bohr W X' T − |Bohr|/|G|| →
   ∃ η, 0≤η ∧ η ≤ (ε/2)·√(α·δB) ∧
     ‖inSum452 γ W X' T‖ ≤ η·(|G|/√(|T|·|X'|))`.
  Note: no subset hypotheses `W,X',T ⊆ Bohr`, and `ε=0` and
  arbitrarily small `α,δB` are allowed. See §5 obstruction.
* Sub446 `discNorm442_eq442` (`Sub446Cor.lean:397-404`):
  `((discNorm442 B W X' T:ℝ):ℂ) = ((B.card:ℂ)/(card G:ℂ))·
   ∑χ, rel_Wχ·conj(rel_Tχ)·conj(rel_{X'}χ)`, with
  `discNorm442 B W X' T = (∑x∈T,∑y∈X', if x+y∈W then
   (|W|/|B|_ℝ)⁻¹ else 0)/(|T|_ℝ·|X'|_ℝ)` (`:334-337`).
  The `χ=0` term is `|B|/card G`, **not** `1`.
* Sub449 `in_add_out_eq448` (`Sub449OutSpan.lean:183-189`):
  `inSum448 + outSum448 =
   ((card G:ℂ)/(B.card:ℂ))·(((discNorm442:ℝ):ℂ) − (B.card:ℂ)/(card G:ℂ))`.
  I.e. `(card G/|B|)·(D−|B|/card G) = inSum+outSum` in `ℂ`; in the
  scaled units `D̃ := (card G/|B|)·D` the trivial term is `1` and
  `D̃−1 = inSum+outSum` (§2 below, `scaledDisc455`).
* Sub449 `discNorm448_of_trim448` (`:141-145`): trim double average
  `≤1−ε` is definitionally `discNorm442 ≤ 1−ε`. This is **unscaled**
  `D≤1−ε`; it does **not** give scaled deviation `≥ε` (Sub449 gap 1,
  §2 `trim455_not_implies_deviation`).
* Sub438 `trim438_spec438` (`Sub438Trim.lean:320-331`): bad carrier
  `T i`, double average `≤1−1/d`, carrier size `≥|X i|/(10000·d·k)`.
* Sub446 `cor442_proved` hypothesis `hOut` (`Sub446Cor.lean:609-614`):
  `((card G)/|B|)·ε ≤ ‖∑_{χ∉spanΓ} conj(rel_Tχ·rel_{X'}χ)·rel_Wχ‖`.
* Sub453 `inSum_coset_dev452` (`Sub453Coset.lean:788-798`): pointwise
  `‖rel_Wχ−rel_Bχ‖≤η` on `spanΓ∖{0}` bounds the deviation summand of
  `inSum_decomp452` (`:773-784`, `rel_W=(rel_W−rel_B)+rel_B`) by
  `η·|G|/√(|T||X'|)`. Sub453 flags: the `rel_B` summand is **not**
  controlled by `W`-equidistribution alone.
* Sub317 `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`)
  proves `LpSampling267` (`Sub311SsP.lean:375-388`) at
  `C0268=4096001`: tuple translates `∑ⱼ(bⱼ−aⱼ)`, `a,b` in a sample
  `S⊆Bohr(Γ₀,ρ)` of density `exp(−Dexp)|Bohr|`, defect for
  `convExp (indFun263 A)(indFun263 L)`, **not** plain translates of
  `1_A` by all of `H`, and not for arbitrary `H`-coset densities.

## What is proved here

1. Conversion (§2): `scaledDisc455 B W X' T := (|G|/|B|)·discNorm442`,
   `D̃−1 = inSum+outSum` in `ℂ`, norm identity, scaled-vs-unscaled
   deviation identity, correct trim implications and the
   scaled core `εs/2 ≤ ‖outSum‖` from scaled deviation `≥εs` plus
   `‖inSum‖≤εs/2`.
2. `SamplerDefect455` (§3): `∀s`, (a) verbatim Sub317 tuple part for
   `A=W,X',T` at `p=2,kk=1,L={0},epsp=((2:ℝ)^s)⁻¹` (proved in tree,
   `tuple455_of_proved268`, not used in the in-sum proof);
   (b) plain `H`-translate `L¹` defects for `1_T,1_{X'},1_W`,
   `H=coordKerSubgroup γ` (=`ann(spanΓ)`, Sub453 §1), at level
   `2^{-s}` (not used in the in-sum proof; see gaps);
   (c) deviation part `‖rel_Wχ−rel_Bχ‖≤2^{-s}` on `spanΓ∖{0}`;
   (d) `rel_B`-part sum bound `≤2^{-s}·|G|/√(|T||X'|)`.
   Conjuncts (c)+(d) are the **isolated coset-equidistribution
   bridge**: they are not proved from (a)+(b) here, and §5 shows
   (d) (hence (a)+(b)⇒(d)) is false in general.
3. Main conditional theorem `outspanDev455` (§4):
   `OutSpanDev452` verbatim, modulo `SamplerDefect455` for all data.
   Proof: `inSum_decomp452` + `inSum_coset_dev452` for (c),
   hypothesis (d) for the `rel_B` summand; total
   `‖inSum‖≤(2·2^{-s})·|G|/√(|T||X'|)`. For `ε>0` choose `s` with
   `2·2^{-s}≤(ε/2)√(αδB)` (`exists_level452`, Sub453); for
   `ε=0` the `∀s` form of (c)+(d) forces `inSum=0` (η=0). No trim
   input is needed beyond the `hDev` antecedent already in
   `OutSpanDev452`; trim⇒`hDev` is false without extra hypotheses
   (§2), exactly Sub449 gap 1 / Sub453 gaps.

## Gaps / obstructions (flagged, not hidden)

* Trim `discNorm442≤1−ε` alone does not give `hDev` (§2 lemma):
  `D=|B|/|G|=1−ε` has zero deviation. A sufficient extra condition
  is `1−ε/2≤|B|/|G|` (`deviation448_of_disc448`, Sub449).
* (a) Sub317 tuple-shift convolution defect does not give (b)
  plain `H`-translates, nor (c). (b) plain `H`-`L¹` defect forces
  coset densities near `{0,1}` on average, not constant density
  per `B`-coset, so it does not give (c) either.
* (d) is false under (a)+(b)+(c) alone: §5 abstract factor-2
  obstruction, and the `ZMod 2` instance `B=W=X'=T={0}`,
  `γ` nontrivial, `α=δB=1`, `ε=1/2`: `H={0}` so (b) defect `0`,
  (c) defect `0` (`W=B`), `outSum=0`, `inSum=1`, but (d) bound is
  `2^{1-s}<1` for `s≥2`, and `OutSpanDev452`'s conclusion would
  need `1≤1/2`. So `SamplerDefect455` as a whole is a strong
  isolated hypothesis, not a consequence of Sub317.
* `OutSpanDev452` itself (unconditionally) is refuted by §5's
  lemma applied to that instance (and by tiny-`α` variants).
  Its intended use with exact densities still fails by the
  factor 2 whenever `outSum=0`, `inSum≠0`, `ε`=full deviation.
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

namespace Erdos787Analytic.Sub456OutSpan

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. `inSum452 = inSum448` (term order only) -/

theorem term452_eq_term448455 (W X' T : Finset G) (χ : AddChar G ℂ) :
    term452 W X' T χ = term448 W X' T χ := by
  rw [term452_eq452, term448_eq448]

theorem inSum452_eq_inSum448455 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) :
    inSum452 γ W X' T = inSum448 γ W X' T := by
  unfold inSum452 inSum448
  exact Finset.sum_congr rfl fun χ _ => term452_eq_term448455 W X' T χ

theorem outSum452_eq_outSum448455 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) :
    outSum452 γ W X' T = outSum448 γ W X' T := by
  unfold outSum452 outSum448
  exact Finset.sum_congr rfl fun χ _ => term452_eq_term448455 W X' T χ

/-! ## §2. Scaled discrepancy: trivial term `1`, trim conversions -/

/-- Scaled discrepancy `D̃ = (|G|/|B|)·discNorm442 B W X' T`.
In these units the `χ=0` term of `discNorm442_eq442` is `1`. -/
noncomputable def scaledDisc455 (B W X' T : Finset G) : ℝ :=
  ((Fintype.card G : ℝ) / (B.card : ℝ)) * discNorm442 B W X' T

/-- **Conversion lemma:** `((D̃−1:ℝ):ℂ) = inSum448 + outSum448`.
This is `in_add_out_eq448` rewritten: that identity is
`(card G/|B|)·(D−|B|/card G) = inSum+outSum` in `ℂ` with `D`
unscaled (`discNorm442`), whose `χ=0` contribution is `|B|/card G`. -/
theorem scaledDisc455_sub_one_eq455 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) :
    (((scaledDisc455 B W X' T - 1 : ℝ)) : ℂ) =
      inSum448 γ W X' T + outSum448 γ W X' T := by
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [in_add_out_eq448 hB hW hX' hT]
  unfold scaledDisc455
  push_cast
  field_simp [hBc, hNc]

/-- Norm form: `‖inSum+outSum‖ = |D̃−1|`. -/
theorem norm_in_add_out_scaled455 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) :
    ‖inSum448 γ W X' T + outSum448 γ W X' T‖ =
      |scaledDisc455 B W X' T - 1| := by
  rw [← scaledDisc455_sub_one_eq455 hB hW hX' hT, Complex.norm_real,
    Real.norm_eq_abs]

/-- Scaled-vs-unscaled deviation identity:
`|D̃−1| = (|G|/|B|)·|D−|B|/|G||`. -/
theorem abs_scaledDisc455_sub_one455 {B W X' T : Finset G}
    (hB : B.Nonempty) :
    |scaledDisc455 B W X' T - 1| =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have heq : scaledDisc455 B W X' T - 1 =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        (discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)) := by
    unfold scaledDisc455
    field_simp [hBpos.ne', hNpos.ne']
  rw [heq, abs_mul, abs_div, abs_of_pos hNpos, abs_of_pos hBpos]

/-- Trim (`discNorm448_of_trim448`, Sub449) gives only the unscaled
bound, hence in scaled units `D̃ ≤ (|G|/|B|)(1−ε)`. -/
theorem scaledDisc455_le_of_trim455 {B W X' T : Finset G} {ε : ℝ}
    (hB : B.Nonempty)
    (h : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    scaledDisc455 B W X' T ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - ε) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hD : discNorm442 B W X' T ≤ 1 - ε := discNorm448_of_trim448 h
  unfold scaledDisc455
  exact mul_le_mul_of_nonneg_left hD (div_nonneg hNpos.le hBpos.le)

/-- Scaled trim **does** give scaled deviation:
`D̃≤1−εs ⇒ εs≤|D̃−1|`. -/
theorem scaledDev_of_scaledTrim455 {Ds εs : ℝ} (h : Ds ≤ 1 - εs) :
    εs ≤ |Ds - 1| := by
  by_cases hεs : 0 ≤ εs
  · rw [abs_of_nonpos (by linarith : Ds - 1 ≤ 0)]
    linarith
  · have hnn := abs_nonneg (Ds - 1)
    linarith

/-- Trim alone (unscaled `D≤1−ε`) does **not** give deviation:
`D=t=1/2`, `ε=1/2` satisfies `D≤1−ε` with `|D−t|=0<ε`.
This is Sub449 gap 1 / Sub453's `hDev` gap. -/
theorem trim455_not_implies_deviation :
    ∃ D t ε : ℝ, 0 < ε ∧ D ≤ 1 - ε ∧ ¬ ε ≤ |D - t| := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
  norm_num

/-- One sufficient extra condition (Sub449
`deviation448_of_disc448`): trim `D≤1−ε` plus
`1−ε/2≤|B|/|G|` gives the verbatim `hDev` at level `ε/2`. -/
theorem hDev_of_trim_and_largeB455 {B W X' T : Finset G} {ε : ℝ}
    (hε : 0 < ε) (hD : discNorm442 B W X' T ≤ 1 - ε)
    (ht : 1 - ε / 2 ≤ (B.card : ℝ) / (Fintype.card G : ℝ)) :
    ε / 2 ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)| :=
  deviation448_of_disc448 hε hD ht

/-- **Scaled core:** scaled deviation `εs≤|D̃−1|` plus
`‖inSum448‖≤εs/2` gives `εs/2≤‖outSum448‖`
(the scaled form of Sub449 `outspan448_core`). -/
theorem outSum_ge_half_of_scaled455 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) {εs : ℝ}
    (hDevS : εs ≤ |scaledDisc455 B W X' T - 1|)
    (hin : ‖inSum448 γ W X' T‖ ≤ εs / 2) :
    εs / 2 ≤ ‖outSum448 γ W X' T‖ := by
  have hnorm := norm_in_add_out_scaled455 (γ := γ) hB hW hX' hT
  have htri : ‖inSum448 γ W X' T + outSum448 γ W X' T‖ ≤
      ‖inSum448 γ W X' T‖ + ‖outSum448 γ W X' T‖ := norm_add_le _ _
  linarith

/-! ## §3. `SamplerDefect455` -/

/-- Verbatim-`LpSampling267` budget at `p=2, kk=1, C0=C0268,
epsp=((2:ℝ)^s)⁻¹`: `Dexp = C0268·2·1²·log(2K)/epsp²+1`
(the `Dexp` slot of `LpSampling267`, `Sub311SsP.lean:375-388`). -/
noncomputable def Dexp455 (K : ℝ) (s : ℕ) : ℝ :=
  C0268 * 2 * (1 : ℝ) ^ 2 * Real.log (2 * K) / (((2 : ℝ) ^ s)⁻¹) ^ 2 + 1

/-- **Sub317 tuple part is proved, verbatim:** the
`LpSampling267 … C0268 (Dexp455 K s) 1` instance for any `A,K,s`
is exactly `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`)
at `p=2, epsp=((2:ℝ)^s)⁻¹, kk=1`. Its conclusion (after the
`LpSampling267` antecedents: doubling `|A+Bohr|≤K|A|`, budget
`≤Dexp`, sample density `exp(−Dexp)|Bohr|≤|S|`) is a defect for
tuple shifts `∑ⱼ(bⱼ−aⱼ)` applied to
`convExp (indFun263 A)(indFun263 {0})` — not plain `1_A`
translates by `H`. -/
theorem tuple455_of_proved268 (K : ℝ) (s : ℕ) (A : Finset G)
    {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := {0})
      2 (((2 : ℝ) ^ s)⁻¹) K C0268 (Dexp455 K s) 1 :=
  lpSampling267_proved268 2 (((2 : ℝ) ^ s)⁻¹) K (Dexp455 K s) 1

/-- **Sampler defect at level `s` (`SamplerDefect455`).**
For every `s:ℕ`:
(a) verbatim Sub317 tuple part for `W,X',T` (proved above; the
    single `K` must dominate the three doubling constants
    `|A+Bohr(Γ,ρ)|≤K|A|` in any intended instantiation);
(b) plain `L¹` defect for translates by every
    `h∈H=coordKerSubgroup γ` (`H⊆Bohr(Γ,ρ)` for all `ρ≥0`,
    `coordKerSubgroup_subset_bohrSet452`, Sub453 §1):
    `lpAvgPow267 (1_A(·+h)−1_A) 1 ≤ 2^{-s}·(|A|/|G|)`,
    i.e. counting `∑x|1_A(x+h)−1_A(x)|≤2^{-s}|A|`, for
    `A=T,X',W` separately;
(c) coset-equidistribution deviation part:
    `‖rel_Wχ−rel_Bχ‖≤2^{-s}` on `spanΓ∖{0}`,
    `B=Bohr(Γ,ρ)` (the hypothesis of `inSum_coset_dev452`);
(d) `rel_B`-part sum bound at level `2^{-s}`.
Conjuncts (c)+(d) are isolated bridge hypotheses: §5 shows
(a)+(b)+(c) do not imply (d) in general. The `∀s` form is
needed for the `ε=0` case of `OutSpanDev452` (§4). -/
noncomputable def SamplerDefect455 {r : ℕ}
    (γ : Fin r → AddChar G ℂ) (ρ : ℝ) (W X' T : Finset G) (K : ℝ) : Prop :=
  ∀ s : ℕ,
    LpSampling267 (Γ₀ := Finset.univ.image γ) (ρ := ρ) (A := W) (L := {0})
        2 (((2 : ℝ) ^ s)⁻¹) K C0268 (Dexp455 K s) 1 ∧
    LpSampling267 (Γ₀ := Finset.univ.image γ) (ρ := ρ) (A := X') (L := {0})
        2 (((2 : ℝ) ^ s)⁻¹) K C0268 (Dexp455 K s) 1 ∧
    LpSampling267 (Γ₀ := Finset.univ.image γ) (ρ := ρ) (A := T) (L := {0})
        2 (((2 : ℝ) ^ s)⁻¹) K C0268 (Dexp455 K s) 1 ∧
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 T (x + h) - ind442 T x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((T.card : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 X' (x + h) - ind442 X' x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((X'.card : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 W (x + h) - ind442 W x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((W.card : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ χ ∈ spanChars268 γ, χ ≠ 0 →
      ‖relCoeff264 W χ -
        relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
        (((2 : ℝ) ^ s)⁻¹)) ∧
    ‖∑ χ ∈ (spanChars268 γ).erase 0,
      (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
        relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖ ≤
      (((2 : ℝ) ^ s)⁻¹) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-! ## §4. Main conditional theorem -/

/-- **In-span bound at level `s`** from conjuncts (c)+(d) of
`SamplerDefect455` (via Sub453 `inSum_decomp452` +
`inSum_coset_dev452`; constant `2`):
`‖inSum448‖ ≤ (2·2^{-s})·|G|/√(|T||X'|)`. -/
theorem inSum_norm_le455 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hSamp : SamplerDefect455 γ ρ W X' T K) (s : ℕ) :
    ‖inSum448 γ W X' T‖ ≤
      (2 * (((2 : ℝ) ^ s)⁻¹)) * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  obtain ⟨_, _, _, _, _, _, hdev, hrelB⟩ := hSamp s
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

/-- **Main theorem `outspanDev455`:** `OutSpanDev452` verbatim
(Sub454Final) modulo `SamplerDefect455` for all step data.
`s` choice (`ε>0`): `2·2^{-s}≤(ε/2)√(αδB)` via
`exists_level452` (Sub453), i.e. `2^{-s}≤ε√(αδB)/4`
(`Cγ=2`); then `η=2·2^{-s}≤(|G|/|B|)(ε/2)`-conversion is
Sub454's `hin452_of_outSpanDev452`. The `ε=0` case uses the
`∀s` defect to force `inSum=0`, `η=0`. -/
theorem outspanDev455
    (hSamp : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G) (K : ℝ), SamplerDefect455 γ ρ W X' T K) :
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
    exact inSum_norm_le455 (ρ := ρ) hX' hT (hSamp (ρ := ρ) γ W X' T 1) s
  rcases hε.eq_or_lt with hε0 | hεpos
  · -- `ε = 0`: `η = 0`; `∀s` defect forces `inSum = 0`.
    refine ⟨0, le_rfl, ?_, ?_⟩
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
  · -- `ε > 0`: choose `s` with `2·2^{-s} ≤ (ε/2)√(αδB)`.
    have htpos : (0 : ℝ) < (ε / 2) * Real.sqrt (α * δB) :=
      mul_pos (half_pos hεpos)
        (Real.sqrt_pos.mpr (mul_pos hα hδB))
    obtain ⟨s, hs⟩ := exists_level452 (Cγ := 2) (t := (ε / 2) * Real.sqrt (α * δB))
      (by norm_num) htpos
    exact ⟨2 * (((2 : ℝ) ^ s)⁻¹),
      mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg (by norm_num) s)),
      hs, hin452 s⟩

/-- Corollary (verbatim `hOut` form, Sub446): under the same
modulo, deviation `hDev` + `outspanDev455` give
Sub446 `cor442_proved`'s out-of-span hypothesis at `ε/2`
(Sub454 `outspan452_of_dev452`). -/
theorem hOut455
    (hSamp : ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
      (W X' T : Finset G) (K : ℝ), SamplerDefect455 γ ρ W X' T K)
    {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hα : 0 < α) (hδB : 0 < δB)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ :=
  outspan452_of_dev452 (outspanDev455 hSamp) γ hρ hε hα hδB hW hX' hT
    hX'dens hδdens hDev

/-! ## §5. Obstruction: `OutSpanDev452` conclusion is false when
`outSum = 0`, `ε` is the full deviation, densities are exact -/

/-- **Factor-2 obstruction.** If `outSum452 = 0`,
`α≤|X'|/|B|`, `δB≤|T|/|B|` are (bounds for) the densities,
`ε=|discNorm442 B W X' T−|B|/|G||>0`, then no `η` as in
`OutSpanDev452`'s conclusion exists: `‖inSum452‖`
`=(|G|/|B|)·ε`, while any admissible `η` gives
`‖inSum452‖≤(|G|/|B|)·(ε/2)`. Hence `OutSpanDev452`
(unconditional) is false whenever such a datum exists
(e.g. `ZMod 2`, `B=W=X'=T={0}`, nontrivial `γ`, `α=δB=1`,
`ε=1/2`: `outSum=0`, `inSum=1`), and no sampler defect of
plain-translate/`H`-invariance type (which that datum
satisfies exactly, `H={0}`, `W=B`) can repair it: conjunct
(d) of `SamplerDefect455` fails there. -/
theorem not_exists_eta_of_outSum_eq_zero455 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {ρ ε α δB : ℝ}
    (hρ : 0 ≤ ρ) (hεpos : 0 < ε) (hαnn : 0 ≤ α) (hδnn : 0 ≤ δB)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hαdens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hεeq : ε = |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hout : outSum452 γ W X' T = 0) :
    ¬ ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  rintro ⟨η, hηnn, hηle, hbound⟩
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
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
  have hsqrtle : Real.sqrt (α * δB) ≤
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) / (B.card : ℝ) :=
    sqrt_card_div452_ge hBpos hαnn hδnn hαdens hδdens
  have hηbound : ‖inSum452 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε / 2) := by
    calc ‖inSum452 γ W X' T‖
        ≤ η * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := hbound
      _ ≤ ((ε / 2) * Real.sqrt (α * δB)) * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hηle
            (div_nonneg hNpos.le hsqrtpos.le)
      _ ≤ ((ε / 2) * (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
            (B.card : ℝ))) * ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hNpos.le hsqrtpos.le)
          exact mul_le_mul_of_nonneg_left hsqrtle (by linarith [hεpos.le])
      _ = ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε / 2) := by
          field_simp [hsqrtpos.ne', hBpos.ne']
  have hout448 : outSum448 γ W X' T = 0 := by
    rw [← outSum452_eq_outSum448455]
    exact hout
  have hnormeq : ‖inSum452 γ W X' T‖ =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε := by
    have h1 : ‖inSum448 γ W X' T + outSum448 γ W X' T‖ =
        |scaledDisc455 B W X' T - 1| :=
      norm_in_add_out_scaled455 hBne hW hX' hT
    rw [hout448, add_zero, abs_scaledDisc455_sub_one455 hBne, ← hεeq] at h1
    rwa [inSum452_eq_inSum448455]
  have hfac : (0 : ℝ) < ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε :=
    mul_pos (div_pos hNpos hBpos) hεpos
  rw [hnormeq] at hηbound
  have hfac2 : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε =
      2 * (((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε / 2)) := by ring
  linarith

/-! ## §6. Concrete `ZMod 2` obstruction (formalised)

`G=ZMod 2`, `γ` the nontrivial character (`Fin 1`), `ρ=1/2`,
`B=Bohr(Γ,ρ)={0}`, `W=X'=T={0}`, `α=δB=1`, `ε=1/2`.
Then `spanΓ=univ`, `outSum452=0`, `inSum452=1`,
`discNorm442=1`, deviation `1/2`. Conjuncts (a) (tuple, by
`tuple455_of_proved268`), (b) (plain: `H=coordKerSubgroup γ={0}`),
(c) (dev: `W=B`) hold, but (d) fails at `s=2`
(`1≤(1/4)·2` false); hence `¬SamplerDefect455` here and
`¬OutSpanDev452` by §5. -/

noncomputable def psi455 : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (show ((-1 : ℂ)) ^ 2 = 1 by norm_num)

theorem psi455_apply455 (a : ZMod 2) : psi455 a = (-1 : ℂ) ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem psi455_zero455 : psi455 0 = 1 := by
  simp

theorem zmod2_cases455 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem psi455_one455 : psi455 1 = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [psi455_apply455, h1]
  norm_num

theorem psi455_eq_one_iff455 {a : ZMod 2} : psi455 a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rcases zmod2_cases455 a with rfl | rfl
    · rfl
    · rw [psi455_one455] at h
      norm_num at h
  · rintro rfl
    exact psi455_zero455

noncomputable def gamma455 : Fin 1 → AddChar (ZMod 2) ℂ :=
  fun _ => psi455

theorem gamma455_apply455 (i : Fin 1) (y : ZMod 2) :
    gamma455 i y = psi455 y :=
  rfl

theorem bohr_gamma455 :
    bohrSet (Finset.univ.image gamma455) (1 / 2) = {0} := by
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    rw [mem_bohrSet] at hx
    rcases zmod2_cases455 x with rfl | rfl
    · rfl
    · have h := hx psi455
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
      rw [psi455_one455] at h
      norm_num at h
  · rintro rfl
    rw [mem_bohrSet]
    intro ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
    rw [gamma455_apply455, psi455_zero455]
    norm_num

theorem span_gamma455_eq_univ455 :
    spanChars268 gamma455 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro χ
  rw [mem_spanChars268]
  intro y hy
  have hy0 : y = 0 := by
    have h1 := mem_coordKer.mp hy 0
    rw [gamma455_apply455] at h1
    exact psi455_eq_one_iff455.mp h1
  rw [hy0]
  simp

theorem eq_zero_of_mem_coordKerSubgroup455 {h : ZMod 2}
    (hh : h ∈ coordKerSubgroup gamma455) : h = 0 := by
  have h1 := mem_coordKerSubgroup.mp hh 0
  rw [gamma455_apply455] at h1
  exact psi455_eq_one_iff455.mp h1

theorem disc_gamma455 :
    discNorm442 (bohrSet (Finset.univ.image gamma455) (1 / 2))
      {0} {0} {0} = 1 := by
  rw [bohr_gamma455]
  norm_num [discNorm442]
  decide

theorem outSum_gamma455 :
    outSum452 gamma455 {0} {0} {0} = 0 := by
  unfold outSum452
  rw [span_gamma455_eq_univ455]
  simp

theorem inSum_gamma455 :
    inSum452 gamma455 {0} {0} {0} = 1 := by
  have hBne : (bohrSet (Finset.univ.image gamma455) (1 / 2)).Nonempty := by
    rw [bohr_gamma455]
    exact ⟨0, by simp⟩
  have h := in_add_out452 (γ := gamma455)
    (B := bohrSet (Finset.univ.image gamma455) (1 / 2))
    (W := {0}) (X' := {0}) (T := {0})
    hBne ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩
  rw [outSum_gamma455, disc_gamma455, bohr_gamma455] at h
  simp at h
  norm_num at h
  exact h

theorem dev455_zmod2 :
    ∀ χ ∈ spanChars268 gamma455, χ ≠ 0 →
      ‖relCoeff264 ({0} : Finset (ZMod 2)) χ -
        relCoeff264 (bohrSet (Finset.univ.image gamma455) (1 / 2)) χ‖ ≤
        (((2 : ℝ) ^ 2)⁻¹) := by
  intro χ _ _
  rw [bohr_gamma455]
  have hnn : (0 : ℝ) ≤ (((2 : ℝ) ^ 2)⁻¹) :=
    inv_nonneg.mpr (pow_nonneg (by norm_num) 2)
  simpa using hnn

theorem plain455_zmod2 (s : ℕ) (A : Finset (ZMod 2)) :
    ∀ h ∈ coordKerSubgroup gamma455,
      lpAvgPow267 (fun x => ind442 A (x + h) - ind442 A x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) *
          ((A.card : ℝ) / (Fintype.card (ZMod 2) : ℝ)) := by
  intro h hh
  have hh0 : h = 0 := eq_zero_of_mem_coordKerSubgroup455 hh
  subst hh0
  have hfun : (fun x => ind442 A (x + 0) - ind442 A x) = fun _ => 0 := by
    funext x
    simp
  rw [hfun]
  have hnn : (0 : ℝ) ≤ (((2 : ℝ) ^ s)⁻¹) *
      ((A.card : ℝ) / (Fintype.card (ZMod 2) : ℝ)) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) s))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa [lpAvgPow267] using hnn

theorem relBsum_gamma455 :
    (∑ χ ∈ (spanChars268 gamma455).erase 0,
      (starRingEnd ℂ)
        (relCoeff264 ({0} : Finset (ZMod 2)) χ *
          relCoeff264 ({0} : Finset (ZMod 2)) χ) *
        relCoeff264 (bohrSet (Finset.univ.image gamma455) (1 / 2)) χ) = 1 := by
  rw [bohr_gamma455]
  have hsum : (∑ χ ∈ (spanChars268 gamma455).erase 0,
      (starRingEnd ℂ)
        (relCoeff264 ({0} : Finset (ZMod 2)) χ *
          relCoeff264 ({0} : Finset (ZMod 2)) χ) *
        relCoeff264 ({0} : Finset (ZMod 2)) χ) =
      inSum448 gamma455 {0} {0} {0} :=
    rfl
  rw [hsum, ← inSum452_eq_inSum448455, inSum_gamma455]

theorem not_samplerDefect455_zmod2 {K : ℝ} :
    ¬ SamplerDefect455 gamma455 (1 / 2) {0} {0} {0} K := by
  intro hS
  obtain ⟨_, _, _, _, _, _, _, hrelB⟩ := hS 2
  rw [relBsum_gamma455] at hrelB
  norm_num [ZMod.card] at hrelB

theorem not_outSpanDev455_zmod2 :
    ¬ @OutSpanDev452 (ZMod 2) _ _ _ := by
  intro hOut
  have hspec := @hOut 1 gamma455 (1 / 2) (1 / 2) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    {0} {0} {0} (by simp) (by simp) (by simp)
    (by rw [bohr_gamma455]; simp) (by rw [bohr_gamma455]; simp)
    (by
      rw [disc_gamma455, bohr_gamma455]
      simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
      norm_num)
  exact not_exists_eta_of_outSum_eq_zero455
    (γ := gamma455) (ρ := (1 / 2 : ℝ)) (ε := (1 / 2 : ℝ))
    (α := 1) (δB := 1) (W := {0}) (X' := {0}) (T := {0})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp)
    (by rw [bohr_gamma455]; simp) (by rw [bohr_gamma455]; simp)
    (by
      rw [disc_gamma455, bohr_gamma455]
      simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
      norm_num)
    outSum_gamma455 hspec

end Erdos787Analytic.Sub456OutSpan

#print axioms Erdos787Analytic.Sub456OutSpan.scaledDisc455_sub_one_eq455
#print axioms Erdos787Analytic.Sub456OutSpan.tuple455_of_proved268
#print axioms Erdos787Analytic.Sub456OutSpan.outspanDev455
#print axioms Erdos787Analytic.Sub456OutSpan.hOut455
#print axioms Erdos787Analytic.Sub456OutSpan.not_exists_eta_of_outSum_eq_zero455
#print axioms Erdos787Analytic.Sub456OutSpan.not_samplerDefect455_zmod2
#print axioms Erdos787Analytic.Sub456OutSpan.not_outSpanDev455_zmod2
