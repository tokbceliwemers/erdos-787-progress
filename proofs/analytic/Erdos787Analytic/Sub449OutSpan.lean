import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.BohrSets

/-!
# Sub448 — out-of-span deviation from trim discrepancy + sampling defect

Scratch only: `C:\Temp\opencode\sub448_outspan.lean`.
Namespace `Erdos787Analytic.Sub449OutSpan`.
Verify: `lake env lean C:\Temp\opencode\sub448_outspan.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim inputs (read in tree)

* Sub446 `cor442_proved` out-of-span hypothesis (`Sub446Cor.lean:607-614`):
  `((Fintype.card G:ℝ)/((bohrSet (univ.image γ) ρ).card:ℝ)) * ε ≤
   ‖∑ χ ∈ univ.filter (fun χ => χ ∉ spanChars268 γ),
     (starRingEnd ℂ)(relCoeff264 T χ * relCoeff264 X' χ) * relCoeff264 W χ‖`.
  `outspan448` below proves this form with `ε' = ε/2`.
* Sub446 `discNorm442_eq442` (`Sub446Cor.lean:397-404`):
  `((discNorm442 B W X' T:ℝ):ℂ) = ((B.card:ℂ)/(Fintype.card G:ℂ)) *
   ∑ χ, relCoeff264 W χ * conj(relCoeff264 T χ) * conj(relCoeff264 X' χ)`,
  where `discNorm442 B W X' T = (∑x∈T,∑y∈X', if x+y∈W then
  ((W.card:ℝ)/(B.card:ℝ))⁻¹ else 0)/((T.card:ℝ)*(X'.card:ℝ))`.
  The `χ=0` term contributes `(B.card:ℂ)/(card G:ℂ)` in `D`-scaling,
  i.e. `1` in `(card G/|B|)`-scaling (`in_add_out_eq448` below).
* Sub438 `trim438_spec438` (`Sub438Trim.lean:320-331`), `η=1/(10000d)`:
  bad carrier `T i`, target `j>i`, `(η/k)|X i| ≤ |T i|` and double
  average `≤ 1-1/d`, i.e. `discNorm442 B W X' T ≤ 1-ε` at `ε=1/d` for
  `F_ij(x,y)=1_W(x+y)/γ_W`, `γ_W=|W|/|B|` (`discNorm448_of_trim448`).
* Sub317 `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`) proves,
  at `C0=C0268=4096001`, `LpSampling267` (`Sub311SsP.lean:375-388`):
  for `p≥2`, `0<epsp≤1`, `K≥1`, doubling `|A+Bohr(Γ₀,ρ)|≤K|A|`,
  budget `C0*p*kk²*log(2K)/epsp²+1 ≤ Dexp`, there is `T⊆Bohr(Γ₀,ρ)`,
  `exp(-Dexp)|Bohr|≤|T|`, and for all tuples `a b:Fin kk→G` in `T`,
  `lpAvgPow267 (fun x => convExp (indFun263 A)(indFun263 L)(x+∑(b-a))
   - convExp (indFun263 A)(indFun263 L) x) p ≤ epsp^p*(|A|/|G|)^p*(|L|/|G|)`.
* BohrSets: `bohrSet Γ ρ = {x | ∀γ∈Γ, ‖γ x-1‖≤ρ}` (no Fourier transform
  of the Bohr measure in tree beyond `norm_avg_char_sub_one_le` and the
  spectral-mass bound `sum_norm_mul_norm_fourier_le`, Beker A.5 (19)).

## What is proved here (conditional skeleton, gaps flagged)

`outspan448`: from trim discrepancy `discNorm442 ≤ 1-ε`, the explicit
deviation hypothesis `hDev: ε ≤ |discNorm442 - |B|/|G||`,
`SamplerDefect448 γ ρ W K` (below) at level `s`, and the level
condition `hs448: ((2:ℝ)^s)⁻¹ ≤ (ε/2)*(√(|T||X'|)/|B|)`, conclude
Sub446's out-of-span hypothesis verbatim with `ε'=ε/2`.  Proof:
`in_add_out_eq448` splits `(card G/|B|)(D-|B|/|G|)` as
`inSum448 + outSum448` (χ=0 term removed); `inSum_norm_le448` bounds
`‖inSum448‖ ≤ ((2:ℝ)^s)⁻¹ * (card G/√(|T||X'|))` from the Fourier
conjunct of `SamplerDefect448` and spectral mass; triangle inequality.
`outspan448_of_inBound448`/`outspan448_core` take only the in-span sum
bound `‖inSum448‖ ≤ (card G/|B|)(ε/2)`.  `exists_pow_inv_lt448` gives
the level `s` (Archimedean); with densities `α≤|X'|/|B|`,
`δB≤|T|/|B|` one has `√(|T||X'|)/|B| ≥ √(αδB)`, so
`2^{-s} ≤ (ε/2)√(αδB)` suffices (report §3).

## Gaps (not proved; `SamplerDefect448`/`hDev` are isolated hypotheses)

1. `hDev` does **not** follow from `trim438_spec438`'s
   `discNorm442 ≤ 1-1/d` alone: the trivial term is `|B|/|G|`, not `1`
   (Sub446 §2).  `D=|B|/|G|≤1-ε` is compatible with zero deviation.
   `deviation448_of_disc448` records one sufficient extra condition
   (`1-ε/2 ≤ |B|/|G|`), not available in general.
2. `SamplerDefect448`'s physical conjuncts are the `p=2`, `kk=1`,
   `L={0}` shape of `LpSampling267` (density `exp(-Dexp)|B|≤|B'|`
   at the Sub317 budget; `lpAvgPow267` defect of `ind442 W` translates).
   Verbatim `LpSampling267` gives tuple translates `t=b-a∈T-T` for
   `convExp (indFun263 A)(indFun263 L)`, not `h∈B'` translates of
   `ind442 W`; that specialization is not proved here.
3. `SamplerDefect448`'s Fourier conjunct
   (`‖relCoeff264 W χ‖≤2^{-s}` for all `χ∈spanChars268 γ∖{0}`) is the
   needed consequence, isolated as a hypothesis; deriving it from the
   physical defect would need an averaging lower bound
   `avg_{h∈B'}‖χh-1‖≥c` for `χ∈span∖{0}`, not in tree.  Moreover it is
   false as stated for `χ=γ_i∈span` when `W⊆Bohr(Γ,ρ)`:
   `BohrSets.norm_avg_char_sub_one_le` gives `‖relCoeff264 W γ_i-1‖≤ρ`,
   so `‖relCoeff264 W γ_i‖≥1-ρ`.  The usable corrected form is the
   in-span *sum* bound of `outspan448_core`, not pointwise smallness
   on all of `span∖{0}` (see report).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling

namespace Erdos787Analytic.Sub449OutSpan

set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The correlation term, in-span and out-of-span sums -/

/-- The Sub446 correlation term at `χ`, in the exact order of
`cor442_proved`'s `hOut`: `conj(rel_T χ * rel_{X'} χ) * rel_W χ`. -/
noncomputable def term448 (W X' T : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * relCoeff264 W χ

/-- Out-of-span sum: `∑_{χ∉spanΓ} conj(rel_Tχ·rel_{X'}χ)·rel_Wχ`
(verbatim the sum in Sub446 `cor442_proved` hypothesis `hOut`). -/
noncomputable def outSum448 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
    term448 W X' T χ

/-- In-span non-trivial sum: `∑_{χ∈spanΓ∖{0}}` of the same term. -/
noncomputable def inSum448 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0, term448 W X' T χ

theorem term448_eq448 {W X' T : Finset G} (χ : AddChar G ℂ) :
    term448 W X' T χ =
      relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ) := by
  unfold term448
  rw [map_mul]; ring

theorem outSum448_eq_filter {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) :
    outSum448 γ W X' T =
      ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ := by
  unfold outSum448 term448
  apply Finset.sum_congr _ (fun χ _ => rfl)
  ext χ; simp

/-! ## §2. Trim discrepancy in `discNorm442` form; deviation lemma -/

/-- `trim438_spec438`'s double average `≤1-1/d` for
`F(x,y)=1_W(x+y)/γ_W` is definitionally `discNorm442 B W X' T ≤ 1-ε`
at `ε=1/d` (`γ_W=|W|/|B|`). -/
theorem discNorm448_of_trim448 {B W X' T : Finset G} {ε : ℝ}
    (h : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    discNorm442 B W X' T ≤ 1 - ε := h

/-- One sufficient extra condition for deviation from the trivial
term: if `discNorm442 ≤ 1-ε` and `1-ε/2 ≤ |B|/|G|`, then
`ε/2 ≤ |discNorm442 - |B|/|G||`.  (Not implied by trim alone.) -/
theorem deviation448_of_disc448 {D t ε : ℝ} (hε : 0 < ε)
    (hD : D ≤ 1 - ε) (ht : 1 - ε / 2 ≤ t) : ε / 2 ≤ |D - t| := by
  rw [abs_of_nonpos (by linarith : D - t ≤ 0)]
  linarith

/-! ## §3. `SamplerDefect448`: Sub317-shaped sampling defect at level `s` -/

/-- **Sampler defect at level `s` (`SamplerDefect448`).**  For every
`s:ℕ` there is `B'⊆Bohr(Γ,ρ)`, nonempty, of density
`exp(-Dexp_s)|B|≤|B'|` at the Sub317 budget
`Dexp_s = C0268*2*log(2K)/(((2:ℝ)^s)⁻¹)^2+1` (`p=2`, `kk=1`,
`epsp=((2:ℝ)^s)⁻¹` in `LpSampling267`), with `l2` translate defect
for `ind442 W` by every `h∈B'` in the `L={0}` form
`≤ epsp²·(|W|/|G|)²·(1/|G|)`, and the Fourier consequence isolated
here: `‖relCoeff264 W χ‖≤((2:ℝ)^s)⁻¹` for `χ∈spanΓ∖{0}`.
See the file header for what is/is not verbatim Sub317 and gap 3. -/
noncomputable def SamplerDefect448 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (ρ : ℝ) (W : Finset G) (K : ℝ) : Prop :=
  ∀ s : ℕ, ∃ B' : Finset G,
    B' ⊆ bohrSet (Finset.univ.image γ) ρ ∧ B'.Nonempty ∧
    Real.exp (-(C0268 * 2 * Real.log (2 * K) / (((2 : ℝ)^s)⁻¹)^2 + 1)) *
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤ (B'.card : ℝ) ∧
    (∀ h ∈ B', lpAvgPow267 (fun x => ind442 W (x + h) - ind442 W x) 2 ≤
      (((2 : ℝ)^s)⁻¹)^2 * ((W.card : ℝ) / (Fintype.card G : ℝ))^2 *
        ((Fintype.card G : ℝ)⁻¹)) ∧
    (∀ χ ∈ spanChars268 γ, χ ≠ 0 → ‖relCoeff264 W χ‖ ≤ ((2 : ℝ)^s)⁻¹)

/-! ## §4. Exact split of the deviation: trivial + in-span + out-of-span -/

/-- **Deviation split (verbatim `discNorm442_eq442`):**
`(card G/|B|)·(D - |B|/card G) = inSum448 + outSum448` in `ℂ`,
where `D = discNorm442 B W X' T`.  The `χ=0` term is `1` in this
scaling.  Holds for any nonempty `B` (only nonemptiness is used). -/
theorem in_add_out_eq448 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} (hB : B.Nonempty) (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) :
    inSum448 γ W X' T + outSum448 γ W X' T =
      (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
        (((discNorm442 B W X' T : ℝ) : ℂ) -
          (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
  classical
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have h0span : (0 : AddChar G ℂ) ∈ spanChars268 γ := by
    rw [mem_spanChars268]
    intro y _hy
    simp
  have hf0 : term448 W X' T 0 = 1 := by
    unfold term448
    simp [relCoeff264_zero hW, relCoeff264_zero hT, relCoeff264_zero hX']
  have hpart : (∑ χ ∈ spanChars268 γ, term448 W X' T χ) +
        outSum448 γ W X' T =
      ∑ χ, term448 W X' T χ := by
    unfold outSum448
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ) (term448 W X' T)]
    congr 1 <;> apply Finset.sum_congr _ (fun χ _ => rfl) <;> ext χ <;> simp
  have h2 : (1 : ℂ) + inSum448 γ W X' T =
      ∑ χ ∈ spanChars268 γ, term448 W X' T χ := by
    unfold inSum448
    simpa [hf0] using
      Finset.add_sum_erase (spanChars268 γ) (term448 W X' T) h0span
  have key : inSum448 γ W X' T + outSum448 γ W X' T =
      (∑ χ, term448 W X' T χ) - 1 := by
    linear_combination hpart + h2
  calc inSum448 γ W X' T + outSum448 γ W X' T
      = (∑ χ, term448 W X' T χ) - 1 := key
    _ = (∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ)) - 1 := by
        congr 1
        exact Finset.sum_congr rfl fun χ _ => term448_eq448 χ
    _ = (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
          (((discNorm442 B W X' T : ℝ) : ℂ) -
            (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
        rw [discNorm442_eq442 hB hW hX' hT]
        field_simp [hBc, hNc]

/-! ## §5. In-span bound from the Fourier conjunct + spectral mass -/

/-- **In-span bound:** if `‖relCoeff264 W χ‖≤η` for all
`χ∈spanΓ∖{0}`, then
`‖inSum448‖ ≤ η·(card G/√(|T||X'|))`.
Proof: triangle inequality, pointwise bound, spectral mass
`BohrSets.sum_norm_mul_norm_fourier_le` (Beker A.5 (19)) over the
full dual group. -/
theorem inSum_norm_le448 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    (hFourier : ∀ χ ∈ spanChars268 γ, χ ≠ 0 →
      ‖relCoeff264 W χ‖ ≤ η) :
    ‖inSum448 γ W X' T‖ ≤
      η * ((Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  have hterm : ∀ χ ∈ (spanChars268 γ).erase 0,
      ‖term448 W X' T χ‖ ≤ η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
    intro χ hχ
    have hχ0 : χ ≠ 0 := (Finset.mem_erase.mp hχ).1
    have hχspan : χ ∈ spanChars268 γ := (Finset.mem_erase.mp hχ).2
    have hle := hFourier χ hχspan hχ0
    unfold term448
    rw [norm_mul, Complex.norm_conj, norm_mul]
    calc ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ * ‖relCoeff264 W χ‖
        = (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) * ‖relCoeff264 W χ‖ := by
          ring
      _ ≤ (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) * η :=
          mul_le_mul_of_nonneg_left hle
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by ring
  have hmass : (∑ χ ∈ (spanChars268 γ).erase 0,
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset 0 _).trans (Finset.subset_univ _))
      (fun χ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (sum_norm_mul_norm_fourier_le hT hX')
  calc ‖inSum448 γ W X' T‖
      = ‖∑ χ ∈ (spanChars268 γ).erase 0, term448 W X' T χ‖ := rfl
    _ ≤ ∑ χ ∈ (spanChars268 γ).erase 0, ‖term448 W X' T χ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
          η * (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) :=
        Finset.sum_le_sum hterm
    _ = η * (∑ χ ∈ (spanChars268 γ).erase 0,
          ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
        rw [Finset.mul_sum]
    _ ≤ η * ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hmass hη

/-! ## §6. Core extraction: deviation + in-span bound ⇒ out-of-span -/

/-- **Core:** deviation `ε ≤ |D-|B|/|G||` plus in-span bound
`‖inSum448‖ ≤ (card G/|B|)(ε/2)` gives out-of-span bound
`(card G/|B|)(ε/2) ≤ ‖outSum448‖` (i.e. Sub446 `hOut` at `ε'=ε/2`). -/
theorem outspan448_core {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W X' T : Finset G} (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hin : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2)) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖outSum448 γ W X' T‖ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hnorm_total : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε ≤
      ‖inSum448 γ W X' T + outSum448 γ W X' T‖ := by
    have heq : ‖inSum448 γ W X' T + outSum448 γ W X' T‖ =
        ((Fintype.card G : ℝ) / (B.card : ℝ)) *
          |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| := by
      rw [in_add_out_eq448 hBne hW hX' hT, norm_mul]
      have hpre : ‖((Fintype.card G : ℂ)) / ((B.card : ℂ))‖ =
          (Fintype.card G : ℝ) / (B.card : ℝ) := by simp
      have hsub : (((discNorm442 B W X' T : ℝ) : ℂ) -
            (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) =
          (((discNorm442 B W X' T -
            (B.card : ℝ) / (Fintype.card G : ℝ) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hpre, hsub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hDev
      (div_nonneg hNpos.le hBpos.le)
  have htri : ‖inSum448 γ W X' T + outSum448 γ W X' T‖ ≤
      ‖inSum448 γ W X' T‖ + ‖outSum448 γ W X' T‖ := norm_add_le _ _
  linarith

/-- **Core variant:** the in-span *sum* bound is the only sampling
input needed; no pointwise Fourier bound is used here. -/
theorem outspan448_of_inBound448 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {W X' T : Finset G} (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hin : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2)) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
  have hcore := outspan448_core hρ hW hX' hT hε hDev hin
  rwa [outSum448_eq_filter] at hcore

/-! ## §7. Level choice and main theorem `outspan448` -/

/-- Archimedean level choice: some `s` has `((2:ℝ)^s)⁻¹ < t`. -/
theorem exists_pow_inv_lt448 {t : ℝ} (ht : 0 < t) :
    ∃ s : ℕ, ((2 : ℝ)^s)⁻¹ < t := by
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one ht (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨s, ?_⟩
  have heq : ((2 : ℝ)^s)⁻¹ = (1 / 2) ^ s := by
    rw [div_pow, one_pow, one_div]
  rwa [heq]

/-- **`outspan448`:** trim carrier data at `B=Bohr(Γ,ρ)`, `Γ=univ.image γ`,
endpoint densities `α` for `W,X'`, carrier density `δB` for `T`
(as in `cor442_proved`), trim discrepancy `discNorm442 ≤ 1-ε`,
deviation `hDev`, and `SamplerDefect448 γ ρ W K` at a level `s` with
`2^{-s} ≤ (ε/2)·√(|T||X'|)/|B|`, imply Sub446 `cor442_proved`'s
out-of-span hypothesis verbatim at `ε'=ε/2`:
`((card G)/|B|)*(ε/2) ≤ ‖∑_{χ∉spanΓ} conj(rel_Tχ·rel_{X'}χ)·rel_Wχ‖`.
Regularity/densities/`hDisc` are carried for compatibility with
`cor442_proved` consumption (the extraction uses `hDev`, `hSamp`,
`hs448`; see header gaps 1–3). -/
theorem outspan448 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    {K : ℝ}
    (hDisc : discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T ≤ 1 - ε)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hSamp : SamplerDefect448 γ ρ W K)
    {s : ℕ}
    (hs448 : ((2 : ℝ)^s)⁻¹ ≤ (ε / 2) *
      (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))) :
    ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  obtain ⟨B', _hB'sub, _hB'ne, _hB'dens, _hdefect, hFourier⟩ := hSamp s
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hTpos hX'pos)
  have hin : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε / 2) := by
    refine le_trans (inSum_norm_le448 hW hX' hT
      (inv_nonneg.mpr (pow_nonneg (by norm_num) s)) hFourier) ?_
    have hmul := mul_le_mul_of_nonneg_right hs448
      (show (0 : ℝ) ≤ (Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) from
        div_nonneg hNpos.le hsqrtpos.le)
    refine le_trans hmul (le_of_eq ?_)
    calc (ε / 2) * (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) / (B.card : ℝ)) *
          ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))
        = ((ε / 2) * ((Fintype.card G : ℝ) / (B.card : ℝ))) *
            (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by ring
      _ = ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε / 2) := by
          rw [div_self hsqrtpos.ne']; ring
  have hcore := outspan448_core hρ0.le hW hX' hT hε.le hDev hin
  rwa [outSum448_eq_filter] at hcore

/-- **Existence of the level:** modulo `SamplerDefect448` and `hDev`,
some `s` (with `2^{-s} < (ε/2)·√(|T||X'|)/|B|`; under the densities
`α,δB` it suffices that `2^{-s} < (ε/2)·√(α·δB)`) yields the
out-of-span bound at `ε'=ε/2`. -/
theorem outspan448_exists {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    {K : ℝ}
    (hDisc : discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T ≤ 1 - ε)
    (hDev : ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hSamp : SamplerDefect448 γ ρ W K) :
    ∃ s : ℕ, ((Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have ht : (0 : ℝ) < (ε / 2) *
      (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) / (B.card : ℝ)) :=
    mul_pos (half_pos hε)
      (div_pos (Real.sqrt_pos.mpr (mul_pos hTpos hX'pos)) hBpos)
  obtain ⟨s, hs⟩ := exists_pow_inv_lt448 ht
  exact ⟨s, outspan448 hρ0 hρ2 hreg hdpos hW hX' hT hWsub hX'sub hTsub
    hα hε hδB hWdens hX'dens hδdens hDisc hDev hSamp hs.le⟩

end Erdos787Analytic.Sub449OutSpan

#print axioms Erdos787Analytic.Sub449OutSpan.in_add_out_eq448
#print axioms Erdos787Analytic.Sub449OutSpan.inSum_norm_le448
#print axioms Erdos787Analytic.Sub449OutSpan.outspan448_core
#print axioms Erdos787Analytic.Sub449OutSpan.outspan448
#print axioms Erdos787Analytic.Sub449OutSpan.outspan448_exists
