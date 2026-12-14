import Erdos787Analytic.Sub475TauE
import Erdos787Analytic.Sub471Sampler
import Erdos787Analytic.Sub473Coset
import Erdos787Analytic.Sub438Trim

/-!
# Sub476 — does produced-data equidistribution rescue an `α`-independent Row gain?

Scratch only: `C:\Temp\opencode\sub476_equip.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub477Equip`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub476_equip.lean` (retry once).

Ingredients audited in tree (see `.md` for verbatim quotes):
Sub317 `lpSampling267_proved268` + `LpSampling267` (Sub311SsP:375-388);
`SamplerAssembly.exists_good_shift_set` (SamplerAssembly:82-93);
Sub443 `A5Pair442`/`Pair442` (isolated, not proved);
Sub438 `relativeChang438` / `chang438` (dissociated only);
Sub471 `ProdBound471`/`InSumBound471`/`exists_level471_le` (s≤12000H);
Sub475 `dichotomy471`/`bohr_saturated471`; Sub473 corrected coset form.

## What is proved here

* `Equip476` (named hypothesis): outside `spanΓ ∪ Spec`,
  `‖rel_{X'}χ‖≤θ` and `‖rel_Tχ‖≤θ`, and `|Spec|≤S`.
* `sum_out_mul_le_equip476`: the honest CS mass bound
  `Σ_{χ∉spanΓ}‖rel_Tχ‖‖rel_{X'}χ‖ ≤ S + θ·|G|/√|X'|` (and the `T` version).
  The `θ·|G|/√|X'|` term is `θ` times the `L¹` bound
  `Σχ‖rel_{X'}χ‖≤√(|G|·Σχ‖rel_{X'}χ‖²)=|G|/√|X'|` (Parseval).
* `exists_large_of_mass476` + `equip_gain_X476/T476`: conditional
  τE extraction.  With unscaled deviation `εu`, in-sum bound
  `‖inSum448‖≤(|G|/|B|)(εu/2)`, and Equip mass `D`,
  `min(1/16, ((|G|/|B|)(εu/2))²/D²) ≤ τE²`, `τE≤‖rel_Wχ‖`, `χ∉spanΓ` active.
* `equip_alpha_independent476`: if moreover
  `D = S+θ|G|/√|X'| ≤ |G|/|B| = 1/α_B`, then
  `min(1/16, εu²/4) ≤ τE²` — genuinely `α`-independent.
  `theta_mul_le_half476`: the `θ`-half of that condition is exactly
  `θ ≤ √|X'|/(2|B|)` (square: `θ²≤|X'|/(4|B|²)=α_{X'}^B/(4|B|)`).
* `coset_gain476`: Sub473 corrected wrapper — centred gain still
  carries the factor `α_B·τdiff²` (Equip gives no centred in-span data).
* Countermodel (§counter): for **any** `G` with `|G|≥8`
  (e.g. `ZMod 8`), `γ≡0`, `X'=T={0}`, `W=G∖{0}`, `Spec=G∖{0}` in the
  dual, `θ=0`: Equip476 **holds**, deviation `εu=1`, in-sum `=0`, yet
  every out-of-span `χ` has `‖rel_Wχ‖≤1/7`, so no α-independent
  `min(1/16,εu²/4)≤τE²` exists.  Also any Equip `Spec` with `θ<1`
  for this datum needs `S≥7`, while Chang at `δ=1` bounds every
  *dissociated* σ on `ZMod 8` by `<7`: Chang does not bound `|Spec|`.

Verdict (report): the conditional algebra works *iff*
`S+θ|G|/√|X'| ≲ |G|/|B|`; in-tree samplers do not supply Equip476
at all, and Chang supplies only a dissociated subset.  With
`θ=2^{-s}`, `s=12000H`, the θ-condition needs `|B|≲α_{X'}2^{24000H}/4`,
and the Chang dissociated bound at that θ is `≫1/α_B`.  No rescue
in tree; `α_B` (equivalently `1/|B|` in the θ-condition, `S·α_B` in
the Spec condition) is unavoidable without new input.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub473Coset

namespace Erdos787Analytic.Sub477Equip

set_option maxHeartbeats 1200000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Audit checks (exact in-tree names used below / in report) -/

#check @Erdos787Analytic.exists_good_shift_set
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.Sub443Sampler.A5Pair442
#check @Erdos787Analytic.Sub443Sampler.Pair442
#check @Erdos787Analytic.Sub438Trim.relativeChang438
#check @Erdos787Analytic.Sub438Trim.chang438
#check @Erdos787Analytic.Sub471Sampler.ProdBound471
#check @Erdos787Analytic.Sub471Sampler.InSumBound471
#check @Erdos787Analytic.Sub471Sampler.exists_level471_le
#check @Erdos787Analytic.Sub475TauE.dichotomy471
#check @Erdos787Analytic.Sub475TauE.bohr_saturated471
#check @Erdos787Analytic.Sub473Coset.exists_cosetDens_ge_of_single471

/-! ## §1. The equidistribution hypothesis and the CS mass bound -/

/-- **Equip476 (named hypothesis).**  Produced-data equidistribution:
outside the exempt set `spanΓ ∪ Spec`, both produced scale sets
`X'` and carrier `T` have all relative Fourier coefficients
`≤ θ`; the exempt spectrum has `(Spec.card : ℝ) ≤ S`.  No in-span
information is asserted (on `spanΓ`, e.g. at generators `γ i`,
`‖rel_W (γ i)‖ ≥ 1-ρ` for `W ⊆ Bohr` in tree). -/
def Equip476 {r : ℕ} (γ : Fin r → AddChar G ℂ) (X' T : Finset G)
    (Spec : Finset (AddChar G ℂ)) (θ S : ℝ) : Prop :=
  (∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ → χ ∉ Spec →
    ‖relCoeff264 X' χ‖ ≤ θ ∧ ‖relCoeff264 T χ‖ ≤ θ) ∧
  (Spec.card : ℝ) ≤ S

/-- `L¹` bound for a relative coefficient sequence, by Cauchy–Schwarz
and Parseval (`sum_relCoeff_sq442`: `Σχ‖rel_Aχ‖²=|G|/|A|`):
`Σχ‖rel_Aχ‖ ≤ √(|G|·(|G|/|A|)) = |G|/√|A|`. -/
theorem sum_norm_rel_le476 {A : Finset G} (hA : A.Nonempty) :
    (∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : AddChar G ℂ => (1 : ℝ)) (fun χ => ‖relCoeff264 A χ‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, AddChar.card_eq,
    nsmul_eq_mul, mul_one, sum_relCoeff_sq442 hA] at hCS
  have hSnn : (0 : ℝ) ≤ ∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ :=
    Finset.sum_nonneg fun χ _ => norm_nonneg _
  calc (∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖)
      = Real.sqrt ((∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖) ^ 2) :=
        (Real.sqrt_sq hSnn).symm
    _ ≤ Real.sqrt ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) / (A.card : ℝ))) :=
        Real.sqrt_le_sqrt hCS
    _ = (Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ) := by
        have heq : (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) / (A.card : ℝ)) =
            (Fintype.card G : ℝ) ^ 2 / (A.card : ℝ) := by
          ring
        rw [heq, Real.sqrt_div (sq_nonneg (Fintype.card G : ℝ)), Real.sqrt_sq hNpos.le]

/-- **Auxiliary mass bound (one orientation).**  If `B` equidistributes
at level `θ` outside `spanΓ∪Spec`, then
`Σ_{χ∉spanΓ}‖rel_Aχ‖‖rel_Bχ‖ ≤ S + θ·(|G|/√|A|)`.
Proof: split by `Spec`; on `Spec` use `‖rel‖≤1` termwise
(`≤|Spec|≤S`); off `Spec` use `‖rel_B‖≤θ`, then `L¹` bound for `A`. -/
theorem sum_out_mul_le_aux476 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {Spec : Finset (AddChar G ℂ)} {θ S : ℝ} (hθ : 0 ≤ θ)
    (hScard : (Spec.card : ℝ) ≤ S)
    (hsmall : ∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ → χ ∉ Spec →
      ‖relCoeff264 B χ‖ ≤ θ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ * ‖relCoeff264 B χ‖) ≤
      S + θ * ((Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ)) := by
  classical
  set Out : Finset (AddChar G ℂ) :=
    Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ) with hOutdef
  set f : AddChar G ℂ → ℝ := fun χ => ‖relCoeff264 A χ‖ * ‖relCoeff264 B χ‖ with hfdef
  have hsplit := Finset.sum_filter_add_sum_filter_not Out (fun χ => χ ∈ Spec) f
  have hpart1 : (∑ χ ∈ Out.filter (fun χ => χ ∈ Spec), f χ) ≤ S := by
    calc (∑ χ ∈ Out.filter (fun χ => χ ∈ Spec), f χ)
        ≤ ∑ _χ ∈ Out.filter (fun χ => χ ∈ Spec), (1 : ℝ) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hA1 := norm_relCoeff_le442 hA χ
          have hB1 := norm_relCoeff_le442 hB χ
          calc ‖relCoeff264 A χ‖ * ‖relCoeff264 B χ‖
              ≤ 1 * 1 := mul_le_mul hA1 hB1 (norm_nonneg _) (by norm_num)
            _ = 1 := mul_one _
      _ = ((Out.filter (fun χ => χ ∈ Spec)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Spec.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun χ hχ =>
            (Finset.mem_filter.mp hχ).2)
      _ ≤ S := hScard
  have hpart2 : (∑ χ ∈ Out.filter (fun χ => χ ∉ Spec), f χ) ≤
      θ * ((Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ)) := by
    calc (∑ χ ∈ Out.filter (fun χ => χ ∉ Spec), f χ)
        ≤ ∑ χ ∈ Out.filter (fun χ => χ ∉ Spec), θ * ‖relCoeff264 A χ‖ := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχmem := Finset.mem_filter.mp hχ
          have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχmem.1).2
          have hχspec : χ ∉ Spec := hχmem.2
          calc ‖relCoeff264 A χ‖ * ‖relCoeff264 B χ‖
              ≤ ‖relCoeff264 A χ‖ * θ :=
                mul_le_mul_of_nonneg_left (hsmall χ hχout hχspec) (norm_nonneg _)
            _ = θ * ‖relCoeff264 A χ‖ := by ring
      _ = θ * (∑ χ ∈ Out.filter (fun χ => χ ∉ Spec), ‖relCoeff264 A χ‖) := by
          rw [Finset.mul_sum]
      _ ≤ θ * (∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hθ
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun χ _ _ => norm_nonneg _)
      _ ≤ θ * ((Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_norm_rel_le476 hA) hθ
  have hgoal : (∑ χ ∈ Out, f χ) ≤
      S + θ * ((Fintype.card G : ℝ) / Real.sqrt (A.card : ℝ)) := by
    rw [← hsplit]
    linarith [hpart1, hpart2]
  exact hgoal

/-- **Equip mass bound (both orientations).**  Under `Equip476`,
`Σ_{χ∉spanΓ}‖rel_Tχ‖‖rel_{X'}χ‖ ≤ S + θ·|G|/√|X'|` and
`≤ S + θ·|G|/√|T|`.  Compare the trivial spectral mass
`|G|/√(|T||X'|)` (`sum_norm_mul_norm_fourier_le`): the `X'`-term
improves it by the factor `θ√|T|`, the `T`-term by `θ√|X'|`, at the
price `+S`. -/
theorem sum_out_mul_le_equip476 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {Spec : Finset (AddChar G ℂ)} {θ S : ℝ} (hθ : 0 ≤ θ)
    (hEquip : Equip476 γ X' T Spec θ S) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
        S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ)) ∧
      (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
        S + θ * ((Fintype.card G : ℝ) / Real.sqrt (T.card : ℝ)) := by
  classical
  obtain ⟨hsmall, hScard⟩ := hEquip
  have hcomm : (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) =
      (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 X' χ‖ * ‖relCoeff264 T χ‖) :=
    Finset.sum_congr rfl fun χ _ => mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hcomm]
    exact sum_out_mul_le_aux476 hX' hT hθ hScard
      (fun χ h1 h2 => (hsmall χ h1 h2).2)
  · exact sum_out_mul_le_aux476 hT hX' hθ hScard
      (fun χ h1 h2 => (hsmall χ h1 h2).1)

/-! ## §2. Conditional τE extraction from a mass bound, and Equip corollaries -/

/-- **Extraction from an out-of-span mass bound (abstract `M`).**
Unscaled deviation `εu≤|D-|B|/|G||` plus the in-sum bound
`‖inSum448‖≤(|G|/|B|)(εu/2)` (Sub449 `outspan448_core` consumption,
the corrected Sub471 `InSumBound471` input at the chosen level)
gives `(|G|/|B|)(εu/2)≤‖outSum448‖`; maximising `‖rel_W‖` over the
out-of-span set (`scalar_exists_of_mass442`) with mass
`Σ_out‖rel_T‖‖rel_{X'}‖≤M` yields active out-of-span `χ` and
`τE=min(‖rel_Wχ‖,1/4)` with
`min(1/16, ((|G|/|B|)(εu/2))²/M²) ≤ τE²` (and `0<M`). -/
theorem exists_large_of_mass476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {εu M : ℝ} (hε : 0 < εu)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εu ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2))
    (hMass : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤ M) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧ 0 < M ∧
      min (1 / 16 : ℝ)
        ((((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2)) ^ 2 / M ^ 2) ≤
        τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  set L : ℝ := ((Fintype.card G : ℝ) / (B.card : ℝ)) * (εu / 2) with hLdef
  have hLpos : 0 < L := mul_pos (div_pos hNpos hBpos) (half_pos hε)
  have hOutNorm : L ≤ ‖outSum448 γ W X' T‖ :=
    outspan448_core hρ0.le hW hX' hT hε.le hDev hIn
  rw [outSum448_eq_filter] at hOutNorm
  obtain ⟨χ, hχmem, hbound⟩ :=
    scalar_exists_of_mass442 hsout hLpos.le hOutNorm hMass
  have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχmem).2
  have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact hχout ((mem_spanChars268).mpr hcon)
  have hL2pos : (0 : ℝ) < L ^ 2 := pow_pos hLpos 2
  have hrpos : 0 < ‖relCoeff264 W χ‖ := by
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hbound
    simp at hbound
    linarith [hbound, hL2pos]
  have hMnn : 0 ≤ M :=
    le_trans (Finset.sum_nonneg fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hMass
  have hMpos : 0 < M := by
    by_contra hc
    push_neg at hc
    have hz : M = 0 := le_antisymm hc hMnn
    rw [hz] at hbound
    simp at hbound
    linarith [hbound, hL2pos]
  refine ⟨χ, min ‖relCoeff264 W χ‖ (1 / 4), hχout, hact,
    lt_min hrpos (by norm_num), min_le_right _ _, min_le_left _ _, hMpos, ?_⟩
  have hdiv : L ^ 2 / M ^ 2 ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    rw [div_le_iff₀ (pow_pos hMpos 2)]
    calc L ^ 2 ≤ M ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hbound
      _ = ‖relCoeff264 W χ‖ ^ 2 * M ^ 2 := by ring
  have hτsq : (min ‖relCoeff264 W χ‖ (1 / 4 : ℝ)) ^ 2 =
      min (‖relCoeff264 W χ‖ ^ 2) (1 / 16 : ℝ) := by
    rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with h | h
    · have hsq : ‖relCoeff264 W χ‖ ^ 2 ≤ (1 / 16 : ℝ) := by
        have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
        norm_num at hh ⊢
        exact hh
      rw [min_eq_left h, min_eq_left hsq]
    · have hsq : (1 / 16 : ℝ) ≤ ‖relCoeff264 W χ‖ ^ 2 := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) h 2
        norm_num at hh ⊢
        exact hh
      rw [min_eq_right h, min_eq_right hsq]
      norm_num
  rw [hτsq]
  exact le_trans (min_le_min le_rfl hdiv) (le_of_eq (min_comm _ _))

/-- **Equip gain, `X'` orientation.**  Under `Equip476` the mass is
`D_X = S + θ·|G|/√|X'|`, so
`min(1/16, ((|G|/|B|)(εu/2))²/D_X²) ≤ τE²`.  In `B`-relative densities
(`α_B=|B|/|G|`, `α_{X'}=|X'|/|B|`): numerator `=(εu/(2α_B))²`,
`D_X = S + θ√|G|/√(α_Bα_{X'})`. -/
theorem equip_gain_X476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {εu θ S : ℝ} (hε : 0 < εu) (hθ : 0 ≤ θ)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εu ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2))
    {Spec : Finset (AddChar G ℂ)}
    (hEquip : Equip476 γ X' T Spec θ S) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      0 < S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ)) ∧
      min (1 / 16 : ℝ)
        ((((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2)) ^ 2 /
          (S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ))) ^ 2) ≤
        τE ^ 2 :=
  exists_large_of_mass476 hρ0 hW hX' hT hε hsout hDev hIn
    (sum_out_mul_le_equip476 hX' hT hθ hEquip).1

/-- **Equip gain, `T` orientation** (mass `D_T=S+θ·|G|/√|T|`). -/
theorem equip_gain_T476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {εu θ S : ℝ} (hε : 0 < εu) (hθ : 0 ≤ θ)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εu ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2))
    {Spec : Finset (AddChar G ℂ)}
    (hEquip : Equip476 γ X' T Spec θ S) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      0 < S + θ * ((Fintype.card G : ℝ) / Real.sqrt (T.card : ℝ)) ∧
      min (1 / 16 : ℝ)
        ((((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2)) ^ 2 /
          (S + θ * ((Fintype.card G : ℝ) / Real.sqrt (T.card : ℝ))) ^ 2) ≤
        τE ^ 2 :=
  exists_large_of_mass476 hρ0 hW hX' hT hε hsout hDev hIn
    (sum_out_mul_le_equip476 hX' hT hθ hEquip).2

/-- **(a) α-independent gain under the exact Equip size condition.**
If `D_X = S+θ·|G|/√|X'| ≤ |G|/|B| (=1/α_B)`, then
`min(1/16, εu²/4) ≤ τE²`: no `α_B, α_{X'}, δ_B` on the right.
Splitting the budget in halves `S≤|G|/(2|B|)`,
`θ·|G|/√|X'|≤|G|/(2|B|)` suffices; the second is
`θ≤√|X'|/(2|B|)` (`theta_mul_le_half476` below). -/
theorem equip_alpha_independent476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {εu θ S : ℝ} (hε : 0 < εu) (hθ : 0 ≤ θ)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εu ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2))
    {Spec : Finset (AddChar G ℂ)}
    (hEquip : Equip476 γ X' T Spec θ S)
    (hD : S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ)) ≤
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16 : ℝ) (εu ^ 2 / 4) ≤ τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hDpos, hgain⟩ :=
    equip_gain_X476 hρ0 hW hX' hT hε hθ hsout hDev hIn hEquip
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have hε4 : εu ^ 2 / 4 ≤
      ((((Fintype.card G : ℝ) / (B.card : ℝ)) * (εu / 2)) ^ 2 /
        (S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ))) ^ 2) := by
    rw [le_div_iff₀ (pow_pos hDpos 2)]
    have hDsq : (S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ))) ^ 2 ≤
        ((Fintype.card G : ℝ) / (B.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hDpos.le hD 2
    calc (εu ^ 2 / 4) *
          (S + θ * ((Fintype.card G : ℝ) / Real.sqrt (X'.card : ℝ))) ^ 2
        ≤ (εu ^ 2 / 4) * ((Fintype.card G : ℝ) / (B.card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hDsq (by positivity)
      _ = (((Fintype.card G : ℝ) / (B.card : ℝ)) * (εu / 2)) ^ 2 := by ring
  exact le_trans (min_le_min le_rfl hε4) hgain

/-- **Exact θ-requirement (scalar).**  For positive `N,B,Xc`:
`θ·(N/√Xc) ≤ (1/2)(N/B)` iff `θ ≤ √Xc/(2B)`.
Squared: `θ² ≤ Xc/(4B²)`; with `Xc=|X'|`, `B=|B|` this is
`θ² ≤ α_{X'}^B/(4|B|)`.  The `1/|B|` is the unavoidable α_B-trace:
`√|X'|/(2|B|) = (1/2)√(α_{X'}^B/|B|)=√α_{X'}^B/(2√(α_B|G|))`. -/
theorem theta_mul_le_half476 {θ N B Xc : ℝ} (hN : 0 < N) (hB : 0 < B) (hX : 0 < Xc) :
    θ * (N / Real.sqrt Xc) ≤ (1 / 2) * (N / B) ↔ θ ≤ Real.sqrt Xc / (2 * B) := by
  have hsqrt : (0 : ℝ) < Real.sqrt Xc := Real.sqrt_pos.mpr hX
  have heq1 : θ * (N / Real.sqrt Xc) = N * (θ / Real.sqrt Xc) := by ring
  have heq2 : (1 / 2 : ℝ) * (N / B) = N * (1 / (2 * B)) := by
    field_simp
  rw [heq1, heq2, mul_le_mul_iff_right₀ hN, div_le_iff₀ hsqrt]
  have heq3 : (1 / (2 * B)) * Real.sqrt Xc = Real.sqrt Xc / (2 * B) := by ring
  rw [heq3]

/-- **(b) Coset branch (Sub473 corrected form, wrapper).**  A centred
in-span coefficient `τdiff ≤ ‖rel_Wχ-rel_Bχ‖` (`χ∈spanΓ∖{0}`) gives
coset density gain factor `1+α_B·τdiff²` — the `α_B` factor is in
Sub473's `ParsevalCentred471` identity itself.  `Equip476` (out-of-span
only) supplies no centred in-span coefficient, so this branch is not
rescued by equip either (see report). -/
theorem coset_gain476 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hParseval : ParsevalCentred471 γ (ρ := ρ) W)
    {χ : AddChar G ℂ} (hχ : χ ∈ (spanChars268 γ).erase 0)
    {τdiff : ℝ} (hτnn : 0 ≤ τdiff)
    (hτ : τdiff ≤ ‖relCoeff264 W χ -
      relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ‖) :
    ∃ c ∈ bohrSet (Finset.univ.image γ) ρ,
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (Fintype.card G : ℝ)) * τdiff ^ 2) ≤
        cosetDens471 γ W c :=
  exists_cosetDens_ge_of_single471 γ hρ hW hWsub hParseval hχ hτnn hτ

/-! ## §3. Countermodel: perfect equip (`θ=0`) but tiny gain (Spec absorbs all)

`γ≡0` on `Fin 1`, so `spanΓ={0}`, `B=G`, `α_B=1`.  `X'=T={0}`,
`W=G∖{0}`, `Spec=(univ:{AddChar}).erase 0`, `θ=0`, `S=|G|-1`.
Deviation `εu=1` (disc `D=0` vs `α_B=1`), in-sum `=0`, Equip holds
vacuously outside `Spec`, yet `‖rel_Wχ‖=1/(|G|-1)` for every
out-of-span `χ≠0`.  For `|G|≥8` this is `<1/4`, refuting any
α-independent `min(1/16,εu²/4)≤τE²`.  The `S`-condition
`S≤|G|/|B|=1` fails maximally (`S=|G|-1`): sharpness of §2. -/

/-- The zero family `γ : Fin 1 → AddChar G ℂ`. -/
def gamma476 : Fin 1 → AddChar G ℂ := fun _ => 0

/-- The countermodel endpoint `W = G ∖ {0}`. -/
def W476 : Finset G := Finset.univ.erase 0

theorem image_gamma476 : Finset.univ.image (gamma476 (G := G)) = {0} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem eq_zero_of_mem_span476 {χ : AddChar G ℂ}
    (hχ : χ ∈ spanChars268 (gamma476 (G := G))) : χ = 0 := by
  rw [mem_spanChars268] at hχ
  ext y
  have hy : y ∈ coordKer (gamma476 (G := G)) := by
    rw [mem_coordKer]
    intro i
    simp [gamma476]
  have h1 := hχ y hy
  simpa using h1

theorem span_gamma476_erase476 :
    (spanChars268 (gamma476 (G := G))).erase 0 = ∅ := by
  ext χ
  constructor
  · intro hχ
    have hχmem := Finset.mem_erase.mp hχ
    exact absurd (eq_zero_of_mem_span476 hχmem.2) hχmem.1
  · intro hχ
    simp at hχ

theorem bohr_gamma476_one :
    bohrSet (Finset.univ.image (gamma476 (G := G))) 1 = Finset.univ := by
  rw [image_gamma476]
  ext x
  simp [mem_bohrSet]

theorem card_W476 : (W476 (G := G)).card = Fintype.card G - 1 := by
  unfold W476
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

theorem W476_nonempty476 (hcard : 8 ≤ Fintype.card G) : (W476 (G := G)).Nonempty := by
  rw [← Finset.card_pos, card_W476]
  omega

/-- Singleton relative coefficient is `1` (Sub473 form). -/
theorem rel_singleton476 (χ : AddChar G ℂ) :
    relCoeff264 ({0} : Finset G) χ = 1 :=
  relCoeff_singleton471 χ

/-- Countermodel coefficients: for `χ≠0`, `‖rel_Wχ‖ = 1/(|G|-1) ≤ 1/7`. -/
theorem norm_rel_W476_le {χ : AddChar G ℂ} (hχ : χ ≠ 0)
    (hcard : 8 ≤ Fintype.card G) :
    ‖relCoeff264 (W476 (G := G)) χ‖ ≤ 1 / 7 := by
  have hWne := W476_nonempty476 hcard
  have hsum0 : (∑ x : G, χ x) = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  have hsumc : (∑ x : G, (starRingEnd ℂ) (χ x)) = 0 := by
    have h := congrArg (starRingEnd ℂ) hsum0
    simpa [map_sum] using h
  have hsumW : (∑ x ∈ W476 (G := G), (starRingEnd ℂ) (χ x)) = -1 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun x : G => (starRingEnd ℂ) (χ x)) (Finset.mem_univ (0 : G))
    rw [hsumc] at hadd
    simp only [AddChar.map_zero_eq_one, map_one] at hadd
    have herase : (∑ x ∈ Finset.univ.erase (0 : G), (starRingEnd ℂ) (χ x)) = -1 := by
      linear_combination hadd
    exact herase
  have hrel : relCoeff264 (W476 (G := G)) χ =
      ((W476 (G := G)).card : ℂ)⁻¹ * (-1) := by
    rw [relCoeff264_apply442 hWne, hsumW]
  rw [hrel, norm_mul]
  have hnorminv : ‖(((W476 (G := G)).card : ℂ))⁻¹‖ =
      (((W476 (G := G)).card : ℝ))⁻¹ := by simp
  rw [hnorminv]
  simp only [norm_neg, norm_one, mul_one]
  have h7nat : 7 ≤ (W476 (G := G)).card := by
    rw [card_W476]
    omega
  have h7 : (7 : ℝ) ≤ ((W476 (G := G)).card : ℝ) := by exact_mod_cast h7nat
  have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) h7
  rw [inv_eq_one_div]
  exact hle

/-- The countermodel disc is `0` (`0+0∉W`). -/
theorem discNorm_counter476 :
    discNorm442 (bohrSet (Finset.univ.image (gamma476 (G := G))) 1)
      (W476 (G := G)) {0} {0} = 0 := by
  rw [bohr_gamma476_one]
  have hnot : ((0 : G) + (0 : G)) ∉ W476 (G := G) := by simp [W476]
  unfold discNorm442
  simp only [Finset.sum_singleton, Finset.card_singleton, hnot, ↓reduceIte]
  norm_num

/-- The countermodel in-sum is `0` (`spanΓ∖{0}=∅`). -/
theorem inSum_counter476 :
    inSum448 (gamma476 (G := G)) (W476 (G := G)) {0} {0} = 0 := by
  unfold inSum448
  rw [span_gamma476_erase476]
  simp

/-- **Countermodel datum**: Equip476 (θ=0), deviation εu=1, in-sum=0. -/
theorem countermodel476 (hcard : 8 ≤ Fintype.card G) :
    Equip476 (gamma476 (G := G)) {0} {0} (Finset.univ.erase 0) 0
        ((Fintype.card G : ℝ) - 1) ∧
      (1 : ℝ) ≤ |discNorm442
        (bohrSet (Finset.univ.image (gamma476 (G := G))) 1)
        (W476 (G := G)) {0} {0} -
        ((bohrSet (Finset.univ.image (gamma476 (G := G))) 1).card : ℝ) /
          (Fintype.card G : ℝ)| ∧
      ‖inSum448 (gamma476 (G := G)) (W476 (G := G)) {0} {0}‖ ≤
        ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image (gamma476 (G := G))) 1).card : ℝ)) *
          ((1 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardR : (8 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hcard
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro χ hχout hχspec
    exfalso
    apply hχspec
    have hχne : χ ≠ 0 := by
      intro h
      apply hχout
      rw [h, mem_spanChars268]
      intro y _
      simp
    rw [Finset.mem_erase]
    exact ⟨hχne, Finset.mem_univ χ⟩
  · have herase : ((Finset.univ.erase (0 : AddChar G ℂ)).card : ℝ) =
        (Fintype.card G : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        AddChar.card_eq, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    exact le_of_eq herase
  · rw [discNorm_counter476, bohr_gamma476_one]
    simp [Finset.card_univ, hNpos.ne']
  · rw [inSum_counter476, bohr_gamma476_one]
    simp [Finset.card_univ, hNpos.ne']

/-- **No α-independent gain at the countermodel datum.**  Despite
Equip476 with `θ=0`, deviation `1`, and in-sum `0`, there is no
out-of-span `χ` and `τE≤‖rel_Wχ‖` with `min(1/16,1/4)≤τE²`. -/
theorem not_alphaIndependent476 (hcard : 8 ≤ Fintype.card G) :
    ¬ ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 (gamma476 (G := G)) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 (W476 (G := G)) χ‖ ∧
      min (1 / 16 : ℝ) ((1 : ℝ) ^ 2 / 4) ≤ τE ^ 2 := by
  rintro ⟨χ, τE, hχout, hτpos, -, hτle, hgain⟩
  have hχne : χ ≠ 0 := by
    intro h
    apply hχout
    rw [h, mem_spanChars268]
    intro y _
    simp
  have hnorm := norm_rel_W476_le hχne hcard
  have hτsq : τE ^ 2 ≤ ‖relCoeff264 (W476 (G := G)) χ‖ ^ 2 :=
    pow_le_pow_left₀ hτpos.le hτle 2
  have hnormsq : ‖relCoeff264 (W476 (G := G)) χ‖ ^ 2 ≤ (1 / 7 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hmin : min (1 / 16 : ℝ) ((1 : ℝ) ^ 2 / 4) = 1 / 16 :=
    min_eq_left (by norm_num)
  rw [hmin] at hgain
  have hlt : (1 / 7 : ℝ) ^ 2 < 1 / 16 := by norm_num
  linarith [hgain, hτsq, hnormsq, hlt]

/-- **Spec lower bound at the countermodel datum:** any Equip476
with `θ<1` for `X'=T={0}`, `γ≡0` needs `S≥|G|-1≥7` (`rel_{{0}}≡1`
forces every nontrivial χ into Spec). -/
theorem spec_card_ge476 {Spec : Finset (AddChar G ℂ)} {θ S : ℝ}
    (hcard : 8 ≤ Fintype.card G) (hθ : θ < 1)
    (hEquip : Equip476 (gamma476 (G := G)) {0} {0} Spec θ S) :
    (7 : ℝ) ≤ S := by
  obtain ⟨hsmall, hScard⟩ := hEquip
  have hsub : Finset.univ.erase (0 : AddChar G ℂ) ⊆ Spec := by
    intro χ hχ
    rw [Finset.mem_erase] at hχ
    by_contra hSpec
    have hχout : χ ∉ spanChars268 (gamma476 (G := G)) := by
      intro hmem
      exact hχ.1 (eq_zero_of_mem_span476 hmem)
    have hle := (hsmall χ hχout hSpec).1
    rw [rel_singleton476] at hle
    simp at hle
    linarith [hle, hθ]
  have hcardle : ((Finset.univ.erase (0 : AddChar G ℂ)).card : ℝ) ≤ (Spec.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have herase : ((Finset.univ.erase (0 : AddChar G ℂ)).card : ℝ) =
      (Fintype.card G : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      AddChar.card_eq, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hcardR : (8 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hcard
  linarith [hcardle, herase, hScard]

/-- **Chang does not bound Spec (ZMod 8, δ=1):** every dissociated
`σ` has `(σ.card:ℝ) ≤ 2log 8 ≤ 6 < 7 ≤ S` for any Equip Spec above.
Chang bounds dissociated subsets of the large spectrum, not the
whole large spectrum that Equip476 must exempt. -/
theorem chang_dissociated_ZMod8_lt476
    {σ : Finset (AddChar (ZMod 8) ℂ)} (hdis : DissociatedSet σ) :
    (σ.card : ℝ) < 7 := by
  have h := chang438 (A := ({0} : Finset (ZMod 8))) ⟨0, by simp⟩ hdis
    (η := (1 : ℝ)) (by norm_num) (by
      intro γ _
      have heq : fourierCoeff (densityOfSubset ({0} : Finset (ZMod 8))) γ =
          relCoeff264 ({0} : Finset (ZMod 8)) γ := rfl
      rw [heq, rel_singleton476]
      simp)
  simp only [Finset.card_singleton, ZMod.card, one_pow, mul_one] at h
  have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
    have h2 := Erdos787Analytic.Sub447Scales.log_two_le_one442
    have heq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [heq]
    linarith [h2]
  have hlogeq : Real.log (((8 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = Real.log (8 : ℝ) := by
    norm_num
  rw [hlogeq] at h
  linarith [h, hlog8]

/-- `ZMod 8` instance of the countermodel (card `8`). -/
theorem countermodel_ZMod8_476 :
    Equip476 (gamma476 (G := ZMod 8)) {0} {0} (Finset.univ.erase 0) 0
        ((Fintype.card (ZMod 8) : ℝ) - 1) ∧
      ¬ ∃ χ : AddChar (ZMod 8) ℂ, ∃ τE : ℝ,
        χ ∉ spanChars268 (gamma476 (G := ZMod 8)) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
        τE ≤ ‖relCoeff264 (W476 (G := ZMod 8)) χ‖ ∧
        min (1 / 16 : ℝ) ((1 : ℝ) ^ 2 / 4) ≤ τE ^ 2 := by
  have hcard : 8 ≤ Fintype.card (ZMod 8) := by
    rw [ZMod.card]
  exact ⟨(countermodel476 hcard).1, not_alphaIndependent476 hcard⟩

#print axioms sum_norm_rel_le476
#print axioms sum_out_mul_le_equip476
#print axioms exists_large_of_mass476
#print axioms equip_gain_X476
#print axioms equip_alpha_independent476
#print axioms theta_mul_le_half476
#print axioms coset_gain476
#print axioms countermodel476
#print axioms not_alphaIndependent476
#print axioms spec_card_ge476
#print axioms chang_dissociated_ZMod8_lt476
#print axioms countermodel_ZMod8_476

end Erdos787Analytic.Sub477Equip
