import Erdos787Analytic.Sub499Sampler
import Erdos787Analytic.Sub453Coset
import Erdos787Analytic.Sub471Sampler

/-!
# Sub486 — Sanders equidistribution: exact fibre identity + conditional `L²` form

Scratch only: `C:\Temp\opencode\sub486_equi.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub504Equi`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub486_equi.lean` (retry once). No placeholders.

## Checked in-tree quotes (§0)

* `LpSampling267` (`Sub311SsP.lean:375-388`), proved at `C0 = C0268`
  by `Sub317Sampling.lpSampling267_proved268`: for arbitrary input sets
  `A, L` (no Fourier hypothesis on either), a doubling hypothesis
  `|A + Bohr(Γ₀,ρ)| ≤ K|A|`, and budget
  `C0268·p·kk²·log(2K)/epsp² + 1 ≤ Dexp`, there is a **sample shift set**
  `T ⊆ Bohr(Γ₀,ρ)`, `exp(-Dexp)·|Bohr| ≤ |T|`, whose tuple shifts
  `Σⱼ(bⱼ-aⱼ)`, `aⱼ,bⱼ ∈ T`, all have
  `lpAvgPow267 (τ_t(1_A*1_L) - 1_A*1_L) p ≤ epsp^p (|A|/|G|)^p (|L|/|G|)`.
* `Sub484Mass.l2sq_conv482` (`Sub484Mass.lean:164-180`): for every shift `t`,
  `l2sq262 (τ_t(1_A*1_L) - 1_A*1_L)
   = ((|A|/|G|)(|L|/|G|))² Σ_χ ‖rel_Aχ‖²‖rel_Lχ‖²‖χt-1‖²`.
* `Sub499Sampler.weighted485_spec` (alias of
  `Sub484Mass.exists_weighted_sum_le482`): at `p=2, kk=1` the proved
  sampler gives `Σ_χ ‖rel_A‖²‖rel_L‖²‖χ(y-x)-1‖² ≤ epsp²/(|L|/|G|)`
  for `x,y` in the *sample* `T` only.

## (i) Exact fibre-average identity (proved, §1)

For `Γ = univ.image γ`, `B = Bohr(Γ,ρ)`, `ρ ≥ 0`, and `χ ∉ spanChars268 γ`
(equivalently `∃ y ∈ coordKer γ, χ y ≠ 1`, by the definition of
`spanChars268`): `Σ_{t∈B} χ t = 0` (`sum_char_bohr_eq_zero486`, by
translation by such a `y`: `B` is `coordKer`-periodic since membership
depends only on the values `γᵢ(x)`).  Hence
`relCoeff264 B χ = 0` (`relCoeff_bohr_eq_zero486`) and, with `μ` uniform
on `B`,

  `𝔼_{t∼μ}‖χt-1‖² = 2`   (`avgWeight_bohr_eq_two486`),

exactly, for every `ρ ≥ 0`, with no regularity and no smallness claim:
`‖χt-1‖² = 2 - 2Re(χt)` sums to `2|B|`.  Bonus exact statement
(`convExp_ind_bohr_add_ker486`): with `L = Bohr(Γ,ρ')`, the smoothed
function `1_A * 1_L` is constant along `coordKer γ`-cosets (fibres of
`Φ_γ`), termwise.  Sharpness: over a singleton shift set the same
average is `0` (`avgWeight_singleton486`), so uniformity over a full
Bohr set is essential.

## (ii) Conditional equidistribution (proved conditionally, §2–§4)

Averaging `l2sq_conv482` over `t` uniform on `B'' = Bohr(Γ,ρ'')` gives
the exact identity `avgDefect_eq486`.  The hypothesis that would be
needed is isolated as `DefectAvg486`: the averaged defect over the
**whole** `B''` is `≤ epsp² (|A|/|G|)² (|L|/|G|)`.  This is *not* what
Sub317 proves (it produces a thin sample `T` of density `exp(-Dexp)`,
and `𝔼_{t∈T-T}‖χt-1‖²` for `χ ∉ spanΓ` is uncontrolled — it can
concentrate where `χ ≈ 1`).  Under `DefectAvg486`, using (i) termwise
on the out-of-span part and nonnegativity in-span:

  `Σ_{χ∉spanΓ} ‖rel_Aχ‖²‖rel_Lχ‖² ≤ epsp² / (2·(|L|/|G|))`
  (`sum_out_weighted_le486`),

and under the additional explicit lower bound
`∀χ∉spanΓ, c ≤ ‖rel_Lχ‖²` (`0 < c`):

  `Σ_{χ∉spanΓ} ‖rel_Aχ‖² ≤ epsp² / (2·c·(|L|/|G|))`
  (`sum_out_rel_sq_le486`), equivalently the span mass captures all but
  that much of the Parseval total `|G|/|A|` (§4, via
  `sum_relCoeff_sq442`).

**Warning (proved, §3): the choice `L = Bohr(Γ,ρ')` makes this vacuous.**
For that `L`, `rel_L(χ) = 0` for every `χ ∉ spanΓ` by (i), so the
weighted out-of-span sum is identically `0`
(`sum_out_weighted_bohr_L_eq_zero486`) and no `c > 0` lower bound
exists (`not_low_bohr486`).  Sanders smoothing by a Bohr set therefore
gives the exact fibre-constant model of `1_A * 1_L`, but *no* control
of `Σ_out‖rel_A‖²`; a useful `L` here must be non-Φ-measurable with
`rel_L` bounded below out-of-span.  No such `L` is supplied in-tree.

## (iii) `epsp` accounting (§5)

The conditional bound is `≤ δ` iff `epsp² ≤ 2·c·α_L·δ`
(`epsp_sq_le_iff486`), i.e. `epsp = exp(-O(H))` whenever
`c·α_L·δ = exp(-O(H))`.  At `epsp = 2^{-s}`, `s ≤ 12000·H442 k`, the
Sub317 budget `DexpMin486` equals Sub471's `Dexp455`, and
`log Dexp455 ≤ log(C0268·2·log(2K)+1) + 24000·H442 k`
(`Sub471Sampler.log_Dexp455_le471_of_level`).  With the mild explicit
side condition `log(C0268·2·log(2K)+1) ≤ 1000·H442 k` this is
`≤ 25000·H442 k`, and `25000·H442 k < 35838·log k ≤ 198·log(Dd k)`
eventually (`eventually_25000H442_lt486`, using
`Sub499Sampler.log_Dd_ge485 : 181·log k ≤ log(Dd k)`):
`log_DexpMin486_lt_198486`.  So an `exp(-O(H))` accuracy fits the
`(Dd)^198` log-loss budget at leading order (coefficient
`25000 < 35838 = 198·181`), as long as the needed level
`s = -log₂ epsp` indeed satisfies `s ≤ 12000·H`, i.e.
`2·c·α_L·δ ≥ 2^{-24000·H}` roughly.  The binding constraints are the
*form* of `DefectAvg486` (not supplied by Sub317) and the lower bound
on `rel_L` out-of-span (fails for Bohr `L`), not the `Dexp` cost.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub305L2Sampling
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub484Mass
open Erdos787Analytic.Sub499Sampler

namespace Erdos787Analytic.Sub504Equi

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- Audit checks: the exact in-tree statements quoted above. -/
#check @Erdos787Analytic.Sub311SsP.LpSampling267
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.Sub484Mass.l2sq_conv482
#check @Erdos787Analytic.Sub499Sampler.weighted485_spec
#check @Erdos787Analytic.Sub471Sampler.log_Dexp455_le471_of_level
#check @Erdos787Analytic.Sub499Sampler.log_Dd_ge485

/-! ## §0. The proved sampler content, aliased verbatim -/

/-- **Weighted bound from `LpSampling267` at `p=2, kk=1`** (Sub484Mass
`exists_weighted_sum_le482` = Sub499Sampler `weighted485_spec`):
there is a shift set `T ⊆ Bohr(Γ₀,ρ)` of density `≥exp(-Dexp)` with
`Σ_χ ‖rel_A‖²‖rel_L‖²‖χ(y-x)-1‖² ≤ epsp²/(|L|/|G|)` for `x,y ∈ T`.
Note the shifts range over the thin sample `T`, not uniformly over a
Bohr set — this is the quantifier gap to `DefectAvg486` in §2. -/
theorem weighted486_spec {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (hK : 1 ≤ K) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hbud : C0268 * 2 * (1 : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1 ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, ∀ y ∈ T,
        (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (y - x) - 1‖ ^ 2) ≤
          epsp ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) :=
  Sub484Mass.exists_weighted_sum_le482 hA hL hK he0 he1 hBne hdbl hbud

/-! ## §1. Exact fibre averaging over a Bohr set -/

/-- `χ ∉ spanΓ` iff some kernel element moves `χ` (definition of
`spanChars268` negated). -/
theorem exists_mem_coordKer_ne_one486 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : χ ∉ spanChars268 γ) :
    ∃ y ∈ coordKer γ, χ y ≠ 1 := by
  by_contra h
  push_neg at h
  exact hχ (mem_spanChars268.mpr h)

/-- `Bohr(Γ,ρ)` is `coordKer γ`-periodic: membership depends only on
the values `γᵢ(x)`. -/
theorem bohrSet_add_mem_iff486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {x y : G} (hy : y ∈ coordKer γ) :
    x + y ∈ bohrSet (Finset.univ.image γ) ρ ↔
      x ∈ bohrSet (Finset.univ.image γ) ρ := by
  have heq : ∀ ψ ∈ Finset.univ.image γ, ψ (x + y) = ψ x := by
    intro ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
    rw [AddChar.map_add_eq_mul, mem_coordKer.mp hy i, mul_one]
  constructor
  · intro hx
    rw [mem_bohrSet] at hx ⊢
    intro ψ hψ
    rw [← heq ψ hψ]
    exact hx ψ hψ
  · intro hx
    rw [mem_bohrSet] at hx ⊢
    intro ψ hψ
    rw [heq ψ hψ]
    exact hx ψ hψ

/-- **Exact fibre average:** `Σ_{t∈Bohr(Γ,ρ)} χ t = 0` for
`χ ∉ spanΓ`, any `ρ` (no regularity, no smallness).  Proof: translate
by a kernel element `y₀` with `χ y₀ ≠ 1`; the Bohr set is invariant
and each fibre (coset) sum is killed by `χ(x+y₀) = χ y₀ · χ x`. -/
theorem sum_char_bohr_eq_zero486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {χ : AddChar G ℂ} (hχ : χ ∉ spanChars268 γ) :
    (∑ t ∈ bohrSet (Finset.univ.image γ) ρ, χ t) = 0 := by
  obtain ⟨y0, hy0, hne⟩ := exists_mem_coordKer_ne_one486 hχ
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  have himage : B.image (fun t => t + y0) = B := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (bohrSet_add_mem_iff486 hy0).mpr ht
    · intro hz
      refine ⟨z - y0, ?_, by simp⟩
      have h := (bohrSet_add_mem_iff486 (x := z - y0) hy0).mp
        (show (z - y0) + y0 ∈ B by simpa using hz)
      exact h
  have hS : (∑ t ∈ B, χ t) = χ y0 * (∑ t ∈ B, χ t) := by
    calc (∑ t ∈ B, χ t) = ∑ t ∈ B.image (fun t => t + y0), χ t := by rw [himage]
      _ = ∑ t ∈ B, χ (t + y0) :=
          Finset.sum_image (fun a _ b _ hab => by
            have h := congrArg (fun z : G => z - y0) hab
            simpa using h)
      _ = χ y0 * (∑ t ∈ B, χ t) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by
            rw [AddChar.map_add_eq_mul]; ring
  have hfactor : (1 - χ y0) * (∑ t ∈ B, χ t) = 0 := by
    linear_combination hS
  exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- The conjugated fibre sum also vanishes. -/
theorem sum_conj_char_bohr_eq_zero486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {χ : AddChar G ℂ} (hχ : χ ∉ spanChars268 γ) :
    (∑ t ∈ bohrSet (Finset.univ.image γ) ρ, (starRingEnd ℂ) (χ t)) = 0 := by
  rw [← map_sum, sum_char_bohr_eq_zero486 hχ]
  simp

/-- **Bohr Fourier vanishing:** `rel_{Bohr(Γ,ρ)}(χ) = 0` exactly for
`χ ∉ spanΓ` (`ρ ≥ 0`).  This is the dual form of Sub453's transversal
vanishing `ν̂ = 0` on `spanΓ∖{0}`: here the *Bohr average* kills the
complement of the span. -/
theorem relCoeff_bohr_eq_zero486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {χ : AddChar G ℂ} (hχ : χ ∉ spanChars268 γ) :
    relCoeff264 (bohrSet (Finset.univ.image γ) ρ) χ = 0 := by
  have hB : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ⟩
  rw [relCoeff264_apply442 hB χ, sum_conj_char_bohr_eq_zero486 hχ, mul_zero]

/-- `‖χt-1‖² = 2 - 2Re(χt)` for a character value. -/
theorem norm_char_sub_one_sq486 (χ : AddChar G ℂ) (t : G) :
    ‖χ t - 1‖ ^ 2 = 2 - 2 * (χ t).re := by
  have hz : (χ t).re * (χ t).re + (χ t).im * (χ t).im = 1 := by
    have h2 : ‖χ t‖ ^ 2 = 1 := by rw [AddChar.norm_apply]; norm_num
    rwa [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination hz

/-- The averaged weight `𝔼_{t∈B}‖χt-1‖²`. -/
noncomputable def avgWeight486 (B : Finset G) (χ : AddChar G ℂ) : ℝ :=
  ((B.card : ℝ))⁻¹ * ∑ t ∈ B, ‖χ t - 1‖ ^ 2

theorem avgWeight486_nonneg (B : Finset G) (χ : AddChar G ℂ) :
    0 ≤ avgWeight486 B χ := by
  unfold avgWeight486
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun t _ => pow_nonneg (norm_nonneg _) 2)

/-- **(i) The exact weight identity:** `𝔼_{t∈Bohr(Γ,ρ)}‖χt-1‖² = 2`
for `χ ∉ spanΓ`, `ρ ≥ 0`.  Via `‖χt-1‖² = 2 - 2Re(χt)` and
`Σ_{t∈B} χt = 0`. -/
theorem avgWeight_bohr_eq_two486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {χ : AddChar G ℂ} (hχ : χ ∉ spanChars268 γ) :
    avgWeight486 (bohrSet (Finset.univ.image γ) ρ) χ = 2 := by
  classical
  set B : Finset G := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hB0 : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hsumre : (∑ t ∈ B, (χ t).re) = 0 := by
    have hre : (∑ t ∈ B, (χ t).re) = (∑ t ∈ B, χ t).re :=
      (Complex.re_sum B (fun t => χ t)).symm
    rw [hre, sum_char_bohr_eq_zero486 hχ]
    simp
  have hsum : (∑ t ∈ B, ‖χ t - 1‖ ^ 2) = 2 * (B.card : ℝ) := by
    calc (∑ t ∈ B, ‖χ t - 1‖ ^ 2)
        = ∑ t ∈ B, (2 - 2 * (χ t).re) :=
          Finset.sum_congr rfl fun t _ => norm_char_sub_one_sq486 χ t
      _ = 2 * (B.card : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumre]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold avgWeight486
  rw [hsum]
  field_simp [hB0.ne']

/-- Sharpness of uniformity: over the singleton shift set `{0}` the
weight is `0` for every `χ` — an arbitrary sampler set `T` (as produced
by Sub317) can have vanishing out-of-span weights. -/
theorem avgWeight_singleton486 (χ : AddChar G ℂ) :
    avgWeight486 ({0} : Finset G) χ = 0 := by
  simp [avgWeight486]

/-- **Exact fibre-constancy of Bohr smoothing:** with
`L = Bohr(Γ,ρ')`, `1_A * 1_L` (in `convExp` form) is constant along
`coordKer γ`-cosets.  Termwise: `(z-y)+h ∈ L ↔ (z-y) ∈ L`.  This is
the exact Sanders model; it needs no sampler and no `epsp`. -/
theorem convExp_ind_bohr_add_ker486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ' : ℝ}
    {A : Finset G} {y : G} (hy : y ∈ coordKer γ) (z : G) :
    convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ')) (z + y) =
      convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ')) z := by
  classical
  unfold convExp indFun263
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmem : (z + y - t) ∈ bohrSet (Finset.univ.image γ) ρ' ↔
      (z - t) ∈ bohrSet (Finset.univ.image γ) ρ' := by
    have heq : z + y - t = (z - t) + y := by abel
    rw [heq]
    exact bohrSet_add_mem_iff486 hy
  by_cases h1 : z + y - t ∈ bohrSet (Finset.univ.image γ) ρ'
  · have h2 := hmem.mp h1
    simp [h1, h2]
  · have h2 : (z - t) ∉ bohrSet (Finset.univ.image γ) ρ' :=
      fun hh2 => h1 (hmem.mpr hh2)
    simp [h1, h2]

/-! ## §2. Averaged defect identity and the named hypothesis -/

/-- The `L²` convolution defect averaged over `t` uniform on `B''`. -/
noncomputable def avgDefect486 (A L B'' : Finset G) : ℝ :=
  ((B''.card : ℝ))⁻¹ * ∑ t ∈ B'', l2sq262 (fun x =>
    convExp (indFun263 A) (indFun263 L) (x + t) -
      convExp (indFun263 A) (indFun263 L) x)

/-- **Averaged Parseval identity** (any `B''`, by `l2sq_conv482`
termwise + finite-sum swap):
`𝔼_{t∈B''}‖τ_t(1_A*1_L)-(1_A*1_L)‖²
 = ((|A|/|G|)(|L|/|G|))² Σ_χ ‖rel_Aχ‖²‖rel_Lχ‖² 𝔼_{t∈B''}‖χt-1‖²`. -/
theorem avgDefect_eq486 {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    (B'' : Finset G) :
    avgDefect486 A L B'' =
      ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
        ∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
          avgWeight486 B'' χ := by
  classical
  have step1 : (∑ t ∈ B'', l2sq262 (fun x =>
        convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x)) =
      ∑ t ∈ B'', ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
        ∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
          ‖χ t - 1‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ => l2sq_conv482 hA hL t
  unfold avgDefect486 avgWeight486
  rw [step1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The needed defect hypothesis (isolated, not proved by Sub317):**
the defect of `1_A * 1_L` averaged over `t` uniform on the *whole*
Bohr set `Bohr(Γ,ρ'')` is at most the `LpSampling267` right-hand side
at `p=2`.  Sub317 proves the analogous bound only for shifts from a
thin sample `T` of density `exp(-Dexp)` (see `weighted486_spec`); the
uniform-Bohr average is a different, stronger quantifier shape. -/
def DefectAvg486 {r : ℕ} (γ : Fin r → AddChar G ℂ) (ρ'' : ℝ)
    (A L : Finset G) (epsp : ℝ) : Prop :=
  avgDefect486 A L (bohrSet (Finset.univ.image γ) ρ'') ≤
    epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
      ((L.card : ℝ) / (Fintype.card G : ℝ))

/-- Scalar cancellation: `(a·l)²·(2s) ≤ e·a²·l` (with `a,l > 0`) gives
`s ≤ e/(2l)` — the prefactor algebra in §2/§4. -/
theorem le_div_of_prefactor486 {a l s e : ℝ} (ha : 0 < a) (hl : 0 < l)
    (h : (a * l) ^ 2 * (2 * s) ≤ e * a ^ 2 * l) :
    s ≤ e / (2 * l) := by
  have hpos : (0 : ℝ) < a ^ 2 * l := mul_pos (pow_pos ha 2) hl
  rw [le_div_iff₀ (mul_pos (by norm_num) hl)]
  have key : (a ^ 2 * l) * (s * (2 * l)) ≤ (a ^ 2 * l) * e := by
    have e1 : (a * l) ^ 2 * (2 * s) = (a ^ 2 * l) * (s * (2 * l)) := by ring
    have e2 : e * a ^ 2 * l = (a ^ 2 * l) * e := by ring
    rwa [e1, e2] at h
  have key' : (s * (2 * l)) * (a ^ 2 * l) ≤ e * (a ^ 2 * l) := by
    have e3 : (s * (2 * l)) * (a ^ 2 * l) = (a ^ 2 * l) * (s * (2 * l)) := by ring
    have e4 : e * (a ^ 2 * l) = (a ^ 2 * l) * e := by ring
    rw [e3, e4]
    exact key
  exact (mul_le_mul_iff_left₀ hpos).mp key'

/-! ## §3. Conditional weighted bound; the Bohr-`L` obstruction -/

/-- **Conditional out-of-span weighted bound.**  Under `DefectAvg486`
at `B'' = Bohr(Γ,ρ'')` (`ρ'' ≥ 0`), the exact weight `2` from §1 and
nonnegativity in-span give
`Σ_{χ∉spanΓ} ‖rel_A‖²‖rel_L‖² ≤ epsp²/(2·(|L|/|G|))`. -/
theorem sum_out_weighted_le486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ'' : ℝ}
    (hρ'' : 0 ≤ ρ'') {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp : ℝ} (hDef : DefectAvg486 γ ρ'' A L epsp) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2) ≤
      epsp ^ 2 / (2 * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  set B'' : Finset G := bohrSet (Finset.univ.image γ) ρ'' with hB''def
  set Out : Finset (AddChar G ℂ) :=
    Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ) with hOutdef
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha0 : (0 : ℝ) < (A.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hN
  have hl0 : (0 : ℝ) < (L.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hN
  have hDef' : avgDefect486 A L B'' ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := hDef
  have hId := avgDefect_eq486 hA hL B''
  have htermnn : ∀ χ : AddChar G ℂ,
      0 ≤ ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 * avgWeight486 B'' χ :=
    fun χ => mul_nonneg
      (mul_nonneg (pow_nonneg (norm_nonneg _) 2) (pow_nonneg (norm_nonneg _) 2))
      (avgWeight486_nonneg B'' χ)
  have hle_out_all :
      (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
          avgWeight486 B'' χ) ≤
        ∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
          avgWeight486 B'' χ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Out)
      (fun χ _ _ => htermnn χ)
  have hsum_out :
      (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
          avgWeight486 B'' χ) =
        2 * (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχ).2
    rw [avgWeight_bohr_eq_two486 hρ'' hχout]
    ring
  have hPnn : (0 : ℝ) ≤ ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
      ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) :=
    pow_nonneg (mul_nonneg ha0.le hl0.le) 2
  have key1 : ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
      (2 * (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2)) ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
    calc ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
        (2 * (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2))
        = ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
          (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
            avgWeight486 B'' χ) := by rw [hsum_out]
      _ ≤ ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
          (∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 *
            avgWeight486 B'' χ) :=
          mul_le_mul_of_nonneg_left hle_out_all hPnn
      _ = avgDefect486 A L B'' := hId.symm
      _ ≤ epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
          ((L.card : ℝ) / (Fintype.card G : ℝ)) := hDef'
  exact le_div_of_prefactor486 ha0 hl0 key1

/-- **Bohr-`L` vacuity:** for `L = Bohr(Γ,ρ')` the weighted out-of-span
sum is identically `0` (by §1 `rel_L = 0` out-of-span), so the
conditional bound above contains no information about `rel_A`. -/
theorem sum_out_weighted_bohr_L_eq_zero486 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {ρ' : ℝ} (hρ' : 0 ≤ ρ') (A : Finset G) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ ^ 2 *
          ‖relCoeff264 (bohrSet (Finset.univ.image γ) ρ') χ‖ ^ 2) = 0 := by
  classical
  refine Finset.sum_eq_zero fun χ hχ => ?_
  have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχ).2
  rw [relCoeff_bohr_eq_zero486 hρ' hχout]
  simp

/-- Consequently no positive lower bound `c ≤ ‖rel_Lχ‖²` out-of-span
can hold for `L = Bohr(Γ,ρ')` whenever an out-of-span character
exists: the unweighted corollary in §4 requires a genuinely different,
non-Φ-measurable `L`. -/
theorem not_low_bohr486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ' c : ℝ}
    (hρ' : 0 ≤ ρ') (hc : 0 < c)
    (hout : ∃ χ : AddChar G ℂ, χ ∉ spanChars268 γ)
    (hlow : ∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ →
      c ≤ ‖relCoeff264 (bohrSet (Finset.univ.image γ) ρ') χ‖ ^ 2) :
    False := by
  obtain ⟨χ, hχ⟩ := hout
  have h1 := hlow χ hχ
  rw [relCoeff_bohr_eq_zero486 hρ' hχ, norm_zero] at h1
  norm_num at h1
  linarith

/-! ## §4. Unweighted conditional form and Parseval split -/

/-- **Conditional unweighted equidistribution bound.**  Under
`DefectAvg486` and the explicit lower bound
`∀χ∉spanΓ, c ≤ ‖rel_Lχ‖²` (`0 < c`):
`Σ_{χ∉spanΓ} ‖rel_Aχ‖² ≤ epsp²/(2·c·(|L|/|G|))`. -/
theorem sum_out_rel_sq_le486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ'' : ℝ}
    (hρ'' : 0 ≤ ρ'') {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp c : ℝ} (hc : 0 < c) (hDef : DefectAvg486 γ ρ'' A L epsp)
    (hLlow : ∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ →
      c ≤ ‖relCoeff264 L χ‖ ^ 2) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ ^ 2) ≤
      epsp ^ 2 / (2 * c * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  set Out : Finset (AddChar G ℂ) :=
    Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ) with hOutdef
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl0 : (0 : ℝ) < (L.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hN
  have hw := sum_out_weighted_le486 hρ'' hA hL hDef
  have hcle : c * (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2) ≤
      ∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχ).2
    have h1 := hLlow χ hχout
    have hnn : (0 : ℝ) ≤ ‖relCoeff264 A χ‖ ^ 2 := pow_nonneg (norm_nonneg _) 2
    calc c * ‖relCoeff264 A χ‖ ^ 2
        ≤ ‖relCoeff264 L χ‖ ^ 2 * ‖relCoeff264 A χ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ = ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2 := by ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) <
      2 * c * ((L.card : ℝ) / (Fintype.card G : ℝ)))]
  have hw2 : (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2 * ‖relCoeff264 L χ‖ ^ 2) *
        (2 * ((L.card : ℝ) / (Fintype.card G : ℝ))) ≤ epsp ^ 2 :=
    (le_div_iff₀ (mul_pos (by norm_num) hl0)).mp hw
  have hmul := mul_le_mul_of_nonneg_right hcle
    (show (0 : ℝ) ≤ 2 * ((L.card : ℝ) / (Fintype.card G : ℝ)) by positivity)
  have e : (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2) *
        (2 * c * ((L.card : ℝ) / (Fintype.card G : ℝ))) =
      (c * (∑ χ ∈ Out, ‖relCoeff264 A χ‖ ^ 2)) *
        (2 * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by ring
  rw [e]
  exact le_trans hmul hw2

/-- **Parseval split:** out-of-span mass `=` total mass `|G|/|A|` minus
in-span mass.  Hence an out-of-span bound is exactly the statement
that the span characters capture almost all of the `L²` mass. -/
theorem sum_out_rel_sq_eq_total_sub_span486 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {A : Finset G} (hA : A.Nonempty) :
    (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 A χ‖ ^ 2) =
      ((Fintype.card G : ℝ) / (A.card : ℝ)) -
        ∑ χ ∈ spanChars268 γ, ‖relCoeff264 A χ‖ ^ 2 := by
  classical
  have htot := sum_relCoeff_sq442 hA
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun χ : AddChar G ℂ => χ ∈ spanChars268 γ)
    (f := fun χ => ‖relCoeff264 A χ‖ ^ 2)
  have hfilt : Finset.univ.filter (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ) =
      spanChars268 γ := by
    ext χ
    simp
  rw [hfilt] at hpart
  linarith [htot, hpart]

/-- **Span-mass form of the conditional bound:** under `DefectAvg486`
plus the `rel_L` lower bound, the span mass is at least the Parseval
total minus `epsp²/(2·c·α_L)`. -/
theorem span_sq_ge_of_defect486 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ'' : ℝ}
    (hρ'' : 0 ≤ ρ'') {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp c : ℝ} (hc : 0 < c) (hDef : DefectAvg486 γ ρ'' A L epsp)
    (hLlow : ∀ χ : AddChar G ℂ, χ ∉ spanChars268 γ →
      c ≤ ‖relCoeff264 L χ‖ ^ 2) :
    ((Fintype.card G : ℝ) / (A.card : ℝ)) -
        epsp ^ 2 / (2 * c * ((L.card : ℝ) / (Fintype.card G : ℝ))) ≤
      ∑ χ ∈ spanChars268 γ, ‖relCoeff264 A χ‖ ^ 2 := by
  classical
  have h1 := sum_out_rel_sq_le486 hρ'' hA hL hc hDef hLlow
  have h2 := sum_out_rel_sq_eq_total_sub_span486 (γ := γ) hA
  linarith [h1, h2]

/-! ## §5. `epsp` accounting against the `(Dd)^198` budget -/

/-- Scalar price form: the conditional out-of-span bound is `≤ δ` iff
`epsp² ≤ 2·c·α_L·δ`. -/
theorem epsp_sq_le_iff486 {epsp δ c αL : ℝ} (hc : 0 < c) (hα : 0 < αL) :
    epsp ^ 2 / (2 * c * αL) ≤ δ ↔ epsp ^ 2 ≤ 2 * c * αL * δ := by
  have hpos : (0 : ℝ) < 2 * c * αL := by positivity
  rw [div_le_iff₀ hpos]
  constructor <;> intro h
  · have e : δ * (2 * c * αL) = 2 * c * αL * δ := by ring
    rwa [e] at h
  · have e : δ * (2 * c * αL) = 2 * c * αL * δ := by ring
    rwa [e]

/-- The minimal Sub317 density budget at `p=2, kk=1`:
`DexpMin = C0268·2·log(2K)/epsp² + 1`. -/
noncomputable def DexpMin486 (K epsp : ℝ) : ℝ :=
  C0268 * 2 * (1 : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1

theorem DexpMin486_eq_Dexp455 (K : ℝ) (s : ℕ) :
    DexpMin486 K (((2 : ℝ) ^ s)⁻¹) = Dexp455 K s := rfl

/-- **Log-density cost at level `s ≤ 12000·H`** (Sub471
`log_Dexp455_le471_of_level` transported to `DexpMin486`):
`log Dexp ≤ log(C0268·2·log(2K)+1) + 24000·H442 k`. -/
theorem log_DexpMin486_le {k : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {s : ℕ} (hs : (s : ℝ) ≤ 12000 * H442 k) :
    Real.log (DexpMin486 K (((2 : ℝ) ^ s)⁻¹)) ≤
      Real.log (C0268 * 2 * Real.log (2 * K) + 1) + 24000 * H442 k := by
  rw [DexpMin486_eq_Dexp455]
  exact Sub471Sampler.log_Dexp455_le471_of_level hK hs

/-- Eventually `25000·H442 k < 35838·log k`: since
`H442 k = log(2k)+1 ≤ log k + 2` and `log k → ∞`, the leading
coefficient `25000 < 35838 = 198·181` wins. -/
theorem eventually_25000H442_lt486 :
    ∃ k0 : ℕ, ∀ k ≥ k0, 25000 * H442 k < 35838 * Real.log (k : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp 10)
  have hnlog : 10 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 10) hn
    rwa [Real.log_exp] at h
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos 10) hn
  refine ⟨max n 6, fun k hk => ?_⟩
  have hkn : n ≤ k := le_trans (le_max_left n 6) hk
  have hk6 : 6 ≤ k := le_trans (le_max_right n 6) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk : (10 : ℝ) ≤ Real.log (k : ℝ) := by
    refine le_trans hnlog.le ?_
    exact Real.log_le_log hn0 (by exact_mod_cast hkn)
  have hH : H442 k ≤ Real.log (k : ℝ) + 2 := by
    have h2 : Real.log (2 : ℝ) ≤ 1 := log_two_le_one442
    unfold H442
    rw [Real.log_mul (by norm_num) hkpos.ne']
    linarith [h2]
  have h53 : (25000 : ℝ) * H442 k ≤ 30000 * Real.log (k : ℝ) := by
    linarith [hH, hlogk]
  have hlogpos : (0 : ℝ) < Real.log (k : ℝ) := by linarith [hlogk]
  linarith [h53, hlogpos]

/-- **Budget fit:** at level `s ≤ 12000·H442 k`, under the explicit
mild side condition `log(C0268·2·log(2K)+1) ≤ 1000·H442 k` on the
doubling constant, eventually in `k`,
`log DexpMin486(K, 2^{-s}) < 198·log(Dd k)`
(using `log(Dd k) ≥ 181·log k`, Sub499).  I.e. an `exp(-O(H))`
accuracy `epsp = 2^{-s}` fits the `(Dd)^198` log-loss budget. -/
theorem log_DexpMin486_lt_198486 :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ {K : ℝ} {s : ℕ}, 1 ≤ K →
      (s : ℝ) ≤ 12000 * H442 k →
      Real.log (C0268 * 2 * Real.log (2 * K) + 1) ≤ 1000 * H442 k →
      Real.log (DexpMin486 K (((2 : ℝ) ^ s)⁻¹)) <
        198 * Real.log (Sub69MdblBound.Dd k) := by
  obtain ⟨k0, hk0⟩ := eventually_25000H442_lt486
  refine ⟨max k0 1, fun k hk K s hK hs hlogK => ?_⟩
  have hk0k : k0 ≤ k := le_trans (le_max_left k0 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right k0 1) hk
  have hle := log_DexpMin486_le (k := k) hK hs
  have hDd := Sub499Sampler.log_Dd_ge485 hk1
  have hH := hk0 k hk0k
  have h198 : 35838 * Real.log (k : ℝ) ≤
      198 * Real.log (Sub69MdblBound.Dd k) := by linarith [hDd]
  linarith [hle, hlogK, hH, h198]

#print axioms sum_char_bohr_eq_zero486
#print axioms relCoeff_bohr_eq_zero486
#print axioms avgWeight_bohr_eq_two486
#print axioms convExp_ind_bohr_add_ker486
#print axioms avgDefect_eq486
#print axioms sum_out_weighted_le486
#print axioms sum_out_weighted_bohr_L_eq_zero486
#print axioms not_low_bohr486
#print axioms sum_out_rel_sq_le486
#print axioms sum_out_rel_sq_eq_total_sub_span486
#print axioms span_sq_ge_of_defect486
#print axioms epsp_sq_le_iff486
#print axioms log_DexpMin486_le
#print axioms eventually_25000H442_lt486
#print axioms log_DexpMin486_lt_198486

end Erdos787Analytic.Sub504Equi
