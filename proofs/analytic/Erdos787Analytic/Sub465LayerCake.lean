import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.SamplerAssembly
import Erdos787Analytic.Sub317Sampling

/-!
# Sub464 — smoothed layer-cake τE extraction, honest form

Scratch only: `C:\Temp\opencode\sub464_layercake.lean`.
Namespace `Erdos787Analytic.Sub465LayerCake`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub464_layercake.lean`. No `lake build`,
no edits under `proofs/`.

## Verbatim inputs read in tree

* Sub462 `TauE460` (`Sub462Final.lean:187-211`), `c460 = 1/1024`
  (`:157-160`): for `B = Bohr(univ.image γ, ρ)`, `α_{X'} = |X'|/|B|`,
  `γ = |W|/|B|`,
  `min (1/16) (c460·εdev²·((|X'|/|B|)·((|G|/|B|)/(|W|/|B|)))) ≤ τE²`
  from the **unscaled deviation**
  `εdev ≤ |discNorm442 B W X' T - |B|/|G||`.
  This is *stronger* than the form proved below (see §7 algebra:
  its RHS is `c460·ε²·α_{X'}·|G|/|W|`, provedform RHS is
  `εs²·α_{X'}·δB/4` at smoothed level `εs`).
* Sub463 `tauE460` (`Sub463LayerCake.lean:740-759`): scaled deviation
  `hDevS : epss ≤ |scaledDisc455 B W X' T - 1|` plus
  `hIn : ‖inSum448 γ W X' T‖ ≤ epss/2` give
  `min (epss²·αX·δB·α_B²/4) (1/16) ≤ τE²`, `α_B = |B|/|G|`.
* Sub463 `tauE460_unscaled` (`:889-910`): unscaled deviation
  `εu ≤ |discNorm442 B W X' T - |B|/|G||` plus
  `‖inSum448‖ ≤ (|G|/|B|)(εu/2)` give
  `min (εu²·αX·δB/4) (1/16) ≤ τE²`.  Constant `1/4` is the halving.
* Sub463 `InSum460` (`:696-700`):
  `‖inSum448 γ W X' T‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`,
  and `inSum460_of_sampler455` (`:704-708`) from `SamplerDefect455`.
* Sub463 `scaledDev460_of_trim460` (`:945-950`): trim
  `discNorm442 B W X' T ≤ 1-eps` gives scaled deviation only under
  `((|G|/|B|))·(1-eps) ≤ 1-epss`, i.e. `epss ≤ 1-(1-eps)/α_B`.
  For Bohr-thin `B` (`α_B ≪ 1`) the RHS is negative: the condition is
  **false** at produced parameters with `eps,epss > 0`.  Trim alone
  gives no deviation (`Sub456.trim455_not_implies_deviation`:
  `D = t = 1/2`, `ε = 1/2`).  **No theorem below derives a deviation
  from trim alone**; the smoothed deviation is proved from an
  *original unscaled deviation* plus a `NuHat464` defect bound.
* Sub463 layer-cake (`layercake460`, `:193-204`) and convolution
  identity (`fourierCoeff_rowMean460`, `:348-353`):
  `ĝ(χ) = (|B|/|G|)·rel_W(χ)·conj(rel_{X'}(χ))` for
  `g(x) = E_{y∈X'}1_W(x+y)/γ_W`.  §1 below wraps both verbatim.
  But Sub463 `not_sharp_transfer460` (`:1008-1015`) shows pointwise
  layer-cake domination does **not** dominate `rel_T` Fourier
  coefficients, so no `rel_T` bound is extracted from layer-cake here.
* Sub446 `discNorm442_eq442` (`Sub446Cor.lean:397-404`),
  `exists_large_relCoeff_of_deviation442` (`:473-482`),
  `cor442_proved` (`:591-619`), `norm_relCoeff_le442` (`:294-297`),
  `scalar_exists_of_mass442` / `mul_bound_of_mass442`.
* Sub453 smoothed machinery (`Sub453Coset.lean`): `nuHat452 R χ`
  (`:280-281`, `ν̂(0)=1`, `‖ν̂‖≤1`), transversal `ν̂ = 0` on
  `spanΓ∖{0}` (`nuHat_trans452_eq_zero452`, `:338-342`),
  `discSmooth452_eq452` (`:468-475`),
  `exists_large_smooth452` (`:886-947`), `cor452_of_smooth452`
  (`:952-1024`), `smoothDev_lower452` (`:692-699`),
  `inSum_coset_dev452` (`:788-798`), `exists_level452` (`:868-877`).
  Its §4b obstruction: no transversal lies in `Bohr(Γ,ρ)` unless
  `Bohr = G`, so a transversal defect is **not** supplied by sampling.
* `SamplerAssembly.exists_good_shift_set`
  (`SamplerAssembly.lean:82-93`): **there is no measure `ν`, no
  `ν̂`, and no `Spec_θ(W)` in that statement.**  Verbatim conclusion:
  `∃ b : Fin m → G, ∃ T ⊆ B0,
    (1/2)·((|D|/|D+B0|)^m) ≤ |T|/|B0| ∧
    ∀ s ∈ T, (|Bsharp|)⁻¹·∑_{x∈Bsharp}(samplerE m u D Q (b-s) x)^p ≤ ζ^p
      ∧ (∀ j, b j - s ∈ D)`.
  §8 below wraps it verbatim.  `NuHat464` in this file is therefore
  an **isolated hypothesis** on an abstract smoothing finset `R`
  (with `ν̂ = nuHat452 R`), not a consequence of `exists_good_shift_set`.
* Sub317 `lpSampling267_proved268` (`Sub317Sampling.lean:1905-1907`),
  verbatim type wrapped in §8: `LpSampling267 … p epsp K C0268 Dexp kk`
  at `C0268 = 4096001`.  It is a tuple-translate `Lp` defect, not a
  `ν̂` bound on a spectrum.

## What is proved here

1. **Defect bound from `NuHat464`** (`defect464_scaled_le`):
   if `‖ν̂_R χ - 1‖ ≤ eps_s` on `Spec` and `‖rel_W χ‖ ≤ θ` off `Spec`,
   then `‖ν̂_R χ - 1‖·‖rel_W χ‖ ≤ eps_s + 2θ` for *every* `χ`
   (off `Spec` use `‖ν̂-1‖ ≤ 2`), hence in scaled units
   `(|G|/|B|)·|D_R - D| ≤ (eps_s+2θ)·|G|/√(|T||X'|)`.
2. **Smoothed deviation from original deviation**
   (`smoothedDev464_of_dev464_NuHat464`): original unscaled deviation
   `ε0 ≤ |D - |B|/|G||` plus defect choice
   `(eps_s+2θ)·|G|/√(|T||X'|) ≤ (|G|/|B|)(ε0/2)` give
   `ε0/2 ≤ |D_R - |B|/|G||`.  (Trim supplies neither ingredient.)
3. **Smoothed in-span bound** (`inSumSmooth464_le_of_InSum464_NuHat464`):
   `‖inSumSmooth‖ ≤ ‖inSum448‖ + (eps_s+2θ)·|G|/√(|T||X'|)`, where
   `InSum464` is `InSum460` verbatim at level `s`.
4. **Main extraction `tauE464`**: smoothed deviation at level `εs`
   plus smoothed in-span bound `‖inSumSmooth‖ ≤ (|G|/|B|)(εs/2)`
   give an active `χ ∉ spanΓ` and `τE = min ‖rel_W χ‖ (1/4)` with
   `min (εs²·αX·δB/4) (1/16) ≤ τE²` — the Sub463 `tauE460_unscaled`
   form (`1/4` from halving), with `inSum448/outSum448` replaced by
   their `ν̂`-weighted smoothed analogues.  Proof: split
   `D_R = α_B(1 + inSmooth + outSmooth)`, halve, then
   Sub453 `exists_large_smooth452` (which undoes `ν̂` by `‖ν̂‖≤1`)
   and the Sub446 density substitution.
5. **Assembly `tauE464_of_dev464_InSum460_NuHat464`**: original
   deviation `ε0`, `NuHat464` with both defect and `InSum460` level
   at `(|G|/|B|)(ε0/8)` in scaled units, give the conclusion at
   smoothed level `εs = ε0/2`:
   `min (((ε0/2)²·αX·δB)/4) (1/16) ≤ τE²`.

## Remaining hypotheses (exact, isolated)

* `NuHat464 R W Spec eps_s θ` (§2): `R` nonempty, `0 ≤ eps_s`,
  `0 ≤ θ`, `∀χ∈Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s`,
  `∀χ∉Spec, ‖relCoeff264 W χ‖ ≤ θ`.  Not in `SamplerAssembly`.
* `InSum464 γ W X' T s := InSum460 γ W X' T s` (Sub463 verbatim),
  supplied in tree only modulo `SamplerDefect455` (c)+(d) via
  `inSum460_of_sampler455` (Sub456 `inSum_norm_le455`).
* Original unscaled deviation `ε0 ≤ |discNorm442 B W X' T - |B|/|G||`
  in the assembly theorem (equivalently `SmoothedDeviation464` at
  level `εs` in `tauE464`).  Trim `D ≤ 1-eps` does not give it.

`TauE460` (Sub462) is **not** proved here: its RHS is stronger than
the proved form by the factor computed in §7 / the report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub463LayerCake
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub465LayerCake

set_option maxHeartbeats 1600000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Layer-cake and convolution identity, verbatim wrappers -/

/-- Layer-cake pointwise, verbatim `Sub463LayerCake.layercake460`
(`Sub463LayerCake.lean:193-195`).  Applied below only as a wrapper:
`not_sharp_transfer460` blocks transferring it to `rel_T`. -/
theorem layercake464 {g : G → ℝ} {T : Finset G} {eps : ℝ} (heps : 0 < eps)
    (hT : ∀ x ∈ T, g x ≤ 1 - eps) (x : G) :
    indReal460 T x ≤ posPart460 (1 - g x) / eps :=
  Erdos787Analytic.Sub463LayerCake.layercake460 heps hT x

/-- Convolution identity, verbatim
`Sub463LayerCake.fourierCoeff_rowMean460` (`Sub463LayerCake.lean:348-353`):
`ĝ(χ) = (|B|/|G|)·rel_W(χ)·conj(rel_{X'}(χ))`. -/
theorem ghat464 {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (χ : AddChar G ℂ) :
    fourierCoeff (rowMeanFun460 B W X') χ =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 X' χ) :=
  Erdos787Analytic.Sub463LayerCake.fourierCoeff_rowMean460 hB hW hX' χ

/-- Trim alone gives no deviation (verbatim existence statement of
`Sub456OutSpan.trim455_not_implies_deviation`, `Sub456OutSpan.lean:230-233`). -/
theorem trim464_not_implies_deviation :
    ∃ D t ε : ℝ, 0 < ε ∧ D ≤ 1 - ε ∧ ¬ ε ≤ |D - t| :=
  Erdos787Analytic.Sub456OutSpan.trim455_not_implies_deviation

/-- Scaled deviation from trim **only under** the extra scale condition
verbatim from `Sub463LayerCake.scaledDev460_of_trim460`
(`Sub463LayerCake.lean:945-950`).  At Bohr-thin `B` the condition
`((|G|/|B|))·(1-eps) ≤ 1-epss` cannot hold for `eps,epss > 0` when
`|G|/|B| > 1/(1-eps)`; it is recorded, not used. -/
theorem scaledDev464_of_trim464 {B W X' T : Finset G} {eps epss : ℝ}
    (hB : B.Nonempty)
    (htrim : discNorm442 B W X' T ≤ 1 - eps)
    (hscale : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - eps) ≤
      1 - epss) :
    epss ≤ |scaledDisc455 B W X' T - 1| :=
  Erdos787Analytic.Sub463LayerCake.scaledDev460_of_trim460 hB htrim hscale

/-! ## §2. `NuHat464`, `InSum464`, smoothed sums, smoothed deviation -/

/-- **`NuHat464`:** `ν̂`-bound for the abstract smoothing finset `R`
(`ν̂ = nuHat452 R`, Sub453 `:280-281`), split at an arbitrary finite
`Spec ⊆ AddChar G ℂ`: `‖ν̂(χ)-1‖ ≤ eps_s` on `Spec`, and
`‖rel_W(χ)‖ ≤ θ` off `Spec`.  This is **not** a statement in
`SamplerAssembly.exists_good_shift_set` (see §8); it is the isolated
Fourier hypothesis the defect bound actually needs. -/
def NuHat464 (R W : Finset G) (Spec : Finset (AddChar G ℂ))
    (eps_s θ : ℝ) : Prop :=
  R.Nonempty ∧ 0 ≤ eps_s ∧ 0 ≤ θ ∧
    (∀ χ ∈ Spec, ‖nuHat452 R χ - 1‖ ≤ eps_s) ∧
    (∀ χ ∉ Spec, ‖relCoeff264 W χ‖ ≤ θ)

/-- **`InSum464`:** `Sub463LayerCake.InSum460` verbatim
(`Sub463LayerCake.lean:696-700`):
`‖inSum448 γ W X' T‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`. -/
noncomputable def InSum464 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  Erdos787Analytic.Sub463LayerCake.InSum460 γ W X' T s

/-- `InSum464` from `SamplerDefect455` at level `s`, verbatim
`Sub463LayerCake.inSum460_of_sampler455` (Sub456 `inSum_norm_le455`). -/
theorem inSum464_of_sampler455 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hSamp : SamplerDefect455 γ ρ W X' T K) (s : ℕ) :
    InSum464 γ W X' T s :=
  Erdos787Analytic.Sub463LayerCake.inSum460_of_sampler455 hX' hT hSamp s

/-- Smoothed in-span sum: `∑_{χ∈spanΓ∖{0}} ν̂_R(χ)·term448(χ)`
(Sub453 `outSumSmooth452` analogue on the span). -/
noncomputable def inSumSmooth464 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (R W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0, nuHat452 R χ * term448 W X' T χ

/-- **`SmoothedDeviation464`:** unscaled smoothed deviation at level
`εs`, trivial term `|B|/|G|` (not `1`; `1` is the scaled trivial term). -/
def SmoothedDeviation464 (B W X' T R : Finset G) (εs : ℝ) : Prop :=
  εs ≤ |discSmooth452 B W X' T R -
    (B.card : ℝ) / (Fintype.card G : ℝ)|

/-! ## §3. Pointwise `ν̂` bound and the smoothed defect -/

/-- Pointwise key bound: `‖ν̂_R χ - 1‖·‖rel_W χ‖ ≤ eps_s + 2θ` for all
`χ`.  On `Spec`: factor `≤ eps_s·1` (`Sub446Cor.norm_relCoeff_le442`).
Off `Spec`: `‖ν̂-1‖ ≤ ‖ν̂‖+1 ≤ 2` (`nuHat452_norm_le_one452`) times
`‖rel_W‖ ≤ θ`. -/
theorem norm_nuHat_sub_one_mul_rel_le464 {R W : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (hNu : NuHat464 R W Spec eps_s θ) (hW : W.Nonempty)
    (χ : AddChar G ℂ) :
    ‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖ ≤ eps_s + 2 * θ := by
  obtain ⟨hR, heps, hθ, hSpec, hoff⟩ := hNu
  have hrel1 : ‖relCoeff264 W χ‖ ≤ 1 := norm_relCoeff_le442 hW χ
  have hsub2 : ‖nuHat452 R χ - 1‖ ≤ 2 := by
    calc ‖nuHat452 R χ - 1‖ ≤ ‖nuHat452 R χ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          gcongr
          · exact nuHat452_norm_le_one452 hR χ
          · simp
      _ = 2 := by norm_num
  by_cases hχ : χ ∈ Spec
  · calc ‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖
        ≤ eps_s * 1 :=
          mul_le_mul (hSpec χ hχ) hrel1 (norm_nonneg _) heps
      _ ≤ eps_s + 2 * θ := by linarith [heps, hθ]
  · calc ‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖
        ≤ 2 * θ :=
          mul_le_mul hsub2 (hoff χ hχ) (norm_nonneg _) (by norm_num)
      _ ≤ eps_s + 2 * θ := by linarith [heps, hθ]

/-- Norm of a `term448`: `‖term448 W X' T χ‖ =
‖rel_T χ‖·‖rel_{X'} χ‖·‖rel_W χ‖`. -/
theorem norm_term448464 {W X' T : Finset G} (χ : AddChar G ℂ) :
    ‖term448 W X' T χ‖ =
      ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ * ‖relCoeff264 W χ‖ := by
  simp [term448, mul_assoc]

/-- **Smoothed defect bound (scaled):**
`(|G|/|B|)·|D_R - D| ≤ (eps_s+2θ)·(|G|/√(|T||X'|))` from `NuHat464`.
Proof: `discSmooth452_eq452` minus `discNorm442_eq442`, pointwise
bound above, triangle inequality, spectral mass
`BohrSets.sum_norm_mul_norm_fourier_le`. -/
theorem defect464_scaled_le {B W X' T R : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hNu : NuHat464 R W Spec eps_s θ) :
    ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        |discSmooth452 B W X' T R - discNorm442 B W X' T| ≤
      (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  classical
  obtain ⟨hR, heps, hθ, hSpec, hoff⟩ := hNu
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hcoeffnn : (0 : ℝ) ≤ eps_s + 2 * θ := by linarith [heps, hθ]
  set Sdiff : ℂ := ∑ χ, (nuHat452 R χ - 1) * term448 W X' T χ with hSdef
  have hSsum : (∑ χ, nuHat452 R χ * relCoeff264 W χ *
        (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ)) -
      (∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ)) = Sdiff := by
    rw [hSdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [term448_eq448]
    ring
  have hdiff : (((discSmooth452 B W X' T R - discNorm442 B W X' T : ℝ)) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) * Sdiff := by
    rw [Complex.ofReal_sub, discSmooth452_eq452 hB hW hX' hT hR,
      discNorm442_eq442 hB hW hX' hT, ← mul_sub, hSsum]
  have hnormdiff : |discSmooth452 B W X' T R - discNorm442 B W X' T| =
      ((B.card : ℝ) / (Fintype.card G : ℝ)) * ‖Sdiff‖ := by
    have h := congrArg Norm.norm hdiff
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [norm_mul] at h
    have hpre : ‖((B.card : ℂ) / (Fintype.card G : ℂ))‖ =
        (B.card : ℝ) / (Fintype.card G : ℝ) := by simp
    rw [hpre] at h
    exact h
  have hSle : ‖Sdiff‖ ≤ (eps_s + 2 * θ) *
      ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
    have hNu' : NuHat464 R W Spec eps_s θ := ⟨hR, heps, hθ, hSpec, hoff⟩
    calc ‖Sdiff‖ ≤ ∑ χ, ‖(nuHat452 R χ - 1) * term448 W X' T χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ, (eps_s + 2 * θ) *
            (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul, norm_term448464]
          have hpt := norm_nuHat_sub_one_mul_rel_le464 hNu' hW χ
          have heq : ‖nuHat452 R χ - 1‖ *
                (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ *
                  ‖relCoeff264 W χ‖) =
              (‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖) *
                (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hpt
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (eps_s + 2 * θ) *
            (∑ χ, ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
          rw [Finset.mul_sum]
      _ ≤ (eps_s + 2 * θ) *
            ((Fintype.card G : ℝ) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_norm_mul_norm_fourier_le hT hX')
            hcoeffnn
  rw [hnormdiff]
  have heq : ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        (((B.card : ℝ) / (Fintype.card G : ℝ)) * ‖Sdiff‖) = ‖Sdiff‖ := by
    field_simp [hBpos.ne', hNpos.ne']
  rw [heq]
  exact hSle

/-- **Smoothed deviation from original deviation + `NuHat464` defect:**
if `ε0 ≤ |D - |B|/|G||` and the scaled defect choice
`(eps_s+2θ)·(|G|/√(|T||X'|)) ≤ (|G|/|B|)(ε0/2)` holds, then
`ε0/2 ≤ |D_R - |B|/|G||` (`SmoothedDeviation464` at `ε0/2`).
Via Sub453 `smoothDev_lower452`.  Trim is not used. -/
theorem smoothedDev464_of_dev464_NuHat464 {B W X' T R : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hNu : NuHat464 R W Spec eps_s θ)
    (hε0 : 0 < ε0)
    (hDev0 : ε0 ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|)
    (hchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 2)) :
    ε0 / 2 ≤ |discSmooth452 B W X' T R -
      (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hGBpos : (0 : ℝ) < (Fintype.card G : ℝ) / (B.card : ℝ) :=
    div_pos hNpos hBpos
  have hdef_scaled := defect464_scaled_le hB hW hX' hT hNu
  have hdef_le : |discSmooth452 B W X' T R - discNorm442 B W X' T| ≤
      ε0 / 2 := by
    have hle : ((Fintype.card G : ℝ) / (B.card : ℝ)) *
          |discSmooth452 B W X' T R - discNorm442 B W X' T| ≤
        ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 2) :=
      le_trans hdef_scaled hchoice
    exact le_of_mul_le_mul_left hle hGBpos
  have h := smoothDev_lower452 hDev0 hdef_le
  have heq : ε0 - ε0 / 2 = ε0 / 2 := by ring
  rwa [heq] at h

/-! ## §4. Smoothed in-span bound from `InSum464` + `NuHat464` -/

/-- `‖inSumSmooth‖ ≤ ‖inSum448‖ + (eps_s+2θ)·|G|/√(|T||X'|)`:
split off `inSum448`, bound the difference sum over `spanΓ∖{0}` by
the pointwise `NuHat464` bound and spectral mass over `univ`. -/
theorem inSumSmooth464_le_of_InSum464_NuHat464 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {W X' T R : Finset G}
    {Spec : Finset (AddChar G ℂ)} {eps_s θ : ℝ}
    (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hNu : NuHat464 R W Spec eps_s θ) :
    ‖inSumSmooth464 γ R W X' T‖ ≤ ‖inSum448 γ W X' T‖ +
      (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
  obtain ⟨hR, heps, hθ, hSpec, hoff⟩ := hNu
  have hNu' : NuHat464 R W Spec eps_s θ := ⟨hR, heps, hθ, hSpec, hoff⟩
  have hcoeffnn : (0 : ℝ) ≤ eps_s + 2 * θ := by linarith [heps, hθ]
  have hdiffEq : inSumSmooth464 γ R W X' T - inSum448 γ W X' T =
      ∑ χ ∈ (spanChars268 γ).erase 0,
        (nuHat452 R χ - 1) * term448 W X' T χ := by
    unfold inSumSmooth464 inSum448
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hdiffle : ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ ≤
      (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
    rw [hdiffEq]
    calc ‖∑ χ ∈ (spanChars268 γ).erase 0,
            (nuHat452 R χ - 1) * term448 W X' T χ‖
        ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
            ‖(nuHat452 R χ - 1) * term448 W X' T χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ (spanChars268 γ).erase 0,
            (eps_s + 2 * θ) *
              (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul, norm_term448464]
          have hpt := norm_nuHat_sub_one_mul_rel_le464 hNu' hW χ
          have heq : ‖nuHat452 R χ - 1‖ *
                (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖ *
                  ‖relCoeff264 W χ‖) =
              (‖nuHat452 R χ - 1‖ * ‖relCoeff264 W χ‖) *
                (‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hpt
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (eps_s + 2 * θ) *
            (∑ χ ∈ (spanChars268 γ).erase 0,
              ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) := by
          rw [Finset.mul_sum]
      _ ≤ (eps_s + 2 * θ) *
            ((Fintype.card G : ℝ) /
              Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeffnn
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.erase_subset 0 _).trans (Finset.subset_univ _)) ?_) ?_
          · intro χ _ _
            exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
          · exact sum_norm_mul_norm_fourier_le hT hX'
  have heq : inSumSmooth464 γ R W X' T =
      inSum448 γ W X' T +
        (inSumSmooth464 γ R W X' T - inSum448 γ W X' T) := by
    simp
  have htri : ‖inSumSmooth464 γ R W X' T‖ ≤
      ‖inSum448 γ W X' T‖ +
        ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ := by
    calc ‖inSumSmooth464 γ R W X' T‖
        = ‖inSum448 γ W X' T +
            (inSumSmooth464 γ R W X' T - inSum448 γ W X' T)‖ :=
          congrArg Norm.norm heq
      _ ≤ ‖inSum448 γ W X' T‖ +
            ‖inSumSmooth464 γ R W X' T - inSum448 γ W X' T‖ :=
          norm_add_le _ _
  exact le_trans htri (add_le_add le_rfl hdiffle)

/-! ## §5. Smoothed split identity and norm -/

/-- Smoothed split: `D_R = (|B|/|G|)·(1 + inSumSmooth + outSumSmooth)`.
General-`R` analogue of Sub453 `discSmooth_trans452_eq452`
(which is the `R = trans452 γ` case, in-span killed). -/
theorem discSmooth464_split {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T R : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty) :
    ((discSmooth452 B W X' T R : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        (1 + inSumSmooth464 γ R W X' T +
          outSumSmooth452 γ R W X' T) := by
  classical
  rw [discSmooth452_eq452 hB hW hX' hT hR]
  congr 1
  have hterm : ∀ χ : AddChar G ℂ,
      nuHat452 R χ * relCoeff264 W χ *
          (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) =
        nuHat452 R χ * term448 W X' T χ := by
    intro χ
    rw [term448_eq448]
    ring
  have hsumterm : (∑ χ, nuHat452 R χ * relCoeff264 W χ *
        (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ)) =
      ∑ χ, nuHat452 R χ * term448 W X' T χ :=
    Finset.sum_congr rfl fun χ _ => hterm χ
  rw [hsumterm]
  have hpart : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ),
          nuHat452 R χ * term448 W X' T χ) +
        outSumSmooth452 γ R W X' T =
      ∑ χ, nuHat452 R χ * term448 W X' T χ := by
    unfold outSumSmooth452
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ)
      (fun χ => nuHat452 R χ * term448 W X' T χ)]
  have h0span : (0 : AddChar G ℂ) ∈ spanChars268 γ := by
    rw [mem_spanChars268]
    intro y _hy
    simp
  have hspan : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ),
          nuHat452 R χ * term448 W X' T χ) =
      1 + inSumSmooth464 γ R W X' T := by
    have hfilter : Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∈ spanChars268 γ) = spanChars268 γ := by
      ext χ
      simp [spanChars268]
    rw [hfilter]
    have h2 : nuHat452 R 0 * term448 W X' T 0 +
          (∑ χ ∈ (spanChars268 γ).erase 0,
            nuHat452 R χ * term448 W X' T χ) =
        ∑ χ ∈ spanChars268 γ, nuHat452 R χ * term448 W X' T χ :=
      Finset.add_sum_erase _ _ h0span
    have h0val : nuHat452 R 0 * term448 W X' T 0 = 1 := by
      simp [nuHat452_zero452 hR, term448, relCoeff264_zero hW,
        relCoeff264_zero hT, relCoeff264_zero hX']
    unfold inSumSmooth464
    rw [← h2, h0val]
  rw [← hpart, hspan]

/-- Norm identity: `‖inSmooth + outSmooth‖ =
(|G|/|B|)·|D_R - |B|/|G||`. -/
theorem norm_in_add_out_smooth464 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T R : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty) :
    ‖inSumSmooth464 γ R W X' T + outSumSmooth452 γ R W X' T‖ =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        |discSmooth452 B W X' T R -
          (B.card : ℝ) / (Fintype.card G : ℝ)| := by
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have heq := discSmooth464_split (γ := γ) hB hW hX' hT hR
  have hout : inSumSmooth464 γ R W X' T + outSumSmooth452 γ R W X' T =
      (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
        (((discSmooth452 B W X' T R : ℝ) : ℂ) -
          (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
    have h1 : (1 : ℂ) + inSumSmooth464 γ R W X' T +
          outSumSmooth452 γ R W X' T =
        (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
          ((discSmooth452 B W X' T R : ℝ) : ℂ) := by
      rw [heq]
      field_simp [hBc, hNc]
    calc inSumSmooth464 γ R W X' T + outSumSmooth452 γ R W X' T
        = (1 + inSumSmooth464 γ R W X' T +
            outSumSmooth452 γ R W X' T) - 1 := by ring
      _ = (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
            (((discSmooth452 B W X' T R : ℝ) : ℂ) -
              (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
          rw [h1]
          field_simp [hBc, hNc]
  rw [hout, norm_mul]
  have hpre : ‖((Fintype.card G : ℂ)) / ((B.card : ℂ))‖ =
      (Fintype.card G : ℝ) / (B.card : ℝ) := by simp
  have hsub : (((discSmooth452 B W X' T R : ℝ) : ℂ) -
        (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) =
      (((discSmooth452 B W X' T R -
        (B.card : ℝ) / (Fintype.card G : ℝ) : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hpre, hsub, Complex.norm_real, Real.norm_eq_abs]

/-! ## §6. Main extraction `tauE464` -/

/-- **τE extraction at smoothed level (`tauE464`), exact constants.**
From `SmoothedDeviation464` at level `εs`
(`εs ≤ |D_R - |B|/|G||`, `B = Bohr(univ.image γ, ρ)`) and the smoothed
in-span bound `‖inSumSmooth464‖ ≤ (|G|/|B|)(εs/2)`, there is an active
`χ ∉ spanΓ` and `τE = min ‖rel_W χ‖ (1/4)` with

`min (εs²·αX·δB/4) (1/16) ≤ τE²`

(the Sub463 `tauE460_unscaled` form, constant `1/4` from halving
the smoothed deviation between in- and out-of-span; the weighted
`ν̂` in `outSumSmooth452` is undone by `‖ν̂‖ ≤ 1` inside Sub453
`exists_large_smooth452`). -/
theorem tauE464 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T R : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hR : R.Nonempty)
    {αX δB εs : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hεs : 0 < εs)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevSm : SmoothedDeviation464
      (bohrSet (Finset.univ.image γ) ρ) W X' T R εs)
    (hInSm : ‖inSumSmooth464 γ R W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εs / 2)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εs ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hGBnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) / (B.card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  -- Halving: smoothed deviation is at least half out-of-span.
  have hnormid := norm_in_add_out_smooth464 (γ := γ) hBne hW hX' hT hR
  have hDevScaled : ((Fintype.card G : ℝ) / (B.card : ℝ)) * εs ≤
      ‖inSumSmooth464 γ R W X' T + outSumSmooth452 γ R W X' T‖ := by
    rw [hnormid]
    exact mul_le_mul_of_nonneg_left hDevSm hGBnn
  have htri : ‖inSumSmooth464 γ R W X' T +
        outSumSmooth452 γ R W X' T‖ ≤
      ‖inSumSmooth464 γ R W X' T‖ +
        ‖outSumSmooth452 γ R W X' T‖ := norm_add_le _ _
  have houtge : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (εs / 2) ≤
      ‖outSumSmooth452 γ R W X' T‖ := by
    have heq : ((Fintype.card G : ℝ) / (B.card : ℝ)) * εs =
        ((Fintype.card G : ℝ) / (B.card : ℝ)) * (εs / 2) +
          ((Fintype.card G : ℝ) / (B.card : ℝ)) * (εs / 2) := by ring
    linarith [hDevScaled, htri, hInSm, heq]
  -- Weighted extraction (Sub453), then density substitution.
  obtain ⟨χ, hχout, hmul⟩ := exists_large_smooth452 hBne hW hX' hT hR
    (show (0 : ℝ) ≤ εs / 2 by linarith [hεs.le]) hsout houtge
  have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact hχout (mem_spanChars268.mpr hcon)
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hαB : αX * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (αX * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδ.le hBpos.le) hX'pos.le
  have hε'2nn : (0 : ℝ) ≤ (εs / 2) ^ 2 := sq_nonneg _
  have hprodε : (((εs / 2) ^ 2 * αX * δB)) * (B.card : ℝ) ^ 2 ≤
      (εs / 2) ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by
    calc ((εs / 2) ^ 2 * αX * δB) * (B.card : ℝ) ^ 2
        = (εs / 2) ^ 2 * ((αX * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by
          ring
      _ ≤ (εs / 2) ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hε'2nn
      _ = (εs / 2) ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
  have hrelbound : (εs / 2) ^ 2 * αX * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hle : ((εs / 2) ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodε ?_
      calc (εs / 2) ^ 2 * ((T.card : ℝ) * (X'.card : ℝ))
          ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hmul
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  have hrelbound4 : εs ^ 2 * αX * δB / 4 ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have heq : εs ^ 2 * αX * δB / 4 = (εs / 2) ^ 2 * αX * δB := by ring
    rw [heq]
    exact hrelbound
  have hpos2 : (0 : ℝ) < εs ^ 2 * αX * δB / 4 := by
    have h1 : (0 : ℝ) < εs ^ 2 * αX * δB :=
      mul_pos (mul_pos (pow_pos hεs 2) hα) hδ
    linarith [h1]
  have hrelpos : 0 < ‖relCoeff264 W χ‖ := by
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hrelbound4
    simp at hrelbound4
    linarith
  refine ⟨χ, min ‖relCoeff264 W χ‖ (1 / 4), hχout, hact,
    lt_min hrelpos (by norm_num), min_le_right _ _, min_le_left _ _, ?_⟩
  rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact le_trans (min_le_left _ _) hrelbound4
  · rw [min_eq_right hle]
    calc min (εs ^ 2 * αX * δB / 4) (1 / 16 : ℝ) ≤ 1 / 16 :=
          min_le_right _ _
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num

/-- **Assembly (`tauE464_of_dev464_InSum460_NuHat464`).**  Original
unscaled deviation `ε0`, `NuHat464`, `InSum464` at level `s` with
level choice `(2·2^{-s})·M ≤ (|G|/|B|)(ε0/8)`, and defect choice
`(eps_s+2θ)·M ≤ (|G|/|B|)(ε0/8)` (`M = |G|/√(|T||X'|)`) give the
`tauE464` conclusion at smoothed level `εs = ε0/2`:
`min (((ε0/2)²·αX·δB)/4) (1/16) ≤ τE²`.
No trim, layer-cake, or `SamplerAssembly` input is used. -/
theorem tauE464_of_dev464_InSum460_NuHat464 {r : ℕ}
    {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T R : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {Spec : Finset (AddChar G ℂ)} {eps_s θ ε0 αX δB : ℝ}
    (hNu : NuHat464 R W Spec eps_s θ)
    (hα : 0 < αX) (hδ : 0 < δB) (hε0 : 0 < ε0)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev0 : ε0 ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (s : ℕ) (hInSum : InSum464 γ W X' T s)
    (hlevel : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8))
    (hdefchoice : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (ε0 / 8)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (((ε0 / 2) ^ 2 * αX * δB) / 4) (1 / 16) ≤ τE ^ 2 := by
  classical
  obtain ⟨hR, heps, hθ, hSpec, hoff⟩ := hNu
  have hNu' : NuHat464 R W Spec eps_s θ := ⟨hR, heps, hθ, hSpec, hoff⟩
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hGBnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) / (B.card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  -- Smoothed deviation at ε0/2 (defect choice is at ε0/8 ≤ ε0/2).
  have hchoice2 : (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 2) := by
    refine le_trans hdefchoice ?_
    have hle : ε0 / 8 ≤ ε0 / 2 := by linarith [hε0.le]
    exact mul_le_mul_of_nonneg_left hle hGBnn
  have hDevSm : ε0 / 2 ≤ |discSmooth452 B W X' T R -
      (B.card : ℝ) / (Fintype.card G : ℝ)| :=
    smoothedDev464_of_dev464_NuHat464 hBne hW hX' hT hNu' hε0 hDev0
      hchoice2
  -- Smoothed in-span bound at (|G|/|B|)((ε0/2)/2) = (|G|/|B|)(ε0/4).
  have hIn448 : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) :=
    le_trans hInSum hlevel
  have hInSm : ‖inSumSmooth464 γ R W X' T‖ ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * ((ε0 / 2) / 2) := by
    have hle := inSumSmooth464_le_of_InSum464_NuHat464 (γ := γ) hW hX' hT hNu'
    have heq : ((Fintype.card G : ℝ) / (B.card : ℝ)) * ((ε0 / 2) / 2) =
        ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) +
          ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) := by ring
    rw [heq]
    exact le_trans hle (add_le_add hIn448 hdefchoice)
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    tauE464 hρ0 hW hX' hT hR hα hδ (show (0 : ℝ) < ε0 / 2 by linarith [hε0])
      hX'dens hδdens hsout hDevSm hInSm
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have heq : (ε0 / 2) ^ 2 * αX * δB / 4 =
      ((ε0 / 2) ^ 2 * αX * δB) / 4 := by ring
  rwa [heq] at hbound

/-! ## §6b. Choice of parameters and the transversal variant -/

/-- Density-based defect choice: if
`eps_s + 2θ ≤ (ε0/8)·√(αX·δB)` then the scaled defect choice
`(eps_s+2θ)·(|G|/√(|T||X'|)) ≤ (|G|/|B|)(ε0/8)` holds, via Sub453
`sqrt_card_div452_ge` (`√(αX·δB) ≤ √(|T||X'|)/|B|`). -/
theorem defect_choice464_of_density_choice {B X' T : Finset G}
    {αX δB ε0 eps_s θ : ℝ}
    (hB : B.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hα0 : 0 ≤ αX) (hδ0 : 0 ≤ δB) (hε0 : 0 ≤ ε0)
    (hαdens : αX ≤ (X'.card : ℝ) / (B.card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) / (B.card : ℝ))
    (hchoice : eps_s + 2 * θ ≤ (ε0 / 8) * Real.sqrt (αX * δB)) :
    (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hprodpos : (0 : ℝ) < (T.card : ℝ) * (X'.card : ℝ) :=
    mul_pos (by exact_mod_cast Finset.card_pos.mpr hT)
      (by exact_mod_cast Finset.card_pos.mpr hX')
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    Real.sqrt_pos.mpr hprodpos
  have hsqrtge := sqrt_card_div452_ge hBpos hα0 hδ0 hαdens hδdens
  have h1 : eps_s + 2 * θ ≤
      (ε0 / 8) * (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
        (B.card : ℝ)) :=
    le_trans hchoice
      (mul_le_mul_of_nonneg_left hsqrtge (by linarith [hε0]))
  calc (eps_s + 2 * θ) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))
      ≤ ((ε0 / 8) * (Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) /
          (B.card : ℝ))) *
          ((Fintype.card G : ℝ) /
            Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) :=
        mul_le_mul_of_nonneg_right h1
          (div_nonneg hNpos.le hsqrtpos.le)
    _ = ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) := by
        field_simp [hsqrtpos.ne', hBpos.ne']

/-- Level choice for `InSum464` at `ε0/8`, from Sub453
`exists_level452` (`Cγ = 2·M`, `M = |G|/√(|T||X'|)`) — existence of
`s` only; any `s = O(H)` bound is parameter bookkeeping in the
report, exactly as in Sub453 (`exists_level452`, `:863-867`). -/
theorem exists_level464 {T X' : Finset G} {B : Finset G} {ε0 : ℝ}
    (hB : B.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hε0 : 0 < ε0) :
    ∃ s : ℕ, (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hprodpos : (0 : ℝ) < (T.card : ℝ) * (X'.card : ℝ) :=
    mul_pos (by exact_mod_cast Finset.card_pos.mpr hT)
      (by exact_mod_cast Finset.card_pos.mpr hX')
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) :=
    div_pos hNpos (Real.sqrt_pos.mpr hprodpos)
  obtain ⟨s, hs⟩ := exists_level452
    (Cγ := 2 * ((Fintype.card G : ℝ) /
      Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))))
    (t := ((Fintype.card G : ℝ) / (B.card : ℝ)) * (ε0 / 8))
    (by positivity) (by positivity)
  refine ⟨s, ?_⟩
  have heq : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) =
      (2 * ((Fintype.card G : ℝ) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) *
        (((2 : ℝ) ^ s)⁻¹) := by ring
  rwa [heq]

/-- **Transversal variant (`tauE464_transversal`).**  For
`R = trans452 γ` the in-span smoothed sum is `0` exactly
(Sub453 `discSmooth_trans452_eq452`), so no `InSum464` or `NuHat464`
is needed — but the defect hypothesis
`|discSmooth452 … (trans452 γ) - discNorm442 …| ≤ Δ ≤ ε0/2` is the
isolated Sub453 §4b gap (no transversal in a proper Bohr set).
Conclusion at the *original* level: `min (ε0²·αX·δB/4) (1/16) ≤ τE²`
via Sub453 `cor452_of_smoothDev452` at `ε0 - Δ ≥ ε0/2`. -/
theorem tauE464_transversal {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    {αX δB ε0 Δ : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hε0 : 0 < ε0)
    (hΔε : Δ < ε0) (hΔhalf : Δ ≤ ε0 / 2)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev0 : ε0 ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (hdef : |discSmooth452 (bohrSet (Finset.univ.image γ) ρ) W X' T
        (trans452 γ) -
      discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T| ≤ Δ) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (ε0 ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 ∧
      W.Nonempty ∧ W ⊆ bohrSet (Finset.univ.image γ) ρ := by
  obtain ⟨χ, τE, hact, hτpos, hτ14, hτle, hbound, hWne, hWsub'⟩ :=
    cor452_of_smoothDev452 hρ0 hW hX' hT hWsub hα hδ hΔε
      hX'dens hδdens hsout hDev0 hdef
  refine ⟨χ, τE, hact, hτpos, hτ14, hτle, ?_, hWne, hWsub'⟩
  have hαδnn : (0 : ℝ) ≤ αX * δB := mul_nonneg hα.le hδ.le
  have hge : ε0 / 2 ≤ ε0 - Δ := by linarith [hΔhalf]
  have hsq : (ε0 / 2) ^ 2 ≤ (ε0 - Δ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hε0.le]) hge 2
  have hmono : ε0 ^ 2 * αX * δB / 4 ≤ (ε0 - Δ) ^ 2 * αX * δB := by
    have heq : ε0 ^ 2 * αX * δB / 4 = (ε0 / 2) ^ 2 * (αX * δB) := by ring
    rw [heq]
    have heq2 : (ε0 - Δ) ^ 2 * αX * δB = (ε0 - Δ) ^ 2 * (αX * δB) := by
      ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hsq hαδnn
  exact le_trans (min_le_min hmono le_rfl) hbound

/-! ## §7. `TauE460` (Sub462) algebra: why it is stronger -/

/-- Algebra for the Sub462 `TauE460` RHS (`Sub462Final.lean:204-211`):
with `α_{X'} = |X'|/|B|`, `γ = |W|/|B|`,
`c460·ε²·(α_{X'}·(|G|/|B|)/γ) = c460·ε²·(|X'|/|W|)·(|G|/|B|)`.
Hence (at `ε = εs`) its ratio to the proved
`εs²·αX·δB/4` (with `αX = |X'|/|B|`) is
`4·c460/(α_W·δB)`, `α_W = |W|/|G|` — large when `α_W·δB` is small.
`TauE460` is **not** proved in this file. -/
theorem tauE460_rhs464_eq {B W X' : Finset G} {ε : ℝ}
    (hB : (B.card : ℝ) ≠ 0) (hW : (W.card : ℝ) ≠ 0) :
    c460 * ε ^ 2 *
        (((X'.card : ℝ) / (B.card : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) /
            ((W.card : ℝ) / (B.card : ℝ)))) =
      c460 * ε ^ 2 * ((X'.card : ℝ) / (W.card : ℝ)) *
        ((Fintype.card G : ℝ) / (B.card : ℝ)) := by
  field_simp [hB, hW]

/-! ## §8. Sampler verbatim wrappers (no `ν̂`/`Spec` content) -/

/-- Verbatim wrapper for `SamplerAssembly.exists_good_shift_set`
(`SamplerAssembly.lean:82-93`).  Its conclusion is a tuple `b` and
shift set `T ⊆ B0` with `samplerE` averaged bound — no smoothing
measure, no `ν̂`, no spectrum.  Hence it does not supply `NuHat464`. -/
theorem exists_good_shift_set464 {D Q B0 Bsharp : Finset G}
    (hD : D.Nonempty) (hB0 : B0.Nonempty) (hBsharp : Bsharp.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) {ζ : ℝ} (hζ : 0 < ζ)
    (hKζ : 2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p) :
    ∃ b : Fin m → G, ∃ T ⊆ B0,
      (1 / 2) * (((D.card : ℝ)) /
        (((D ×ˢ B0).image (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ) ∧
      ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤
        ζ ^ p ∧ (∀ j, b j - s ∈ D) :=
  Erdos787Analytic.exists_good_shift_set hD hB0 hBsharp hm hu0 hu1 hp hζ
    hKζ

/-- Verbatim type wrapper for Sub317 `lpSampling267_proved268`
(`Sub317Sampling.lean:1905-1907`): `LpSampling267` at
`C0268 = 4096001`.  A tuple-translate `Lp` defect, not a `ν̂` bound. -/
theorem lpSampling464_ref {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p epsp K Dexp : ℝ) (kk : ℕ) :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      p epsp K C0268 Dexp kk :=
  Erdos787Analytic.Sub317Sampling.lpSampling267_proved268 p epsp K Dexp kk

end Erdos787Analytic.Sub465LayerCake

#print axioms Erdos787Analytic.Sub465LayerCake.layercake464
#print axioms Erdos787Analytic.Sub465LayerCake.ghat464
#print axioms Erdos787Analytic.Sub465LayerCake.defect464_scaled_le
#print axioms Erdos787Analytic.Sub465LayerCake.smoothedDev464_of_dev464_NuHat464
#print axioms Erdos787Analytic.Sub465LayerCake.inSumSmooth464_le_of_InSum464_NuHat464
#print axioms Erdos787Analytic.Sub465LayerCake.discSmooth464_split
#print axioms Erdos787Analytic.Sub465LayerCake.tauE464
#print axioms Erdos787Analytic.Sub465LayerCake.tauE464_of_dev464_InSum460_NuHat464
#print axioms Erdos787Analytic.Sub465LayerCake.defect_choice464_of_density_choice
#print axioms Erdos787Analytic.Sub465LayerCake.exists_level464
#print axioms Erdos787Analytic.Sub465LayerCake.tauE464_transversal
#print axioms Erdos787Analytic.Sub465LayerCake.tauE460_rhs464_eq
#print axioms Erdos787Analytic.Sub465LayerCake.exists_good_shift_set464
#print axioms Erdos787Analytic.Sub465LayerCake.lpSampling464_ref
