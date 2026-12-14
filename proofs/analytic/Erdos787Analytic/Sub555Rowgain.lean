import Erdos787Analytic.Sub551Theta
import Erdos787Analytic.Sub541Pull
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub440Config

/-!
# Sub496 — Row gain at an iterator step: KM route, trigger matching, honest verdict

Scratch only: `C:\Temp\opencode\sub496_rowgain.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub555Rowgain`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub496_rowgain.lean`. No `sorry`.
Never edit `proofs/`.

## Verbatim forms read in tree

* `Gain438` (Sub440Config:79-85): `∀ γ γ', (0<γ)→(γ'≤1)→(γ≤γ')→
  (RowFail γ → ∃j, γ_j(1+c/(9216k²))≤γ'_j) ∧ …`. Sub444 (§0) proved
  verbatim `Gain438` is vacuous for nonempty failures (adversary
  `γ':=γ`); the successor must be *specified* by the step
  (`gain438_of_successor442`). `row_gain496` below is in that
  corrected, specified-successor form.
* Row test (Sub441 `two_sided438:871-873`): `∀i<j,∀x,
  1-1/(9216k²) ≤ weightedExpect uniformWeight (Fij i j x)`, for
  `kernel455` (Sub457Iter:289-292)
  `Fij i j x y = if x+y∈W_j then (γ_j)⁻¹ else 0` on `↥(X'_i),↥(X'_j)`.
  Its negation at `(i,j,x)` is `RowFail496` below, and for a singleton
  carrier `{x}` it is *exactly* `discNorm442 B_j W_j X'_j {x} < 1-ε_d`
  (`disc_singleton496`), `ε_d=eps452 k=1/(9216k²)`.
* Trim carrier form (Sub438Trim `trim438_spec438:320-331`, Sub444
  `trim_dichotomy442`): bad carrier `T i`, double average
  `≤1-1/d`, every carrier row `rowMean438 < 1-1/d`. For
  `F_ij=1_{W_j}/γ_j` this double average is definitionally unscaled
  `discNorm442 B_j W_j Xp_j (T i) ≤ 1-ε_d` (Sub449
  `discNorm448_of_trim448`).
* `γ_j` form: `γ_j = |W_j|/|B_j|` (`gamma496` below; Sub440Config:70,
  Sub439 `density438`, Sub448 `gamma448` at centre `0`). Floor
  `γ_j ≥ α²/2` is Sub440 `dom438_arith`'s hypothesis
  (`gammaProd_ge_pow438`), not a consequence of regularity (Sub444 §7:
  in-tree half ratio is `10^{-|Γ|}`).
* `discNorm442` (Sub446Cor:334-337) is centred at `β=|B|/|G|`, not
  at `1`: `discNorm442_eq442` (`:397-404`), χ=0 term `β`
  (Sub463 §head, Sub458 §1, Sub551 §1b).

## Headline verdict (proved below)

1. **RowFail (unscaled `disc ≤ 1-ε_d`) does not imply a disc
   deviation from `β`, nor the KM trigger.** `rowFail_not_deviation496`:
   `D=β=ε=1/2` satisfies `D≤1-ε` with `|D-β|=0`. Scaled deviation
   `εs≤|D̃-1|`, `D̃=(|G|/|B|)D`, is an *extra* hypothesis
   (Sub463 `scaledDev460_of_trim460`, Sub458
   `hDev458_of_scaled_trim458`); unscaled trim gives only
   `D̃≤(|G|/|B|)(1-ε_d)`.
2. **Converse knorm bound (new, `disc_sub_beta_le496` +
   `knorm_two_gt496`/`knorm_two_gt_gamma496`).** Generalising
   Sub551 `disc_sub_beta_le495` from `T=X'` to a separate carrier
   `T` and target piece `X'`: `knorm₂≤1+θ ⇒ |disc-β|≤
   (|B|/√(|W||T|))·√√(2θ+θ²)`. Contrapositive, in the RowFail
   regime (`disc≤1`, `W,T⊆B`, so `t:=|disc-β|√(|W||T|)/|B|≤1`):
   `knormLoc261 (B⋆B)(X'⋆X') 2 > 1+t⁴/4`, and under unscaled
   deviation `εu≤|disc-β|`, `>1+εu⁴γ_j²δB²/4` with
   `γ_j=|W|/|B|`, `δB=|T|/|B|`. Since `εu<1`, `γ_j,δB≤1`, this
   bound is `<1+1/4` (`knorm_bound_lt_trigger496`): **Sub405's
   hard-coded trigger `θ=1/4` (`from_norm`/`regular_pair`,
   Sub405Local403:498,628; Sub551 §3 flag) does not fire** from
   RowFail/disc deviation at the `ε_d=1/(9216k²)` scale. The
   θ-general stage 1+2 (`regular_pair_theta495`, Sub551:759) exists,
   but its Cor.4.13 choice `k'(θ)` breaks the `k'≤max k 257` cap
   behind the `(d0+2)^8` rank bound at small `θ`
   (`cor413_trigger_k257_insufficient495`, θ=1/8 already fails).
3. **KM `(1+1/32)` route (`km_gain496`, `km_gain_gamma496`).**
   Sub541 `nice_to_box_pull` (Sub406 `nice_to_box` + `PullData`)
   gives gain `(1+1/32)`, rank `≤r+K63_278(d0+2)^8`, card
   `≥2^{-loss d0 r}|A|`, `PullData T A φ` — *under*
   `AdjustedNice (delta269 R) N A` (Sub404:495-500: `IsNiceAt` =
   prime `Ns`, `A⊆box261 Ns`, coordinates `≥2δNs_i`, smoothing
   average `≥density/2`, `rPlus≤(density/4)|A|`; then a regular
   radius with `doubledCube263 = Bohr`). `AdjustedNice` is a
   ℤ-box smoothing condition, **not** a disc deviation and not
   implied by RowFail on a ZMod Bohr piece. It is the alternative
   branch of Sub404 `adjusted810`'s `Outcome` (retained density
   +(nice)), produced by reduction, not by Row failure.
   `reduced_step`/`reduced_step_pull` (Sub406/Sub541) likewise:
   many-triples terminal ∨ `(1+1/1024)` gain, under large-side
   hypotheses. The increment applies to the ℤ-box set `A` itself:
   in `km_gain_gamma496` we take `A` to be the ℤ-model of the
   `W_j` piece (density identified with `γ_j` by hypothesis), so
   the gain *is* a `γ_j`-gain and the pushed piece
   `W''=(T.image φ).image f ⊆ W_j ⊆ 2S`; applied to an `X'_j`
   model it would gain the source density `α_j`, not `γ_j`
   (Sub444 `xprime_gain_not_gamma_gain442`).
4. **Main conditional Row gain (`row_gain496_pair`, `row_gain496`).**
   The in-tree step whose trigger *is* disc deviation is
   Sub454 `row_gain452` (= Sub457 `row_successor455` = Sub460
   `row_successor458` modulo `OutSpanDev458`): unscaled deviation
   `hDev: εdev≤|disc-β|` + in-span bound modulo
   `OutSpanDev452` (Sub454:168-178; supplied in tree modulo
   `SamplerDefect458` (c)(d) ∀s, Sub458 `outspanDev458`) +
   Sub446 `cor442_proved` gives active χ and
   `min((εdev/2)²αδB,1/16)≤τE²` (Sub463 `tauE460_unscaled` form,
   `min(εu²α_X'δB/4,1/16)≤τE²`), hence dens127 gain
   `1+min((εdev/2)²αδB,1/16)/2` on `W` in
   `Bohr(insert χ Γ,ρ')`, `ρ'∈[floor265,2·floor265]`, rank `+1`.
   `row_gain496` packages this at a `Fin k` iterator step:
   successor `γ'=update γ j0 (dens127…)`, `X''/W''` updated at
   `j0` by intersection with the `x'`-translate of the new Bohr
   set (so `X''⊆S`, `W''` double-from-`S` preserved, other
   coordinates frozen), `γ'_l≥γ_l ∀l`,
   `γ'_{j0}≥γ_{j0}(1+δ496)`, rank `≤|Γ_{j0}|+1≤|Γ_{j0}|+
   K63_278(d0+2)^8`, `(W''_{j0}).card = γ'_{j0}·|B'|`.
   Gain factor is exactly `1+δ496`,
   `δ496=min((εdev/2)²αδB,1/16)/2 ≤ εdev²αδB/8` — the weak form,
   **not** `1+c/(9216k²)` and not `1+1/32`.
5. **Ledger (`steps_le496`).** From `ledger_fin452` (Sub454):
   `steps ≤ (2/δ496)·log αmin⁻¹`; at the min-branch
   `δ496=εdev²αδB/8`, `steps ≤ (16/(εdev²αδB))·log αmin⁻¹`.
   At Config floors (`α≳k^{-724}` from `Dd≍k^{181}`, Sub481 §1;
   `δB≥deltac452∼k^{-3}`, or `δB≥α·deltac` for a trim carrier
   relative to `X'_i`, giving exponents 731 resp. 1455 with
   `εdev=ε_d∼k^{-2}` *assumed*), the certified steps scale is
   `k^{731}H` (resp. `k^{1455}`-scale), exceeding every budget
   `C·k^{13}H^9` eventually (Sub481 `budget_lt_cost_alphaDelta476`,
   `emax13_476`: `e_max=13`; Sub483: even `a=13` in `α≥1/(17D'^4)`
   gives `e=59`). The two-phase `a/V²` version (Sub454
   `row_steps_bound452`, `e=7` *if* `V↦V/10` per Row step) is not
   available unconditionally: literal `floor265` gives
   `log ρ'⁻¹≥log ρ⁻¹+2` and rank `+1`, hence log-volume exponent
   `≥n²` (Sub457 `volume_deficit455`, deficit factor `k/H⁷`).
   A `(1+1/32)` KM gain would give `steps=O(H)` and fit easily —
   but its trigger is not supplied by RowFail (§§2-3 above).

**Verdict:** no in-tree step proves the Gain438 Row factor
`1+c/(9216k²)` (let alone `1+1/32`) from RowFail alone. The
matching-trigger step (`row_gain452`/`tauE460_unscaled`) proves
exactly `1+δ496` above, with `hDev` (scaled/unscaled deviation
from `β`, not from `1`) and the sampler in-span bound as explicit
extra hypotheses; quantitatively this is ledger-fatal at Config
floors. The KM step proves `1+1/32` with the `2^{-loss}` /
`K63(d0+2)^8` accounting, under `AdjustedNice`, which RowFail
does not imply.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44 Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub312Bridges Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub405Local403.Local Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub519Dom2 Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub537Km492 Erdos787Analytic.Sub546Variance
open Erdos787Analytic.Sub541Pull Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub241KMFormal Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub372RankCap Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub284Km411 Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub335Exponent Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub404Adjusted403
open Erdos787Analytic.Sub127L2kEnergy Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub300RelTransfer Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub324PrimeSmall Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub347Red810

namespace Erdos787Analytic.Sub555Rowgain

noncomputable section

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Verbatim scales and the RowFail predicate -/

/-- Row tolerance `ε_d = 1/(9216k²)` (Sub441 `two_sided438` Row). -/
noncomputable def epsRow496 (k : ℕ) : ℝ := 1 / (9216 * (k : ℝ) ^ 2)

theorem epsRow496_eq_eps452 (k : ℕ) :
    epsRow496 k = Erdos787Analytic.Sub454Final.eps452 k := rfl

/-- `γ`-density form: `|W|/|B|` (Sub440Config:70 `γ_j=|W_j|/|B_j|`). -/
abbrev gamma496 (W B : Finset G) : ℝ := (W.card : ℝ) / (B.card : ℝ)

/-- **RowFail496** (negation of Sub441's Row test at `kernel455`,
singleton-carrier form): for some `i<j` and `x∈X'_i`, the row mean
over the target piece `X'_j`,
`discNorm442 B_j W_j X'_j {x} = E_{y∈X'_j} 1_{W_j}(x+y)/γ_j`,
is `< 1-1/(9216k²)`. -/
noncomputable def RowFail496 {k : ℕ} (X' W Bv : Fin k → Finset G) : Prop :=
  ∃ i j : Fin k, i < j ∧ ∃ x ∈ X' i,
    discNorm442 (Bv j) (W j) (X' j) {x} < 1 - epsRow496 k

theorem discNorm442_nonneg496 {B W X' T : Finset G} :
    0 ≤ discNorm442 B W X' T := by
  unfold discNorm442
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact inv_nonneg.mpr
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact le_refl 0

/-- Singleton carrier = row mean over the target piece (Sub463
`rowMean460` form, same sum/card). -/
theorem disc_singleton496 {B W X' : Finset G} (x : G) :
    discNorm442 B W X' {x} =
      (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        ((X'.card : ℝ)) := by
  simp [discNorm442]

/-- Trim-carrier average: if every row of `T` is bad
(`discNorm442 … {x} ≤ 1-ε`), the double average over `T×X'` is
`≤1-ε` (Sub438Trim carrier double-average form). -/
theorem disc_le_of_rows_le496 {B W X' T : Finset G} {ε : ℝ}
    (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hrows : ∀ x ∈ T, discNorm442 B W X' {x} ≤ 1 - ε) :
    discNorm442 B W X' T ≤ 1 - ε := by
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hinner : ∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) ≤
        (1 - ε) * (X'.card : ℝ) := by
    intro x hx
    have h := hrows x hx
    rw [disc_singleton496] at h
    exact (div_le_iff₀ hX'pos).mp h
  unfold discNorm442
  rw [div_le_iff₀ (mul_pos hTpos hX'pos)]
  calc (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0)
      ≤ ∑ _x ∈ T, (1 - ε) * (X'.card : ℝ) :=
        Finset.sum_le_sum hinner
    _ = (1 - ε) * ((T.card : ℝ) * (X'.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## §1. RowFail does not imply disc deviation from β -/

/-- **Obstruction (abstract form):** unscaled trim/disc bound
`D ≤ 1-ε` does not give deviation `ε ≤ |D-β|`: `D=β=ε=1/2`
(Sub458 `trim458_not_implies_hDev458` = Sub456
`trim455_not_implies_deviation`, reproved here in the disc
normalisation). Physically `D=β` is global-density independence,
far below the trim threshold `1` when `|B|≪|G|` (Sub463 §5). -/
theorem rowFail_not_deviation496 :
    ∃ D β ε : ℝ, 0 < ε ∧ 0 ≤ β ∧ β ≤ 1 ∧ D ≤ 1 - ε ∧ ¬ ε ≤ |D - β| :=
  ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Scaled deviation from a *scaled* trim `D̃ ≤ 1-εs`
(`D̃=(|G|/|B|)·discNorm442`, Sub456 `scaledDisc455`): unscaled
deviation `≥ εs·β` (Sub458 `hDev458_of_scaled_trim458` verbatim).
This is the extra hypothesis `hDev` in `row_gain496` needs; it
does not follow from unscaled RowFail. -/
theorem hDev496_of_scaled_trim {B W X' T : Finset G} (hB : B.Nonempty)
    {εs : ℝ} (h : Erdos787Analytic.Sub456OutSpan.scaledDisc455 B W X' T ≤ 1 - εs) :
    εs * ((B.card : ℝ) / (Fintype.card G : ℝ)) ≤
      |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| :=
  Erdos787Analytic.Sub458OutSpan.hDev458_of_scaled_trim458 hB h

/-! ## §2. Disc bound (general carrier/target) and knorm converse -/

/-- **Generalised disc bound** (`disc_sub_beta_le496`): Sub551
`disc_sub_beta_le495` with the carrier `T` separated from the
target piece `X'` (there `T=X'=A`). If
`knormLoc261 (B⋆B) (X'⋆X') 2 ≤ 1+θ` then
`|discNorm442 B W X' T - β| ≤ (|B|/√(|W||T|))·√√(2θ+θ²)`,
centre `β=|B|/|G|`. Proof: Sub551 §1b with `‖rel_{X'}ψ‖≤√√(2θ+θ²)`
(Sub551 `norm_rel_le495`) for `ψ≠0` and spectral mass over
`W,T` (`sum_norm_mul_norm_fourier_le`). -/
theorem disc_sub_beta_le496 {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hkn : knormLoc261 (starDens259 B) (starDens259 X') 2 ≤ 1 + θ) :
    |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| ≤
      ((B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (T.card : ℝ))) *
        Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) := by
  classical
  set β : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hβdef
  have hβnn : 0 ≤ β := by positivity
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  set M : ℝ := Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) with hMdef
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  have hdisc := discNorm442_eq442 hB hW hX' hT
  have hterm0 : relCoeff264 W (0 : AddChar G ℂ) *
      (starRingEnd ℂ) (relCoeff264 T 0) *
        (starRingEnd ℂ) (relCoeff264 X' 0) = 1 := by
    rw [relCoeff264_zero hW, relCoeff264_zero hT, relCoeff264_zero hX']
    simp
  have hsplit : (∑ ψ, relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
        (starRingEnd ℂ) (relCoeff264 X' ψ)) =
      1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
          (starRingEnd ℂ) (relCoeff264 X' ψ) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun ψ => relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
        (starRingEnd ℂ) (relCoeff264 X' ψ)) (Finset.mem_univ (0 : AddChar G ℂ))
    rw [hterm0] at h
    exact h.symm
  have hdevcast : ((discNorm442 B W X' T - β : ℝ) : ℂ) =
      (β : ℂ) * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
          (starRingEnd ℂ) (relCoeff264 X' ψ) := by
    have hβc : (β : ℂ) = (B.card : ℂ) / (Fintype.card G : ℂ) := by
      rw [hβdef]
      simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    calc ((discNorm442 B W X' T - β : ℝ) : ℂ)
        = ((discNorm442 B W X' T : ℝ) : ℂ) - (β : ℂ) := by push_cast; ring
      _ = (β : ℂ) * (1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
            relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
              (starRingEnd ℂ) (relCoeff264 X' ψ)) - (β : ℂ) := by
          rw [hdisc, hsplit, hβc]
      _ = (β : ℂ) * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
            relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
              (starRingEnd ℂ) (relCoeff264 X' ψ) := by ring
  have hnormdev : ‖((discNorm442 B W X' T - β : ℝ) : ℂ)‖ ≤
      β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) := by
    rw [hdevcast, norm_mul]
    have hβnorm : ‖(β : ℂ)‖ = β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβnn]
    rw [hβnorm]
    refine mul_le_mul_of_nonneg_left ?_ hβnn
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
    have hle := Erdos787Analytic.Sub551Theta.norm_rel_le495 hX' hB hθ0 hkn hψ0
    calc ‖relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 T ψ) *
            (starRingEnd ℂ) (relCoeff264 X' ψ)‖
        = (‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) * ‖relCoeff264 X' ψ‖ := by
          simp [mul_assoc]
      _ ≤ (‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) * M :=
          mul_le_mul_of_nonneg_left hle
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M * (‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) := by ring
  have hmass : (∑ ψ, ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) :=
    sum_norm_mul_norm_fourier_le hW hT
  have herase_le : (∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) ≤
      ∑ ψ, ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfinal : β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) ≤
      ((B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (T.card : ℝ))) * M := by
    have h1 : β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          ‖relCoeff264 W ψ‖ * ‖relCoeff264 T ψ‖) ≤
        β * (M * ((Fintype.card G : ℝ) /
          Real.sqrt ((W.card : ℝ) * (T.card : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hβnn
      exact mul_le_mul_of_nonneg_left (herase_le.trans hmass) hMnn
    refine le_trans h1 (le_of_eq ?_)
    rw [hβdef]
    field_simp [hNpos.ne']
  have habs : |discNorm442 B W X' T - β| =
      ‖((discNorm442 B W X' T - β : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  exact hnormdev.trans hfinal

/-- **Knorm converse** (`knorm_two_gt496`): in the RowFail regime
(`disc≤1`, `W,T⊆B`), with
`t = |disc-β|·√(|W||T|)/|B| ∈ (0,1]`,
`1 + t⁴/4 < knormLoc261 (B⋆B) (X'⋆X') 2`.
Contrapositive of `disc_sub_beta_le496` at `θ=t⁴/4`
(`2θ+θ² = t⁴/2+t⁸/16 < t⁴`). -/
theorem knorm_two_gt496 {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hWB : W ⊆ B) (hTB : T ⊆ B)
    (hdisc1 : discNorm442 B W X' T ≤ 1)
    (hΔpos : 0 < |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|) :
    1 + (|discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| *
        Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) ^ 4 / 4 <
      knormLoc261 (starDens259 B) (starDens259 X') 2 := by
  classical
  set β : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hβdef
  set Δ : ℝ := |discNorm442 B W X' T - β| with hΔdef
  set C : ℝ := (B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) with hCdef
  set t : ℝ := Δ / C with htdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hsqrtpos : (0 : ℝ) < Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hWpos hTpos)
  have hCpos : 0 < C := div_pos hBpos hsqrtpos
  have hWleB : (W.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hWB
  have hTleB : (T.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTB
  have hsqrtle : Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) ≤ (B.card : ℝ) := by
    have hprod : (W.card : ℝ) * (T.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
      calc (W.card : ℝ) * (T.card : ℝ) ≤ (B.card : ℝ) * (B.card : ℝ) :=
            mul_le_mul hWleB hTleB (Nat.cast_nonneg _) hBpos.le
        _ = (B.card : ℝ) ^ 2 := by ring
    calc Real.sqrt ((W.card : ℝ) * (T.card : ℝ))
        ≤ Real.sqrt ((B.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (B.card : ℝ) := Real.sqrt_sq hBpos.le
  have hCge1 : (1 : ℝ) ≤ C := by
    rw [hCdef, le_div_iff₀ hsqrtpos]
    calc (1 : ℝ) * Real.sqrt ((W.card : ℝ) * (T.card : ℝ))
        = Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) := one_mul _
      _ ≤ (B.card : ℝ) := hsqrtle
  have hβnn : 0 ≤ β := by positivity
  have hβle1 : β ≤ 1 := by
    rw [hβdef]
    have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
      by exact_mod_cast Fintype.card_pos
    rw [div_le_one hNpos]
    have hle : B.card ≤ Fintype.card G := by
      have h := Finset.card_le_univ B
      simpa using h
    exact_mod_cast hle
  have hdiscnn : 0 ≤ discNorm442 B W X' T := discNorm442_nonneg496
  have hΔle1 : Δ ≤ 1 := by
    rw [hΔdef, abs_le]
    constructor <;> linarith [hdisc1, hβle1, hdiscnn, hβnn]
  have htpos : 0 < t := div_pos hΔpos hCpos
  have htle1 : t ≤ 1 := by
    rw [htdef, div_le_one hCpos]
    exact le_trans hΔle1 hCge1
  have ht_eq : t = Δ * Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) := by
    rw [htdef, hCdef]
    field_simp [hsqrtpos.ne', hBpos.ne']
  rw [← ht_eq]
  by_contra hcon
  push_neg at hcon
  set θ : ℝ := t ^ 4 / 4 with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hle := disc_sub_beta_le496 hB hW hX' hT hθ0 hcon
  have hθlt : 2 * θ + θ ^ 2 < t ^ 4 := by
    have ht4pos : 0 < t ^ 4 := pow_pos htpos 4
    have ht8le : t ^ 8 ≤ t ^ 4 :=
      pow_le_pow_of_le_one htpos.le htle1 (by norm_num)
    have heq : 2 * θ + θ ^ 2 = t ^ 4 / 2 + t ^ 8 / 16 := by
      rw [hθdef]; ring
    rw [heq]
    linarith [ht8le, ht4pos]
  have hsqrtlt : Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) < t := by
    have hnn : (0 : ℝ) ≤ 2 * θ + θ ^ 2 := by positivity
    have h1 : Real.sqrt (2 * θ + θ ^ 2) < Real.sqrt (t ^ 4) :=
      Real.sqrt_lt_sqrt hnn hθlt
    have h2 : Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) < Real.sqrt (Real.sqrt (t ^ 4)) :=
      Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h1
    have h3 : Real.sqrt (Real.sqrt (t ^ 4)) = t := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
        Real.sqrt_sq htpos.le]
    linarith [h2, h3.le]
  have hΔlt : Δ < C * t := by
    have h := mul_lt_mul_of_pos_left hsqrtlt hCpos
    have heq : C * t = C * t := rfl
    calc Δ ≤ C * Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) := hle
      _ < C * t := h
  have hCt : C * t = Δ := by
    rw [htdef]
    field_simp [hCpos.ne']
  linarith [hΔlt, hCt.le]

/-- `√(|W||T|)/|B| = √(γ_W·δ_T)` with `γ_W=|W|/|B|`, `δ_T=|T|/|B|`
(the `γ`-normalisation at piece scale). -/
theorem sqrt_div_eq_sqrt_gamma496 {W T B : Finset G} (hB : B.Nonempty) :
    Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) =
      Real.sqrt (gamma496 W B * gamma496 T B) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have heq : gamma496 W B * gamma496 T B =
      ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) ^ 2 := by
    unfold gamma496
    rw [div_mul_div_comm, ← sq]
  rw [heq, Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_sq hBpos.le]

/-- **Knorm converse, `γ`-form** (`knorm_two_gt_gamma496`): under
unscaled deviation `εu ≤ |disc-β|`,
`1 + εu⁴·γ_j²·δB²/4 < knormLoc261 (B⋆B) (X'⋆X') 2`,
`γ_j=gamma496 W B`, `δB=gamma496 T B`. -/
theorem knorm_two_gt_gamma496 {B W X' T : Finset G} {εu : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hWB : W ⊆ B) (hTB : T ⊆ B)
    (hdisc1 : discNorm442 B W X' T ≤ 1) (hεu : 0 < εu)
    (hDev : εu ≤ |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)|) :
    1 + εu ^ 4 * (gamma496 W B) ^ 2 * (gamma496 T B) ^ 2 / 4 <
      knormLoc261 (starDens259 B) (starDens259 X') 2 := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hΔpos : 0 < |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| :=
    lt_of_lt_of_le hεu hDev
  have hmain := knorm_two_gt496 hB hW hX' hT hWB hTB hdisc1 hΔpos
  set t : ℝ := |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| *
    Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) with htdef
  set t0 : ℝ := εu * Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)
    with ht0def
  have hfacnn : 0 ≤ Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) hBpos.le
  have ht0nn : 0 ≤ t0 := by
    rw [ht0def]
    exact div_nonneg (mul_nonneg hεu.le (Real.sqrt_nonneg _)) hBpos.le
  have ht0le : t0 ≤ t := by
    have h1 : εu * (Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) ≤
        |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| *
          (Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hDev hfacnn
    have e0 : t0 = εu * (Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) := by
      rw [ht0def]; ring
    have et : t = |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| *
        (Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) := by
      rw [htdef]; ring
    rw [e0, et]
    exact h1
  have ht0eq : t0 = εu * Real.sqrt (gamma496 W B * gamma496 T B) := by
    rw [ht0def,
      show εu * Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ) =
        εu * (Real.sqrt ((W.card : ℝ) * (T.card : ℝ)) / (B.card : ℝ)) by ring,
      sqrt_div_eq_sqrt_gamma496 hB]
  have ht04 : t0 ^ 4 = εu ^ 4 * (gamma496 W B) ^ 2 * (gamma496 T B) ^ 2 := by
    rw [ht0eq]
    have hsq : (Real.sqrt (gamma496 W B * gamma496 T B)) ^ 2 =
        gamma496 W B * gamma496 T B :=
      Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
        (div_nonneg (Nat.cast_nonneg _) hBpos.le))
    calc (εu * Real.sqrt (gamma496 W B * gamma496 T B)) ^ 4
        = εu ^ 4 * (Real.sqrt (gamma496 W B * gamma496 T B)) ^ 4 := by ring
      _ = εu ^ 4 * (gamma496 W B * gamma496 T B) ^ 2 := by
          rw [show (Real.sqrt (gamma496 W B * gamma496 T B)) ^ 4 =
            ((Real.sqrt (gamma496 W B * gamma496 T B)) ^ 2) ^ 2 by ring, hsq]
      _ = εu ^ 4 * (gamma496 W B) ^ 2 * (gamma496 T B) ^ 2 := by ring
  have hpow : t0 ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ ht0nn ht0le 4
  rw [ht04] at hpow
  linarith [hmain, hpow]

/-- **Trigger insufficiency (numeric):** the converse bound
`1+εu⁴γ²δB²/4` is `<1+1/4` whenever `εu<1`, `γ,δB≤1` — so it
does not reach Sub405's hard-coded trigger `θ=1/4`. At
`εu=ε_d=1/(9216k²)`, `γ_j≥α²/2`, `δB` trim-carrier scale, the
bound is `≪1/4` (§5 of the `.md`). -/
theorem knorm_bound_lt_trigger496 {εu γ δ : ℝ}
    (hε0 : 0 ≤ εu) (hε1 : εu < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 + εu ^ 4 * γ ^ 2 * δ ^ 2 / 4 < 1 + 1 / 4 := by
  have hε4lt : εu ^ 4 < 1 := by
    have h := pow_lt_one₀ hε0 hε1 (show (4 : ℕ) ≠ 0 by norm_num)
    simpa using h
  have hγδle : γ ^ 2 * δ ^ 2 ≤ 1 := by
    have h1 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0 hγ1
    have h2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ1
    calc γ ^ 2 * δ ^ 2 ≤ 1 * 1 :=
          mul_le_mul h1 h2 (sq_nonneg δ) (by norm_num)
      _ = 1 := mul_one _
  have hprod : εu ^ 4 * γ ^ 2 * δ ^ 2 ≤ εu ^ 4 := by
    calc εu ^ 4 * γ ^ 2 * δ ^ 2 = εu ^ 4 * (γ ^ 2 * δ ^ 2) := by ring
      _ ≤ εu ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left hγδle (pow_nonneg hε0 4)
      _ = εu ^ 4 := mul_one _
  linarith [hprod, hε4lt]

/-! ## §3. Direct KM route: `(1+1/32)` under `AdjustedNice` -/

/-- **KM gain (`km_gain496`)**: Sub541 `nice_to_box_pull` verbatim
(Sub406 `nice_to_box` + `PullData`): under
`AdjustedNice (delta269 R) N A` (Sub404 `IsNiceAt` smoothing
condition, *not* a disc deviation) and density
`2^{-(d0+1)}≤density261 A (box261 N)`, a piece `T` in a new ℤ-box
with gain `(1+1/32)`, rank `≤r+K63_278(d0+2)^8`, card
`≥2^{-loss d0 r}|A|`, `midCount261 T≤midCount261 A`, and
`PullData T A φ`. -/
theorem km_gain496 {r R : ℕ} {N : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {d0 : ℝ}
    (hrR : r ≤ R) (hmax : (R : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hd0 : 0 ≤ d0) (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤ density261 A (box261 N))
    (hnice : AdjustedNice (delta269 R) N A) :
    ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
      T ⊆ box261 M ∧ (1 + 1 / 32) * density261 A (box261 N) ≤
        density261 T (box261 M) ∧
      (s : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-loss d0 r) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      midCount261 T ≤ midCount261 A ∧ PullData T A φ :=
  Erdos787Analytic.Sub541Pull.nice_to_box_pull hrR hmax hd0 hdens hnice

/-- **KM `γ`-gain form (`km_gain_gamma496`)**: transfer the `W_j`
piece to a ℤ-box set `A` with `density261 A (box261 N) = γ_j`
(hypothesis: the ℤ-model density identification), `AdjustedNice`
on `A`, and a transfer map `f` landing `A` in `W_j`. Then the KM
piece pushes forward to `W''=(T.image φ).image f ⊆ W_j` with
`γ_j(1+1/32) ≤ density261 T (box261 M)`, rank/card accounting as
in `km_gain496`, and `PullData T A φ`. Applied to an `X'_j`
model instead, the same proof gains the source density, not
`γ_j` (Sub444 obstruction); the increment here is on the
`W_j=A` model, i.e. on doubles `W_j=2X'_j` only through the
identification `density261 A = γ_j`. -/
theorem km_gain_gamma496 {r R : ℕ} {N : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {d0 γj : ℝ} {W : Finset G} {f : (Fin r → ℤ) → G}
    (hrR : r ≤ R) (hmax : (R : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hd0 : 0 ≤ d0) (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤ density261 A (box261 N))
    (hnice : AdjustedNice (delta269 R) N A)
    (hdens_eq : density261 A (box261 N) = γj)
    (hfA : ∀ x ∈ A, f x ∈ W) :
    ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)) (W'' : Finset G),
      W'' = (T.image φ).image f ∧ W'' ⊆ W ∧
      γj * (1 + 1 / 32) ≤ density261 T (box261 M) ∧
      (s : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-loss d0 r) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      PullData T A φ := by
  obtain ⟨s, M, T, φ, _hT, hgain, hrank, hsize, _hmid, hpull⟩ :=
    km_gain496 hrR hmax hd0 hdens hnice
  refine ⟨s, M, T, φ, (T.image φ).image f, rfl, ?_, ?_, hrank, hsize, hpull⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
    exact hfA (φ x) (hpull.1 x hxT)
  · rw [hdens_eq] at hgain
    linarith [hgain]

/-- **Reduced KM step (`km_reduced496`)**: Sub541
`reduced_step_pull` verbatim: many-triples terminal ∨
`(1+1/1024)` gain with `2^{-loss}` card (extra `r^{-Cs·r}`
factor), rank `+K63_278(d0+2)^8`, `PullData`. Trigger is
`reduced_at_strong` geometry (large coordinates), not RowFail. -/
theorem km_reduced496 {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {d0 : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R) (hA : A ⊆ box261 Ns)
    (hd0 : 0 ≤ d0) (hmax : (R : ℝ) ≤ Rmax272 K63_278 (d0 + 2))
    (hd : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hlarge : ∀ i, T271Strong273 R ≤ delta269 R * (Ns i : ℝ)) :
    (r : ℝ) ^ (-(Cp272_512 R r * (r : ℝ))) * density261 A (box261 Ns) *
        (A.card : ℝ) ^ 2 ≤ (midCount261 A : ℝ)
      ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r → ℤ)),
        T ⊆ box261 M ∧ (1 + 1 / 1024) * density261 A (box261 Ns) ≤
          density261 T (box261 M) ∧
        (s : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        (2 : ℝ) ^ (-loss d0 r) *
            ((r : ℝ) ^ (-(Cs272_512 R r * (r : ℝ))) * (A.card : ℝ)) ≤
          (T.card : ℝ) ∧ midCount261 T ≤ midCount261 A ∧ PullData T A φ :=
  Erdos787Analytic.Sub541Pull.reduced_step_pull hr hrR hA hd0 hmax hd hlarge

/-! ## §4. Main conditional Row gain (matching trigger: hDev + sampler) -/

/-- Gain increment at the `hDev` level:
`δ496 = min((εdev/2)²αδB, 1/16)/2` (Sub454 `row_gain452` factor). -/
noncomputable def delta496 (εdev α δB : ℝ) : ℝ :=
  min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2

theorem delta496_nonneg496 {εdev α δB : ℝ}
    (hε : 0 ≤ εdev) (hα : 0 ≤ α) (hδ : 0 ≤ δB) :
    0 ≤ delta496 εdev α δB :=
  div_nonneg (le_min (mul_nonneg (mul_nonneg (sq_nonneg _) hα) hδ)
    (by norm_num)) (by norm_num)

theorem delta496_pos496 {εdev α δB : ℝ}
    (hε : 0 < εdev) (hα : 0 < α) (hδ : 0 < δB) :
    0 < delta496 εdev α δB :=
  half_pos (lt_min (mul_pos (mul_pos (sq_pos_of_pos (half_pos hε)) hα) hδ)
    (by norm_num))

theorem delta496_le_one496 (εdev α δB : ℝ) :
    delta496 εdev α δB ≤ 1 / 32 := by
  unfold delta496
  have h := min_le_right ((εdev / 2) ^ 2 * α * δB) (1 / 16 : ℝ)
  linarith [h]

theorem delta496_le496 {εdev α δB : ℝ} :
    delta496 εdev α δB ≤ εdev ^ 2 * α * δB / 8 := by
  unfold delta496
  have h := min_le_left ((εdev / 2) ^ 2 * α * δB) (1 / 16 : ℝ)
  have heq : ((εdev / 2) ^ 2 * α * δB) / 2 = εdev ^ 2 * α * δB / 8 := by ring
  linarith [h, heq.le]

theorem delta496_eq_of_min496 {εdev α δB : ℝ}
    (hmin : (εdev / 2) ^ 2 * α * δB ≤ 1 / 16) :
    delta496 εdev α δB = εdev ^ 2 * α * δB / 8 := by
  unfold delta496
  rw [min_eq_left hmin]
  ring

/-- `K63_278 ≥ 1` (explicit nat literal, Sub375Capstone8:376). -/
theorem one_le_K63_496 : (1 : ℝ) ≤ (K63_278 : ℝ) := by
  exact_mod_cast (show 1 ≤ K63_278 by decide)

/-- Rank bound upgrade: `+1 ≤ K63_278·(d0+2)^8` for `d0≥0`. -/
theorem one_le_K63_mul496 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (1 : ℝ) ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 := by
  have h1 : (1 : ℝ) ≤ (d0 + 2) ^ 8 := by
    apply one_le_pow₀
    linarith [hd0]
  calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
    _ ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
        mul_le_mul one_le_K63_496 h1 (by norm_num) (by positivity)

/-- **Row gain at a pair (`row_gain496_pair`)**: Sub454
`row_gain452` packaged with next pieces. Hypotheses are exactly
`row_gain452`'s (`hDev` unscaled deviation from `β` + sampler
`OutSpanDev452`), plus `RowFail` disc bound at `ε_d` (recorded,
not sufficient alone, §1) and `X'⊆S`, `W` double-from-`S`.
Conclusion: sub-Bohr `B'=Bohr(insert χ Γ,ρ')`,
`ρ'∈[floor265,2·floor265]`, regular, rank `+1` (hence
`+K63_278(d0+2)^8`), `γ'_val=dens127 W B' x'` with
`γ_j(1+δ496)≤γ'_val`, `γ_j≤γ'_val`, and pieces
`W''=W∩(x'+B')`, `X''=X'∩(x'+B')` with `W''⊆W`, `X''⊆S`,
doubling preserved, `(W''.card:ℝ)=γ'_val·|B'|`. -/
theorem row_gain496_pair {kg r : ℕ}
    (hOutSpan : @Erdos787Analytic.Sub454Final.OutSpanDev452 G _ _ _)
    (γvec : Fin r → AddChar G ℂ) {ρ εdev α δB d0 : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hd0 : 0 ≤ d0)
    (hreg : IsRegularBohr (Finset.univ.image γvec) ρ)
    (hdpos : 0 < ((Finset.univ.image γvec).card : ℝ))
    {W X' T S : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hX'S : X' ⊆ S)
    (hWdouble : ∀ w ∈ W, ∃ z ∈ S, w = z + z)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ gamma496 W (bohrSet (Finset.univ.image γvec) ρ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γvec)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γvec) ρ) W X' T -
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hRowFail : discNorm442 (bohrSet (Finset.univ.image γvec) ρ) W X' T ≤
      1 - epsRow496 kg) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (∃ y ∈ coordKer γvec, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γvec) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γvec) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γvec)) ρ' ∧
      (insert χ (Finset.univ.image γvec)).card ≤
        (Finset.univ.image γvec).card + 1 ∧
      (((insert χ (Finset.univ.image γvec)).card : ℝ) ≤
        ((Finset.univ.image γvec).card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8) ∧
      gamma496 W (bohrSet (Finset.univ.image γvec) ρ) *
          (1 + delta496 εdev α δB) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' ∧
      gamma496 W (bohrSet (Finset.univ.image γvec) ρ) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' ∧
      ∃ W'' X'' : Finset G,
        W'' ⊆ W ∧ X'' ⊆ X' ∧ X'' ⊆ S ∧
        (∀ w ∈ W'', ∃ z ∈ S, w = z + z) ∧
        (W''.card : ℝ) =
          dens127 W (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' *
            ((bohrSet (insert χ (Finset.univ.image γvec)) ρ').card : ℝ) := by
  obtain ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, hdense⟩ :=
    Erdos787Analytic.Sub454Final.row_gain452 hOutSpan γvec hρ0 hρ2 hreg
      hdpos hW hX' hT hWsub hX'sub hTsub hα hε hδB hWdens hX'dens hδdens
      hsout hDev
  set B' := bohrSet (insert χ (Finset.univ.image γvec)) ρ' with hB'def
  set W'' : Finset G := W ∩ B'.image (fun b => x' + b) with hW''def
  set X'' : Finset G := X' ∩ B'.image (fun b => x' + b) with hX''def
  have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by
    have hne : B'.Nonempty := ⟨0, zero_mem_bohrSet hρ'pos.le⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hcardW : (W''.card : ℝ) = dens127 W B' x' * (B'.card : ℝ) := by
    unfold dens127 d127
    rw [hW''def]
    field_simp [hB'pos.ne']
  have hfacnn : 0 ≤ delta496 εdev α δB :=
    delta496_nonneg496 hε.le hα.le hδB.le
  have hγnn : 0 ≤ gamma496 W (bohrSet (Finset.univ.image γvec) ρ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrankK : (((insert χ (Finset.univ.image γvec)).card : ℝ) ≤
      ((Finset.univ.image γvec).card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8) := by
    have h1 : (((insert χ (Finset.univ.image γvec)).card : ℝ) ≤
        ((Finset.univ.image γvec).card : ℝ) + 1) := by
      exact_mod_cast hrank
    refine le_trans h1 ?_
    have h2 := one_le_K63_mul496 hd0
    linarith [h2]
  refine ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, hrankK, ?_, ?_, W'', X'',
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.Subset.trans Finset.inter_subset_left hX'S, ?_, hcardW⟩
  · have hδeq : (1 : ℝ) + delta496 εdev α δB =
        1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2 := rfl
    rw [hδeq]
    exact hdense
  · have hgain := hdense
    have hfac1 : (1 : ℝ) ≤
        1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2 := by
      have hnn : (0 : ℝ) ≤ min ((εdev / 2) ^ 2 * α * δB) (1 / 16 : ℝ) :=
        le_min (mul_nonneg (mul_nonneg (sq_nonneg _) hα.le) hδB.le)
          (by norm_num)
      linarith [hnn]
    calc gamma496 W (bohrSet (Finset.univ.image γvec) ρ)
        = gamma496 W (bohrSet (Finset.univ.image γvec) ρ) * 1 := (mul_one _).symm
      _ ≤ gamma496 W (bohrSet (Finset.univ.image γvec) ρ) *
            (1 + min ((εdev / 2) ^ 2 * α * δB) (1 / 16) / 2) :=
          mul_le_mul_of_nonneg_left hfac1 hγnn
      _ ≤ dens127 W B' x' := hgain
  · intro w hw
    exact hWdouble w (Finset.mem_of_mem_inter_left hw)

/-- **Row gain at an iterator step (`row_gain496`)**: Gain438-shaped
specified-successor form. At a bad pair `(i0,j0)`, `i0<j0`, with
`γ_{j0}=|W_{j0}|/|B_{j0}|` (`hγj0`), successor
`γ'=update γ j0 (dens127 W_{j0} B' x')`, `X''/W''` updated at `j0`
by intersection with the `x'`-translate of `B'` (other coordinates
frozen), satisfies: `∀l, γ_l≤γ'_l`;
`∃j, γ_j(1+δ496 εdev α δB)≤γ'_j` (at `j0`);
`∀l, X''_l⊆S`; `∀l,∀w∈W''_l,∃z∈S,w=z+z`;
`γ'_{j0}` is the `dens127` gain value with
`(W''_{j0}.card:ℝ)=γ'_{j0}|B'|`; rank `|insert χ Γ_{j0}|≤|Γ_{j0}|+1`
and `≤|Γ_{j0}|+K63_278(d0+2)^8`. Hypotheses `hDev`+sampler are
exactly `row_gain496_pair`'s; RowFail (`hRowFail`) alone does not
supply them (§1). -/
theorem row_gain496 {k r : ℕ}
    (hOutSpan : @Erdos787Analytic.Sub454Final.OutSpanDev452 G _ _ _)
    {X' W : Fin k → Finset G} {γ : Fin k → ℝ}
    {Γv : Fin k → Finset (AddChar G ℂ)} {Bv : Fin k → Finset G}
    {S T : Finset G} {i0 j0 : Fin k} {γvec : Fin r → AddChar G ℂ}
    {ρ εdev α δB d0 : ℝ}
    (hij : i0 < j0) (hd0 : 0 ≤ d0)
    (hγj0 : γ j0 = gamma496 (W j0) (Bv j0))
    (hBv : Bv j0 = bohrSet (Finset.univ.image γvec) ρ)
    (hγpos : ∀ j, 0 < γ j)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γvec) ρ)
    (hdpos : 0 < ((Finset.univ.image γvec).card : ℝ))
    (hWj : (W j0).Nonempty) (hXj : (X' j0).Nonempty) (hT : T.Nonempty)
    (hWsub : W j0 ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hXsub : X' j0 ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γvec) ρ)
    (hXS : ∀ l, X' l ⊆ S)
    (hWdouble : ∀ l, ∀ w ∈ W l, ∃ z ∈ S, w = z + z)
    (hα : 0 < α) (hε : 0 < εdev) (hδB : 0 < δB)
    (hWdens : α ≤ gamma496 (W j0) (bohrSet (Finset.univ.image γvec) ρ))
    (hX'dens : α ≤ ((X' j0).card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γvec)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γvec) ρ)
        (W j0) (X' j0) T -
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) / (Fintype.card G : ℝ)|)
    (hRowFail : discNorm442 (bohrSet (Finset.univ.image γvec) ρ)
        (W j0) (X' j0) T ≤ 1 - epsRow496 k) :
    ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G) (γ' : Fin k → ℝ)
      (X'' W'' : Fin k → Finset G),
      (∃ y ∈ coordKer γvec, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 (W j0) χ‖ ∧
      min ((εdev / 2) ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γvec) ρ τE (W j0) ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γvec) ρ τE (W j0) ∧
      IsRegularBohr (insert χ (Finset.univ.image γvec)) ρ' ∧
      (insert χ (Finset.univ.image γvec)).card ≤
        (Finset.univ.image γvec).card + 1 ∧
      (((insert χ (Finset.univ.image γvec)).card : ℝ) ≤
        ((Finset.univ.image γvec).card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8) ∧
      (∀ l, γ l ≤ γ' l) ∧
      (∃ j, γ j * (1 + delta496 εdev α δB) ≤ γ' j) ∧
      γ' j0 = dens127 (W j0)
        (bohrSet (insert χ (Finset.univ.image γvec)) ρ') x' ∧
      (∀ l, X'' l ⊆ S) ∧
      (∀ l, ∀ w ∈ W'' l, ∃ z ∈ S, w = z + z) ∧
      W'' j0 ⊆ W j0 ∧ X'' j0 ⊆ X' j0 ∧
      ((W'' j0).card : ℝ) = γ' j0 *
        ((bohrSet (insert χ (Finset.univ.image γvec)) ρ').card : ℝ) := by
  obtain ⟨χ, τE, ρ', x', hact, hτpos, hτ14, hτcoeff, hτbound, hρ'pos,
    hρ'le, hρ'ge, hρ'le2, hreg', hrank, hrankK, hgain, hmono_j0,
    Wj'', Xj'', hWjsub, hXjsub, hXjS, hWjdouble, hcardW⟩ :=
    row_gain496_pair hOutSpan γvec hρ0 hρ2 hd0 hreg hdpos hWj hXj hT
      hWsub hXsub hTsub (hXS j0) (hWdouble j0) hα hε hδB hWdens hX'dens
      hδdens hsout hDev hRowFail
  set B' := bohrSet (insert χ (Finset.univ.image γvec)) ρ' with hB'def
  set γ' : Fin k → ℝ := Function.update γ j0 (dens127 (W j0) B' x') with hγ'def
  set X'' : Fin k → Finset G :=
    Function.update X' j0 Xj'' with hX''def
  set W'' : Fin k → Finset G :=
    Function.update W j0 Wj'' with hW''def
  have hγ'j0 : γ' j0 = dens127 (W j0) B' x' := by
    rw [hγ'def, Function.update_self]
  have hgain' : γ j0 * (1 + delta496 εdev α δB) ≤ γ' j0 := by
    rw [hγ'j0, hγj0, hBv]
    exact hgain
  have hmono : ∀ l, γ l ≤ γ' l := by
    intro l
    by_cases hl : l = j0
    · rw [hl]
      have hδnn : 0 ≤ delta496 εdev α δB :=
        delta496_nonneg496 hε.le hα.le hδB.le
      calc γ j0 = γ j0 * 1 := (mul_one _).symm
        _ ≤ γ j0 * (1 + delta496 εdev α δB) :=
            mul_le_mul_of_nonneg_left (by linarith [hδnn]) (hγpos j0).le
        _ ≤ γ' j0 := hgain'
    · have heq : γ' l = γ l := by
        rw [hγ'def, Function.update_of_ne hl]
      rw [heq]
  have hX''j0 : X'' j0 = Xj'' := by rw [hX''def, Function.update_self]
  have hW''j0 : W'' j0 = Wj'' := by rw [hW''def, Function.update_self]
  refine ⟨χ, τE, ρ', x', γ', X'', W'', hact, hτpos, hτ14, hτcoeff,
    hτbound, hρ'pos, hρ'le, hρ'ge, hρ'le2, hreg', hrank, hrankK, hmono,
    ⟨j0, hgain'⟩, hγ'j0, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = j0
    · subst hl
      rw [hX''j0]
      exact hXjS
    · have heq : X'' l = X' l := by rw [hX''def, Function.update_of_ne hl]
      rw [heq]
      exact hXS l
  · intro l w hw
    by_cases hl : l = j0
    · subst hl
      rw [hW''j0] at hw
      exact hWjdouble w hw
    · have heq : W'' l = W l := by rw [hW''def, Function.update_of_ne hl]
      rw [heq] at hw
      exact hWdouble l w hw
  · rw [hW''j0]; exact hWjsub
  · rw [hX''j0]; exact hXjsub
  · rw [hW''j0, hγ'j0]
    exact hcardW

/-! ## §5. Ledger consequence -/

/-- **Steps bound (`steps_le496`)**: Sub454 `ledger_fin452` at
`δ=δ496 εdev α δB`. With the min-branch
`δ496=εdev²αδB/8`, `steps ≤ (16/(εdev²αδB))·log αmin⁻¹`
(`steps_le496_of_min`). At Config floors this is the
`k^{731}H` (resp. `k^{1455}`) scale of Sub481 — see `.md`. -/
theorem steps_le496 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {εdev α δB αmin : ℝ}
    {steps : ℕ}
    (hε : 0 < εdev) (hα : 0 < α) (hδB : 0 < δB) (hαpos : 0 < αmin)
    (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ s, s < steps →
      (∏ j, γseq s j) * (1 + delta496 εdev α δB) ≤ ∏ j, γseq (s + 1) j) :
    (steps : ℝ) ≤ (2 / delta496 εdev α δB) * Real.log αmin⁻¹ :=
  Erdos787Analytic.Sub454Final.ledger_fin452
    (delta496_pos496 hε hα hδB)
    (le_trans (delta496_le_one496 εdev α δB) (by norm_num))
    hαpos hα0 hpos hle1 hstep

theorem steps_le496_of_min {k : ℕ} {γseq : ℕ → Fin k → ℝ}
    {εdev α δB αmin : ℝ} {steps : ℕ}
    (hε : 0 < εdev) (hα : 0 < α) (hδB : 0 < δB) (hαpos : 0 < αmin)
    (hmin : (εdev / 2) ^ 2 * α * δB ≤ 1 / 16)
    (hα0 : αmin ≤ ∏ j, γseq 0 j)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hstep : ∀ s, s < steps →
      (∏ j, γseq s j) * (1 + delta496 εdev α δB) ≤ ∏ j, γseq (s + 1) j) :
    (steps : ℝ) ≤ (16 / (εdev ^ 2 * α * δB)) * Real.log αmin⁻¹ := by
  have h := steps_le496 hε hα hδB hαpos hα0 hpos hle1 hstep
  have hδpos : 0 < delta496 εdev α δB := delta496_pos496 hε hα hδB
  have heq : delta496 εdev α δB = εdev ^ 2 * α * δB / 8 :=
    delta496_eq_of_min496 hmin
  have hprodpos : 0 < εdev ^ 2 * α * δB :=
    mul_pos (mul_pos (pow_pos hε 2) hα) hδB
  have h2 : (2 : ℝ) / delta496 εdev α δB = 16 / (εdev ^ 2 * α * δB) := by
    rw [heq]
    field_simp [hprodpos.ne']
    ring
  rwa [h2] at h

/-- TauE form cited for comparison (Sub463 `tauE460_unscaled`
verbatim): unscaled deviation + in-span bound give
`min(εu²α_X'δB/4,1/16) ≤ τE²`. This is the τE² behind
`δ496` above (`δ496 = min((εdev/2)²αδB,1/16)/2` is its
half, via Sub446 `cor442_proved` at `εdev/2`). -/
theorem tauE496 {r : ℕ} {γvec : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {αX δB εu : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hε : 0 < εu)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γvec)).Nonempty)
    (hDev : εu ≤
      |discNorm442 (bohrSet (Finset.univ.image γvec) ρ) W X' T -
        ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ) /
          (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γvec W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γvec) ρ).card : ℝ)) * (εu / 2)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γvec ∧ (∃ y ∈ coordKer γvec, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 :=
  Erdos787Analytic.Sub463LayerCake.tauE460_unscaled hρ0 hW hX' hT
    hα hδ hε hX'dens hδdens hsout hDev hIn

#print axioms disc_singleton496
#print axioms disc_le_of_rows_le496
#print axioms rowFail_not_deviation496
#print axioms disc_sub_beta_le496
#print axioms knorm_two_gt496
#print axioms knorm_two_gt_gamma496
#print axioms knorm_bound_lt_trigger496
#print axioms km_gain496
#print axioms km_gain_gamma496
#print axioms row_gain496_pair
#print axioms row_gain496
#print axioms steps_le496_of_min
#print axioms tauE496

end

end Erdos787Analytic.Sub555Rowgain
