import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub546Variance
import Erdos787Analytic.Sub541Pull
import Erdos787Analytic.Sub405Local403
import Erdos787Analytic.Sub279Km54
import Erdos787Analytic.Sub291Km89Stage
import Erdos787Analytic.Sub321M45

/-!
# Sub495 — terminal equidistribution with correct normalisation

Scratch only: `C:\Temp\opencode\sub495_theta.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub551Theta`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub495_theta.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Headline (details in `.md`)

* The naive terminal claim "`¬(1+1/4 ≤ knorm) ⇒ discNorm442 ∈ [1-1/4,1+1/4]`"
  is **false** as stated: `discNorm442_eq442` centres the discrepancy at
  `β = |B|/|G|`, not at `1`, and at `k=2`, `B=G` there is an explicit
  `ZMod 12` counterexample (§1c). What knorm at `k=2` (or any `k ≥ 2`, by
  moment monotonicity) does control is `S₄ = Σ_{ψ≠0}‖rel_A ψ‖⁴`, via the
  weighted-to-unweighted transfer `1+S₄ ≤ knormPowLoc261 (B⋆B) (A⋆A) 2`
  (§1a), and then
  `|disc − β| ≤ (|B|/√(|W||A|))·(2θ+θ²)^{1/4}` when `knorm₂ ≤ 1+θ` (§1b),
  i.e. `≤ (2θ+θ²)^{1/4}/γ` for `W = 2A`, `γ = |W|/|B|`.
* Covariance over the piece (Sub546 `CovBound494`) is a *double* Fourier
  sum over the piece, not the diagonal over `G`; bounding the diagonal and
  transferring by a Freiman iso gives the ℤ form with
  `V = 8√(2θ+θ²)/γ²` (§2). It does **not** give Sub546 `DiscClose494`
  (centred at `1`): that needs `β ≈ 1`.
* `θ`-parametrisation: stage 1+2 (`regular_pair_theta495`) and Lemma 8.4's
  gain `1+θ/8` are general in `θ ∈ (0,1]` in tree; Sub405's `from_norm` /
  `local_stage` discharge is hard-coded at `θ = 1/4` (sublevel `1/16`,
  `k' = max k 257`, radius floor `ρ/(4(1600Γ)²)`, `ε85 = 1/512`), and
  `257` already fails the Cor. 4.13 trigger bound at `θ = 1/8` (§3).
* Iteration: `km_equid_dichotomy495` (§4) is proved modulo the explicit
  interface `UniformStep495` (knorm-terminal replacing the many-triples
  branch of `iter407_pull`): knorm-terminal piece with the §1 disc interval
  centred at `β`, or a dense piece. `UniformStep495` is **not** discharged
  in tree; the in-tree step (`UniformStepPull407`) has the many-triples
  terminal branch instead.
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

namespace Erdos787Analytic.Sub551Theta

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1a. Spectral inner product and the weighted `L²` transfer -/

/-- Representation form of the Parseval inner product for spectrally
positive real functions: `⟨w,g⟩ = Σ_ψ a_ψ d_ψ` with `a,d ≥ 0` the
nonnegative real Fourier coefficients. -/
theorem exists_coeff_innerExp495 {w g : G → ℝ} (hw : specPos260 w)
    (hg : specPos260 g) :
    ∃ a d : AddChar G ℂ → ℝ, (∀ ψ, 0 ≤ a ψ) ∧ (∀ ψ, 0 ≤ d ψ) ∧
      a 0 = expectReal259 w ∧ d 0 = expectReal259 g ∧
      innerExp259 w g = ∑ ψ, a ψ * d ψ := by
  classical
  choose a ha0 hacoeff using hw
  choose d hd0 hdcoeff using hg
  have hcast : ((innerExp259 w g : ℝ) : ℂ) =
      ∑ ψ, ((a ψ * d ψ : ℝ) : ℂ) := by
    have hN : ((Fintype.card G : ℂ)) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hsum : (∑ x : G, ((w x : ℝ) : ℂ) * ((g x : ℝ) : ℂ)) =
        (Fintype.card G : ℂ) * ∑ ψ, coeffR260 w ψ *
          (starRingEnd ℂ) (coeffR260 g ψ) := by
      have h := Erdos787Analytic.Sub56PairEnergyDirect.sum_mul_conj_eq_card_mul_sum_fourier
        (castFun260 w) (castFun260 g)
      calc (∑ x : G, ((w x : ℝ) : ℂ) * ((g x : ℝ) : ℂ))
          = ∑ x : G, castFun260 w x * (starRingEnd ℂ) (castFun260 g x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [castFun260]
        _ = (Fintype.card G : ℂ) * ∑ ψ, fourierCoeff (castFun260 w) ψ *
              (starRingEnd ℂ) (fourierCoeff (castFun260 g) ψ) := h
        _ = (Fintype.card G : ℂ) * ∑ ψ, coeffR260 w ψ *
              (starRingEnd ℂ) (coeffR260 g ψ) := by
            rfl
    calc ((innerExp259 w g : ℝ) : ℂ)
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, ((w x : ℝ) : ℂ) * ((g x : ℝ) : ℂ) := by
          unfold innerExp259 expectReal259
          simp only [Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast, Complex.ofReal_sum]
      _ = ∑ ψ, coeffR260 w ψ * (starRingEnd ℂ) (coeffR260 g ψ) := by
          rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
      _ = ∑ ψ, ((a ψ * d ψ : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [hacoeff ψ, hdcoeff ψ]
          simp
  refine ⟨a, d, ha0, hd0, ?_, ?_, ?_⟩
  · have h0 := coeffR260_zero w
    rw [hacoeff 0] at h0
    exact_mod_cast h0
  · have h0 := coeffR260_zero g
    rw [hdcoeff 0] at h0
    exact_mod_cast h0
  · apply Complex.ofReal_injective
    rw [hcast, Complex.ofReal_sum]

/-- Weighted `L²` dominates unweighted `L²` for spectrally positive
densities against a pointwise square: `𝔼 g ≤ ⟨w,g⟩` when `𝔼 w = 1`. -/
theorem expectReal_le_innerExp_of_specPos495 {w g : G → ℝ}
    (hw : specPos260 w) (hg : specPos260 g) (hw1 : expectReal259 w = 1) :
    expectReal259 g ≤ innerExp259 w g := by
  obtain ⟨a, d, ha0, hd0, ha00, hd00, hinner⟩ := exists_coeff_innerExp495 hw hg
  rw [hinner, ← hd00]
  have h0eq : a 0 * d 0 = d 0 := by rw [ha00, hw1, one_mul]
  rw [← h0eq]
  exact Finset.single_le_sum (fun ψ _ => mul_nonneg (ha0 ψ) (hd0 ψ))
    (Finset.mem_univ (0 : AddChar G ℂ))

/-- The Fourier coefficient of `A⋆A` is `‖rel_A‖²` (cast). -/
theorem coeffR260_starDens495 {A : Finset G} (ψ : AddChar G ℂ) :
    coeffR260 (starDens259 A) ψ = ((‖relCoeff264 A ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold starDens259
  rw [coeffR260_cross_self]
  congr 2
  unfold coeffR260 relCoeff264
  have hcast : castFun260 (densR259 A) = densityOfSubset A :=
    funext fun x => densR259_cast_densityOfSubset259 A x
  rw [hcast]

/-- **Weighted-to-unweighted `L²` transfer at `k=2`**:
`1 + Σ_{ψ≠0} ‖rel_A ψ‖⁴ ≤ knormPowLoc261 (B⋆B) (A⋆A) 2`. -/
theorem one_add_sum_rel_fourth_le_knormPow495 {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖relCoeff264 A ψ‖ ^ 4 ≤
      knormPowLoc261 (starDens259 B) (starDens259 A) 2 := by
  classical
  set f := starDens259 A with hfdef
  set w := starDens259 B with hwdef
  have hkn : knormPowLoc261 w f 2 =
      innerExp259 w (fun x => f x * f x) := by
    have hfun : (fun x => w x * |f x| ^ 2) = (fun x => w x * (f x * f x)) := by
      funext x
      rw [sq_abs]
      ring
    unfold knormPowLoc261 locExpect261 innerExp259 expectReal259
    rw [hfun]
  have hspecf : specPos260 f := specPos_starDens262 A
  have hspecw : specPos260 w := specPos_starDens262 B
  have hspecg : specPos260 (fun x => f x * f x) :=
    Erdos787Analytic.Sub279Km54.prop54_mul261 hspecf hspecf
  have hge : expectReal259 (fun x => f x * f x) ≤
      innerExp259 w (fun x => f x * f x) :=
    expectReal_le_innerExp_of_specPos495 hspecw hspecg
      (expectReal_starDens259 hB)
  have hparseval : expectReal259 (fun x => f x * f x) =
      ∑ ψ, ‖relCoeff264 A ψ‖ ^ 4 := by
    have h := fourier_parseval (castFun260 f)
    have hterm : ∀ ψ : AddChar G ℂ,
        ‖fourierCoeff (castFun260 f) ψ‖ ^ 2 = ‖relCoeff264 A ψ‖ ^ 4 := by
      intro ψ
      have hc : fourierCoeff (castFun260 f) ψ =
          ((‖relCoeff264 A ψ‖ ^ 2 : ℝ) : ℂ) := coeffR260_starDens495 ψ
      rw [hc]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (norm_nonneg _) _)]
      ring
    rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ)] at h
    calc expectReal259 (fun x => f x * f x)
        = (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖castFun260 f x‖ ^ 2 := by
          unfold expectReal259
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [castFun260, pow_two]
      _ = ∑ ψ, ‖relCoeff264 A ψ‖ ^ 4 := h.symm
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun ψ => ‖relCoeff264 A ψ‖ ^ 4) (Finset.mem_univ (0 : AddChar G ℂ))
  have h0term : ‖relCoeff264 A (0 : AddChar G ℂ)‖ ^ 4 = 1 := by
    rw [relCoeff264_zero hA]
    norm_num
  rw [h0term] at hsplit
  rw [hkn]
  linarith [hge, hparseval, hsplit]

/-- Moment monotonicity: for a density weight and `2 ≤ k`,
`‖f‖_{2,w} ≤ ‖f‖_{k,w}`. -/
theorem knormLoc261_two_le495 {w f : G → ℝ} (hw : isDensity260 w)
    {k : ℕ} (hk : 2 ≤ k) :
    knormLoc261 w f 2 ≤ knormLoc261 w f k := by
  have h2nn : 0 ≤ knormLoc261 w f 2 := knormLoc261_nonneg hw.1 f 2
  have hknn : 0 ≤ knormLoc261 w f k := knormLoc261_nonneg hw.1 f k
  have hpow : (knormLoc261 w f 2) ^ k ≤ knormPowLoc261 w f k :=
    eps_pow_le_knormPowLoc261_of_le hw f (by norm_num) hk
      (knormLoc261 w f 2) h2nn le_rfl
  rw [← knormLoc261_pow hw.1 f k (by omega)] at hpow
  exact le_of_pow_le_pow_left₀ (by omega) hknn hpow

/-! ## §1b. The disc deviation bound, centred at `β = |B|/|G|` -/

/-- `‖rel_A ψ‖ ≤ (2θ+θ²)^{1/4}` (as `√√`) for `ψ ≠ 0` when
`knormLoc261 (B⋆B) (A⋆A) 2 ≤ 1+θ`: each fourth power is at most `S₄`. -/
theorem norm_rel_le495 {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hkn : knormLoc261 (starDens259 B) (starDens259 A) 2 ≤ 1 + θ)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ‖relCoeff264 A ψ‖ ≤ Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) := by
  classical
  have hSnn : (0 : ℝ) ≤ 2 * θ + θ ^ 2 := by positivity
  have hS4 : ∑ ψ' ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 A ψ'‖ ^ 4 ≤ 2 * θ + θ ^ 2 := by
    have h1 := one_add_sum_rel_fourth_le_knormPow495 hA hB
    have h2 : knormPowLoc261 (starDens259 B) (starDens259 A) 2 ≤ (1 + θ) ^ 2 := by
      rw [← knormLoc261_pow (fun x => starDens259_nonneg hB x)
        (starDens259 A) 2 (by norm_num)]
      exact pow_le_pow_left₀
        (knormLoc261_nonneg (fun x => starDens259_nonneg hB x) _ 2) hkn 2
    linarith [h1, h2]
  have hterm : ‖relCoeff264 A ψ‖ ^ 4 ≤ 2 * θ + θ ^ 2 :=
    le_trans (Finset.single_le_sum (fun ψ' _ => pow_nonneg (norm_nonneg _) 4)
      (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩)) hS4
  have hsq : ‖relCoeff264 A ψ‖ ^ 2 ≤ Real.sqrt (2 * θ + θ ^ 2) := by
    rw [Real.le_sqrt (pow_nonneg (norm_nonneg _) 2) hSnn]
    have : (‖relCoeff264 A ψ‖ ^ 2) ^ 2 = ‖relCoeff264 A ψ‖ ^ 4 := by ring
    rw [this]
    exact hterm
  rw [Real.le_sqrt (norm_nonneg _) (Real.sqrt_nonneg _)]
  exact hsq

/-- **Disc deviation from `β`**: if `knormLoc261 (B⋆B) (A⋆A) 2 ≤ 1+θ` then
`|discNorm442 B W A A − |B|/|G|| ≤ (|B|/√(|W||A|))·√√(2θ+θ²)`.
The centre is `β`, not `1` (the `ψ=0` term of `discNorm442_eq442`). -/
theorem disc_sub_beta_le495 {B W A : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hA : A.Nonempty)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hkn : knormLoc261 (starDens259 B) (starDens259 A) 2 ≤ 1 + θ) :
    |discNorm442 B W A A - (B.card : ℝ) / (Fintype.card G : ℝ)| ≤
      ((B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (A.card : ℝ))) *
        Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) := by
  classical
  set β : ℝ := (B.card : ℝ) / (Fintype.card G : ℝ) with hβdef
  have hβnn : 0 ≤ β := by positivity
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set M : ℝ := Real.sqrt (Real.sqrt (2 * θ + θ ^ 2)) with hMdef
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  -- Fourier identity, split off the trivial character.
  have hdisc := discNorm442_eq442 hB hW hA hA
  have hterm0 : relCoeff264 W (0 : AddChar G ℂ) *
      (starRingEnd ℂ) (relCoeff264 A 0) *
        (starRingEnd ℂ) (relCoeff264 A 0) = 1 := by
    rw [relCoeff264_zero hW, relCoeff264_zero hA]
    simp
  have hsplit : (∑ ψ, relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
        (starRingEnd ℂ) (relCoeff264 A ψ)) =
      1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
          (starRingEnd ℂ) (relCoeff264 A ψ) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun ψ => relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
        (starRingEnd ℂ) (relCoeff264 A ψ)) (Finset.mem_univ (0 : AddChar G ℂ))
    rw [hterm0] at h
    exact h.symm
  have hdevcast : ((discNorm442 B W A A - β : ℝ) : ℂ) =
      (β : ℂ) * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
          (starRingEnd ℂ) (relCoeff264 A ψ) := by
    have hβc : (β : ℂ) = (B.card : ℂ) / (Fintype.card G : ℂ) := by
      rw [hβdef]
      simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    calc ((discNorm442 B W A A - β : ℝ) : ℂ)
        = ((discNorm442 B W A A : ℝ) : ℂ) - (β : ℂ) := by push_cast; ring
      _ = (β : ℂ) * (1 + ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
            relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
              (starRingEnd ℂ) (relCoeff264 A ψ)) - (β : ℂ) := by
          rw [hdisc, hsplit, hβc]
      _ = (β : ℂ) * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
            relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
              (starRingEnd ℂ) (relCoeff264 A ψ) := by ring
  have hnormdev : ‖((discNorm442 B W A A - β : ℝ) : ℂ)‖ ≤
      β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) := by
    rw [hdevcast, norm_mul]
    have hβnorm : ‖(β : ℂ)‖ = β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβnn]
    rw [hβnorm]
    refine mul_le_mul_of_nonneg_left ?_ hβnn
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
    have hle := norm_rel_le495 hA hB hθ0 hkn hψ0
    calc ‖relCoeff264 W ψ * (starRingEnd ℂ) (relCoeff264 A ψ) *
            (starRingEnd ℂ) (relCoeff264 A ψ)‖
        = ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖ * ‖relCoeff264 A ψ‖ := by
          simp
      _ = M * (‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) -
            (M - ‖relCoeff264 A ψ‖) * (‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) := by
          ring
      _ ≤ M * (‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) := by
          have hnn : 0 ≤ (M - ‖relCoeff264 A ψ‖) *
              (‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) :=
            mul_nonneg (by linarith [hle])
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith
  -- Spectral mass bound of Beker A.5 (19), in `relCoeff264` form.
  have hmass : (∑ ψ, ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((W.card : ℝ) * (A.card : ℝ)) :=
    sum_norm_mul_norm_fourier_le hW hA
  have herase_le : (∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) ≤
      ∑ ψ, ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfinal : β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) ≤
      ((B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (A.card : ℝ))) * M := by
    have h1 : β * (M * ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          ‖relCoeff264 W ψ‖ * ‖relCoeff264 A ψ‖) ≤
        β * (M * ((Fintype.card G : ℝ) /
          Real.sqrt ((W.card : ℝ) * (A.card : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hβnn
      exact mul_le_mul_of_nonneg_left (herase_le.trans hmass) hMnn
    refine le_trans h1 (le_of_eq ?_)
    rw [hβdef]
    field_simp [hNpos.ne']
  have habs : |discNorm442 B W A A - β| =
      ‖((discNorm442 B W A A - β : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  exact hnormdev.trans hfinal

/-- Interval form at `θ = 1/4`, any `k ≥ 2` with `knorm_k < 1+1/4`
(the negation of Sub405's trigger): `disc ∈ [β−Δ, β+Δ]` with
`Δ = (|B|/√(|W||A|))·√(3/4)`. -/
theorem discNorm_interval_of_knorm495 {B W A : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hA : A.Nonempty)
    {k : ℕ} (hk : 2 ≤ k)
    (hkn : knormLoc261 (starDens259 B) (starDens259 A) k ≤ 1 + 1 / 4) :
    |discNorm442 B W A A - (B.card : ℝ) / (Fintype.card G : ℝ)| ≤
      ((B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (A.card : ℝ))) *
        Real.sqrt (3 / 4) := by
  have hkn2 : knormLoc261 (starDens259 B) (starDens259 A) 2 ≤ 1 + 1 / 4 :=
    (knormLoc261_two_le495 (isDensity_starDens262 hB) hk).trans hkn
  have h := disc_sub_beta_le495 hB hW hA (by norm_num) hkn2
  have hsqrt : Real.sqrt (Real.sqrt (2 * (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2)) =
      Real.sqrt (3 / 4) := by
    congr 2
    norm_num
  rwa [hsqrt] at h

/-- `γ`-form: if `|W| ≤ |A|` (e.g. `W = 2A`) and `γ = |W|/|B|`, then
`|disc − β| ≤ √(3/4)/γ` at `θ = 1/4`. -/
theorem disc_interval_gamma495 {B W A : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hA : A.Nonempty)
    (hWA : (W.card : ℝ) ≤ (A.card : ℝ))
    {k : ℕ} (hk : 2 ≤ k)
    (hkn : knormLoc261 (starDens259 B) (starDens259 A) k ≤ 1 + 1 / 4) :
    |discNorm442 B W A A - (B.card : ℝ) / (Fintype.card G : ℝ)| ≤
      Real.sqrt (3 / 4) / ((W.card : ℝ) / (B.card : ℝ)) := by
  have h := discNorm_interval_of_knorm495 hB hW hA hk hkn
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hW
  have hsqrt : (W.card : ℝ) ≤ Real.sqrt ((W.card : ℝ) * (A.card : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), pow_two]
    exact mul_le_mul_of_nonneg_left hWA (Nat.cast_nonneg _)
  have hdiv : (B.card : ℝ) / Real.sqrt ((W.card : ℝ) * (A.card : ℝ)) ≤
      (B.card : ℝ) / (W.card : ℝ) :=
    div_le_div_of_nonneg_left hBpos.le hWpos hsqrt
  refine h.trans ?_
  have heq : Real.sqrt (3 / 4) / ((W.card : ℝ) / (B.card : ℝ)) =
      ((B.card : ℝ) / (W.card : ℝ)) * Real.sqrt (3 / 4) := by
    field_simp [hWpos.ne', hBpos.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)

/-! ## §1c. Counterexample: `δ = 1/4` centred at `1` is false -/

theorem bohrSet_empty495 {ρ : ℝ} :
    bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- **Counterexample to the naive interval**: `G = ZMod 12`, `B = G`
(`Γ = ∅`), `A = {2,5,6,10,11}`, `k = 2`: `knorm < 1+1/4` but
`discNorm442 B (2A) A A = 39/25 > 1+1/4`. So no bound
`disc ∈ [1−1/4, 1+1/4]` follows from `¬trigger` alone. -/
theorem not_disc_interval_one_quarter495 :
    ∃ A : Finset (ZMod 12), A.Nonempty ∧
      ¬ ((1 : ℝ) + 1 / 4 ≤ knormLoc261
        (starDens259 (bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) 1))
        (starDens259 A) 2) ∧
      discNorm442 (bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) 1)
        (W0of A) A A = 39 / 25 := by
  classical
  refine ⟨{2, 5, 6, 10, 11}, by decide, ?_, ?_⟩
  · -- knorm computation via Sub270 `knormPow_starDens259`
    have hB : bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) (1 : ℝ) =
        Finset.univ := bohrSet_empty495
    have hAne : ({2, 5, 6, 10, 11} : Finset (ZMod 12)).Nonempty := by decide
    have hAcard : (({2, 5, 6, 10, 11} : Finset (ZMod 12)).card : ℝ) = 5 := by
      have h : ({2, 5, 6, 10, 11} : Finset (ZMod 12)).card = 5 := by decide
      exact_mod_cast h
    have hstar1 : starDens259 (Finset.univ : Finset (ZMod 12)) =
        fun _ => (1 : ℝ) := by
      funext x
      simp [starDens259, crossCorrR259, densR259, expectReal259, ZMod.card 12]
    have hsumR : (∑ x : ZMod 12,
        ((rMinus241 ({2, 5, 6, 10, 11} : Finset (ZMod 12)) x : ℝ)) ^ 2) = 71 := by
      have hnat : (∑ x : ZMod 12,
          (rMinus241 ({2, 5, 6, 10, 11} : Finset (ZMod 12)) x) ^ 2) = 71 := by
        decide
      exact_mod_cast hnat
    have hknPowVal : knormPowLoc261
        (starDens259 (bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) 1))
        (starDens259 ({2, 5, 6, 10, 11} : Finset (ZMod 12))) 2 = 852 / 625 := by
      rw [hB, hstar1]
      have heq : knormPowLoc261 (fun _ => (1 : ℝ))
          (starDens259 ({2, 5, 6, 10, 11} : Finset (ZMod 12))) 2 =
          knormPow259 (starDens259 ({2, 5, 6, 10, 11} : Finset (ZMod 12))) 2 := by
        unfold knormPowLoc261 locExpect261 knormPow259
        congr 2
        funext x
        ring
      rw [heq]
      have h := knormPow_starDens259 hAne 1
      rw [show (1 + 1 : ℕ) = 2 from rfl] at h
      rw [h, hsumR, hAcard]
      norm_num [ZMod.card 12]
    intro hge
    have hpow : ((1 : ℝ) + 1 / 4) ^ 2 ≤
        (knormLoc261 (starDens259 (bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) 1))
          (starDens259 ({2, 5, 6, 10, 11} : Finset (ZMod 12))) 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    rw [knormLoc261_pow (fun x => starDens259_nonneg
      (by rw [bohrSet_empty495]; exact Finset.univ_nonempty) x) _ 2
      (by norm_num), hknPowVal] at hpow
    norm_num at hpow
  · -- disc computation: 13 of 25 pairs land in `2A`, `γ⁻¹ = 3`
    have hB : bohrSet (∅ : Finset (AddChar (ZMod 12) ℂ)) (1 : ℝ) =
        Finset.univ := bohrSet_empty495
    have hW : W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12)) =
        {0, 4, 8, 10} := by decide
    have hWcard : ((W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))).card : ℝ) = 4 := by
      have h : (W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))).card = 4 := by
        rw [hW]
        decide
      exact_mod_cast h
    have hBcard : ((Finset.univ : Finset (ZMod 12)).card : ℝ) = 12 := by
      simp [ZMod.card 12]
    have hAcard : (({2, 5, 6, 10, 11} : Finset (ZMod 12)).card : ℝ) = 5 := by
      have h : ({2, 5, 6, 10, 11} : Finset (ZMod 12)).card = 5 := by decide
      exact_mod_cast h
    have hhits : ((({2, 5, 6, 10, 11} : Finset (ZMod 12)) ×ˢ
        ({2, 5, 6, 10, 11} : Finset (ZMod 12))).filter
        (fun p => p.1 + p.2 ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12)))).card = 13 := by
      decide
    rw [hB]
    unfold discNorm442
    rw [hWcard, hBcard, hAcard]
    have hinv : (((4 : ℝ) / 12))⁻¹ = 3 := by norm_num
    have hnum : (∑ x ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
        ∑ y ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
          (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
            then ((4 : ℝ) / 12)⁻¹ else 0)) = 39 := by
      rw [hinv]
      have hterm : ∀ x y : ZMod 12,
          (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
            then (3 : ℝ) else 0) =
          3 * (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
            then (1 : ℝ) else 0) := by
        intro x y
        by_cases h : x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12)) <;>
          simp [h]
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
        (fun y _ => hterm x y))]
      have hsum1 : (∑ x ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
          ∑ y ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
            (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
              then (1 : ℝ) else 0)) = 13 := by
        calc (∑ x ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
              ∑ y ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
                (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
                  then (1 : ℝ) else 0))
            = ∑ p ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)) ×ˢ
                ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
                (if p.1 + p.2 ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
                  then (1 : ℝ) else 0) :=
              (Finset.sum_product' _ _
                (fun x y => if x + y ∈
                  W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
                  then (1 : ℝ) else 0)).symm
          _ = (((({2, 5, 6, 10, 11} : Finset (ZMod 12)) ×ˢ
                ({2, 5, 6, 10, 11} : Finset (ZMod 12))).filter
                (fun p => p.1 + p.2 ∈
                  W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12)))).card : ℝ) := by
              rw [Finset.sum_boole]
          _ = 13 := by rw [hhits]; norm_num
      calc (∑ x ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
            ∑ y ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
              3 * (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
                then (1 : ℝ) else 0))
          = 3 * (∑ x ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
              ∑ y ∈ ({2, 5, 6, 10, 11} : Finset (ZMod 12)),
                (if x + y ∈ W0of ({2, 5, 6, 10, 11} : Finset (ZMod 12))
                  then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
        _ = 39 := by rw [hsum1]; norm_num
    rw [hnum]
    norm_num

/-! ## §2. Covariance bound: ZMod diagonal bound and ℤ transfer -/

/-- ℤ row mean `rowCount/(γ|A|)` (Sub537 `intRowCount492`). -/
noncomputable def rowMeanInt495 (A : Finset ℤ) (γ : ℝ) (x : ℤ) : ℝ :=
  (intRowCount492 A x : ℝ) / ((A.card : ℝ) * γ)

/-- **Transfer**: at a Freiman order-2 iso `f : ℤ → ZMod N₀`, the ℤ
covariance sum over `A` equals the ZMod covariance sum over `A.image f`
(Sub537 `rowCount_image_f492`). -/
theorem sum_sq_rowMeanInt_eq495 {N0 : ℕ} [NeZero N0] {A : Finset ℤ}
    {f : ℤ → ZMod N0}
    (hf : IsAddFreimanIso 2 (↑A : Set ℤ) (↑(A.image f) : Set (ZMod N0)) f)
    {B0 : Finset (ZMod N0)} {γ0 : ℝ} :
    (∑ x ∈ A, (rowMeanInt495 A γ0 x -
        discNorm442 B0 (W0of (A.image f)) (A.image f) (A.image f)) ^ 2) =
      ∑ y ∈ A.image f, (rowMeanZ491 (A.image f) (W0of (A.image f)) γ0 y -
        discNorm442 B0 (W0of (A.image f)) (A.image f) (A.image f)) ^ 2 := by
  classical
  have hinj : Set.InjOn f ↑A := Sub252MainTerm.injOn_of_freiman252 hf
  rw [Finset.sum_image (fun x hx y hy hxy =>
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hcard : (A.image f).card = A.card :=
    Erdos787Analytic.Sub503Transfer.card_image486 (Finset.Subset.refl A) hf
  unfold rowMeanInt495 rowMeanZ491
  rw [rowCount_image_f492 hf hx, hcard]

/-- **Covariance bound over the piece (ZMod form)**:
`Σ_{y∈X₀}(R(y)−disc)² ≤ 4√(2θ+θ²)·|B₀|²/|W₀|` when
`knormLoc261 (B₀⋆B₀) (X₀⋆X₀) 2 ≤ 1+θ`, `γ₀ = |W₀|/|B₀|`.
Proof: `(R−disc)² ≤ 2(R−β)²+2(disc−β)²` pointwise; sum over `X₀` is at most
the diagonal sum over `G` (Sub546 `varG_univ494`, bounded by
`‖rel_{X₀}ψ‖² ≤ √(2θ+θ²)` for `ψ≠0` via §1a) plus the §1b disc deviation. -/
theorem covBound_zmod_of_knorm495 {N0 : ℕ} [NeZero N0]
    {B0 X0 : Finset (ZMod N0)} (hB : B0.Nonempty) (hX : X0.Nonempty)
    {γ0 θ : ℝ} (hγ0 : 0 < γ0) (hθ0 : 0 ≤ θ)
    (hγeq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hkn : knormLoc261 (starDens259 B0) (starDens259 X0) 2 ≤ 1 + θ) :
    (∑ y ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 y -
        discNorm442 B0 (W0of X0) X0 X0) ^ 2) ≤
      4 * Real.sqrt (2 * θ + θ ^ 2) * (B0.card : ℝ) ^ 2 /
        ((W0of X0).card : ℝ) := by
  classical
  set W := W0of X0 with hWdef
  have hWne : W.Nonempty := hX.image _
  set S : ℝ := 2 * θ + θ ^ 2 with hSdef
  have hSnn : 0 ≤ S := by positivity
  set β : ℝ := (B0.card : ℝ) / (N0 : ℝ) with hβdef
  have hNpos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast NeZero.pos N0
  have hBpos : (0 : ℝ) < (B0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hXpos : (0 : ℝ) < (X0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hWne
  have hβnn : 0 ≤ β := by positivity
  -- `‖rel_{X₀} ψ‖² ≤ √S` for `ψ ≠ 0` (§1a via `norm_rel_le495`).
  have hrelSq : ∀ ψ : AddChar (ZMod N0) ℂ, ψ ≠ 0 →
      ‖relCoeff264 X0 ψ‖ ^ 2 ≤ Real.sqrt S := by
    intro ψ hψ
    have hle := norm_rel_le495 hX hB hθ0 hkn hψ
    have hM : (Real.sqrt (Real.sqrt S)) * (Real.sqrt (Real.sqrt S)) =
        Real.sqrt S :=
      Real.mul_self_sqrt (Real.sqrt_nonneg S)
    calc ‖relCoeff264 X0 ψ‖ ^ 2
        = ‖relCoeff264 X0 ψ‖ * ‖relCoeff264 X0 ψ‖ := by ring
      _ ≤ Real.sqrt (Real.sqrt S) * Real.sqrt (Real.sqrt S) :=
          mul_le_mul hle hle (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt S := hM
  -- Diagonal over `G` (Sub546 `varG_univ494`) bounded.
  have hvarG : (∑ y : ZMod N0,
        (rowMeanZ491 X0 W γ0 y - β) ^ 2) ≤
      (B0.card : ℝ) ^ 2 * Real.sqrt S / (W.card : ℝ) := by
    have hdiag := varG_univ494 hB hWne hX hγeq
    rw [hdiag]
    have hterm : ∀ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N0) ℂ),
        β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X0 ψ‖ ^ 2 ≤
          β ^ 2 * Real.sqrt S * ‖relCoeff264 W ψ‖ ^ 2 := by
      intro ψ hψ
      have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
      have hle := hrelSq ψ hψ0
      have hnn : (0 : ℝ) ≤ β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 := by positivity
      calc β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X0 ψ‖ ^ 2
          ≤ β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 * Real.sqrt S :=
            mul_le_mul_of_nonneg_left hle hnn
        _ = β ^ 2 * Real.sqrt S * ‖relCoeff264 W ψ‖ ^ 2 := by ring
    have hsumle : (∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N0) ℂ),
          β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X0 ψ‖ ^ 2) ≤
        β ^ 2 * Real.sqrt S * ((N0 : ℝ) / (W.card : ℝ)) := by
      calc (∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N0) ℂ),
            β ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 * ‖relCoeff264 X0 ψ‖ ^ 2)
          ≤ ∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N0) ℂ),
              β ^ 2 * Real.sqrt S * ‖relCoeff264 W ψ‖ ^ 2 :=
            Finset.sum_le_sum hterm
        _ = β ^ 2 * Real.sqrt S *
              ∑ ψ ∈ Finset.univ.erase (0 : AddChar (ZMod N0) ℂ),
                ‖relCoeff264 W ψ‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ β ^ 2 * Real.sqrt S * ((N0 : ℝ) / (W.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun ψ _ _ => sq_nonneg _)) ?_
            have hparsev := sum_relCoeff_sq442 hWne
            rw [ZMod.card N0] at hparsev
            exact hparsev.le
    have hmul := mul_le_mul_of_nonneg_left hsumle hNpos.le
    refine le_trans hmul (le_of_eq ?_)
    rw [hβdef]
    field_simp [hNpos.ne', hWpos.ne']
  -- Disc deviation (§1b).
  have hdiscDev : |discNorm442 B0 W X0 X0 - β| ≤
      ((B0.card : ℝ) / Real.sqrt ((W.card : ℝ) * (X0.card : ℝ))) *
        Real.sqrt (Real.sqrt S) := by
    have h := disc_sub_beta_le495 hB hWne hX hθ0 hkn
    rw [ZMod.card N0] at h
    exact h
  have hdiscSq : (discNorm442 B0 W X0 X0 - β) ^ 2 ≤
      (B0.card : ℝ) ^ 2 * Real.sqrt S / ((W.card : ℝ) * (X0.card : ℝ)) := by
    have hΔnn : (0 : ℝ) ≤ ((B0.card : ℝ) /
        Real.sqrt ((W.card : ℝ) * (X0.card : ℝ))) * Real.sqrt (Real.sqrt S) :=
      by positivity
    have hsq : (discNorm442 B0 W X0 X0 - β) ^ 2 ≤
        (((B0.card : ℝ) / Real.sqrt ((W.card : ℝ) * (X0.card : ℝ))) *
          Real.sqrt (Real.sqrt S)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiscDev 2
    refine le_trans hsq (le_of_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)), Real.sq_sqrt (Real.sqrt_nonneg S)]
    field_simp
  have hXsq : (∑ y ∈ X0, (rowMeanZ491 X0 W γ0 y - β) ^ 2) ≤
      (B0.card : ℝ) ^ 2 * Real.sqrt S / (W.card : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X0)
      (fun y _ _ => sq_nonneg _)) hvarG
  have hpoint : ∀ y : ZMod N0,
      (rowMeanZ491 X0 W γ0 y - discNorm442 B0 W X0 X0) ^ 2 ≤
        2 * (rowMeanZ491 X0 W γ0 y - β) ^ 2 +
          2 * (discNorm442 B0 W X0 X0 - β) ^ 2 := by
    intro y
    nlinarith [sq_nonneg ((rowMeanZ491 X0 W γ0 y - β) +
      (discNorm442 B0 W X0 X0 - β))]
  have hsumDisc : (X0.card : ℝ) * (discNorm442 B0 W X0 X0 - β) ^ 2 ≤
      (B0.card : ℝ) ^ 2 * Real.sqrt S / (W.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdiscSq hXpos.le
    refine le_trans h (le_of_eq ?_)
    field_simp [hXpos.ne', hWpos.ne']
  calc (∑ y ∈ X0, (rowMeanZ491 X0 W γ0 y -
          discNorm442 B0 W X0 X0) ^ 2)
      ≤ ∑ y ∈ X0, (2 * (rowMeanZ491 X0 W γ0 y - β) ^ 2 +
          2 * (discNorm442 B0 W X0 X0 - β) ^ 2) :=
        Finset.sum_le_sum fun y _ => hpoint y
    _ = 2 * (∑ y ∈ X0, (rowMeanZ491 X0 W γ0 y - β) ^ 2) +
          2 * ((X0.card : ℝ) * (discNorm442 B0 W X0 X0 - β) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((B0.card : ℝ) ^ 2 * Real.sqrt S / (W.card : ℝ)) +
          2 * ((B0.card : ℝ) ^ 2 * Real.sqrt S / (W.card : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hXsq (by norm_num))
          (mul_le_mul_of_nonneg_left hsumDisc (by norm_num))
    _ = 4 * Real.sqrt S * (B0.card : ℝ) ^ 2 / (W.card : ℝ) := by ring

/-- **Covariance bound, `γ`-form**: with `γ₀ = |W₀|/|B₀|`, `W₀ = 2X₀`,
`Σ_{y∈X₀}(R−disc)² ≤ (4√(2θ+θ²)/γ₀²)·|X₀|`, i.e. Sub546
`CovBound494 B₀ X₀ γ₀ (8√(2θ+θ²)/γ₀²)`. -/
theorem covBound494_of_knorm495 {N0 : ℕ} [NeZero N0]
    {B0 X0 : Finset (ZMod N0)} (hB : B0.Nonempty) (hX : X0.Nonempty)
    {γ0 θ : ℝ} (hγ0 : 0 < γ0) (hθ0 : 0 ≤ θ)
    (hγeq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hkn : knormLoc261 (starDens259 B0) (starDens259 X0) 2 ≤ 1 + θ) :
    CovBound494 B0 X0 γ0 (8 * Real.sqrt (2 * θ + θ ^ 2) / γ0 ^ 2) := by
  have htot := covBound_zmod_of_knorm495 hB hX hγ0 hθ0 hγeq hkn
  have hBpos : (0 : ℝ) < (B0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < ((W0of X0).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr (hX.image _)
  have hWX : ((W0of X0).card : ℝ) ≤ (X0.card : ℝ) := by
    have h : (W0of X0).card ≤ X0.card := Finset.card_image_le
    exact_mod_cast h
  have hγle : (4 * Real.sqrt (2 * θ + θ ^ 2) * (B0.card : ℝ) ^ 2 /
        ((W0of X0).card : ℝ)) ≤
      (4 * Real.sqrt (2 * θ + θ ^ 2) / γ0 ^ 2) * (X0.card : ℝ) := by
    have hγ2 : γ0 ^ 2 = ((W0of X0).card : ℝ) ^ 2 / (B0.card : ℝ) ^ 2 := by
      rw [hγeq, div_pow]
    have h1 : (B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ) ≤
        (X0.card : ℝ) * ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ) ^ 2) := by
      have heq : (X0.card : ℝ) * ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ) ^ 2) =
          ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ)) *
            ((X0.card : ℝ) / ((W0of X0).card : ℝ)) := by
        field_simp [hWpos.ne']
      rw [heq]
      have hge1 : (1 : ℝ) ≤ (X0.card : ℝ) / ((W0of X0).card : ℝ) :=
        (one_le_div hWpos).mpr hWX
      calc (B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ)
          = ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ)) * 1 := by ring
        _ ≤ ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ)) *
              ((X0.card : ℝ) / ((W0of X0).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
    calc (4 * Real.sqrt (2 * θ + θ ^ 2) * (B0.card : ℝ) ^ 2 /
          ((W0of X0).card : ℝ))
        = (4 * Real.sqrt (2 * θ + θ ^ 2)) *
            ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ)) := by ring
      _ ≤ (4 * Real.sqrt (2 * θ + θ ^ 2)) *
            ((X0.card : ℝ) * ((B0.card : ℝ) ^ 2 / ((W0of X0).card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 * Real.sqrt (2 * θ + θ ^ 2) / γ0 ^ 2) * (X0.card : ℝ) := by
          rw [hγ2]
          field_simp [hWpos.ne', hBpos.ne', hγ0.ne']
  refine le_trans htot ?_
  have heq : ((8 * Real.sqrt (2 * θ + θ ^ 2) / γ0 ^ 2) / 2) * (X0.card : ℝ) =
      (4 * Real.sqrt (2 * θ + θ ^ 2) / γ0 ^ 2) * (X0.card : ℝ) := by ring
  rw [heq]
  exact hγle

/-- **Covariance bound, ℤ form**: for `A ⊆ ℤ` with Freiman iso
`f : ℤ → ZMod N₀` onto `X₀ = A.image f`, `γ₀ = |2X₀|/|B₀|`, knorm₂ ≤ 1+θ:
`Σ_{x∈A}(R_ℤ(x)−disc)² ≤ 4√(2θ+θ²)·|B₀|²/|2X₀|`. Here `γ₀` is the
carrier density `|2X₀|/|B₀|`, not the box density `|A|/(M+1)`. -/
theorem covBound_int495 {N0 : ℕ} [NeZero N0] {A : Finset ℤ} {f : ℤ → ZMod N0}
    (hf : IsAddFreimanIso 2 (↑A : Set ℤ) (↑(A.image f) : Set (ZMod N0)) f)
    (hA : A.Nonempty) {B0 : Finset (ZMod N0)} (hB : B0.Nonempty)
    {γ0 θ : ℝ} (hγ0 : 0 < γ0) (hθ0 : 0 ≤ θ)
    (hγeq : γ0 = ((W0of (A.image f)).card : ℝ) / (B0.card : ℝ))
    (hkn : knormLoc261 (starDens259 B0) (starDens259 (A.image f)) 2 ≤ 1 + θ) :
    (∑ x ∈ A, (rowMeanInt495 A γ0 x -
        discNorm442 B0 (W0of (A.image f)) (A.image f) (A.image f)) ^ 2) ≤
      4 * Real.sqrt (2 * θ + θ ^ 2) * (B0.card : ℝ) ^ 2 /
        ((W0of (A.image f)).card : ℝ) := by
  rw [sum_sq_rowMeanInt_eq495 hf]
  exact covBound_zmod_of_knorm495 hB (hA.image f) hγ0 hθ0 hγeq hkn

/-! ## §3. `θ`-parametrisation: general stage 1+2, hard-coded `1/4` downstream -/

/-- **Stage 1+2 pair at general deviation `θ ∈ (0,1]`** (Sub405
`regular_pair` with `ε₀ := θ` in place of `1/4`, and `k' = max k n`
chosen by `exists_pow_lt_of_lt_one` in place of the hard-coded `257`).
The trigger bound produced is `(θ/4)/8` at sublevel `θ/4`. -/
theorem regular_pair_theta495 {A : Finset G} {Γ : Finset (AddChar G ℂ)}
    {ρ η d0 θ : ℝ} {k : ℕ}
    (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hθpos : 0 < θ) (hθ1 : θ ≤ 1)
    (hsmall : 100 * η * (Γ.card : ℝ) ≤ θ / 4)
    (hηle : η ≤ 1 / (100 * (Γ.card : ℝ)))
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤
      (A.card : ℝ) / (Fintype.card G : ℝ))
    (hnorm : 1 + θ ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ (k' : ℕ) (X Y : Finset G) (t : G) (d : ℝ), k ≤ k' ∧ 0 ≤ d ∧ d ≤ d0 + 1 ∧
      Stage2Pair269 A θ (bohrSet Γ (η * ρ))
        ((bohrSet Γ ρ).image (fun b => t - b)) X Y d k' := by
  classical
  have hloss0 : 0 ≤ 100 * η * (Γ.card : ℝ) := by positivity
  obtain ⟨t, _htmem, hnormt⟩ :=
    stage1_package_of_smoothing263 (ε0 := θ) hA hρ hη.le hk hθpos.le
      hloss0 (by linarith) hnorm
      (fun f hf => cor710_of_isRegular262 hρ hη hηle hreg hf)
      (pow_gap263 hθpos.le hθ1 hk hloss0 hsmall)
  have hBδne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hη.le hρ)⟩
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hCne : ((bohrSet Γ ρ).image (fun b => t - b)).Nonempty :=
    hB0ne.image _
  have hstage1norm : 1 + 2 * (θ / 4) ≤ knormLoc261
      (convR260 (densR259 (bohrSet Γ (η * ρ)))
        (densR259 ((bohrSet Γ ρ).image (fun b => t - b))))
      (starDens259 A) k := by
    have e : (1 : ℝ) + 2 * (θ / 4) = 1 + θ / 2 := by ring
    rw [e]
    exact hnormt
  obtain ⟨d, hd, hd0, hd1⟩ := d_le_of_density274 hA hdens
  set ε : ℝ := θ / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 16 by linarith) ha1
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδne hCne hk hk'ge hεpos.le hεle1 hd
      (by exact hstage1norm)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδne (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hCne (lt_of_lt_of_le hsizepos hsizeC)
  have htrig : innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (θ / 4)) ≤ (θ / 4) / 8 := by
    calc innerExp259 (convR260 (densR259 C') (densR259 B'))
          (subInd262 A (θ / 4))
        = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
          rw [subInd_eq_sublevel263]
          congr 1
          funext x
          exact convR260_comm263 _ _ x
      _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
      _ ≤ ε / 8 := hbound
      _ = (θ / 4) / 8 := by rw [hεdef]
  exact ⟨k', C', B', t, d, hk'ge, hd0, hd1, hC'sub, hB'sub, hC'ne, hB'ne,
    htrig, hsizeB, hsizeC⟩

/-- **Lemma 8.4 gain at general `θ`**, modulo the specific stage-3 input
`Stage3InputSpecific269` at `θ` (Sub321 `lemma84_of_stage2_specific269`
fed by Sub321 `stage1_strong269`): gain `1+θ/8`. -/
theorem lemma84_gain_theta495 {A : Finset G} {Γ : Finset (AddChar G ℂ)}
    {ρ θ : ℝ} {k : ℕ}
    (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hΓcard : 1 ≤ Γ.card)
    (hθpos : 0 < θ) (hθ1 : θ ≤ 1) (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + θ ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k)
    {rbound sbound : ℝ}
    (hspec : Stage3InputSpecific269 A (bohrSet Γ ρ) k θ rbound sbound) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ t : G, IsProperProg262 P r'
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + t) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + θ / 8) * ((A.card : ℝ) / (Fintype.card G : ℝ))
          ≤ ((A ∩ P).card : ℝ) / (P.card : ℝ) := by
  have hstage1 := stage1_strong269 hA hρ hΓcard hθpos hθ1 hk hreg hnorm
  exact lemma84_of_stage2_specific269 hA ⟨0, zero_mem_bohrSet hρ⟩ hk
    hθpos hθ1 hstage1 hspec

/-- **Sub405 `density_increment` at `θ = 1/4`**, restated with the gain
written as `1+θ/8` (so `θ=1/4` gives `1+(1/4)/8 = 1+1/32`). This is the
only deviation at which the in-tree `Padding.from_norm`/`local_stage`
discharge (radius floor, sublevel `1/16`, `k'=max k 257`, `ε85=1/512`)
is proved. -/
theorem density_increment_theta495 {r' : ℕ} {Ns' m : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ δ rn θ : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} {k : ℕ}
    (hθ : θ = 1 / 4)
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) (hinj : Function.Injective Ns')
    (hA : A2.Nonempty) (hk : 1 ≤ k)
    (hkt : (k : ℝ) ≤ 22 * ((4 * (Nat.ceil (d0 + 1) + 1) : ℕ) : ℝ))
    (hreg : IsRegularBohr Γ ρ) (hρfloor : δ / 12 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓcard : Γ.card = r')
    (hrank : (r' : ℝ) ≤ rn) (hrn : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hδeq : δ = (1 / 512) / (2 * rn))
    (hlarge : ∀ i, 3 ≤ δ * (Ns' i : ℝ))
    (hm : ∀ i, m i ≤ shrunkM265 δ Ns' i) (hB : doubledCube263 Ns' m = bohrSet Γ ρ)
    (hd0 : 0 ≤ d0) (hdens : (2 : ℝ) ^ (-(d0 + 1)) ≤
      (A2.card : ℝ) / (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ))
    (hnorm : 1 + θ ≤ Erdos787Analytic.Sub282Km58.knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k) :
    ∃ P : Finset (∀ i, ZMod (Ns' i)), ∃ rprog : ℕ,
      ∃ θ' : ∀ i, ZMod (Ns' i), IsProperProg262 P rprog
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ')
      ∧ (rprog : ℝ) ≤ (Γ.card : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
      ∧ (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) *
        (2 : ℝ) ^ (-((localCoeff * (K63_278 : ℝ)) * (d0 + 2) ^ 10
          + localCoeff * (d0 + 2) ^ 2 * ((r' : ℝ) + 1))) ≤ (P.card : ℝ)
      ∧ (1 + θ / 8) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
        ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := by
  subst hθ
  exact density_increment hprime hinj hA hk hkt hreg hρfloor hρle1 hΓ1
    hΓcard hrank hrn hδeq hlarge hm hB hd0 hdens hnorm

/-- **Numeric obstruction to `k' ≤ 257` at general `θ`**: at `θ = 1/8`
(`ε = θ/4`, `a = 2^{−θ/8} = 2^{−1/64}`), the Cor. 4.13 trigger bound
`2·a^{k'} ≤ (θ/4)/8` already fails at `k' = 257`
(`2·2^{−257/64} > 1/16 > 1/256`). Hence Sub405's fixed `max k 257`
cannot serve general `θ` through the in-tree Cor. 4.13 route; the
required `k'(θ)` breaks the `Dpar279_pow4_le279` cap `k3 ≤ max k2 257`
behind the rank bound `(525)⁴(d0+2)⁸`. -/
theorem cor413_trigger_k257_insufficient495 :
    ¬ ((2 : ℝ) * ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ 257 ≤ ((1 / 8 : ℝ) / 4) / 8) := by
  intro h
  have h257 : ((2 : ℝ) ^ (-(1 / 64 : ℝ))) ^ 257 = (2 : ℝ) ^ (-(257 / 64 : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 64 : ℝ))) 257,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num
  have hgt : (2 : ℝ) ^ (-(5 : ℝ)) < (2 : ℝ) ^ (-(257 / 64 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h256 : ((1 / 8 : ℝ) / 4) / 8 = 1 / 256 := by norm_num
  rw [h257, h256] at h
  have h16 : (1 / 16 : ℝ) < 2 * (2 : ℝ) ^ (-(257 / 64 : ℝ)) := by
    have hlt := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < 2 by norm_num)
    rw [h5] at hlt
    linarith [hlt]
  linarith [h, h16]

/-- The `Dpar` budget cap quoted verbatim: the `(525)⁴(d0+2)⁸` rank bound
needs `k3 ≤ max k2 257` (Sub372), which the `θ`-general stage-2 choice
`k'(θ)` above violates for small `θ`. -/
theorem dpar_pow4_le495 {d0 d : ℝ} {k_in k2 k3 aB : ℕ}
    (hd0 : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3 : k3 ≤ max k2 257) (haB : aB ≤ 2) :
    (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
  Dpar279_pow4_le279 hd0 hdnn hdle hkin hk2 hk3 haB

/-! ## §4. Iteration with a knorm-terminal branch -/

/-- Doubles of a finset in a general finite abelian group. -/
def doubles495 {H : Type*} [AddCommGroup H] [DecidableEq H] (X : Finset H) :
    Finset H :=
  X.image (fun z => z + z)

/-- **Knorm-terminal datum** at a ℤ-box piece: its mod-`Ns` image `A₂` in
`∏ ZMod (Ns i)` has `knormLoc261 (Bohr(Γ,ρ)⋆) (A₂⋆) k ≤ 1+1/4` for some
`k ≥ 2` (the negation of Sub405's trigger, at an exponent where §1
moment monotonicity applies). -/
def KnormTerminal495 {r : ℕ} (Ns : Fin r → ℕ) (hNs : ∀ i, 0 < Ns i)
    (A : Finset (Fin r → ℤ)) : Prop :=
  letI : ∀ i, NeZero (Ns i) := fun i => ⟨(hNs i).ne'⟩
  ∃ (Γ : Finset (AddChar (∀ i, ZMod (Ns i)) ℂ)) (ρ : ℝ) (k : ℕ),
    0 ≤ ρ ∧ (A.image (modMap262 Ns)).Nonempty ∧ 2 ≤ k ∧
    knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 (A.image (modMap262 Ns))) k ≤ 1 + 1 / 4

/-- **Uniform step with knorm-terminal branch** (`UniformStepPull407`
with the many-triples terminal branch replaced by `KnormTerminal495`).
This interface is **not** discharged in tree: the in-tree step has the
many-triples branch, and at nice pieces `prop89` forces the trigger
`knorm ≥ 1+1/4`, so the knorm-terminal branch is an extra hypothesis. -/
def UniformStep495 (B : ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} (hNs : ∀ i, 0 < Ns i),
  ∀ {A : Finset (Fin r → ℤ)} {d0 : ℝ},
    0 ≤ d0 →
    ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) →
    A ⊆ box261 Ns →
    (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    KnormTerminal495 Ns hNs A
    ∨ ∃ (s : ℕ) (Ms : Fin s → ℕ) (Ts : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
        (∀ i, 0 < Ms i) ∧ Ts ⊆ box261 Ms ∧
        (1 + 1 / 1024) * density261 A (box261 Ns) ≤ density261 Ts (box261 Ms) ∧
        ((max 2 s : ℕ) : ℝ)
          ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) ≤ (Ts.card : ℝ) ∧
        midCount261 Ts ≤ midCount261 A ∧ PullData Ts A φ

set_option maxHeartbeats 1400000 in
/-- **`iter407_pull` with knorm-terminal branch**: either a knorm-terminal
piece `A_{j₀}` (`j₀ ≤ Cstep265·d0`) with all of `iter407_pull`'s size/rank/
density/pullback invariants at step `j₀`, or the current piece at step `j`
with the same invariants. -/
theorem iter495 {B d0 : ℝ} (_hB : 0 ≤ B) (hd0 : 0 ≤ d0)
    (Hstep : UniformStep495 B)
    {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (hNs0 : ∀ i, 0 < Ns0 i) :
    ∀ j : ℕ,
      (∃ (j0 : ℕ) (r : ℕ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
        (φ : (Fin r → ℤ) → (Fin r0 → ℤ)),
          A ⊆ box261 Ns ∧
          (1 + 1 / 1024) ^ j0 * (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) ∧
          (2 : ℝ) ^ (-((j0 : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ)
            ≤ (A.card : ℝ) ∧
          ((max 2 r : ℕ) : ℝ) ≤ 2 + (j0 : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 A : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j0 : ℝ) ≤ Cstep265 * d0 ∧ PullData A A0 φ ∧
          ∃ hNs : ∀ i, 0 < Ns i, KnormTerminal495 Ns hNs A)
      ∨ ∃ (r : ℕ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
        (φ : (Fin r → ℤ) → (Fin r0 → ℤ)),
          A ⊆ box261 Ns ∧
          (1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ)
            ≤ (A.card : ℝ) ∧
          ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 A : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData A A0 φ ∧ (∀ i, 0 < Ns i) := by
  intro j
  induction j with
  | zero =>
      refine Or.inr ⟨r0, Ns0, A0, _root_.id, hsub0, ?_, ?_, ?_, le_refl _, ?_,
        PullData.id A0, hNs0⟩
      · simpa using hdens0
      · simp
      · simpa using hr0
      · simpa using mul_nonneg Cstep265_nonneg hd0
  | succ j ih =>
      rcases ih with hterm | ⟨r, Ns, A, φA, hsub, hmu, hsize, hrank, hmid, hj, hφA, hNs⟩
      · exact Or.inl hterm
      · have hdensA : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := by
          have hg1 : (1 : ℝ) ≤ (1 + 1 / 1024) ^ j := one_le_pow₀ (by norm_num)
          have h := mul_le_mul_of_nonneg_right hg1
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-d0))
          simp only [one_mul] at h
          exact h.trans hmu
        have hmaxA : ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) := by
          have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
          have hjD : (j : ℝ) ≤ Cstep265 * (d0 + 2) :=
            hj.trans (mul_le_mul_of_nonneg_left (by linarith) Cstep265_nonneg)
          have htermle : (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
              ≤ Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
            calc (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
                = (j : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) := by ring
              _ ≤ (Cstep265 * (d0 + 2)) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) :=
                  mul_le_mul_of_nonneg_right hjD
                    (mul_nonneg hKnn (pow_nonneg (by linarith) 8))
              _ = Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by ring
          have hD9 : (2 : ℝ) ≤ (d0 + 2) ^ 9 := by
            calc (2 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (d0 + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
          calc ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
                hrank
            _ ≤ 2 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by linarith [htermle]
            _ ≤ (d0 + 2) ^ 9 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
                linarith [hD9]
            _ = Rmax272 K63_278 (d0 + 2) := by unfold Rmax272 Acoef272; ring
        rcases Hstep hNs hd0 hmaxA hsub hdensA with
          hterm | ⟨s, Ms, Ts, φs, hMspos, hTsub, hgain, hranks, hsizes, hmids, hpulls⟩
        · exact Or.inl ⟨j, r, Ns, A, φA, hsub, hmu, hsize, hrank, hmid, hj,
            hφA, hNs, hterm⟩
        · have hmu'' : (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
              ≤ density261 Ts (box261 Ms) := by
            calc (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
                = (1 + 1 / 1024) * ((1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0)) := by
                  rw [pow_succ]; ring
              _ ≤ density261 Ts (box261 Ms) :=
                  (mul_le_mul_of_nonneg_left hmu (by norm_num)).trans hgain
          refine Or.inr ⟨s, Ms, Ts, φA ∘ φs, hTsub, hmu'', ?_, ?_, ?_, ?_,
            PullData.comp hpulls hφA, hMspos⟩
          · have heqsize : (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                  * (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            calc (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                  * (A0.card : ℝ)
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                    * ((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))
                      * (A0.card : ℝ)) := by
                  rw [heqsize]; ring
              _ ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg (by norm_num) _)
              _ ≤ (Ts.card : ℝ) := hsizes
          · calc ((max 2 s : ℕ) : ℝ)
                ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 := hranks
              _ ≤ (2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8)
                    + (K63_278 : ℝ) * (d0 + 2) ^ 8 := by linarith [hrank]
              _ = 2 + (((j + 1 : ℕ)) : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 := by
                  push_cast; ring
          · have h1 : (midCount261 Ts : ℝ) ≤ (midCount261 A : ℝ) := by
              exact_mod_cast hmids
            exact h1.trans hmid
          · have hμle1 : density261 Ts (box261 Ms) ≤ 1 := density261_le_one hTsub
            have hgle : (1 + 1 / 1024) ^ (j + 1) ≤ (2 : ℝ) ^ d0 := by
              have he : ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                  = (1 + 1 / 1024) ^ (j + 1) := by
                have h2 : (2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0 = 1 := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
                calc ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                    = (1 + 1 / 1024) ^ (j + 1) * ((2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0) := by
                      ring
                  _ = (1 + 1 / 1024) ^ (j + 1) := by rw [h2, mul_one]
              calc (1 + 1 / 1024) ^ (j + 1)
                  = ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0 :=
                    he.symm
                _ ≤ 1 * (2 : ℝ) ^ d0 :=
                    mul_le_mul_of_nonneg_right (hmu''.trans hμle1)
                      (Real.rpow_nonneg (by norm_num) _)
                _ = (2 : ℝ) ^ d0 := by ring
            have hlog : (((j + 1 : ℕ)) : ℝ) * Real.log (1 + 1 / 1024)
                ≤ d0 * Real.log 2 := by
              have h := Real.log_le_log
                (pow_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1024) _) hgle
              rwa [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
            exact steps_bound272 hlog

/-- The §1b disc interval over a product group, with the `NeZero`
instances supplied from `hNs` (cf. `KnormTerminal495`). -/
def DiscInterval495 {r : ℕ} (Ns : Fin r → ℕ) (hNs : ∀ i, 0 < Ns i)
    (A : Finset (∀ i, ZMod (Ns i))) (Γ : Finset (AddChar (∀ i, ZMod (Ns i)) ℂ))
    (ρ : ℝ) : Prop :=
  letI : ∀ i, NeZero (Ns i) := fun i => ⟨(hNs i).ne'⟩
  |discNorm442 (bohrSet Γ ρ) (doubles495 A) A A -
      ((bohrSet Γ ρ).card : ℝ) / (Fintype.card (∀ i, ZMod (Ns i)) : ℝ)| ≤
    Real.sqrt (3 / 4) /
      (((doubles495 A).card : ℝ) / ((bohrSet Γ ρ).card : ℝ))

set_option maxHeartbeats 1400000 in
/-- **KM equidistribution dichotomy (conditional form)**: modulo
`UniformStep495 B`, either a knorm-terminal piece with
`discNorm442` in `[β − √(3/4)/γ, β + √(3/4)/γ]`
(`β = |Bohr(Γ,ρ)|/|∏ZMod|`, `γ = |2A₂|/|Bohr(Γ,ρ)|`, §1b), or a dense
piece (density `≥ 1−ε`) with pullback to `A0`. The interval is centred
at `β`, **not** at `1`. -/
theorem km_equid_dichotomy495 {B d0 ε : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d0)
    (Hstep : UniformStep495 B)
    {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (hNs0 : ∀ i, 0 < Ns0 i)
    (_hε0 : 0 < ε) (_hε1 : ε < 1) :
    (∃ (j0 : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
        T ⊆ box261 Ms ∧
        (2 : ℝ) ^ (-((j0 : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
          (T.card : ℝ) ∧
        ((max 2 s : ℕ) : ℝ) ≤ 2 + (j0 : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
        (j0 : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ ∧
        ∃ (hNs : ∀ i, 0 < Ms i)
          (Γ : Finset (AddChar (∀ i, ZMod (Ms i)) ℂ)) (ρ : ℝ),
          DiscInterval495 Ms hNs (T.image (modMap262 Ms)) Γ ρ)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ := by
  obtain ⟨j0, hj0⟩ := pow_unbounded_of_one_lt
    ((1 - ε) * (2 : ℝ) ^ d0) (show (1 : ℝ) < 1 + 1 / 1024 by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have he : (1 - ε) * (2 : ℝ) ^ d0 * (2 : ℝ) ^ (-d0) = 1 - ε := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hρ : (1 - ε) < (1 + 1 / 1024) ^ j0 * (2 : ℝ) ^ (-d0) := by
    have h := mul_lt_mul_of_pos_right hj0 hpos
    rwa [he] at h
  rcases iter495 hB hd0 Hstep hsub0 hdens0 hr0 hNs0 j0 with
    h | h
  · obtain ⟨j1, s, Ms, T, φ, hTsub, _hdensT, hsize, hrank, hmid, hj1, hφ,
      hNsT, Γ, ρ, k, hρnn, hA2ne, hk2, hkn⟩ := h
    haveI : ∀ i, NeZero (Ms i) := fun i => ⟨(hNsT i).ne'⟩
    refine Or.inl ⟨j1, s, Ms, T, φ, hTsub, hsize, hrank, hmid, hj1,
      hφ, hNsT, Γ, ρ, ?_⟩
    have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρnn⟩
    have hWne : (doubles495 (T.image (modMap262 Ms))).Nonempty := hA2ne.image _
    have hWA : ((doubles495 (T.image (modMap262 Ms))).card : ℝ) ≤
        ((T.image (modMap262 Ms)).card : ℝ) := by
      have hh : (doubles495 (T.image (modMap262 Ms))).card ≤
          (T.image (modMap262 Ms)).card := Finset.card_image_le
      exact_mod_cast hh
    exact disc_interval_gamma495 hBne hWne hA2ne hWA hk2 hkn
  · obtain ⟨s, Ms, T, φ, hTsub, hdensT, hsize, hrank, hmid, hj, hφ, _hMs⟩ := h
    exact Or.inr ⟨j0, s, Ms, T, φ, hTsub, hρ.le.trans hdensT, hsize, hrank,
      hmid, hj, hφ⟩

end

#print axioms Erdos787Analytic.Sub551Theta.one_add_sum_rel_fourth_le_knormPow495
#print axioms Erdos787Analytic.Sub551Theta.disc_sub_beta_le495
#print axioms Erdos787Analytic.Sub551Theta.discNorm_interval_of_knorm495
#print axioms Erdos787Analytic.Sub551Theta.not_disc_interval_one_quarter495
#print axioms Erdos787Analytic.Sub551Theta.covBound494_of_knorm495
#print axioms Erdos787Analytic.Sub551Theta.covBound_int495
#print axioms Erdos787Analytic.Sub551Theta.regular_pair_theta495
#print axioms Erdos787Analytic.Sub551Theta.lemma84_gain_theta495
#print axioms Erdos787Analytic.Sub551Theta.density_increment_theta495
#print axioms Erdos787Analytic.Sub551Theta.cor413_trigger_k257_insufficient495
#print axioms Erdos787Analytic.Sub551Theta.iter495
#print axioms Erdos787Analytic.Sub551Theta.km_equid_dichotomy495

end Erdos787Analytic.Sub551Theta
