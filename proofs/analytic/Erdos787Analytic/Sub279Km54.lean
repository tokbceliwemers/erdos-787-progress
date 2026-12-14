import Erdos787Analytic.Sub276Km5

/-!
# Sub261 (KM §5 assignment): Proposition 5.4 and Corollaries 5.5/5.6

Scratch only: `C:\Temp\opencode\sub261_km54.lean` (+ report
`C:\Temp\opencode\sub261_km54.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub261_km54.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §5.2 (Definition 5.3, Proposition
5.4, Corollaries 5.5/5.6), with the §5.1 spectral package of Sub276Km5
(`coeffR260`, `specPos260`, `prop51_even260`, `convR260`, `isDensity260`)
and the Sub270Km44 density layer (`expectReal259`, `knormPow259`).
This file proves, over a general finite abelian group:

* **KM Proposition 5.4** (`prop54_mul261`, `prop54_center261`,
  `prop54_center_const261`): `{f : f ⪰ 0}` is closed under pointwise
  multiplication, and under centering `f − (D*f) ⪰ 0` for a symmetric
  density `D` (in particular `f − 𝔼[f] ⪰ 0`).
* **KM Corollary 5.5** (`cor55_two261`, `cor55_fin261`, `cor55_fin_nonneg261`):
  `f₁,…,f_k ⪰ 0 ⟹ 𝔼[f₁⋯f_k] ≥ 𝔼[f₁]⋯𝔼[f_k] ≥ 0`.
* **KM Corollary 5.6** (`cor56_all261`, `cor56_odd261`): for a spectrally
  positive density `D`, `𝔼_x (D(x)−1)^k ≥ 0` for every `k` (hence in
  particular for every odd `k`, the paper's statement).

Proofs follow the paper: the product coefficient is the dual convolution
`Σ_{β+β'=ψ} f̂(β)ĝ(β')` (Fourier inversion, adapted from Sub219's
`fourierCoeff_mul219` to a general finite abelian group); centering uses
`coeff (D*f) = coeff D · coeff f`, reality of `coeff D` for symmetric `D`,
and `|coeff D| ≤ 𝔼 D = 1` for a density. Corollary 5.5 is the paper's
two-function centering argument plus induction; Corollary 5.6 is
centering `D−1 ⪰ 0` plus iterated multiplication closure.

Nothing here proves or discharges `KMInput230` (Sub230); these are
proof-side ingredients of KM Thm 2.11 (global route) and, through their
local variants Lemmas 5.8/5.9 (remaining), of Prop 8.9 → Lem 8.4 → Lem 6.6
on the integer route (chain mapped in the report).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5

namespace Erdos787Analytic.Sub279Km54

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Coefficients of pointwise product and difference

The paper's proof of Prop 5.4(i) expands the product of Fourier expansions:
`(Σ_β f̂(β)e_β(-x))(Σ_β' ĝ(β')e_β'(-x)) = Σ_α (Σ_{β+β'=α} f̂(β)ĝ(β'))e_α(-x)`.
In tree conventions this is the dual-convolution formula below
(`coeffR260_mul261`), proved at the complex level by Fourier inversion
(one factor expanded) exactly as in Sub219 `fourierCoeff_mul219`. -/

/-- **Fourier coefficient of a pointwise product** (complex form):
`widehat{f·g}(χ) = Σ_η f̂(η)ĝ(χ−η)`. Proof adapted from Sub219
`fourierCoeff_mul219` (there for `ZMod N`) to a general finite abelian
group; only `fourier_inversion` is used. -/
theorem fourierCoeff_mul261 (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f x * g x) χ =
      ∑ η : AddChar G ℂ, fourierCoeff f η * fourierCoeff g (χ - η) := by
  classical
  have hterm : ∀ (η : AddChar G ℂ) (x : G),
      η x * (starRingEnd ℂ) (χ x) = (starRingEnd ℂ) ((χ - η) x) := by
    intro η x
    have h1 : (χ - η) x = χ x * (starRingEnd ℂ) (η x) := by
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply,
        AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply η x)]
    rw [h1, map_mul]
    simp [mul_comm]
  have hinv : ∀ x : G, f x * g x * (starRingEnd ℂ) (χ x) =
      ∑ η : AddChar G ℂ, fourierCoeff f η *
        (g x * (starRingEnd ℂ) ((χ - η) x)) := by
    intro x
    have h1 : f x * g x * (starRingEnd ℂ) (χ x) =
        (∑ η : AddChar G ℂ, fourierCoeff f η * η x) *
          (g x * (starRingEnd ℂ) (χ x)) := by
      rw [fourier_inversion f x]
      ring
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    calc fourierCoeff f η * η x * (g x * (starRingEnd ℂ) (χ x))
        = fourierCoeff f η * (g x * (η x * (starRingEnd ℂ) (χ x))) := by ring
      _ = fourierCoeff f η * (g x * (starRingEnd ℂ) ((χ - η) x)) := by
          rw [hterm η x]
  calc fourierCoeff (fun x => f x * g x) χ
      = (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, ∑ η : AddChar G ℂ, fourierCoeff f η *
            (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        unfold fourierCoeff
        congr 1
        refine Finset.sum_congr rfl fun x _ => hinv x
    _ = ∑ η : AddChar G ℂ,
          (Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, fourierCoeff f η *
              (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ η : AddChar G ℂ, fourierCoeff f η *
          fourierCoeff g (χ - η) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have hgg : fourierCoeff g (χ - η) =
            (Fintype.card G : ℂ)⁻¹ *
              ∑ x : G, g x * (starRingEnd ℂ) ((χ - η) x) := rfl
        rw [hgg]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring

/-- **Coefficient of a pointwise product (real form)**: the dual
convolution `coeff (f·g) ψ = Σ_β coeff f β · coeff g (ψ−β)`
(tree conventions; the paper's `Σ_{β+β'=α} f̂(β)ĝ(β')`). -/
theorem coeffR260_mul261 (f g : G → ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (fun x => f x * g x) ψ =
      ∑ β : AddChar G ℂ, coeffR260 f β * coeffR260 g (ψ - β) := by
  have hcast : castFun260 (fun x => f x * g x)
      = fun x => (f x : ℂ) * (g x : ℂ) := by
    funext x
    simp [castFun260]
  unfold coeffR260
  rw [hcast, fourierCoeff_mul261]
  refine Finset.sum_congr rfl fun β _ => rfl

/-- **Coefficient of a difference**: `coeff (f−g) = coeff f − coeff g`. -/
theorem coeffR260_sub261 (f g : G → ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (fun x => f x - g x) ψ
      = coeffR260 f ψ - coeffR260 g ψ := by
  unfold coeffR260 castFun260 fourierCoeff
  simp only [Complex.ofReal_sub, sub_mul]
  rw [Finset.sum_sub_distrib, mul_sub]

/-! ## §1. KM Proposition 5.4(i): closure under multiplication -/

/-- **KM Proposition 5.4, closure under multiplication**: if `f, g ⪰ 0`
then the pointwise product `x ↦ f(x)·g(x)` is spectrally positive. -/
theorem prop54_mul261 {f g : G → ℝ} (hf : specPos260 f) (hg : specPos260 g) :
    specPos260 (fun x => f x * g x) := by
  classical
  choose rf hrf0 hrf using hf
  choose rg hrg0 hrg using hg
  intro ψ
  refine ⟨∑ β : AddChar G ℂ, rf β * rg (ψ - β),
    Finset.sum_nonneg fun β _ => mul_nonneg (hrf0 β) (hrg0 _), ?_⟩
  rw [coeffR260_mul261, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hrf β, hrg (ψ - β)]
  push_cast
  ring

/-- Iterated multiplication closure: a finite pointwise product of
spectrally positive functions is spectrally positive. -/
theorem specPos_prodFin261 {t : ℕ} (f : Fin t → G → ℝ)
    (hf : ∀ i, specPos260 (f i)) :
    specPos260 (fun x => ∏ i : Fin t, f i x) := by
  classical
  induction t with
  | zero =>
      intro ψ
      have hprod : (fun x : G => ∏ i : Fin 0, f i x) = fun _ => (1 : ℝ) := by
        funext x
        simp
      rw [hprod, coeffR260_const]
      by_cases hψ : ψ = 0
      · rw [if_pos hψ]
        exact ⟨1, by norm_num, by norm_num⟩
      · rw [if_neg hψ]
        exact ⟨0, le_refl 0, by simp⟩
  | succ t ih =>
      have htail : specPos260 (fun x => ∏ i : Fin t, f i.succ x) :=
        ih (fun i => f i.succ) (fun i => hf i.succ)
      have hprod : (fun x : G => ∏ i : Fin (t + 1), f i x)
          = fun x => f (0 : Fin (t + 1)) x * ∏ i : Fin t, f i.succ x :=
        funext fun x => Fin.prod_univ_succ (fun i => f i x)
      rw [hprod]
      exact prop54_mul261 (hf 0) htail

/-! ## §2. Expectation of a spectrally positive function; constants -/

/-- A spectrally positive function has nonnegative expectation:
`𝔼 f = coeff f 0 = r₀ ≥ 0` (Sub276 `coeffR260_zero`). -/
theorem expect_nonneg_of_specPos261 {f : G → ℝ} (hf : specPos260 f) :
    0 ≤ expectReal259 f := by
  obtain ⟨r, hr, hcr⟩ := hf 0
  rw [coeffR260_zero] at hcr
  have h : expectReal259 f = r := by
    exact_mod_cast hcr
  rw [h]
  exact hr

/-- The constant function `1` is spectrally positive. -/
theorem specPos_const_one261 : specPos260 (fun _ : G => (1 : ℝ)) := by
  intro ψ
  rw [coeffR260_const]
  by_cases hψ : ψ = 0
  · rw [if_pos hψ]
    exact ⟨1, by norm_num, by norm_num⟩
  · rw [if_neg hψ]
    exact ⟨0, le_refl 0, by simp⟩

/-- Convolution with `1` on the left is the constant expectation:
`(1*f)(x) = 𝔼_y f(x−y) = 𝔼 f`. -/
theorem convR260_one_left261 (f : G → ℝ) :
    convR260 (fun _ => (1 : ℝ)) f = fun _ => expectReal259 f := by
  funext x
  have h1 : (fun y : G => (fun _ => (1 : ℝ)) y * f (x - y))
      = fun y => f (x - y) := by
    funext y
    simp
  unfold convR260
  rw [h1]
  exact expectReal259_comp_sub_left260 f x

/-! ## §3. Coefficients of a symmetric density: real and `≤ 1` in absolute value

Paper proof of Prop 5.4(ii): "since `D` is a density, for any `α` we have
`|D̂(α)| = |𝔼_{x∼D} e_α(x)| ≤ 𝔼_{x∼D}|e_α(x)| = 1` … where we have used that
`D(−x) = D(x)` and so `D̂(α) ∈ ℝ`." -/

/-- Coefficients of a symmetric function are real: reflection fixes `D`,
and Sub276 `coeffR260_reflect` identifies the reflected coefficient with
the conjugate. -/
theorem coeffR260_eq_coe_re_of_symmetric261 {D : G → ℝ}
    (hsym : ∀ x, D (-x) = D x) (ψ : AddChar G ℂ) :
    coeffR260 D ψ = ((coeffR260 D ψ).re : ℂ) := by
  have hfun : (fun z => ((D (-z) : ℝ) : ℂ)) = castFun260 D := by
    funext z
    simp [castFun260, hsym z]
  have hconj := coeffR260_reflect D ψ
  rw [hfun] at hconj
  have hconj2 : (starRingEnd ℂ) (coeffR260 D ψ) = coeffR260 D ψ := hconj.symm
  have him : (coeffR260 D ψ).im = 0 := by
    have h := congrArg Complex.im hconj2
    simp at h
    linarith
  apply Complex.ext <;> simp [him]

/-- **Coefficient bound, general form** (the paper's remark after the
Prop 5.4(ii) proof: "this applies more generally to any function `D` with
`‖D‖₁ ≤ 1`"): `|coeff D ψ| ≤ 𝔼_x |D(x)|`. Triangle inequality on
`𝔼_x D(x)·conj ψ(x)`, using `|ψ(x)| = 1`. -/
theorem norm_coeffR260_le_expect_abs261 (D : G → ℝ) (ψ : AddChar G ℂ) :
    ‖coeffR260 D ψ‖ ≤ expectReal259 (fun x => |D x|) := by
  classical
  have hNnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hterm : ∀ x : G,
      ‖((D x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x)‖ = |D x| := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp [AddChar.norm_apply]
  calc ‖coeffR260 D ψ‖
      = (Fintype.card G : ℝ)⁻¹ *
          ‖∑ x : G, ((D x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x)‖ := by
        unfold coeffR260 castFun260 fourierCoeff
        rw [norm_mul]
        congr 1
        simp
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, ‖((D x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hNnn
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, |D x| :=
        congrArg _ (Finset.sum_congr rfl fun x _ => hterm x)
    _ = expectReal259 (fun x => |D x|) := rfl

/-- Coefficients of a density have norm `≤ 1`:
`|coeff D ψ| ≤ 𝔼_x |D(x)| = 𝔼_x D(x) = 1`. -/
theorem norm_coeffR260_le_one261 {D : G → ℝ} (hD : isDensity260 D)
    (ψ : AddChar G ℂ) :
    ‖coeffR260 D ψ‖ ≤ 1 := by
  calc ‖coeffR260 D ψ‖ ≤ expectReal259 (fun x => |D x|) :=
        norm_coeffR260_le_expect_abs261 D ψ
    _ = expectReal259 D :=
        congrArg expectReal259 (funext fun x => abs_of_nonneg (hD.1 x))
    _ = 1 := hD.2

/-- Combined form used in Prop 5.4(ii): a symmetric density has, at each
`ψ`, a real coefficient `r ≤ 1` with `coeff D ψ = (r : ℂ)`. -/
theorem exists_coeffR260_le_one_of_symmetric_density261 {D : G → ℝ}
    (hD : isDensity260 D) (hsym : ∀ x, D (-x) = D x) (ψ : AddChar G ℂ) :
    ∃ r : ℝ, r ≤ 1 ∧ coeffR260 D ψ = (r : ℂ) := by
  refine ⟨(coeffR260 D ψ).re, ?_, coeffR260_eq_coe_re_of_symmetric261 hsym ψ⟩
  calc (coeffR260 D ψ).re ≤ ‖coeffR260 D ψ‖ := Complex.re_le_norm _
    _ ≤ 1 := norm_coeffR260_le_one261 hD ψ

/-! ## §4. KM Proposition 5.4(ii): closure under centering -/

/-- **KM Proposition 5.4, closure under centering**: if `f ⪰ 0` and `D` is
a symmetric density function, then `x ↦ f(x) − (D*f)(x)` is spectrally
positive. Coefficients: `coeff f ψ · (1 − coeff D ψ)` with `coeff f ψ ≥ 0`
real and `coeff D ψ` real `≤ 1`. -/
theorem prop54_center261 {f D : G → ℝ} (hf : specPos260 f)
    (hD : isDensity260 D) (hsym : ∀ x, D (-x) = D x) :
    specPos260 (fun x => f x - convR260 D f x) := by
  intro ψ
  obtain ⟨rf, hrf0, hrf⟩ := hf ψ
  obtain ⟨rd, hrd1, hrd⟩ :=
    exists_coeffR260_le_one_of_symmetric_density261 hD hsym ψ
  refine ⟨rf * (1 - rd), mul_nonneg hrf0 (by linarith), ?_⟩
  rw [coeffR260_sub261, coeffR260_convR260, hrf, hrd]
  push_cast
  ring

/-- **KM Proposition 5.4(ii), particular case** (`D ≡ 1` in the paper):
`f ⪰ 0 ⟹ f − 𝔼[f] ⪰ 0`. -/
theorem prop54_center_const261 {f : G → ℝ} (hf : specPos260 f) :
    specPos260 (fun x => f x - expectReal259 f) := by
  have hdens : isDensity260 (fun _ : G => (1 : ℝ)) :=
    ⟨fun _ => by norm_num, expectReal259_const260 1⟩
  have h := prop54_center261 hf hdens (fun _ => rfl)
  have heq : (fun x : G => f x - convR260 (fun _ => (1 : ℝ)) f x)
      = fun x => f x - expectReal259 f :=
    funext fun x => by rw [congrFun (convR260_one_left261 f) x]
  rwa [heq] at h

/-- Centering a spectrally positive density by `1`: `D ⪰ 0`, `𝔼 D = 1`
gives `D − 1 ⪰ 0` (the `F` of Cor 5.6). -/
theorem specPos_sub_one_of_density261 {D : G → ℝ} (hDspec : specPos260 D)
    (hD : isDensity260 D) :
    specPos260 (fun x => D x - 1) := by
  have h := prop54_center_const261 hDspec
  rwa [hD.2] at h

/-! ## §5. KM Corollary 5.5: positive correlation -/

theorem expectReal_add261 (f g : G → ℝ) :
    expectReal259 (fun x => f x + g x)
      = expectReal259 f + expectReal259 g := by
  unfold expectReal259
  rw [Finset.sum_add_distrib, mul_add]

theorem expectReal_mul_const261 (f : G → ℝ) (c : ℝ) :
    expectReal259 (fun x => f x * c) = expectReal259 f * c := by
  unfold expectReal259
  rw [← Finset.sum_mul]
  ring

/-- **KM Corollary 5.5, two-function case** (the paper's proof):
`⟨f,g⟩ = ⟨f, g−𝔼g⟩ + 𝔼f·𝔼g`, and `⟨f, g−𝔼g⟩ = 𝔼[f·(g−𝔼g)] ≥ 0` since
`f·(g−𝔼g) ⪰ 0` by Prop 5.4(i)+(ii). -/
theorem cor55_two261 {f g : G → ℝ} (hf : specPos260 f) (hg : specPos260 g) :
    expectReal259 f * expectReal259 g
      ≤ expectReal259 (fun x => f x * g x) := by
  have hcenter : specPos260 (fun x => g x - expectReal259 g) :=
    prop54_center_const261 hg
  have hprod : specPos260 (fun x => f x * (g x - expectReal259 g)) :=
    prop54_mul261 hf hcenter
  have hnonneg : 0 ≤ expectReal259 (fun x => f x * (g x - expectReal259 g)) :=
    expect_nonneg_of_specPos261 hprod
  have hid : expectReal259 (fun x => f x * g x)
      = expectReal259 (fun x => f x * (g x - expectReal259 g))
        + expectReal259 f * expectReal259 g := by
    have hpoint : (fun x => f x * g x)
        = fun x => f x * (g x - expectReal259 g) + f x * expectReal259 g := by
      funext x
      ring
    rw [hpoint, expectReal_add261, expectReal_mul_const261]
  linarith [hnonneg, hid.le]

/-- **KM Corollary 5.5 (general form)**: for `f₁,…,f_t ⪰ 0`,
`𝔼[f₁]⋯𝔼[f_t] ≤ 𝔼[f₁⋯f_t]`, by induction from the two-function case
(the paper: "it suffices to verify this for just two functions"). -/
theorem cor55_fin261 {t : ℕ} (f : Fin t → G → ℝ)
    (hf : ∀ i, specPos260 (f i)) :
    (∏ i : Fin t, expectReal259 (f i))
      ≤ expectReal259 (fun x => ∏ i : Fin t, f i x) := by
  classical
  induction t with
  | zero =>
      simp [expectReal259_const260]
  | succ t ih =>
      have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
      have htail_spec : specPos260 (fun x => ∏ i : Fin t, f i.succ x) :=
        specPos_prodFin261 (fun i => f i.succ) (fun i => hf i.succ)
      have hf0nn : 0 ≤ expectReal259 (f 0) :=
        expect_nonneg_of_specPos261 (hf 0)
      have htwo := cor55_two261 (hf 0) htail_spec
      have hprod : (fun x : G => ∏ i : Fin (t + 1), f i x)
          = fun x => f (0 : Fin (t + 1)) x * ∏ i : Fin t, f i.succ x :=
        funext fun x => Fin.prod_univ_succ (fun i => f i x)
      rw [hprod]
      calc (∏ i : Fin (t + 1), expectReal259 (f i))
          = expectReal259 (f 0) * ∏ i : Fin t, expectReal259 (f i.succ) :=
            Fin.prod_univ_succ (fun i => expectReal259 (f i))
        _ ≤ expectReal259 (f 0)
              * expectReal259 (fun x => ∏ i : Fin t, f i.succ x) :=
            mul_le_mul_of_nonneg_left htail hf0nn
        _ ≤ expectReal259 (fun x => f (0 : Fin (t + 1)) x
              * ∏ i : Fin t, f i.succ x) := htwo

/-- **KM Corollary 5.5 with the `≥ 0` tail** (the form restated as
Prop 2.13 in §2.3 of the paper): each `𝔼[f_i] ≥ 0`, hence
`0 ≤ 𝔼[f₁]⋯𝔼[f_t] ≤ 𝔼[f₁⋯f_t]`. -/
theorem cor55_fin_chain261 {t : ℕ} (f : Fin t → G → ℝ)
    (hf : ∀ i, specPos260 (f i)) :
    0 ≤ ∏ i : Fin t, expectReal259 (f i)
      ∧ (∏ i : Fin t, expectReal259 (f i))
        ≤ expectReal259 (fun x => ∏ i : Fin t, f i x) :=
  ⟨Finset.prod_nonneg fun i _ => expect_nonneg_of_specPos261 (hf i),
    cor55_fin261 f hf⟩

/-! ## §6. KM Corollary 5.6: odd central moments -/

/-- Iterated multiplication closure: powers of a spectrally positive
function are spectrally positive (paper Cor 5.6 proof: "`F^k = F·F⋯F ⪰ 0`"). -/
theorem specPos_pow261 {h : G → ℝ} (hh : specPos260 h) (t : ℕ) :
    specPos260 (fun x => (h x) ^ t) := by
  induction t with
  | zero =>
      have h1 : (fun x : G => (h x) ^ 0) = fun _ => (1 : ℝ) := by
        funext x
        simp
      rw [h1]
      exact specPos_const_one261
  | succ t ih =>
      have heq : (fun x : G => (h x) ^ (t + 1))
          = fun x => h x * (h x) ^ t :=
        funext fun x => by rw [pow_succ']
      rw [heq]
      exact prop54_mul261 hh ih

/-- **KM Corollary 5.6 (all moments)**: for a spectrally positive density
`D`, `𝔼_x (D(x)−1)^k ≥ 0` for every `k ∈ ℕ`. Proof: `D−1 ⪰ 0` by Prop
5.4(ii), powers are spectrally positive by Prop 5.4(i), and the expectation
of a spectrally positive function is its `0`-th coefficient `≥ 0`. -/
theorem cor56_all261 {D : G → ℝ} (hDspec : specPos260 D)
    (hD : isDensity260 D) (k : ℕ) :
    0 ≤ expectReal259 (fun x => (D x - 1) ^ k) := by
  have hcenter := specPos_sub_one_of_density261 hDspec hD
  have hpow := specPos_pow261 hcenter k
  exact expect_nonneg_of_specPos261 hpow

/-- **KM Corollary 5.6 (paper form, odd moments)**: for a spectrally
positive density `D`, `𝔼_{x∈G} (D(x)−1)^k ≥ 0` for every odd `k`
(the paper adds "(and hence for all `k∈ℕ`)"; both are `cor56_all261`). -/
theorem cor56_odd261 {D : G → ℝ} (hDspec : specPos260 D)
    (hD : isDensity260 D) {k : ℕ} (_hk : Odd k) :
    0 ≤ expectReal259 (fun x => (D x - 1) ^ k) :=
  cor56_all261 hDspec hD k

/-! ## §7. Downstream form: odd moments of `A⋆A − 1`

The application in the paper's proof of Thm 2.11 (§2.3) is Cor 5.6 at
`D := A⋆A` for a density `A`: `A⋆A` is a spectrally positive density
(Sub276 `specPos_cross_self260`; density shown here via the `0`-th
coefficient), so `𝔼((A⋆A)(x)−1)^k ≥ 0` — the input to Prop 5.7. -/

/-- The self-cross-correlation of a density is a density. Nonnegativity is
direct; `𝔼(A⋆A) = 1` is the `0`-th coefficient:
`coeff (A⋆A) 0 = ‖coeff A 0‖² = ‖𝔼 A‖² = 1` (Sub276
`coeffR260_cross_self`, `coeffR260_zero`). -/
theorem isDensity_cross_self261 {A : G → ℝ} (hA : isDensity260 A) :
    isDensity260 (crossCorrR259 A A) := by
  classical
  refine ⟨fun x => ?_, ?_⟩
  · unfold crossCorrR259 expectReal259
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hA.1 _) (hA.1 _)
  · have h1 : ((expectReal259 (crossCorrR259 A A) : ℝ) : ℂ)
        = ((‖coeffR260 A 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← coeffR260_zero, coeffR260_cross_self]
    have h2 : coeffR260 A 0 = 1 := by
      rw [coeffR260_zero, hA.2]
      norm_num
    rw [h2] at h1
    simp only [norm_one, one_pow] at h1
    exact_mod_cast h1

/-- **Cor 5.6 at `D = A⋆A`** (the Thm 2.11 input): for a density `A`,
`𝔼_x ((A⋆A)(x) − 1)^k ≥ 0` for every `k` (in particular odd `k`). -/
theorem cor56_cross_self261 {A : G → ℝ} (hA : isDensity260 A) (k : ℕ) :
    0 ≤ expectReal259 (fun x => (crossCorrR259 A A x - 1) ^ k) :=
  cor56_all261 (specPos_cross_self260 A) (isDensity_cross_self261 hA) k

end Erdos787Analytic.Sub279Km54

#print axioms Erdos787Analytic.Sub279Km54.fourierCoeff_mul261
#print axioms Erdos787Analytic.Sub279Km54.coeffR260_mul261
#print axioms Erdos787Analytic.Sub279Km54.coeffR260_sub261
#print axioms Erdos787Analytic.Sub279Km54.prop54_mul261
#print axioms Erdos787Analytic.Sub279Km54.specPos_prodFin261
#print axioms Erdos787Analytic.Sub279Km54.expect_nonneg_of_specPos261
#print axioms Erdos787Analytic.Sub279Km54.norm_coeffR260_le_expect_abs261
#print axioms Erdos787Analytic.Sub279Km54.norm_coeffR260_le_one261
#print axioms Erdos787Analytic.Sub279Km54.coeffR260_eq_coe_re_of_symmetric261
#print axioms Erdos787Analytic.Sub279Km54.prop54_center261
#print axioms Erdos787Analytic.Sub279Km54.prop54_center_const261
#print axioms Erdos787Analytic.Sub279Km54.cor55_two261
#print axioms Erdos787Analytic.Sub279Km54.cor55_fin261
#print axioms Erdos787Analytic.Sub279Km54.cor55_fin_chain261
#print axioms Erdos787Analytic.Sub279Km54.specPos_pow261
#print axioms Erdos787Analytic.Sub279Km54.cor56_all261
#print axioms Erdos787Analytic.Sub279Km54.cor56_odd261
#print axioms Erdos787Analytic.Sub279Km54.isDensity_cross_self261
#print axioms Erdos787Analytic.Sub279Km54.cor56_cross_self261
