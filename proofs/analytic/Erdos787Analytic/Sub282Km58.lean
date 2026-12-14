import Erdos787Analytic.Sub276Km5
import Erdos787Analytic.Sub270Km44

/-!
# Sub261 (KM §5 assignment): Lemmas 5.8 and 5.9 (local variants)

Scratch only: `C:\Temp\opencode\sub261_km58.lean` (+ report
`C:\Temp\opencode\sub261_km58.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub261_km58.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Paper: Kelley--Meka, arXiv:2302.05537v6, §5.3 (Lemma 5.8 local
decoupling, Lemma 5.9 lower-bounds-from-upper-bounds local variant),
using the weighted `k`-norm of Definition §4.3
(`‖f‖_{k,D} = ⟨D,|f|^k⟩^{1/k}`) and Proposition 5.7 (odd moments,
proved in Appendix D of the paper). Inputs are tree lemmas from
Sub276Km5 (Prop 5.1, decoupling, `specPos260`, `decoupling_weighted`
machinery) and Sub270Km44 (density layer: `expectReal259`,
`knormPow259`, `knorm259`, `crossCorrR259` = `⋆`).

Lemma 5.9 is proved via a local form of Prop 5.7
(`prop57_odd_moments_loc261`), whose odd-moment hypothesis is
discharged directly by a weighted Fourier expansion
(`locExpect_cross_pow_nonneg261`) -- no Prop 5.4 / Cor 5.5 / Cor 5.6
input is needed (those are formalized in parallel elsewhere and are
deliberately not imported here).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5

namespace Erdos787Analytic.Sub282Km58

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Local (weighted) norms: KM Definition in §4.3 -/

/-- Local expectation under a (weighted) function `W`:
`𝔼_{x∼W} f(x)`, i.e. `⟨W, f⟩ = 𝔼_x W(x) f(x)` in the paper's
inner-product notation (§3.1). For a density `W = D` this is
expectation under the probability distribution `D`. -/
noncomputable def locExpect261 (W f : G → ℝ) : ℝ :=
  expectReal259 (fun x => W x * f x)

/-- Weighted `k`-norm power `‖f‖_{k,W}^k = ⟨W, |f|^k⟩`
(KM §4.3, Definition: weighted `k`-(semi)norm). -/
noncomputable def knormPowLoc261 (W f : G → ℝ) (k : ℕ) : ℝ :=
  locExpect261 W (fun x => |f x| ^ k)

/-- Weighted `k`-norm `‖f‖_{k,W} = ⟨W,|f|^k⟩^{1/k}` (KM §4.3). -/
noncomputable def knormLoc261 (W f : G → ℝ) (k : ℕ) : ℝ :=
  (knormPowLoc261 W f k) ^ ((k : ℝ)⁻¹)

/-- Translate of a density: `(T_θ D)(x) := D(x - θ)` (KM Lemma 5.8). -/
noncomputable def translate261 (D : G → ℝ) (θ : G) : G → ℝ :=
  fun x => D (x - θ)

/-- Real `specCoeff` of `D` at `ψ`: the real part of `coeffR260 D ψ`.
For spectrally positive `D` this is the nonnegative real value of
the Fourier coefficient (paper's `D̂(γ) ≥ 0`). -/
noncomputable def specCoeff261 (D : G → ℝ) (ψ : AddChar G ℂ) : ℝ :=
  (coeffR260 D ψ).re

theorem locExpect261_nonneg {W f : G → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ locExpect261 W f := by
  unfold locExpect261 expectReal259
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (hf x)

theorem locExpect261_mono {W f g : G → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hfg : ∀ x, f x ≤ g x) : locExpect261 W f ≤ locExpect261 W g := by
  unfold locExpect261 expectReal259
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hW x)

theorem locExpect261_add (W f g : G → ℝ) :
    locExpect261 W (fun x => f x + g x)
      = locExpect261 W f + locExpect261 W g := by
  unfold locExpect261 expectReal259
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem locExpect261_sub (W f g : G → ℝ) :
    locExpect261 W (fun x => f x - g x)
      = locExpect261 W f - locExpect261 W g := by
  unfold locExpect261 expectReal259
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem locExpect261_const {D : G → ℝ} (hD : isDensity260 D) (c : ℝ) :
    locExpect261 D (fun _ => c) = c := by
  have h1 : (Fintype.card G : ℝ)⁻¹ * ∑ x, D x = 1 := hD.2
  unfold locExpect261 expectReal259
  rw [← Finset.sum_mul]
  have heq : (Fintype.card G : ℝ)⁻¹ * (∑ x, D x) * c = c := by
    rw [h1, one_mul]
  calc (Fintype.card G : ℝ)⁻¹ * ((∑ x, D x) * c)
      = ((Fintype.card G : ℝ)⁻¹ * ∑ x, D x) * c := by ring
    _ = c := heq

theorem locExpect261_zero (W : G → ℝ) :
    locExpect261 W (fun _ => (0 : ℝ)) = 0 := by
  simp [locExpect261, expectReal259]

theorem locExpect261_sum {ι : Type*} (W : G → ℝ) (s : Finset ι) (F : ι → G → ℝ) :
    locExpect261 W (fun x => ∑ j ∈ s, F j x)
      = ∑ j ∈ s, locExpect261 W (F j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [locExpect261_zero]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ j ∈ insert a s, F j x)
        = fun x => F a x + ∑ j ∈ s, F j x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, locExpect261_add, ih, Finset.sum_insert ha]

theorem knormPowLoc261_nonneg {W : G → ℝ} (hW : ∀ x, 0 ≤ W x) (f : G → ℝ) (k : ℕ) :
    0 ≤ knormPowLoc261 W f k :=
  locExpect261_nonneg hW fun x => pow_nonneg (abs_nonneg _) _

theorem knormLoc261_nonneg {W : G → ℝ} (hW : ∀ x, 0 ≤ W x) (f : G → ℝ) (k : ℕ) :
    0 ≤ knormLoc261 W f k :=
  Real.rpow_nonneg (knormPowLoc261_nonneg hW f k) _

theorem knormLoc261_pow {W : G → ℝ} (hW : ∀ x, 0 ≤ W x) (f : G → ℝ) (k : ℕ)
    (hk : k ≠ 0) : (knormLoc261 W f k) ^ k = knormPowLoc261 W f k := by
  unfold knormLoc261
  exact Real.rpow_inv_natCast_pow (knormPowLoc261_nonneg hW f k) hk

/-- For even `k`, `‖f‖_{k,W}^k = ⟨W, f^k⟩` (since `|f|^k = f^k`). -/
theorem knormPowLoc261_eq_locExpect_pow {W f : G → ℝ} {k : ℕ} (hk : Even k) :
    knormPowLoc261 W f k = locExpect261 W (fun x => (f x) ^ k) := by
  unfold knormPowLoc261
  congr 1
  funext x
  exact abs_pow_eq_pow_even260 hk (f x)

theorem translate261_nonneg {D : G → ℝ} (hD : ∀ x, 0 ≤ D x) (θ : G) :
    ∀ x, 0 ≤ translate261 D θ x := fun x => hD (x - θ)

/-! ## §1. Spectral coefficients and translates -/

theorem coeffR260_eq_specCoeff_of_specPos {D : G → ℝ} (hD : specPos260 D)
    (ψ : AddChar G ℂ) : coeffR260 D ψ = (specCoeff261 D ψ : ℂ) := by
  obtain ⟨r, hr, he⟩ := hD ψ
  unfold specCoeff261
  rw [he]
  simp

theorem specCoeff261_nonneg {D : G → ℝ} (hD : specPos260 D) (ψ : AddChar G ℂ) :
    0 ≤ specCoeff261 D ψ := by
  obtain ⟨r, hr, he⟩ := hD ψ
  unfold specCoeff261
  rw [he]
  simpa using hr

/-- Fourier coefficient of a translate, tree conventions:
`coeff (T_θ D) ψ = conj (ψ θ) * coeff D ψ` (the paper writes
`D̂(γ) e_γ(θ)` under its opposite sign convention; the factor has
modulus `1` in either convention). -/
theorem coeffR260_translate261 (D : G → ℝ) (θ : G) (ψ : AddChar G ℂ) :
    coeffR260 (translate261 D θ) ψ
      = (starRingEnd ℂ) (ψ θ) * coeffR260 D ψ := by
  have hsum : (∑ x : G, ((D (x - θ) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x))
      = (starRingEnd ℂ) (ψ θ)
        * ∑ y : G, ((D y : ℝ) : ℂ) * (starRingEnd ℂ) (ψ y) := by
    rw [← Equiv.sum_comp (Equiv.addRight θ)
      (fun x : G => ((D (x - θ) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    show ((D ((y + θ) - θ) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ (y + θ))
      = (starRingEnd ℂ) (ψ θ) * (((D y : ℝ) : ℂ) * (starRingEnd ℂ) (ψ y))
    simp only [add_sub_cancel_right, AddChar.map_add_eq_mul, map_mul]
    ring
  unfold coeffR260 castFun260 fourierCoeff translate261
  rw [hsum]
  ring

theorem norm_coeffR260_translate261 (D : G → ℝ) (θ : G) (ψ : AddChar G ℂ) :
    ‖coeffR260 (translate261 D θ) ψ‖ = ‖coeffR260 D ψ‖ := by
  rw [coeffR260_translate261, norm_mul]
  have h1 : ‖(starRingEnd ℂ) (ψ θ)‖ = 1 := by
    rw [Complex.norm_conj]
    exact AddChar.norm_apply ψ θ
  rw [h1, one_mul]

theorem norm_coeffR260_of_specPos {D : G → ℝ} (hD : specPos260 D)
    (ψ : AddChar G ℂ) : ‖coeffR260 D ψ‖ = specCoeff261 D ψ := by
  rw [coeffR260_eq_specCoeff_of_specPos hD ψ, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (specCoeff261_nonneg hD ψ)]

/-! ## §2. Weighted Fourier identity (weighted Prop 5.1) -/

theorem expectC260_const_mul261 (c : ℂ) (f : G → ℂ) :
    expectC260 (fun x => c * f x) = c * expectC260 f := by
  unfold expectC260
  rw [← Finset.mul_sum]
  ring

theorem expectC260_mul_char261 (W : G → ℝ) (ψ : AddChar G ℂ) :
    expectC260 (fun x => castFun260 W x * ψ x) = coeffR260 W (-ψ) := by
  unfold expectC260 coeffR260 castFun260 fourierCoeff
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, Complex.conj_conj]

theorem cast_locExpect261 (W f : G → ℝ) :
    ((locExpect261 W f : ℝ) : ℂ)
      = expectC260 (fun x => castFun260 W x * castFun260 f x) := by
  unfold expectC260 locExpect261 expectReal259 castFun260
  push_cast
  rfl

/-- **Weighted Proposition 5.1**: for real `W, U` and any `t`,
`⟨W, U^t⟩` (cast to `ℂ`) equals
`∑_{β : Fin t → Ĝ} (∏_j Û(β_j)) · Ŵ(-∑_j β_j)`
(tree conventions; the paper's proof of Lemma 5.8 groups the sum by
`γ = ∑ β_j`). Proof: Fourier inversion for `U^t` (as in Sub276's
`prop51_complex260`), then `expectC260_mul_char261`. -/
theorem locExpect261_pow_cast (W U : G → ℝ) (t : ℕ) :
    ((locExpect261 W (fun x => (U x) ^ t) : ℝ) : ℂ)
      = ∑ β : Fin t → AddChar G ℂ,
          (∏ j, coeffR260 U (β j)) * coeffR260 W (-∑ j, β j) := by
  classical
  have hpoint : ∀ x : G, (castFun260 U x) ^ t
      = ∑ β : Fin t → AddChar G ℂ, ∏ j, (coeffR260 U (β j) * (β j) x) := by
    intro x
    have h := fourier_inversion (castFun260 U) x
    rw [h]
    exact Fintype.sum_pow (fun ψ => coeffR260 U ψ * ψ x) t
  have hinner : ∀ β : Fin t → AddChar G ℂ,
      expectC260 (fun x => castFun260 W x
          * ∏ j, (coeffR260 U (β j) * (β j) x))
        = (∏ j, coeffR260 U (β j)) * coeffR260 W (-∑ j, β j) := by
    intro β
    have hfun : (fun x => castFun260 W x
          * ∏ j, (coeffR260 U (β j) * (β j) x))
        = fun x => (∏ j, coeffR260 U (β j))
          * (castFun260 W x * ((∑ j, β j) x)) := by
      funext x
      rw [AddChar.sum_apply, Finset.prod_mul_distrib]
      ring
    rw [hfun, expectC260_const_mul261, expectC260_mul_char261]
  calc ((locExpect261 W (fun x => (U x) ^ t) : ℝ) : ℂ)
      = expectC260 (fun x => castFun260 W x * (castFun260 U x) ^ t) := by
        rw [cast_locExpect261]
        congr 1
        funext x
        simp [castFun260]
    _ = expectC260 (fun x => castFun260 W x
          * ∑ β : Fin t → AddChar G ℂ,
            ∏ j, (coeffR260 U (β j) * (β j) x)) := by
        congr 1
        funext x
        rw [hpoint x]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ β : Fin t → AddChar G ℂ,
          castFun260 W x * ∏ j, (coeffR260 U (β j) * (β j) x) := by
        unfold expectC260
        congr 1
        exact Finset.sum_congr rfl fun x _ => by
          show castFun260 W x * (∑ β : Fin t → AddChar G ℂ,
                ∏ j, (coeffR260 U (β j) * (β j) x))
              = ∑ β : Fin t → AddChar G ℂ,
                castFun260 W x * ∏ j, (coeffR260 U (β j) * (β j) x)
          rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ β : Fin t → AddChar G ℂ, ∑ x : G,
          castFun260 W x * ∏ j, (coeffR260 U (β j) * (β j) x) := by
        congr 1
        exact Finset.sum_comm
    _ = ∑ β : Fin t → AddChar G ℂ, expectC260 (fun x => castFun260 W x
          * ∏ j, (coeffR260 U (β j) * (β j) x)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => rfl
    _ = ∑ β : Fin t → AddChar G ℂ,
          (∏ j, coeffR260 U (β j)) * coeffR260 W (-∑ j, β j) :=
        Finset.sum_congr rfl fun β _ => hinner β

/-! ## §3. KM Lemma 5.8: local decoupling inequality -/

/-- Weighted power sum for `f⋆f` (weighted Prop 5.1 + §3.3 identity 4):
for even `k`, `‖f⋆f‖_{k,D}^k = ∑_β D̂(-∑β) · ∏_j ‖f̂(β_j)‖²`
(`D̂` is `specCoeff261 D`, nonnegative by spectral positivity). -/
theorem knormPowLoc261_cross_self {D : G → ℝ} (hD : specPos260 D) (f : G → ℝ)
    {k : ℕ} (hk : Even k) :
    knormPowLoc261 D (crossCorrR259 f f) k
      = ∑ β : Fin k → AddChar G ℂ, specCoeff261 D (-∑ j, β j)
          * ∏ j, ‖coeffR260 f (β j)‖ ^ 2 := by
  classical
  rw [knormPowLoc261_eq_locExpect_pow hk]
  apply Complex.ofReal_injective
  rw [locExpect261_pow_cast, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [Complex.ofReal_mul, Complex.ofReal_prod,
    coeffR260_eq_specCoeff_of_specPos hD (-∑ j, β j)]
  have hprod : (∏ j, coeffR260 (crossCorrR259 f f) (β j))
      = ∏ j, ((‖coeffR260 f (β j)‖ ^ 2 : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun j _ => coeffR260_cross_self f (β j)
  rw [hprod]
  ring

/-- First bound in the paper's Lemma 5.8 proof: the local norm power
of `f*g` under a translate of `D` is at most the sum of
`|D̂|·∏|f̂|·∏|ĝ|` (triangle inequality after weighted Prop 5.1; the
translate contributes only a phase of modulus `1`). -/
theorem knormPowLoc261_conv_le {D : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (θ : G) (f g : G → ℝ) {k : ℕ} (hk : Even k) :
    knormPowLoc261 (translate261 D θ) (convR260 f g) k
      ≤ ∑ β : Fin k → AddChar G ℂ, specCoeff261 D (-∑ j, β j)
          * ((∏ j, ‖coeffR260 f (β j)‖) * ∏ j, ‖coeffR260 g (β j)‖) := by
  classical
  have hWnn : ∀ x, 0 ≤ translate261 D θ x := translate261_nonneg hDdens.1 θ
  have hexpnn : 0 ≤ knormPowLoc261 (translate261 D θ) (convR260 f g) k :=
    knormPowLoc261_nonneg hWnn _ _
  have hcast : ((knormPowLoc261 (translate261 D θ) (convR260 f g) k : ℝ) : ℂ)
      = ∑ β : Fin k → AddChar G ℂ,
          (∏ j, (coeffR260 f (β j) * coeffR260 g (β j)))
            * coeffR260 (translate261 D θ) (-∑ j, β j) := by
    rw [knormPowLoc261_eq_locExpect_pow hk, locExpect261_pow_cast]
    apply Finset.sum_congr rfl
    intro β _
    congr 1
    exact Finset.prod_congr rfl fun j _ => coeffR260_convR260 f g (β j)
  calc knormPowLoc261 (translate261 D θ) (convR260 f g) k
      = ‖((knormPowLoc261 (translate261 D θ) (convR260 f g) k : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hexpnn]
    _ = ‖∑ β : Fin k → AddChar G ℂ,
          (∏ j, (coeffR260 f (β j) * coeffR260 g (β j)))
            * coeffR260 (translate261 D θ) (-∑ j, β j)‖ := by rw [hcast]
    _ ≤ ∑ β : Fin k → AddChar G ℂ,
          ‖(∏ j, (coeffR260 f (β j) * coeffR260 g (β j)))
            * coeffR260 (translate261 D θ) (-∑ j, β j)‖ :=
          norm_sum_le _ _
    _ = ∑ β : Fin k → AddChar G ℂ, specCoeff261 D (-∑ j, β j)
          * ((∏ j, ‖coeffR260 f (β j)‖) * ∏ j, ‖coeffR260 g (β j)‖) := by
          apply Finset.sum_congr rfl
          intro β _
          have e1 : ‖∏ j, (coeffR260 f (β j) * coeffR260 g (β j))‖
              = (∏ j, ‖coeffR260 f (β j)‖) * ∏ j, ‖coeffR260 g (β j)‖ := by
            rw [norm_prod Finset.univ
              (fun j => coeffR260 f (β j) * coeffR260 g (β j))]
            rw [Finset.prod_congr rfl (fun j _ => norm_mul _ _),
              Finset.prod_mul_distrib]
          have e2 : ‖coeffR260 (translate261 D θ) (-∑ j, β j)‖
              = specCoeff261 D (-∑ j, β j) := by
            rw [norm_coeffR260_translate261, norm_coeffR260_of_specPos hDspec]
          rw [norm_mul, e1, e2]
          ring

/-- **Weighted local decoupling, power form** (paper's per-tuple
AM--GM with parameter `η`, before optimizing): for even `k`, `η > 0`,
`‖f*g‖_{k,T_θD}^k ≤ (η‖f⋆f‖_{k,D}^k + ‖g⋆g‖_{k,D}^k/η)/2`. -/
theorem decoupling_weighted_pow_loc261 {D : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (θ : G) (f g : G → ℝ) {k : ℕ} (hk : Even k)
    {η : ℝ} (hη : 0 < η) :
    knormPowLoc261 (translate261 D θ) (convR260 f g) k
      ≤ (η * knormPowLoc261 D (crossCorrR259 f f) k
          + knormPowLoc261 D (crossCorrR259 g g) k / η) / 2 := by
  classical
  have hterm : ∀ β : Fin k → AddChar G ℂ,
      specCoeff261 D (-∑ j, β j)
        * ((∏ j, ‖coeffR260 f (β j)‖) * ∏ j, ‖coeffR260 g (β j)‖)
        ≤ (η * (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
            + (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
              / η) / 2 := by
    intro β
    have hr := specCoeff261_nonneg hDspec (-∑ j, β j)
    have hmul : (∏ j, ‖coeffR260 f (β j)‖) * (∏ j, ‖coeffR260 g (β j)‖)
        ≤ (η * (∏ j, ‖coeffR260 f (β j)‖) ^ 2
            + (∏ j, ‖coeffR260 g (β j)‖) ^ 2 / η) / 2 :=
      mul_le_weighted260
        (Finset.prod_nonneg fun j _ => norm_nonneg (coeffR260 f (β j)))
        (Finset.prod_nonneg fun j _ => norm_nonneg (coeffR260 g (β j))) hη
    have hscaled := mul_le_mul_of_nonneg_left hmul hr
    have heq : specCoeff261 D (-∑ j, β j)
          * ((η * (∏ j, ‖coeffR260 f (β j)‖) ^ 2
              + (∏ j, ‖coeffR260 g (β j)‖) ^ 2 / η) / 2)
        = (η * (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
            + (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
              / η) / 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      ring
    rwa [heq] at hscaled
  have hsum_eq :
      (∑ β : Fin k → AddChar G ℂ,
        (η * (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
          + (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
            / η) / 2)
        = (η * (∑ β : Fin k → AddChar G ℂ,
              specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
            + (∑ β : Fin k → AddChar G ℂ,
              specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
              / η) / 2 := by
    have hterm_eq : ∀ β : Fin k → AddChar G ℂ,
        (η * (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
          + (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
            / η) / 2
          = (η * (specCoeff261 D (-∑ j, β j)
                * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)) / 2
            + ((specCoeff261 D (-∑ j, β j)
                * ∏ j, ‖coeffR260 g (β j)‖ ^ 2) / η) / 2 :=
      fun β => by ring
    rw [Finset.sum_congr rfl (fun β _ => hterm_eq β), Finset.sum_add_distrib]
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    ring
  calc knormPowLoc261 (translate261 D θ) (convR260 f g) k
      ≤ ∑ β : Fin k → AddChar G ℂ, specCoeff261 D (-∑ j, β j)
          * ((∏ j, ‖coeffR260 f (β j)‖) * ∏ j, ‖coeffR260 g (β j)‖) :=
          knormPowLoc261_conv_le hDdens hDspec θ f g hk
    _ ≤ ∑ β : Fin k → AddChar G ℂ,
          (η * (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 f (β j)‖ ^ 2)
            + (specCoeff261 D (-∑ j, β j) * ∏ j, ‖coeffR260 g (β j)‖ ^ 2)
              / η) / 2 :=
          Finset.sum_le_sum fun β _ => hterm β
    _ = (η * knormPowLoc261 D (crossCorrR259 f f) k
          + knormPowLoc261 D (crossCorrR259 g g) k / η) / 2 := by
          rw [hsum_eq, knormPowLoc261_cross_self hDspec f hk,
            knormPowLoc261_cross_self hDspec g hk]

/-- Local decoupling, power form (optimizing `η` via Sub276's
`le_sqrt_mul_of_weighted260`): for even `k`,
`‖f*g‖_{k,T_θD}^k ≤ √(‖f⋆f‖_{k,D}^k · ‖g⋆g‖_{k,D}^k)`. -/
theorem decoupling_pow_loc261 {D : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (θ : G) (f g : G → ℝ) {k : ℕ} (hk : Even k) :
    knormPowLoc261 (translate261 D θ) (convR260 f g) k
      ≤ Real.sqrt (knormPowLoc261 D (crossCorrR259 f f) k
          * knormPowLoc261 D (crossCorrR259 g g) k) := by
  apply le_sqrt_mul_of_weighted260 (knormPowLoc261_nonneg hDdens.1 _ _)
    (knormPowLoc261_nonneg hDdens.1 _ _)
    (knormPowLoc261_nonneg (translate261_nonneg hDdens.1 θ) _ _)
  intro η hη
  exact decoupling_weighted_pow_loc261 hDdens hDspec θ f g hk hη

/-- Local decoupling, norm form (intermediate): for even `k ≠ 0`,
`‖f*g‖_{k,T_θD} ≤ ‖f⋆f‖_{k,D}^{1/2} ‖g⋆g‖_{k,D}^{1/2}`. -/
theorem decoupling_norm_loc261 {D : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (θ : G) (f g : G → ℝ) {k : ℕ} (hk : Even k)
    (hk0 : k ≠ 0) :
    knormLoc261 (translate261 D θ) (convR260 f g) k
      ≤ (knormLoc261 D (crossCorrR259 f f) k) ^ ((1 : ℝ) / 2)
        * (knormLoc261 D (crossCorrR259 g g) k) ^ ((1 : ℝ) / 2) := by
  have hX := knormPowLoc261_nonneg hDdens.1 (crossCorrR259 f f) k
  have hY := knormPowLoc261_nonneg hDdens.1 (crossCorrR259 g g) k
  have hP := knormPowLoc261_nonneg (translate261_nonneg hDdens.1 θ)
    (convR260 f g) k
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hk0
  have hpow := decoupling_pow_loc261 hDdens hDspec θ f g hk
  have hstep : knormLoc261 (translate261 D θ) (convR260 f g) k
      ≤ (Real.sqrt (knormPowLoc261 D (crossCorrR259 f f) k
          * knormPowLoc261 D (crossCorrR259 g g) k)) ^ ((k : ℝ)⁻¹) := by
    unfold knormLoc261
    exact Real.rpow_le_rpow hP hpow (by positivity)
  refine le_trans hstep (le_of_eq ?_)
  unfold knormLoc261
  rw [← Real.rpow_mul hX, ← Real.rpow_mul hY, ← Real.mul_rpow hX hY,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hX hY)]
  congr 1
  ring

/-- **KM Lemma 5.8 (local decoupling inequality), main form**: let
`D` be a spectrally-positive density, `(T_θ D)(x) := D(x-θ)`. For
arbitrary real `f, g` and even `k ≠ 0`,
`‖f*g‖_{k,T_θD}^2 ≤ ‖f⋆f‖_{k,D} ‖g⋆g‖_{k,D}`. -/
theorem lemma58_local_decoupling261 {D : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (θ : G) (f g : G → ℝ) {k : ℕ} (hk : Even k)
    (hk0 : k ≠ 0) :
    (knormLoc261 (translate261 D θ) (convR260 f g) k) ^ 2
      ≤ knormLoc261 D (crossCorrR259 f f) k
        * knormLoc261 D (crossCorrR259 g g) k := by
  have hb : 0 ≤ knormLoc261 D (crossCorrR259 f f) k :=
    knormLoc261_nonneg hDdens.1 _ _
  have hc : 0 ≤ knormLoc261 D (crossCorrR259 g g) k :=
    knormLoc261_nonneg hDdens.1 _ _
  have h := decoupling_norm_loc261 hDdens hDspec θ f g hk hk0
  have hsq := pow_le_pow_left₀
    (knormLoc261_nonneg (translate261_nonneg hDdens.1 θ) _ _) h 2
  have heq : ((knormLoc261 D (crossCorrR259 f f) k) ^ ((1 : ℝ) / 2)
        * (knormLoc261 D (crossCorrR259 g g) k) ^ ((1 : ℝ) / 2)) ^ 2
      = knormLoc261 D (crossCorrR259 f f) k
        * knormLoc261 D (crossCorrR259 g g) k := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hb, Real.sq_sqrt hc]
  rwa [heq] at hsq

/-- **KM Lemma 5.8, particular case**: if `A` is a density function,
`‖A*A-1‖_{k,T_θD} ≤ ‖A⋆A-1‖_{k,D}` for even `k ≠ 0`. -/
theorem lemma58_local_decoupling_density261 {D A : G → ℝ}
    (hDdens : isDensity260 D) (hDspec : specPos260 D) (hA : isDensity260 A)
    (θ : G) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    knormLoc261 (translate261 D θ) (fun x => convR260 A A x - 1) k
      ≤ knormLoc261 D (fun x => crossCorrR259 A A x - 1) k := by
  have h := decoupling_norm_loc261 hDdens hDspec θ
    (fun y => A y - 1) (fun y => A y - 1) hk hk0
  have hconv : convR260 (fun y => A y - 1) (fun y => A y - 1)
      = fun x => convR260 A A x - 1 :=
    funext fun x => convR260_sub_one260 hA.2 hA.2 x
  have hcross : crossCorrR259 (fun y => A y - 1) (fun y => A y - 1)
      = fun x => crossCorrR259 A A x - 1 :=
    funext fun x => crossCorrR259_sub_one_self260 hA.2 x
  rw [hconv, hcross] at h
  have ht : 0 ≤ knormLoc261 D (fun x => crossCorrR259 A A x - 1) k :=
    knormLoc261_nonneg hDdens.1 _ _
  have heq : (knormLoc261 D (fun x => crossCorrR259 A A x - 1) k)
        ^ ((1 : ℝ) / 2)
      * (knormLoc261 D (fun x => crossCorrR259 A A x - 1) k)
        ^ ((1 : ℝ) / 2)
      = knormLoc261 D (fun x => crossCorrR259 A A x - 1) k := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt ht
  rwa [heq] at h

/-! ## §4. Odd moments under a spectrally positive density -/

/-- **Odd (in fact all) moments of a self-correlation are nonnegative
under a spectrally positive density**: for `h⋆h` and spectrally
positive `D`, `𝔼_{x∼D} ((h⋆h)(x))^t ≥ 0` for every `t` (in particular
odd `t`). This is the input needed for Prop 5.7 in Lemma 5.9,
proved directly by the weighted Fourier identity: every summand is
`D̂(-∑β)·∏‖ĥ(β_j)‖² ≥ 0`. (The paper deduces this from Prop 5.4
closure under multiplication and Cor 5.6; the direct expansion
avoids those inputs.) -/
theorem locExpect261_cross_pow_nonneg {D : G → ℝ} (hD : specPos260 D)
    (h : G → ℝ) (t : ℕ) :
    0 ≤ locExpect261 D (fun x => (crossCorrR259 h h x) ^ t) := by
  classical
  have hsum_eq : locExpect261 D (fun x => (crossCorrR259 h h x) ^ t)
      = ∑ β : Fin t → AddChar G ℂ, specCoeff261 D (-∑ j, β j)
          * ∏ j, ‖coeffR260 h (β j)‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [locExpect261_pow_cast, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [Complex.ofReal_mul, Complex.ofReal_prod,
      coeffR260_eq_specCoeff_of_specPos hD (-∑ j, β j)]
    have hprod : (∏ j, coeffR260 (crossCorrR259 h h) (β j))
        = ∏ j, ((‖coeffR260 h (β j)‖ ^ 2 : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun j _ => coeffR260_cross_self h (β j)
    rw [hprod]
    ring
  rw [hsum_eq]
  apply Finset.sum_nonneg
  intro β _
  apply mul_nonneg (specCoeff261_nonneg hD _)
  exact Finset.prod_nonneg fun j _ => pow_nonneg (norm_nonneg _) _

/-- **Moment monotonicity under a density** (Jensen for `t ↦ t^{b/a}`
on `ℝ≥0`, repeated `convexOn_rpow` + `ConvexOn.map_sum_le`): if
`a ≤ b` and `ε ≤ ‖Z‖_{a,D}` with `ε ≥ 0`, then `ε^b ≤ ‖Z‖_{b,D}^b`.
This is the finite-probability-space `L^a ≤ L^b` step used in the
paper's Prop 5.7 (`𝔼|Z|^j ≥ ε^j` for even `j ≥ k_0`). -/
theorem eps_pow_le_knormPowLoc261_of_le {D : G → ℝ} (hD : isDensity260 D)
    (Z : G → ℝ) {a b : ℕ} (ha : a ≠ 0) (hab : a ≤ b) (ε : ℝ) (hε : 0 ≤ ε)
    (hεa : ε ≤ knormLoc261 D Z a) :
    ε ^ b ≤ knormPowLoc261 D Z b := by
  classical
  have hD0 : ∀ x, 0 ≤ D x := hD.1
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have haRne : (a : ℝ) ≠ 0 := ne_of_gt haR
  have hr1 : (1 : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
    rw [one_le_div haR]
    exact_mod_cast hab
  have har : (a : ℝ) * ((b : ℝ) / (a : ℝ)) = (b : ℝ) := by
    field_simp
  have hw_sum : ∑ x : G, D x / (Fintype.card G : ℝ) = 1 := by
    have h1 : (Fintype.card G : ℝ)⁻¹ * ∑ x, D x = 1 := hD.2
    rw [← Finset.sum_div]
    calc (∑ x, D x) / (Fintype.card G : ℝ)
        = (Fintype.card G : ℝ)⁻¹ * ∑ x, D x := by
          rw [div_eq_inv_mul, mul_comm]
      _ = 1 := h1
  have hloc_eq : ∀ f : G → ℝ, locExpect261 D f
      = ∑ x : G, (D x / (Fintype.card G : ℝ)) • f x := by
    intro f
    unfold locExpect261 expectReal259
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [smul_eq_mul]
    ring
  have hJensen := (convexOn_rpow hr1).map_sum_le
    (t := (Finset.univ : Finset G))
    (w := fun x => D x / (Fintype.card G : ℝ))
    (p := fun x => |Z x| ^ a)
    (fun x _ => div_nonneg (hD0 x) (Nat.cast_nonneg _)) hw_sum
    (fun x _ => Set.mem_Ici.mpr (pow_nonneg (abs_nonneg _) a))
  have hLHS : (∑ x : G, (D x / (Fintype.card G : ℝ)) • |Z x| ^ a)
      = knormPowLoc261 D Z a := by
    unfold knormPowLoc261
    rw [hloc_eq]
  have hpowx : ∀ x : G, (|Z x| ^ a) ^ ((b : ℝ) / (a : ℝ)) = |Z x| ^ b := by
    intro x
    have h1 : (|Z x| ^ a : ℝ) = |Z x| ^ ((a : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [h1, ← Real.rpow_mul (abs_nonneg _), har, Real.rpow_natCast]
  have hRHS : (∑ x : G, (D x / (Fintype.card G : ℝ))
        • (|Z x| ^ a) ^ ((b : ℝ) / (a : ℝ)))
      = knormPowLoc261 D Z b := by
    unfold knormPowLoc261
    rw [hloc_eq]
    apply Finset.sum_congr rfl
    intro x _
    rw [hpowx x]
  rw [hLHS, hRHS] at hJensen
  have hεpow_a : ε ^ a ≤ knormPowLoc261 D Z a := by
    have h := pow_le_pow_left₀ hε hεa a
    rwa [knormLoc261_pow hD0 Z a ha] at h
  have hεb_eq : ε ^ b = (ε ^ a) ^ ((b : ℝ) / (a : ℝ)) := by
    have h1 : (ε ^ a : ℝ) = ε ^ ((a : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [h1, ← Real.rpow_mul hε, har, Real.rpow_natCast]
  calc ε ^ b = (ε ^ a) ^ ((b : ℝ) / (a : ℝ)) := hεb_eq
    _ ≤ (knormPowLoc261 D Z a) ^ ((b : ℝ) / (a : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hε a) hεpow_a
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ knormPowLoc261 D Z b := hJensen

/-! ## §5. Binomial sums for Proposition 5.7 -/

theorem binom_sum_eq261 (ε : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * ε ^ j) = (1 + ε) ^ n := by
  calc ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * ε ^ j)
      = ∑ j ∈ Finset.range (n + 1), ε ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [one_pow, mul_one]
        ring
    _ = (ε + 1) ^ n := (add_pow ε 1 n).symm
    _ = (1 + ε) ^ n := by rw [add_comm]

/-- Even binomial sum bound: `(1+ε)^n ≤ 2∑_{even j} C(n,j)ε^j`
from `(1+ε)^n = ∑_{even} + ∑_{odd}` and
`(1-ε)^n = ∑_{even} - ∑_{odd} ≥ 0`. -/
theorem even_binom_sum_ge261 {ε : ℝ} (hε0 : 0 ≤ ε) (hεh : ε ≤ 1 / 2) (n : ℕ) :
    (1 + ε) ^ n
      ≤ 2 * ∑ j ∈ (Finset.range (n + 1)).filter Even, ((n.choose j : ℝ) * ε ^ j) := by
  classical
  set a : ℕ → ℝ := fun j => ((n.choose j : ℝ) * ε ^ j) with ha_def
  have hTot : ∑ j ∈ Finset.range (n + 1), a j = (1 + ε) ^ n :=
    binom_sum_eq261 ε n
  have hfilterOdd : (Finset.range (n + 1)).filter Odd
      = (Finset.range (n + 1)).filter (fun j => ¬ Even j) := by
    apply Finset.filter_congr
    intro x _
    exact Nat.not_even_iff_odd.symm
  have hEO0 := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
    (fun j => Even j) a
  rw [← hfilterOdd] at hEO0
  have hexp : (1 - ε) ^ n = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * a j := by
    calc (1 - ε) ^ n = (-ε + 1) ^ n := by congr 1; ring
      _ = ∑ j ∈ Finset.range (n + 1), (-ε) ^ j * (1 : ℝ) ^ (n - j)
            * (n.choose j : ℝ) := add_pow (-ε) 1 n
      _ = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * a j := by
          apply Finset.sum_congr rfl
          intro j _
          show (-ε) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ)
            = (-1 : ℝ) ^ j * (((n.choose j : ℝ)) * ε ^ j)
          rw [one_pow, mul_one, neg_pow]
          ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
    (fun j => Even j) (fun j => (-1 : ℝ) ^ j * a j)
  have heven_part :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j), (-1 : ℝ) ^ j * a j
        = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j), a j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2.neg_one_pow, one_mul]
  have hodd_part :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ Even j), (-1 : ℝ) ^ j * a j
        = -∑ j ∈ (Finset.range (n + 1)).filter Odd, a j := by
    rw [hfilterOdd, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hOdd : Odd j := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
    rw [hOdd.neg_one_pow]
    ring
  have hAlt : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j), a j)
      - (∑ j ∈ (Finset.range (n + 1)).filter Odd, a j) = (1 - ε) ^ n := by
    linarith [hsplit, heven_part, hodd_part, hexp, hEO0]
  have hnonneg : (0 : ℝ) ≤ (1 - ε) ^ n := pow_nonneg (by linarith) n
  linarith [hTot, hEO0, hAlt, hnonneg]

/-- Chernoff bound for the low binomial tail, plus the ratio bound
`q^{k'} ≤ 1/8` for `q = (1+ε/2)/(1+ε)`: if `4(k_0+3) ≤ εk'` then
`∑_{j<k_0} C(k',j)ε^j ≤ (1/8)(1+ε)^{k'}`. Proof: for `j < k_0`,
`2^j ≤ 2^{k_0}`, so the low sum is at most
`2^{k_0}(1+ε/2)^{k'}`; and `q ≤ exp(-ε/4)`, whence
`2^{k_0} q^{k'} ≤ 2^{k_0} exp(-εk'/4) ≤ 1/8` using
`exp(εk'/4) ≥ exp(k_0+3) ≥ 2^{k_0+3}`. This replaces the binomial
median step in the paper's appendix proof of Prop 5.7, at the cost
of the larger threshold `4(k_0+3) ≤ εk'` (still `k' = O(k_0/ε)`). -/
theorem binom_low_sum_and_qpow_le261 {ε : ℝ} (hε0 : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    {k0 k' : ℕ} (hk0le : k0 ≤ k')
    (hthresh : 4 * ((k0 : ℝ) + 3) ≤ ε * (k' : ℝ)) :
    (∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j)
      ≤ (1 / 8) * (1 + ε) ^ k')
    ∧ (((1 + ε / 2) / (1 + ε)) ^ k' ≤ 1 / 8) := by
  classical
  have hthresh_pos : (0 : ℝ) < 4 * ((k0 : ℝ) + 3) := by positivity
  have hεpos : 0 < ε := by
    rcases eq_or_lt_of_le hε0 with h0 | hpos
    · exfalso
      rw [← h0] at hthresh
      simp at hthresh
      linarith [hthresh, hthresh_pos]
    · exact hpos
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  set q : ℝ := (1 + ε / 2) / (1 + ε) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hqexp : q ≤ Real.exp (-(ε / 4)) := by
    rw [hqdef, div_le_iff₀ h1ε]
    have hexpge : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by
      have h := Real.add_one_le_exp (-(ε / 4))
      linarith [h]
    have hmul := mul_le_mul_of_nonneg_left hexpge h1ε.le
    have hεsq : ε * ε ≤ ε := by
      calc ε * ε ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left (le_trans hεh (by norm_num)) hε0
        _ = ε := mul_one ε
    have hprod_eq : (1 + ε) * (1 - ε / 4) = 1 + 3 * ε / 4 - ε * ε / 4 := by ring
    calc (1 + ε / 2) ≤ (1 + ε) * (1 - ε / 4) := by
          rw [hprod_eq]; linarith [hεsq]
      _ ≤ (1 + ε) * Real.exp (-(ε / 4)) := hmul
      _ = Real.exp (-(ε / 4)) * (1 + ε) := by ring
  have hqpow_exp : q ^ k' ≤ Real.exp (-(ε * (k' : ℝ) / 4)) := by
    calc q ^ k' ≤ (Real.exp (-(ε / 4))) ^ k' := pow_le_pow_left₀ hq0 hqexp k'
      _ = Real.exp (-(ε * (k' : ℝ) / 4)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hy_ge : (k0 : ℝ) + 3 ≤ ε * (k' : ℝ) / 4 := by linarith [hthresh]
  have hexp_y_ge : (2 : ℝ) ^ (k0 + 3) ≤ Real.exp (ε * (k' : ℝ) / 4) := by
    calc (2 : ℝ) ^ (k0 + 3) ≤ (Real.exp 1) ^ (k0 + 3) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp ((k0 : ℝ) + 3) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (ε * (k' : ℝ) / 4) := Real.exp_le_exp.mpr hy_ge
  have hqpow_inv : q ^ k' ≤ ((2 : ℝ) ^ (k0 + 3))⁻¹ := by
    refine le_trans hqpow_exp ?_
    rw [Real.exp_neg]
    have h1 : (Real.exp (ε * (k' : ℝ) / 4))⁻¹ ≤ ((2 : ℝ) ^ (k0 + 3))⁻¹ := by
      gcongr
    exact h1
  have hqpow8 : q ^ k' ≤ 1 / 8 := by
    refine le_trans hqpow_inv ?_
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (k0 + 3) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (k0 + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8) h8
    refine le_trans hinv ?_
    norm_num
  have hbracket : (2 : ℝ) ^ k0 * q ^ k' ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left hqpow_inv
      (pow_nonneg (by norm_num) _)) ?_
    have heq : (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (k0 + 3))⁻¹ = 1 / 8 := by
      rw [pow_add]
      have hne : ((2 : ℝ) ^ k0) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    rw [heq]
  have hBlow_le : ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j)
      ≤ (2 : ℝ) ^ k0 * (1 + ε / 2) ^ k' := by
    have hterm : ∀ j ∈ Finset.range k0,
        ((k'.choose j : ℝ) * ε ^ j)
          ≤ (2 : ℝ) ^ k0 * ((k'.choose j : ℝ) * (ε / 2) ^ j) := by
      intro j hj
      have hjle : j ≤ k0 := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hnn : (0 : ℝ) ≤ (k'.choose j : ℝ) * (ε / 2) ^ j :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
      have hεpow : ε ^ j = (2 : ℝ) ^ j * (ε / 2) ^ j := by
        rw [← mul_pow]
        congr 1
        ring
      calc ((k'.choose j : ℝ) * ε ^ j)
          = (2 : ℝ) ^ j * (((k'.choose j : ℝ)) * (ε / 2) ^ j) := by
            rw [hεpow]; ring
        _ ≤ (2 : ℝ) ^ k0 * (((k'.choose j : ℝ)) * (ε / 2) ^ j) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hjle) hnn
    calc ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j)
        ≤ ∑ j ∈ Finset.range k0,
            (2 : ℝ) ^ k0 * ((k'.choose j : ℝ) * (ε / 2) ^ j) :=
            Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ k0
            * ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * (ε / 2) ^ j) := by
            rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ k0
            * ∑ j ∈ Finset.range (k' + 1), ((k'.choose j : ℝ) * (ε / 2) ^ j) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (by intro j hj
                    exact Finset.mem_range.mpr
                      (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)))
                (fun j _ _ => mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (by linarith) _)))
              (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ k0 * (1 + ε / 2) ^ k' := by
            rw [binom_sum_eq261 (ε / 2) k']
  have hfactor : (1 + ε / 2) ^ k' = (1 + ε) ^ k' * q ^ k' := by
    rw [hqdef, ← mul_pow]
    congr 1
    field_simp
  have hBlow : ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j)
      ≤ (1 / 8) * (1 + ε) ^ k' := by
    calc ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j)
        ≤ (2 : ℝ) ^ k0 * (1 + ε / 2) ^ k' := hBlow_le
      _ = (1 + ε) ^ k' * ((2 : ℝ) ^ k0 * q ^ k') := by
            rw [hfactor]; ring
      _ ≤ (1 + ε) ^ k' * (1 / 8) :=
            mul_le_mul_of_nonneg_left hbracket (pow_nonneg (by linarith) _)
      _ = (1 / 8) * (1 + ε) ^ k' := by ring
  exact ⟨hBlow, hqpow8⟩

theorem locExpect261_const_mul (W : G → ℝ) (c : ℝ) (f : G → ℝ) :
    locExpect261 W (fun x => c * f x) = c * locExpect261 W f := by
  have hsum : (∑ x : G, W x * (c * f x)) = ∑ x : G, c * (W x * f x) :=
    Finset.sum_congr rfl fun x _ => by ring
  unfold locExpect261 expectReal259
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Binomial expansion of a local moment:
`𝔼_{W} X^n = ∑_j C(n,j) 𝔼_W (X-1)^j`. -/
theorem locExpect261_pow_expand (W X : G → ℝ) (n : ℕ) :
    locExpect261 W (fun x => (X x) ^ n)
      = ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * locExpect261 W (fun x => (X x - 1) ^ j)) := by
  have hpoint : ∀ x : G, (X x) ^ n
      = ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (X x - 1) ^ j) := by
    intro x
    calc (X x) ^ n = ((X x - 1) + 1) ^ n := by congr 1; ring
      _ = ∑ j ∈ Finset.range (n + 1),
            (X x - 1) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) :=
            add_pow _ _ _
      _ = ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) * (X x - 1) ^ j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [one_pow, mul_one]
            ring
  have hfun : (fun x => (X x) ^ n)
      = fun x => ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (X x - 1) ^ j) :=
    funext hpoint
  calc locExpect261 W (fun x => (X x) ^ n)
      = locExpect261 W (fun x => ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (X x - 1) ^ j)) := by rw [hfun]
    _ = ∑ j ∈ Finset.range (n + 1),
          locExpect261 W (fun x => ((n.choose j : ℝ) * (X x - 1) ^ j)) :=
          locExpect261_sum W _ _
    _ = ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * locExpect261 W (fun x => (X x - 1) ^ j)) :=
          Finset.sum_congr rfl fun j _ => locExpect261_const_mul W _ _

/-! ## §6. KM Proposition 5.7 (local odd moments) -/

/-- **KM Proposition 5.7, local form** (paper §5.2, proof in
Appendix D; threshold relaxed here from `2k_0/ε` to `4(k_0+3) ≤ εk'`,
still `k' = O(k_0/ε)`, via the Chernoff low-tail bound
`binom_low_sum_and_qpow_le261` in place of the binomial-median step):
let `D` be a density, `X : G → ℝ` with
`𝔼_{x∼D} (X(x)-1)^t ≥ 0` for all odd `t` and
`‖X-1‖_{k_0,D} ≥ ε` for even `k_0 ≥ 2` and `ε ∈ [0,1/2]`. Then for
every `k'` with `4(k_0+3) ≤ εk'`, `‖X‖_{k',D} ≥ 1 + ε/2`.

Proof following the paper: expand `𝔼_D X^{k'} = ∑_j C(k',j)𝔼_D(X-1)^j`;
odd terms are `≥ 0` by hypothesis, even terms `≥ 0`, and even terms
with `j ≥ k_0` are `≥ C(k',j)ε^j` by moment monotonicity
(`eps_pow_le_knormPowLoc261_of_le`). The remaining binomial sum is
`≥ (3/8)(1+ε)^{k'}`: the full even sum is `≥ (1/2)(1+ε)^{k'}` and the
low even part is at most the Chernoff low tail `≤ (1/8)(1+ε)^{k'}`.
Then `(1+ε/2)^{k'} ≤ (1/8)(1+ε)^{k'}` (ratio bound) finishes. -/
theorem prop57_odd_moments_loc261 {D : G → ℝ} (hD : isDensity260 D) (X : G → ℝ)
    {k0 : ℕ} {ε : ℝ} (hk0even : Even k0) (hk02 : 2 ≤ k0)
    (hε0 : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (hodd : ∀ t, Odd t → 0 ≤ locExpect261 D (fun x => (X x - 1) ^ t))
    (hnorm : ε ≤ knormLoc261 D (fun x => X x - 1) k0)
    {k' : ℕ} (hthresh : 4 * ((k0 : ℝ) + 3) ≤ ε * (k' : ℝ)) :
    1 + ε / 2 ≤ knormLoc261 D X k' := by
  classical
  have hD0 : ∀ x, 0 ≤ D x := hD.1
  have hk0le : k0 ≤ k' := by
    have hεk' : ε * (k' : ℝ) ≤ (1 / 2) * (k' : ℝ) :=
      mul_le_mul_of_nonneg_right hεh (Nat.cast_nonneg _)
    have hkle : (k0 : ℝ) ≤ (k' : ℝ) := by
      have hk00 : (0 : ℝ) ≤ (k0 : ℝ) := Nat.cast_nonneg _
      linarith [hthresh, hεk', hk00]
    exact_mod_cast hkle
  have hmk' : (3 / 8) * (1 + ε) ^ k' ≤ knormPowLoc261 D X k' := by
    have hAbs : locExpect261 D (fun x => (X x) ^ k') ≤ knormPowLoc261 D X k' := by
      unfold knormPowLoc261
      apply locExpect261_mono hD0
      intro x
      calc (X x) ^ k' ≤ |(X x) ^ k'| := le_abs_self _
        _ = |X x| ^ k' := abs_pow _ _
    have hSumLB : (∑ j ∈ (Finset.range (k' + 1)).filter
          (fun j => Even j ∧ k0 ≤ j), ((k'.choose j : ℝ) * ε ^ j))
        ≤ ∑ j ∈ Finset.range (k' + 1),
          ((k'.choose j : ℝ)
            * locExpect261 D (fun x => (X x - 1) ^ j)) := by
      have hsub : (∑ j ∈ (Finset.range (k' + 1)).filter
            (fun j => Even j ∧ k0 ≤ j),
            ((k'.choose j : ℝ)
              * locExpect261 D (fun x => (X x - 1) ^ j)))
          ≤ ∑ j ∈ Finset.range (k' + 1),
            ((k'.choose j : ℝ)
              * locExpect261 D (fun x => (X x - 1) ^ j)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        apply mul_nonneg (Nat.cast_nonneg _)
        by_cases hjE : Even j
        · have hmj : locExpect261 D (fun x => (X x - 1) ^ j)
              = knormPowLoc261 D (fun x => X x - 1) j :=
            (knormPowLoc261_eq_locExpect_pow hjE).symm
          rw [hmj]
          exact knormPowLoc261_nonneg hD0 _ _
        · exact hodd j (Nat.not_even_iff_odd.mp hjE)
      refine le_trans ?_ hsub
      apply Finset.sum_le_sum
      intro j hj
      have hjE : Even j := (Finset.mem_filter.mp hj).2.1
      have hjge : k0 ≤ j := (Finset.mem_filter.mp hj).2.2
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hmj : locExpect261 D (fun x => (X x - 1) ^ j)
          = knormPowLoc261 D (fun x => X x - 1) j :=
        (knormPowLoc261_eq_locExpect_pow hjE).symm
      rw [hmj]
      exact eps_pow_le_knormPowLoc261_of_le hD (fun x => X x - 1)
        (by omega) hjge ε hε0 hnorm
    obtain ⟨hBlowBound, hqpow8⟩ :=
      binom_low_sum_and_qpow_le261 hε0 hεh hk0le hthresh
    have hEvenTot := even_binom_sum_ge261 hε0 hεh k'
    have hEge : (3 / 8) * (1 + ε) ^ k'
        ≤ ∑ j ∈ (Finset.range (k' + 1)).filter (fun j => Even j ∧ k0 ≤ j),
          ((k'.choose j : ℝ) * ε ^ j) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        ((Finset.range (k' + 1)).filter Even) (fun j => j < k0)
        (fun j => ((k'.choose j : ℝ) * ε ^ j))
      have hge_eq : (((Finset.range (k' + 1)).filter Even).filter
            (fun j => ¬ j < k0))
          = (Finset.range (k' + 1)).filter (fun j => Even j ∧ k0 ≤ j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, not_lt]
        tauto
      rw [hge_eq] at hsplit
      have hlt_le : ∑ j ∈ ((Finset.range (k' + 1)).filter Even).filter
              (fun j => j < k0), ((k'.choose j : ℝ) * ε ^ j)
          ≤ ∑ j ∈ Finset.range k0, ((k'.choose j : ℝ) * ε ^ j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 _)
      linarith [hsplit, hlt_le, hBlowBound, hEvenTot]
    calc (3 / 8) * (1 + ε) ^ k'
        ≤ ∑ j ∈ (Finset.range (k' + 1)).filter (fun j => Even j ∧ k0 ≤ j),
            ((k'.choose j : ℝ) * ε ^ j) := hEge
      _ ≤ ∑ j ∈ Finset.range (k' + 1),
            ((k'.choose j : ℝ)
              * locExpect261 D (fun x => (X x - 1) ^ j)) := hSumLB
      _ = locExpect261 D (fun x => (X x) ^ k') :=
            (locExpect261_pow_expand D X k').symm
      _ ≤ knormPowLoc261 D X k' := hAbs
  obtain ⟨_, hqpow8⟩ := binom_low_sum_and_qpow_le261 hε0 hεh hk0le hthresh
  have hk'posR : (0 : ℝ) < (k' : ℝ) := by
    have hthresh_pos : (0 : ℝ) < 4 * ((k0 : ℝ) + 3) := by
      have hk00 : (0 : ℝ) ≤ (k0 : ℝ) := Nat.cast_nonneg _
      linarith
    have hpos : 0 < ε * (k' : ℝ) := lt_of_lt_of_le hthresh_pos hthresh
    rcases Nat.eq_zero_or_pos k' with hk0' | hkpos'
    · subst hk0'
      simp at hpos
    · exact_mod_cast hkpos'
  have h1εpos : (0 : ℝ) < 1 + ε := by linarith
  have hpowTarget : (1 + ε / 2) ^ k' ≤ knormPowLoc261 D X k' := by
    have hfactor : (1 + ε / 2) ^ k'
        = ((1 + ε / 2) / (1 + ε)) ^ k' * (1 + ε) ^ k' := by
      rw [← mul_pow]
      congr 1
      rw [div_mul_cancel₀ _ (ne_of_gt h1εpos)]
    have hTnn : (0 : ℝ) ≤ (1 + ε) ^ k' := pow_nonneg (by linarith) _
    calc (1 + ε / 2) ^ k'
        = ((1 + ε / 2) / (1 + ε)) ^ k' * (1 + ε) ^ k' := hfactor
      _ ≤ (1 / 8) * (1 + ε) ^ k' :=
          mul_le_mul_of_nonneg_right hqpow8 hTnn
      _ ≤ (3 / 8) * (1 + ε) ^ k' := by linarith [hTnn]
      _ ≤ knormPowLoc261 D X k' := hmk'
  calc 1 + ε / 2 = ((1 + ε / 2) ^ k') ^ ((k' : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast (1 + ε / 2) k',
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε / 2),
          mul_inv_cancel₀ (ne_of_gt hk'posR), Real.rpow_one]
    _ ≤ (knormPowLoc261 D X k') ^ ((k' : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (by linarith) _) hpowTarget
          (inv_nonneg.mpr hk'posR.le)
    _ = knormLoc261 D X k' := rfl

/-! ## §7. KM Lemma 5.9: lower bounds from upper bounds (local) -/

/-- **KM Lemma 5.9 (lower bounds from upper bounds -- local variant)**:
if `‖A⋆A - 1‖_{k,D} ≥ ε` for some `ε ∈ [0,1/2]` and spectrally-positive
density `D`, then `‖A⋆A‖_{k',D} ≥ 1 + ε/2` for some
`k' ≤ O(k/ε)` (here explicitly `k' ≤ 11k/ε` when `ε ≠ 0`, and
`k' = k` when `ε = 0`). Here `A` is a density function (as in the
paper's proof, which uses `A⋆A - 1 = (A-1)⋆(A-1)`), `k` is even,
`k ≥ 2`.

Proof following the paper: `D·(A⋆A-1)^t` is spectrally positive for
all `t` (here proved directly by `locExpect261_cross_pow_nonneg`
applied to `h = A-1`, using `(A-1)⋆(A-1) = A⋆A-1`), so
`X := A⋆A` under `x ∼ D` satisfies the odd-moment hypothesis of
Prop 5.7 (`prop57_odd_moments_loc261`), which gives the conclusion
for every large `k'`; choose `k' = ⌈4(k+3)/ε⌉₊`. The case `ε = 0`
is discharged from the first odd moment (`𝔼_D X ≥ 1`) and moment
monotonicity `‖X‖_{1,D} ≤ ‖X‖_{k,D}`. -/
theorem lemma59_local_lower261 {D A : G → ℝ} (hDdens : isDensity260 D)
    (hDspec : specPos260 D) (hAdens : isDensity260 A)
    {k : ℕ} {ε : ℝ} (hkEven : Even k) (hk2 : 2 ≤ k)
    (hε0 : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (h : ε ≤ knormLoc261 D (fun x => crossCorrR259 A A x - 1) k) :
    ∃ k' : ℕ, 0 < k' ∧ (ε ≠ 0 → (k' : ℝ) ≤ 11 * (k : ℝ) / ε)
      ∧ 1 + ε / 2 ≤ knormLoc261 D (crossCorrR259 A A) k' := by
  classical
  have hodd : ∀ t, Odd t
      → 0 ≤ locExpect261 D (fun x => (crossCorrR259 A A x - 1) ^ t) := by
    intro t _
    have hfun : (fun x => (crossCorrR259 A A x - 1) ^ t)
        = fun x => ((crossCorrR259 (fun y => A y - 1) (fun y => A y - 1)) x)
            ^ t := by
      funext x
      rw [crossCorrR259_sub_one_self260 hAdens.2 x]
    rw [hfun]
    exact locExpect261_cross_pow_nonneg hDspec (fun y => A y - 1) t
  by_cases hεzero : ε = 0
  · subst hεzero
    refine ⟨k, by omega, ?_, ?_⟩
    · intro hne
      exact absurd rfl hne
    · simp only [zero_div, add_zero]
      have h1odd : 0 ≤ locExpect261 D (fun x => crossCorrR259 A A x - 1) := by
        simpa using hodd 1 odd_one
      have hlocsub : locExpect261 D (fun x => crossCorrR259 A A x - 1)
          = locExpect261 D (crossCorrR259 A A) - 1 := by
        have hsub := locExpect261_sub D (crossCorrR259 A A) (fun _ => (1 : ℝ))
        rwa [locExpect261_const hDdens (1 : ℝ)] at hsub
      have hXexp : (1 : ℝ) ≤ locExpect261 D (crossCorrR259 A A) := by
        linarith [h1odd, hlocsub]
      have hAbsExp : (1 : ℝ)
          ≤ locExpect261 D (fun x => |crossCorrR259 A A x|) :=
        le_trans hXexp (locExpect261_mono hDdens.1 fun x => le_abs_self _)
      have hknorm1 : (1 : ℝ) ≤ knormLoc261 D (crossCorrR259 A A) 1 := by
        unfold knormLoc261 knormPowLoc261
        simp only [pow_one, Nat.cast_one, inv_one, Real.rpow_one]
        exact hAbsExp
      have hpow1 : (1 : ℝ) ^ k ≤ knormPowLoc261 D (crossCorrR259 A A) k :=
        eps_pow_le_knormPowLoc261_of_le hDdens (crossCorrR259 A A)
          (by norm_num) (by omega) (1 : ℝ) (by norm_num) hknorm1
      have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hstep : (1 : ℝ) ^ ((k : ℝ)⁻¹)
          ≤ (knormPowLoc261 D (crossCorrR259 A A) k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by norm_num) (by simpa using hpow1)
          (inv_nonneg.mpr hkposR.le)
      rwa [Real.one_rpow] at hstep
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεzero)
    set k' : ℕ := ⌈4 * ((k : ℝ) + 3) / ε⌉₊ with hk'def
    have hceil : 4 * ((k : ℝ) + 3) / ε ≤ (k' : ℝ) := Nat.le_ceil _
    have hthresh : 4 * ((k : ℝ) + 3) ≤ ε * (k' : ℝ) := by
      have h := (div_le_iff₀ hεpos).mp hceil
      calc 4 * ((k : ℝ) + 3) ≤ (k' : ℝ) * ε := h
        _ = ε * (k' : ℝ) := mul_comm _ _
    have hk'pos : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with hk0' | hkpos'
      · exfalso
        rw [hk0'] at hthresh
        simp at hthresh
        have hk00 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        linarith [hthresh]
      · exact hkpos'
    have hbound : (k' : ℝ) ≤ 11 * (k : ℝ) / ε := by
      have hceil_lt : (k' : ℝ) < 4 * ((k : ℝ) + 3) / ε + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by positivity) hε0)
      have hbound_real : (k' : ℝ) * ε ≤ 11 * (k : ℝ) := by
        calc (k' : ℝ) * ε ≤ (4 * ((k : ℝ) + 3) / ε + 1) * ε :=
              mul_le_mul_of_nonneg_right hceil_lt.le hε0
          _ = 4 * ((k : ℝ) + 3) + ε := by
              field_simp
          _ ≤ 11 * (k : ℝ) := by
              have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              linarith [hk2R, hεh]
      exact (le_div_iff₀ hεpos).mpr hbound_real
    refine ⟨k', hk'pos, fun _ => hbound, ?_⟩
    exact prop57_odd_moments_loc261 hDdens (crossCorrR259 A A) hkEven hk2
      hε0 hεh hodd h hthresh

end Erdos787Analytic.Sub282Km58

#print axioms Erdos787Analytic.Sub282Km58.locExpect261_pow_cast
#print axioms Erdos787Analytic.Sub282Km58.knormPowLoc261_cross_self
#print axioms Erdos787Analytic.Sub282Km58.knormPowLoc261_conv_le
#print axioms Erdos787Analytic.Sub282Km58.decoupling_weighted_pow_loc261
#print axioms Erdos787Analytic.Sub282Km58.decoupling_pow_loc261
#print axioms Erdos787Analytic.Sub282Km58.decoupling_norm_loc261
#print axioms Erdos787Analytic.Sub282Km58.lemma58_local_decoupling261
#print axioms Erdos787Analytic.Sub282Km58.lemma58_local_decoupling_density261
#print axioms Erdos787Analytic.Sub282Km58.locExpect261_cross_pow_nonneg
#print axioms Erdos787Analytic.Sub282Km58.eps_pow_le_knormPowLoc261_of_le
#print axioms Erdos787Analytic.Sub282Km58.binom_low_sum_and_qpow_le261
#print axioms Erdos787Analytic.Sub282Km58.even_binom_sum_ge261
#print axioms Erdos787Analytic.Sub282Km58.locExpect261_pow_expand
#print axioms Erdos787Analytic.Sub282Km58.prop57_odd_moments_loc261
#print axioms Erdos787Analytic.Sub282Km58.lemma59_local_lower261
