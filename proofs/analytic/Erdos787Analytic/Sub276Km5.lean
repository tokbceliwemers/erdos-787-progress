import Erdos787Analytic.Sub270Km44
import Erdos787Analytic.FourierConvolution

/-!
# Sub260 (KM §5 assignment): Proposition 5.1 and Lemma 5.2

Scratch only: `C:\Temp\opencode\sub260_km5.lean` (+ report
`C:\Temp\opencode\sub260_km5.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub260_km5.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Paper: Kelley--Meka, arXiv:2302.05537v6, §5.1 (Proposition 5.1,
Lemma 5.2), with §3.2/§3.3 normalizations and the §3.1 density layer
of Sub270Km44 (`expectReal259`, `innerExp259`, `knormPow259`,
`knorm259`, `crossCorrR259` = `⋆`). This file proves both assigned
statements completely over a general finite abelian group, with no
named intermediate hypothesis (in particular nothing from §4 Corollaries
is needed):

* **KM Proposition 5.1** (Fourier interpretation of `k`-norms):
  `prop51_complex260` (complex form, every `k`) and its real even-`k`
  corollary `prop51_even260` (`‖f‖_k^k = 𝔼_x f(x)^k` cast to `ℂ`;
  for even `k`, `|f|^k = f^k`).
* **KM Lemma 5.2** (decoupling inequality), in the paper's general
  form `‖f*g‖_k ≤ ‖f⋆f‖_k^{1/2}‖g⋆g‖_k^{1/2}` (`decoupling_norm260`),
  its squared/power form `decoupling_pow260`, and the density form
  `‖A*B-1‖_k ≤ ‖A⋆A-1‖_k^{1/2}‖B⋆B-1‖_k^{1/2}` with the particular
  case `‖A*A-1‖_k ≤ ‖A⋆A-1‖_k` (`decoupling_density260`,
  `decoupling_self_norm260`).

Fourier conventions follow the tree (`FiniteFourier.fourierCoeff`,
`FourierConvolution.convExp`/`fourierCoeff_convExp`); see the report
for the translation to the paper's `f̂(α) = 𝔼_y f(y)e_α(y)` (§3.3),
under which the tree coefficient at `ψ` is the paper's at `-ψ`
(a sum over all characters / zero-sum tuples, hence immaterial in
Prop 5.1 and Lemma 5.2). Also formalized: Definition 5.3
(`specPos260`) and `specPos_cross_self260` (`f⋆f ⪰ 0`), the input
to §5.2 (Prop 5.4/Cor 5.5/5.6, not proved here; see report).

Nothing here proves or discharges `KMInput230` (Sub230); Proposition
5.1 + Lemma 5.2 are proof-side ingredients of KM Thm 2.11/Thm 6.1
via §5.2--§5.3 (chain mapped in the report).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44

namespace Erdos787Analytic.Sub276Km5

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Complex expectation and real convolution (§3.2) -/

/-- Uniform expectation on `G`, complex-valued (companion of
Sub270's `expectReal259`). -/
noncomputable def expectC260 (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x

/-- **Real convolution** `(f*g)(x) = 𝔼_y f(y)g(x-y)` (KM §3.2).
Sub270Km44 already provides the cross-correlation `crossCorrR259`
(`f⋆g`); this is its convolution companion. -/
noncomputable def convR260 (f g : G → ℝ) : G → ℝ :=
  fun x => expectReal259 (fun y => f y * g (x - y))

/-- The cast of a real function to `ℂ`. -/
noncomputable def castFun260 (f : G → ℝ) : G → ℂ := fun x => (f x : ℂ)

/-- **Real Fourier coefficient** (KM §3.3 `f̂`, in tree conventions):
`fourierCoeff` of the cast of `f`. -/
noncomputable def coeffR260 (f : G → ℝ) (ψ : AddChar G ℂ) : ℂ :=
  fourierCoeff (castFun260 f) ψ

theorem expectC260_ofReal (f : G → ℝ) :
    expectC260 (castFun260 f) = ((expectReal259 f : ℝ) : ℂ) := by
  unfold expectC260 expectReal259 castFun260
  push_cast
  rfl

theorem castFun260_convR260 (f g : G → ℝ) :
    castFun260 (convR260 f g) = convExp (castFun260 f) (castFun260 g) := by
  funext x
  unfold castFun260 convR260 expectReal259 convExp
  push_cast
  rfl

theorem castFun260_crossCorrR259 (f g : G → ℝ) :
    castFun260 (crossCorrR259 f g)
      = convExp (fun y => ((f (-y) : ℝ) : ℂ)) (castFun260 g) := by
  funext x
  unfold castFun260 crossCorrR259 expectReal259 convExp
  push_cast
  rfl

/-! ## §1. Fourier coefficients of `*` and `⋆` (§3.3 identities 2--4) -/

/-- Reflection of a real-valued Fourier coefficient:
`coeff of (z ↦ f(-z))` is the conjugate (adapted from the tree's
`norm_fourierCoeff_reflect`, SamplerAssembly). -/
theorem coeffR260_reflect (f : G → ℝ) (ψ : AddChar G ℂ) :
    fourierCoeff (fun z => ((f (-z) : ℝ) : ℂ)) ψ
      = (starRingEnd ℂ) (coeffR260 f ψ) := by
  have hconjγ : ∀ w : G, (starRingEnd ℂ) (ψ w) = (ψ w)⁻¹ := by
    intro w
    have h1 : (ψ w) * (starRingEnd ℂ) (ψ w) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
      simp
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  unfold coeffR260 castFun260 fourierCoeff
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  calc (∑ z, ((f (-z) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ z))
      = ∑ w, ((f w : ℝ) : ℂ) * ψ w := by
        rw [← Equiv.sum_comp (Equiv.neg G)
          (fun z => ((f (-z) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ z))]
        refine Finset.sum_congr rfl fun w _ => ?_
        show ((f (-(-w)) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ (-w))
          = ((f w : ℝ) : ℂ) * ψ w
        simp only [neg_neg, AddChar.map_neg_eq_inv, ← hconjγ w,
          Complex.conj_conj]
    _ = ∑ w, (starRingEnd ℂ) (((f w : ℝ) : ℂ) * (starRingEnd ℂ) (ψ w)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]

/-- **Convolution theorem, real form** (§3.3 identity 2):
`coeffR260 (f*g) ψ = coeffR260 f ψ * coeffR260 g ψ`. -/
theorem coeffR260_convR260 (f g : G → ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (convR260 f g) ψ = coeffR260 f ψ * coeffR260 g ψ := by
  unfold coeffR260
  rw [castFun260_convR260, fourierCoeff_convExp]

/-- **Cross-correlation theorem, real form** (§3.3 identity 3):
`coeffR260 (f⋆g) ψ = conj (coeffR260 f ψ) * coeffR260 g ψ`. -/
theorem coeffR260_crossCorrR259 (f g : G → ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (crossCorrR259 f g) ψ
      = (starRingEnd ℂ) (coeffR260 f ψ) * coeffR260 g ψ := by
  have hrefl : fourierCoeff (fun y => ((f (-y) : ℝ) : ℂ)) ψ
      = (starRingEnd ℂ) (coeffR260 f ψ) := coeffR260_reflect f ψ
  unfold coeffR260 at hrefl ⊢
  rw [castFun260_crossCorrR259, fourierCoeff_convExp, hrefl]

/-- **Self-cross-correlation coefficients** (§3.3 identity 4):
`coeffR260 (f⋆f) ψ = ‖coeffR260 f ψ‖²` (as a cast real number). -/
theorem coeffR260_cross_self (f : G → ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (crossCorrR259 f f) ψ
      = ((‖coeffR260 f ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [coeffR260_crossCorrR259, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-! ## §2. Spectral positivity (Definition 5.3) -/

/-- **KM Definition 5.3 (spectrally positive, `f ⪰ 0`)**: every Fourier
coefficient of `f` is real and nonnegative. -/
def specPos260 (f : G → ℝ) : Prop :=
  ∀ ψ : AddChar G ℂ, ∃ r : ℝ, 0 ≤ r ∧ coeffR260 f ψ = (r : ℂ)

/-- Any self-cross-correlation is spectrally positive (paper §5.2:
"`(f⋆f)(x) = ∑_α |f̂(α)|² e_α(-x) ⪰ 0`"). -/
theorem specPos_cross_self260 (f : G → ℝ) :
    specPos260 (crossCorrR259 f f) := by
  intro ψ
  exact ⟨‖coeffR260 f ψ‖ ^ 2, by positivity, coeffR260_cross_self f ψ⟩

/-- Coefficient at the trivial character is the expectation:
`coeffR260 f 0 = 𝔼_x f(x)`. -/
theorem coeffR260_zero (f : G → ℝ) :
    coeffR260 f 0 = ((expectReal259 f : ℝ) : ℂ) := by
  unfold coeffR260 castFun260 fourierCoeff
  simp [expectReal259]

/-- Coefficient of a constant function: `coeffR260 (fun _ => c) ψ`
is `c` at `ψ = 0` and `0` elsewhere (character orthogonality). -/
theorem coeffR260_const (c : ℝ) (ψ : AddChar G ℂ) :
    coeffR260 (fun _ => c) ψ = if ψ = 0 then (c : ℂ) else 0 := by
  classical
  unfold coeffR260 castFun260 fourierCoeff
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · rw [if_neg hψ]
    have hsum0 : (∑ x : G, ψ x) = 0 := by
      rw [AddChar.sum_eq_ite, if_neg hψ]
    have hsum : (∑ x : G, (starRingEnd ℂ) (ψ x)) = 0 := by
      rw [← map_sum, hsum0, map_zero]
    rw [← Finset.mul_sum, hsum, mul_zero, mul_zero]

/-! ## §3. KM Proposition 5.1 (Fourier interpretation of `k`-norms) -/

/-- **KM Proposition 5.1, complex form at every `k`**: for `f : G → ℂ`,
`𝔼_x f(x)^k = ∑_{(α : Fin k → AddChar G ℂ), ∑ α = 0} ∏_j coeff f (α_j)`
(tree conventions; the paper states the real even-`k` case
`‖f‖_k^k = 𝔼_x f(x)^k = ∑_{α₁+⋯+α_k=0} ∏ f̂(α_j)`, see
`prop51_even260`). Proof as in the paper: expand
`(∑_α f̂(α)e_α(-x))^k` by Fourier inversion and take the expectation,
using character orthogonality `𝔼_x χ(x) = 𝟙(χ = 0)`. -/
theorem prop51_complex260 (f : G → ℂ) (k : ℕ) :
    expectC260 (fun x => (f x) ^ k)
      = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, fourierCoeff f (α j) := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hpoint : ∀ x : G, (f x) ^ k
      = ∑ α : Fin k → AddChar G ℂ, ∏ j, (fourierCoeff f (α j) * (α j) x) := by
    intro x
    rw [fourier_inversion f x]
    exact Fintype.sum_pow (fun ψ => fourierCoeff f ψ * ψ x) k
  have hinner : ∀ α : Fin k → AddChar G ℂ,
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∏ j, (fourierCoeff f (α j) * (α j) x)
        = if (∑ j, α j) = 0 then ∏ j, fourierCoeff f (α j) else 0 := by
    intro α
    have hterm : ∀ x : G, ∏ j, (fourierCoeff f (α j) * (α j) x)
        = (∏ j, fourierCoeff f (α j)) * ((∑ j, α j) x) := by
      intro x
      rw [AddChar.sum_apply, Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum,
      AddChar.sum_eq_ite]
    by_cases hα : (∑ j, α j) = 0
    · rw [if_pos hα, if_pos hα]
      field_simp
    · rw [if_neg hα, if_neg hα, mul_zero, mul_zero]
  calc expectC260 (fun x => (f x) ^ k)
      = (Fintype.card G : ℂ)⁻¹ *
          ∑ x : G, ∑ α : Fin k → AddChar G ℂ,
            ∏ j, (fourierCoeff f (α j) * (α j) x) := by
          unfold expectC260
          exact congrArg _ (Finset.sum_congr rfl fun x _ => hpoint x)
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ α : Fin k → AddChar G ℂ, ∑ x : G,
            ∏ j, (fourierCoeff f (α j) * (α j) x) := by
          rw [Finset.sum_comm]
    _ = ∑ α : Fin k → AddChar G ℂ,
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G,
            ∏ j, (fourierCoeff f (α j) * (α j) x) := by
          rw [Finset.mul_sum]
    _ = ∑ α : Fin k → AddChar G ℂ,
          if (∑ j, α j) = 0 then ∏ j, fourierCoeff f (α j) else 0 :=
          Finset.sum_congr rfl fun α _ => hinner α
    _ = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, fourierCoeff f (α j) := by
          rw [Finset.sum_filter]

/-- **KM Proposition 5.1, real form (cast)**: for `f : G → ℝ` and
every `k`, `((𝔼_x f(x)^k : ℝ) : ℂ)
  = ∑_{∑α=0} ∏_j coeffR260 f (α_j)`. -/
theorem prop51_real260 (f : G → ℝ) (k : ℕ) :
    ((expectReal259 (fun x => (f x) ^ k) : ℝ) : ℂ)
      = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, coeffR260 f (α j) := by
  have h := prop51_complex260 (castFun260 f) k
  have hcast : expectC260 (fun x => (castFun260 f x) ^ k)
      = ((expectReal259 (fun x => (f x) ^ k) : ℝ) : ℂ) := by
    unfold expectC260 expectReal259 castFun260
    push_cast
    rfl
  rw [hcast] at h
  exact h

/-- Pointwise: for even `k`, `|a|^k = a^k`. -/
theorem abs_pow_eq_pow_even260 {k : ℕ} (hk : Even k) (a : ℝ) :
    |a| ^ k = a ^ k := hk.pow_abs a

/-- `‖f‖_k^k = 𝔼_x f(x)^k` for even `k` (so `|f|^k = f^k`). -/
theorem knormPow259_eq_expect_pow_even260 (f : G → ℝ) {k : ℕ}
    (hk : Even k) :
    knormPow259 f k = expectReal259 (fun x => (f x) ^ k) := by
  unfold knormPow259 expectReal259
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_pow_eq_pow_even260 hk (f x)

/-- **KM Proposition 5.1 (paper form, even `k`)**:
`((‖f‖_k^k : ℝ) : ℂ) = ∑_{(α), ∑α=0} ∏_j coeffR260 f (α_j)`,
i.e. `‖f‖_k^k = 𝔼_x f(x)^k = ∑_{α₁+⋯+α_k=0} ∏_{j=1}^k f̂(α_j)`
in the paper's notation. -/
theorem prop51_even260 (f : G → ℝ) {k : ℕ} (hk : Even k) :
    ((knormPow259 f k : ℝ) : ℂ)
      = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, coeffR260 f (α j) := by
  rw [knormPow259_eq_expect_pow_even260 f hk]
  exact prop51_real260 f k

/-! ## §4. KM Lemma 5.2: decoupling inequality -/

/-- Weighted AM--GM (the per-tuple step in the paper's proof of
Lemma 5.2, with the parameter `η` as in Lemma 5.8's proof):
`a*b ≤ (η*a² + b²/η)/2` for `a,b ≥ 0`, `η > 0`. -/
theorem mul_le_weighted260 {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη : 0 < η) :
    a * b ≤ (η * a ^ 2 + b ^ 2 / η) / 2 := by
  have hspos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsne : Real.sqrt η ≠ 0 := ne_of_gt hspos
  have h := two_mul_le_add_sq (Real.sqrt η * a) (b / Real.sqrt η)
  have h1 : (Real.sqrt η * a) ^ 2 = η * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη.le]
  have h2 : (b / Real.sqrt η) ^ 2 = b ^ 2 / η := by
    rw [div_pow, Real.sq_sqrt hη.le]
  have h3 : 2 * (Real.sqrt η * a) * (b / Real.sqrt η) = 2 * (a * b) := by
    calc 2 * (Real.sqrt η * a) * (b / Real.sqrt η)
        = 2 * a * b * (Real.sqrt η / Real.sqrt η) := by ring
      _ = 2 * (a * b) := by rw [div_self hsne, mul_one]; ring
  rw [h1, h2, h3] at h
  linarith [h]

/-- **Power-sum identity for `f⋆f`** (Prop 5.1 applied to `f⋆f` with
§3.3 identity 4): for even `k`,
`‖f⋆f‖_k^k = ∑_{∑α=0} ∏_j ‖coeffR260 f (α_j)‖²` (real sum). -/
theorem knormPow_cross_self260 (f : G → ℝ) {k : ℕ} (hk : Even k) :
    knormPow259 (crossCorrR259 f f) k
      = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, ‖coeffR260 f (α j)‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [prop51_even260 (crossCorrR259 f f) hk, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => coeffR260_cross_self f (α j)

/-- **Expectation of `(f*g)^k` bounded by absolute Fourier products**
(first inequality in the paper's proof of Lemma 5.2): for even `k`,
`𝔼_x (f*g)(x)^k ≤ ∑_{∑α=0} (∏‖f̂‖)(∏‖ĝ‖)`. Proof: Prop 5.1 for
`f*g`, the convolution theorem, then the triangle inequality. -/
theorem expect_pow_conv_le260 (f g : G → ℝ) {k : ℕ} (hk : Even k) :
    expectReal259 (fun x => (convR260 f g x) ^ k)
      ≤ ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          (∏ j, ‖coeffR260 f (α j)‖) * (∏ j, ‖coeffR260 g (α j)‖) := by
  classical
  have hcast : ((expectReal259 (fun x => (convR260 f g x) ^ k) : ℝ) : ℂ)
      = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, (coeffR260 f (α j) * coeffR260 g (α j)) := by
    rw [prop51_real260 (convR260 f g) k]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact Finset.prod_congr rfl fun j _ => coeffR260_convR260 f g (α j)
  have hexpnn : 0 ≤ expectReal259 (fun x => (convR260 f g x) ^ k) := by
    rw [← knormPow259_eq_expect_pow_even260 (convR260 f g) hk]
    exact knormPow259_nonneg _ _
  calc expectReal259 (fun x => (convR260 f g x) ^ k)
      = ‖((expectReal259 (fun x => (convR260 f g x) ^ k) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hexpnn]
    _ = ‖∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ∏ j, (coeffR260 f (α j) * coeffR260 g (α j))‖ := by rw [hcast]
    _ ≤ ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          ‖∏ j, (coeffR260 f (α j) * coeffR260 g (α j))‖ :=
          norm_sum_le _ _
    _ = ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          (∏ j, ‖coeffR260 f (α j)‖) * (∏ j, ‖coeffR260 g (α j)‖) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          calc ‖∏ j, (coeffR260 f (α j) * coeffR260 g (α j))‖
              = ∏ j, ‖coeffR260 f (α j) * coeffR260 g (α j)‖ :=
                  norm_prod _ _
            _ = ∏ j, (‖coeffR260 f (α j)‖ * ‖coeffR260 g (α j)‖) :=
                  Finset.prod_congr rfl fun j _ => norm_mul _ _
            _ = (∏ j, ‖coeffR260 f (α j)‖) * (∏ j, ‖coeffR260 g (α j)‖) :=
                  Finset.prod_mul_distrib

/-- **Weighted decoupling, power form**: for even `k` and `η > 0`,
`‖f*g‖_k^k ≤ (η*‖f⋆f‖_k^k + ‖g⋆g‖_k^k/η)/2`
(the paper's per-tuple AM--GM, before optimizing `η`; cf. the
proof of Lemma 5.8). -/
theorem decoupling_weighted_pow260 (f g : G → ℝ) {k : ℕ} (hk : Even k)
    {η : ℝ} (hη : 0 < η) :
    knormPow259 (convR260 f g) k
      ≤ (η * knormPow259 (crossCorrR259 f f) k
          + knormPow259 (crossCorrR259 g g) k / η) / 2 := by
  classical
  have hterm : ∀ α ∈ Finset.univ.filter
        (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
      (∏ j, ‖coeffR260 f (α j)‖) * (∏ j, ‖coeffR260 g (α j)‖)
        ≤ (η * (∏ j, ‖coeffR260 f (α j)‖) ^ 2
            + (∏ j, ‖coeffR260 g (α j)‖) ^ 2 / η) / 2 := by
    intro α _
    apply mul_le_weighted260
    · exact Finset.prod_nonneg fun j _ => norm_nonneg _
    · exact Finset.prod_nonneg fun j _ => norm_nonneg _
    · exact hη
  have hsum_eq :
      (∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
        (η * (∏ j, ‖coeffR260 f (α j)‖) ^ 2
          + (∏ j, ‖coeffR260 g (α j)‖) ^ 2 / η) / 2)
        = (η * (∑ α ∈ Finset.univ.filter
              (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
              ∏ j, ‖coeffR260 f (α j)‖ ^ 2)
            + (∑ α ∈ Finset.univ.filter
                (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
                ∏ j, ‖coeffR260 g (α j)‖ ^ 2) / η) / 2 := by
    have hterm_eq : ∀ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
        (η * (∏ j, ‖coeffR260 f (α j)‖) ^ 2
            + (∏ j, ‖coeffR260 g (α j)‖) ^ 2 / η) / 2
          = (η * (∏ j, ‖coeffR260 f (α j)‖ ^ 2)) / 2
            + ((∏ j, ‖coeffR260 g (α j)‖ ^ 2) / η) / 2 := by
      intro α _
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    ring
  calc knormPow259 (convR260 f g) k
      = expectReal259 (fun x => (convR260 f g x) ^ k) :=
          knormPow259_eq_expect_pow_even260 _ hk
    _ ≤ ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          (∏ j, ‖coeffR260 f (α j)‖) * (∏ j, ‖coeffR260 g (α j)‖) :=
          expect_pow_conv_le260 f g hk
    _ ≤ ∑ α ∈ Finset.univ.filter
          (fun α : Fin k → AddChar G ℂ => ∑ j, α j = 0),
          (η * (∏ j, ‖coeffR260 f (α j)‖) ^ 2
            + (∏ j, ‖coeffR260 g (α j)‖) ^ 2 / η) / 2 :=
          Finset.sum_le_sum hterm
    _ = (η * knormPow259 (crossCorrR259 f f) k
          + knormPow259 (crossCorrR259 g g) k / η) / 2 := by
          rw [hsum_eq, knormPow_cross_self260 f hk,
            knormPow_cross_self260 g hk]

/-- Eliminating the AM--GM parameter `η` (the paper's rescaling /
degenerate-case step, done here directly): if `P ≤ (η*X + Y/η)/2`
for every `η > 0`, with `P,X,Y ≥ 0`, then `P ≤ √(X*Y)`. -/
theorem le_sqrt_mul_of_weighted260 {P X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 ≤ P)
    (h : ∀ η : ℝ, 0 < η → P ≤ (η * X + Y / η) / 2) :
    P ≤ Real.sqrt (X * Y) := by
  by_cases hX0 : X = 0
  · subst hX0
    by_cases hY0 : Y = 0
    · subst hY0
      have h1 := h 1 one_pos
      simp at h1 ⊢
      linarith [h1]
    · have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
      by_cases hP0 : P = 0
      · rw [hP0]
        exact Real.sqrt_nonneg _
      · exfalso
        have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
        have hle := h (Y / P) (div_pos hYpos hPpos)
        have heq : ((Y / P) * 0 + Y / (Y / P)) / 2 = P / 2 := by
          field_simp
          ring
        rw [heq] at hle
        linarith [hle, hPpos]
  · by_cases hY0 : Y = 0
    · subst hY0
      have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
      by_cases hP0 : P = 0
      · rw [hP0]
        exact Real.sqrt_nonneg _
      · exfalso
        have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
        have hle := h (P / X) (div_pos hPpos hXpos)
        have heq : ((P / X) * X + 0 / (P / X)) / 2 = P / 2 := by
          field_simp
          ring
        rw [heq] at hle
        linarith [hle, hPpos]
    · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
      have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
      have hXne : X ≠ 0 := ne_of_gt hXpos
      have hYne : Y ≠ 0 := ne_of_gt hYpos
      have hηpos : 0 < Real.sqrt (Y / X) :=
        Real.sqrt_pos.mpr (div_pos hYpos hXpos)
      have hle := h (Real.sqrt (Y / X)) hηpos
      have heq1 : Real.sqrt (X * Y) = Real.sqrt (Y / X) * X := by
        rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg hX hY)
          (mul_nonneg (Real.sqrt_nonneg _) hX),
          mul_pow, Real.sq_sqrt (div_nonneg hY hX)]
        field_simp
      have heq2 : Real.sqrt (X * Y) = Y / Real.sqrt (Y / X) := by
        rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg hX hY)
          (div_nonneg hY hηpos.le),
          div_pow, Real.sq_sqrt (div_nonneg hY hX)]
        field_simp
      have heq : (Real.sqrt (Y / X) * X + Y / Real.sqrt (Y / X)) / 2
          = Real.sqrt (X * Y) := by
        rw [← heq1, ← heq2]
        ring
      rw [heq] at hle
      exact hle

/-- **KM Lemma 5.2, power form**: for even `k` and real `f, g`,
`‖f*g‖_k^k ≤ √(‖f⋆f‖_k^k * ‖g⋆g‖_k^k)`. -/
theorem decoupling_pow260 (f g : G → ℝ) {k : ℕ} (hk : Even k) :
    knormPow259 (convR260 f g) k
      ≤ Real.sqrt (knormPow259 (crossCorrR259 f f) k
          * knormPow259 (crossCorrR259 g g) k) := by
  apply le_sqrt_mul_of_weighted260 (knormPow259_nonneg _ _)
    (knormPow259_nonneg _ _) (knormPow259_nonneg _ _)
  intro η hη
  exact decoupling_weighted_pow260 f g hk hη

/-- `knorm259` is nonnegative (Sub270's `knormPow259` is). -/
theorem knorm259_nonneg260 (f : G → ℝ) (k : ℕ) :
    0 ≤ knorm259 f k := by
  unfold knorm259
  exact Real.rpow_nonneg (knormPow259_nonneg f k) _

/-- **KM Lemma 5.2 (Decoupling inequality), general form**: for even
`k ≠ 0` and arbitrary real functions `f, g` on the finite abelian
group `G`,
`‖f*g‖_k ≤ ‖f⋆f‖_k^{1/2} * ‖g⋆g‖_k^{1/2}` (paper: Lemma 5.2,
second displayed inequality, proved there for `f,g` general by
reduction to density functions `A,B` via `A-1`). -/
theorem decoupling_norm260 (f g : G → ℝ) {k : ℕ} (hk : Even k)
    (hk0 : k ≠ 0) :
    knorm259 (convR260 f g) k
      ≤ (knorm259 (crossCorrR259 f f) k) ^ ((1 : ℝ) / 2)
        * (knorm259 (crossCorrR259 g g) k) ^ ((1 : ℝ) / 2) := by
  have hX := knormPow259_nonneg (crossCorrR259 f f) k
  have hY := knormPow259_nonneg (crossCorrR259 g g) k
  have hP := knormPow259_nonneg (convR260 f g) k
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hk0
  have hpow := decoupling_pow260 f g hk
  have hstep : knorm259 (convR260 f g) k
      ≤ (Real.sqrt (knormPow259 (crossCorrR259 f f) k
          * knormPow259 (crossCorrR259 g g) k)) ^ ((k : ℝ)⁻¹) := by
    unfold knorm259
    exact Real.rpow_le_rpow hP hpow (by positivity)
  refine le_trans hstep (le_of_eq ?_)
  unfold knorm259
  rw [← Real.rpow_mul hX, ← Real.rpow_mul hY, ← Real.mul_rpow hX hY,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hX hY)]
  congr 1
  ring

/-! ## §5. Density form of Lemma 5.2 (`A*B-1`, `A⋆A-1`) -/

/-- **Density function** (KM Definition 3.1): `D ≥ 0` with `𝔼_x D(x) = 1`. -/
def isDensity260 (D : G → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ expectReal259 D = 1

theorem expectReal259_const260 (c : ℝ) :
    expectReal259 (fun _ : G => c) = c := by
  have hN := cardG_ne259 (G := G)
  unfold expectReal259
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem expectReal259_comp_sub_left260 (D : G → ℝ) (x : G) :
    expectReal259 (fun y => D (x - y)) = expectReal259 D := by
  unfold expectReal259
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft x) D]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Equiv.subLeft]

theorem expectReal259_comp_neg260 (D : G → ℝ) :
    expectReal259 (fun y => D (-y)) = expectReal259 D := by
  unfold expectReal259
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg G) D]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

/-- Convolution with `1` on the right is `1` for a density. -/
theorem convR260_const_one_right260 {D : G → ℝ} (hD : expectReal259 D = 1) :
    convR260 D (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
  funext x
  have h : expectReal259 (fun y => D y * (fun _ => (1 : ℝ)) (x - y))
      = expectReal259 D := by
    congr 1
    funext y
    simp
  unfold convR260
  rw [h, hD]

/-- Convolution with `1` on the left is `1` for a density. -/
theorem convR260_const_one_left260 {D : G → ℝ} (hD : expectReal259 D = 1) :
    convR260 (fun _ => (1 : ℝ)) D = fun _ => (1 : ℝ) := by
  funext x
  have h : expectReal259 (fun y => (fun _ => (1 : ℝ)) y * D (x - y))
      = expectReal259 D := by
    have h1 : (fun y => (fun _ => (1 : ℝ)) y * D (x - y))
        = (fun y => D (x - y)) := by
      funext y
      simp
    rw [h1]
    exact expectReal259_comp_sub_left260 D x
  unfold convR260
  rw [h, hD]

/-- Cross-correlation with `1` on the right is `1` for a density. -/
theorem crossCorrR259_const_one_right260 {D : G → ℝ}
    (hD : expectReal259 D = 1) :
    crossCorrR259 D (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
  funext x
  have h : expectReal259 (fun y => D (-y) * (fun _ => (1 : ℝ)) (x - y))
      = expectReal259 D := by
    have h1 : (fun y => D (-y) * (fun _ => (1 : ℝ)) (x - y))
        = (fun y => D (-y)) := by
      funext y
      simp
    rw [h1]
    exact expectReal259_comp_neg260 D
  unfold crossCorrR259
  rw [h, hD]

/-- Cross-correlation with `1` on the left is `1` for a density. -/
theorem crossCorrR259_const_one_left260 {D : G → ℝ}
    (hD : expectReal259 D = 1) :
    crossCorrR259 (fun _ => (1 : ℝ)) D = fun _ => (1 : ℝ) := by
  funext x
  have h : expectReal259
        (fun y => (fun _ => (1 : ℝ)) (-y) * D (x - y)) = expectReal259 D := by
    have h1 : (fun y => (fun _ => (1 : ℝ)) (-y) * D (x - y))
        = (fun y => D (x - y)) := by
      funext y
      simp
    rw [h1]
    exact expectReal259_comp_sub_left260 D x
  unfold crossCorrR259
  rw [h, hD]

theorem convR260_sub_left260 (f₁ f₂ g : G → ℝ) (x : G) :
    convR260 (fun y => f₁ y - f₂ y) g x
      = convR260 f₁ g x - convR260 f₂ g x := by
  unfold convR260 expectReal259
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem convR260_sub_right260 (f g₁ g₂ : G → ℝ) (x : G) :
    convR260 f (fun y => g₁ y - g₂ y) x
      = convR260 f g₁ x - convR260 f g₂ x := by
  unfold convR260 expectReal259
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem crossCorrR259_sub_left260 (f₁ f₂ g : G → ℝ) (x : G) :
    crossCorrR259 (fun y => f₁ y - f₂ y) g x
      = crossCorrR259 f₁ g x - crossCorrR259 f₂ g x := by
  unfold crossCorrR259 expectReal259
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem crossCorrR259_sub_right260 (f g₁ g₂ : G → ℝ) (x : G) :
    crossCorrR259 f (fun y => g₁ y - g₂ y) x
      = crossCorrR259 f g₁ x - crossCorrR259 f g₂ x := by
  unfold crossCorrR259 expectReal259
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Centering a convolution: `(A-1)*(B-1) = A*B - 1` for densities. -/
theorem convR260_sub_one260 {A B : G → ℝ} (hA : expectReal259 A = 1)
    (hB : expectReal259 B = 1) (x : G) :
    convR260 (fun y => A y - 1) (fun y => B y - 1) x
      = convR260 A B x - 1 := by
  rw [convR260_sub_left260, convR260_sub_right260, convR260_sub_right260]
  have e1 : convR260 A (fun _ => (1 : ℝ)) x = 1 := by
    have h := convR260_const_one_right260 hA
    exact congrFun h x
  have e2 : convR260 (fun _ => (1 : ℝ)) B x = 1 := by
    have h := convR260_const_one_left260 hB
    exact congrFun h x
  have e3 : convR260 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) x = 1 := by
    have h := convR260_const_one_right260 (D := fun _ : G => (1 : ℝ))
      (expectReal259_const260 1)
    exact congrFun h x
  rw [e1, e2, e3]
  ring

/-- Centering a self-cross-correlation: `(D-1)⋆(D-1) = D⋆D - 1`. -/
theorem crossCorrR259_sub_one_self260 {D : G → ℝ}
    (hD : expectReal259 D = 1) (x : G) :
    crossCorrR259 (fun y => D y - 1) (fun y => D y - 1) x
      = crossCorrR259 D D x - 1 := by
  rw [crossCorrR259_sub_left260, crossCorrR259_sub_right260,
    crossCorrR259_sub_right260]
  have e1 : crossCorrR259 D (fun _ => (1 : ℝ)) x = 1 := by
    have h := crossCorrR259_const_one_right260 hD
    exact congrFun h x
  have e2 : crossCorrR259 (fun _ => (1 : ℝ)) D x = 1 := by
    have h := crossCorrR259_const_one_left260 hD
    exact congrFun h x
  have e3 : crossCorrR259 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) x = 1 := by
    have h := crossCorrR259_const_one_right260 (D := fun _ : G => (1 : ℝ))
      (expectReal259_const260 1)
    exact congrFun h x
  rw [e1, e2, e3]
  ring

/-- **KM Lemma 5.2 (density form)**: for density functions `A, B` and
even `k ≠ 0`, `‖A*B-1‖_k ≤ ‖A⋆A-1‖_k^{1/2}‖B⋆B-1‖_k^{1/2}`. -/
theorem decoupling_density260 (A B : G → ℝ) (hA : isDensity260 A)
    (hB : isDensity260 B) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    knorm259 (fun x => convR260 A B x - 1) k
      ≤ (knorm259 (fun x => crossCorrR259 A A x - 1) k) ^ ((1 : ℝ) / 2)
        * (knorm259 (fun x => crossCorrR259 B B x - 1) k) ^ ((1 : ℝ) / 2) := by
  have h := decoupling_norm260 (fun y => A y - 1) (fun y => B y - 1) hk hk0
  have hconv : convR260 (fun y => A y - 1) (fun y => B y - 1)
      = fun x => convR260 A B x - 1 :=
    funext fun x => convR260_sub_one260 hA.2 hB.2 x
  have hcrossA : crossCorrR259 (fun y => A y - 1) (fun y => A y - 1)
      = fun x => crossCorrR259 A A x - 1 :=
    funext fun x => crossCorrR259_sub_one_self260 hA.2 x
  have hcrossB : crossCorrR259 (fun y => B y - 1) (fun y => B y - 1)
      = fun x => crossCorrR259 B B x - 1 :=
    funext fun x => crossCorrR259_sub_one_self260 hB.2 x
  rw [hconv, hcrossA, hcrossB] at h
  exact h

/-- **KM Lemma 5.2, particular case**: for a density `A` and even
`k ≠ 0`, `‖A*A-1‖_k ≤ ‖A⋆A-1‖_k`. -/
theorem decoupling_self_norm260 (A : G → ℝ) (hA : isDensity260 A)
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    knorm259 (fun x => convR260 A A x - 1) k
      ≤ knorm259 (fun x => crossCorrR259 A A x - 1) k := by
  have h := decoupling_density260 A A hA hA hk hk0
  have ht : 0 ≤ knorm259 (fun x => crossCorrR259 A A x - 1) k :=
    knorm259_nonneg260 _ _
  have heq : (knorm259 (fun x => crossCorrR259 A A x - 1) k) ^ ((1 : ℝ) / 2)
      * (knorm259 (fun x => crossCorrR259 A A x - 1) k) ^ ((1 : ℝ) / 2)
      = knorm259 (fun x => crossCorrR259 A A x - 1) k := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt ht
  rwa [heq] at h

end Erdos787Analytic.Sub276Km5

#print axioms Erdos787Analytic.Sub276Km5.coeffR260_convR260
#print axioms Erdos787Analytic.Sub276Km5.coeffR260_crossCorrR259
#print axioms Erdos787Analytic.Sub276Km5.coeffR260_cross_self
#print axioms Erdos787Analytic.Sub276Km5.specPos_cross_self260
#print axioms Erdos787Analytic.Sub276Km5.coeffR260_const
#print axioms Erdos787Analytic.Sub276Km5.prop51_complex260
#print axioms Erdos787Analytic.Sub276Km5.prop51_real260
#print axioms Erdos787Analytic.Sub276Km5.prop51_even260
#print axioms Erdos787Analytic.Sub276Km5.mul_le_weighted260
#print axioms Erdos787Analytic.Sub276Km5.knormPow_cross_self260
#print axioms Erdos787Analytic.Sub276Km5.expect_pow_conv_le260
#print axioms Erdos787Analytic.Sub276Km5.decoupling_weighted_pow260
#print axioms Erdos787Analytic.Sub276Km5.le_sqrt_mul_of_weighted260
#print axioms Erdos787Analytic.Sub276Km5.decoupling_pow260
#print axioms Erdos787Analytic.Sub276Km5.decoupling_norm260
#print axioms Erdos787Analytic.Sub276Km5.decoupling_density260
#print axioms Erdos787Analytic.Sub276Km5.decoupling_self_norm260
