import Erdos787Analytic.Sub217TailGain

/-!
# Sub219: SumSqB at produced scale via tiny-η Chang span + A_r recursion

Scratch only: `C:\Temp\opencode\sub219_modelsq.lean`. No edits to `proofs/`,
`verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub219_modelsq.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Erdos787Analytic.Sub217TailGain` (built olean). Definitions used
verbatim from Sub215/Sub216/Sub217: `ind215`, `specB215` (`B_{r,ψ}`),
`mainSet215`, `outSet216`, `tailCS216`, `TailGain217`,
`tailCS_le_of_sumSqB217_level`, `sum_out_specB216_le`.

## Verdict (summary; details in section headers)

* `ModelSq217` verbatim (`Σ_{∉M}B² ≤ #good²/N³`, η=1/2 Chang `D`) is
  **not** proved and is false at small scales as stated: numerics
  (`sub219_numeric.py`, FFT, `K=20`) give `Σ_out/model = 1.00–1.02`
  (Sub217 numerics: up to `1.07`) for random `S` (constant `1` too
  sharp), `≈0` for interval/subgroup.
  All-`ψ` second moment cannot work: `B_0 ≥ #good·τ(r)/N²` alone gives
  `B_0²` exceeding the SumSqB target by `≥16/α`
  (`sub219_numeric.py`: `B0²/target = 576–2×10⁶`), and
  diag/off-diag decomposition shows diag is negligible (≤3.5%),
  off-diag dominates.
* What is proved: the weaker `SumSqB217` level inequality
  `Σ_{ψ∉M_D}B² ≤ ατ(r)²#good_r²/(16N⁴)` at levels `1≤r<kf`, for a
  *specific* `D` (§5–§7): the Chang dissociated set at the tiny
  threshold `η219² = min_{1≤r<kf} τ(r)³#good_r/(16(r+1)N²|S|^{r+1})`
  (so `η219 ≤ 1/2` is proved; `term219`'s calc gives `η219²≤α²/32`), at produced tuples
  (`S=X''.image f`, `τ₁=tau1Canon S`, `K=8exp(363kf)`), **without**
  `InitFirstOrWeak196` (no `τ₁≥|S|/(2K)` lower bound is used; `η`
  adapts to the actual `τ,G`). Hence `TailGain217` for this `D219`.
  ⚠ `D219 ≠` Sub215's η=1/2 Chang `D`: `SignedMain216(D219)` is *not*
  proved here (in Sub218's terms, `TripleTau218(D219)` remains the open
  input — `M_{D219}` is larger, its annihilator smaller). `hDtail` holds
  with the stronger bound `‖Ŝ‖≤α·η219≤α/2` outside `closure(D219)`.
* Key lemma (§3): for `A_r(ψ)=Σ_{y∈univ^r}|Ê_y(ψ)|²` and
  `2ψ∉closure(D)`, `A_r(ψ) ≤ (r+1)η²|S|^{r+2}/N²` whenever the
  η-large spectrum of `S` (density normalization) lies in `closure(D)`.
  Proof by induction on `r` via the exact recursion
  `A_{r+1}(ψ)=NΣ_χ|T̂(ψ-χ)|²A_r(χ)` (`T=2S`): at each step, either
  `2χ∉closure` (induction gain `η²`) or `2(ψ-χ)∉closure`
  (`|T̂|²≤α²η²` gain, summed against `Σ_χA_r(χ)=|S|^{r+1}/N`).
  Gain `(r+1)η²` vs crude `|S|^{r+2}/N²` (Sub217). Then
  `B_ψ≤A_r(ψ)/τ(r)` outside, `Σ_outB²≤maxB·Σ_outB≤maxB·#good/N`
  (Sub216 Parseval total), and `η²≤τ³#good/(16(r+1)N²|S|^{r+1})`
  closes exactly to the SumSqB target. With η=1/2 the gain is only
  `1/4` (crude numeric proved impossible in Sub217 §4) — tiny `η` is
  essential for this route.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub219ModelSq

set_option maxRecDepth 8192

/-! ## §1. Fourier product, shift, character lemmas (general `ZMod N`) -/

/-- **Fourier of a pointwise product** (convolution form), general `N`:
`widehat{f·g}(χ) = Σ_η f̂(η)ĝ(χ−η)`. Proof adapted verbatim from
Sub196 `fourierCoeff_mul196` (there stated for prime modulus; the proof
uses only `NeZero`). -/
theorem fourierCoeff_mul219 {N : ℕ} [NeZero N] (f g : ZMod N → ℂ)
    (χ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fun x => f x * g x) χ =
      ∑ η : AddChar (ZMod N) ℂ, fourierCoeff f η * fourierCoeff g (χ - η) := by
  classical
  have hterm : ∀ (η : AddChar (ZMod N) ℂ) (x : ZMod N),
      η x * (starRingEnd ℂ) (χ x) = (starRingEnd ℂ) ((χ - η) x) := by
    intro η x
    have h1 : (χ - η) x = χ x * (starRingEnd ℂ) (η x) := by
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply,
        AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply η x)]
    rw [h1, map_mul]
    simp [mul_comm]
  have hinv : ∀ x : ZMod N, f x * g x * (starRingEnd ℂ) (χ x) =
      ∑ η : AddChar (ZMod N) ℂ, fourierCoeff f η *
        (g x * (starRingEnd ℂ) ((χ - η) x)) := by
    intro x
    have h1 : f x * g x * (starRingEnd ℂ) (χ x) =
        (∑ η : AddChar (ZMod N) ℂ, fourierCoeff f η * η x) *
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
      = (Fintype.card (ZMod N) : ℂ)⁻¹ *
          ∑ x : ZMod N, ∑ η : AddChar (ZMod N) ℂ, fourierCoeff f η *
            (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        unfold fourierCoeff
        congr 1
        refine Finset.sum_congr rfl fun x _ => hinv x
    _ = ∑ η : AddChar (ZMod N) ℂ,
          (Fintype.card (ZMod N) : ℂ)⁻¹ *
            ∑ x : ZMod N, fourierCoeff f η *
              (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ η : AddChar (ZMod N) ℂ, fourierCoeff f η *
          fourierCoeff g (χ - η) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have hgg : fourierCoeff g (χ - η) =
            (Fintype.card (ZMod N) : ℂ)⁻¹ *
              ∑ x : ZMod N, g x * (starRingEnd ℂ) ((χ - η) x) := rfl
        rw [hgg]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring

/-- Fourier coefficient of a translate: `widehat{g(·+a)}(θ) = θ(a)·ĝ(θ)`. -/
theorem fourierCoeff_shift219 {N : ℕ} [NeZero N] (g : ZMod N → ℂ) (a : ZMod N)
    (θ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fun x => g (x + a)) θ = θ a * fourierCoeff g θ := by
  classical
  have hterm : ∀ u : ZMod N,
      (starRingEnd ℂ) (θ (u - a)) = θ a * (starRingEnd ℂ) (θ u) := by
    intro u
    rw [← AddChar.map_neg_eq_conj θ (u - a)]
    have heq : -(u - a) = a + (-u) := by abel
    rw [heq, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have hreindex : (∑ x : ZMod N, g (x + a) * (starRingEnd ℂ) (θ x))
      = ∑ u : ZMod N, g u * θ a * (starRingEnd ℂ) (θ u) := by
    have h := Equiv.sum_comp (Equiv.addRight a)
      (fun u : ZMod N => g u * (starRingEnd ℂ) (θ (u - a)))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
    rw [h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hterm u]
    ring
  unfold fourierCoeff
  rw [hreindex]
  have hsum : (∑ u : ZMod N, g u * θ a * (starRingEnd ℂ) (θ u))
      = θ a * ∑ u : ZMod N, g u * (starRingEnd ℂ) (θ u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hsum]
  ring

/-- Sum over the primal group of a character: `N` if `θ=0`, else `0`. -/
theorem sum_char_apply219 {N : ℕ} [NeZero N] (θ : AddChar (ZMod N) ℂ) :
    (∑ a : ZMod N, θ a) = if θ = 0 then (N : ℂ) else 0 := by
  classical
  by_cases hθ : θ = 0
  · subst hθ
    simp [ZMod.card N]
  · rw [if_neg hθ]
    obtain ⟨a0, ha0⟩ : ∃ a0 : ZMod N, θ a0 ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      apply hθ
      ext a
      simp [hcon a]
    have hreindex : (∑ a : ZMod N, θ (a + a0)) = ∑ a : ZMod N, θ a := by
      have h := Equiv.sum_comp (Equiv.addRight a0) (fun a : ZMod N => θ a)
      simpa using h
    have hS : θ a0 * (∑ a : ZMod N, θ a) = ∑ a : ZMod N, θ a := by
      calc θ a0 * (∑ a : ZMod N, θ a)
          = ∑ a : ZMod N, θ (a + a0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [AddChar.map_add_eq_mul]
            ring
        _ = ∑ a : ZMod N, θ a := hreindex
    have h0 : (θ a0 - 1) * (∑ a : ZMod N, θ a) = 0 := by
      rw [sub_mul, one_mul, hS, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exfalso
      exact ha0 (sub_eq_zero.mp h1)
    · exact h2

/-- Fourier coefficient of a character (as a function): delta. -/
theorem fourierCoeff_char219 {N : ℕ} [NeZero N] (θ0 θ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fun a => θ0 a) θ = if θ = θ0 then 1 else 0 := by
  classical
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hterm : ∀ a : ZMod N,
      θ0 a * (starRingEnd ℂ) (θ a) = (θ0 - θ) a := by
    intro a
    have h1 : (θ0 - θ) a = θ0 a * (starRingEnd ℂ) (θ a) := by
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply,
        AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply θ a)]
    rw [h1]
  unfold fourierCoeff
  rw [Finset.sum_congr rfl (fun a _ => hterm a), sum_char_apply219 (θ0 - θ),
    ZMod.card N]
  by_cases h : θ = θ0
  · simp [h, hNne]
  · have hsub : θ0 - θ ≠ 0 := by
      intro hh
      apply h
      exact (sub_eq_zero.mp hh).symm
    simp [h, hsub]

/-- Fourier coefficient of a constant multiple. -/
theorem fourierCoeff_const_mul219 {N : ℕ} [NeZero N] (c : ℂ) (f : ZMod N → ℂ)
    (θ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fun x => c * f x) θ = c * fourierCoeff f θ := by
  classical
  unfold fourierCoeff
  have hsum : (∑ x : ZMod N, (c * f x) * (starRingEnd ℂ) (θ x))
      = c * ∑ x : ZMod N, f x * (starRingEnd ℂ) (θ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  ring

/-- Fourier coefficient of a finite sum of functions. -/
theorem fourierCoeff_sum219 {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (F : ι → ZMod N → ℂ) (θ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fun x => ∑ i ∈ s, F i x) θ
      = ∑ i ∈ s, fourierCoeff (F i) θ := by
  classical
  unfold fourierCoeff
  have h1 : (∑ x : ZMod N, (∑ i ∈ s, F i x) * (starRingEnd ℂ) (θ x))
      = ∑ i ∈ s, ∑ x : ZMod N, F i x * (starRingEnd ℂ) (θ x) := by
    have hterm : ∀ x : ZMod N,
        (∑ i ∈ s, F i x) * (starRingEnd ℂ) (θ x)
          = ∑ i ∈ s, F i x * (starRingEnd ℂ) (θ x) := by
      intro x
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]

/-! ## §2. Fibre factorisation at `snoc` and its Fourier expansion -/

/-- Membership in a snoc fibre: `x ∈ E_{r+1}(snoc y a) ↔ x ∈ E_r(y) ∧ x+a ∈ 2S`. -/
theorem mem_extSet38_snoc219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {r : ℕ}
    (y : Fin r → ZMod N) (a x : ZMod N) :
    x ∈ Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)
      ↔ x ∈ Sub38ExtensionEnergy.extSet38 S r y
        ∧ x + a ∈ Sub38ExtensionEnergy.twoS38 S := by
  classical
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS,
    Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨hxS, hall⟩
    refine ⟨⟨hxS, fun i => ?_⟩, ?_⟩
    · have h := hall (Fin.castSucc i)
      rwa [Fin.snoc_castSucc] at h
    · have h := hall (Fin.last r)
      rw [Fin.snoc_last] at h
      rw [add_comm x a]
      exact h
  · rintro ⟨⟨hxS, hall⟩, ha⟩
    refine ⟨hxS, fun j => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      exact hall i
    · rw [Fin.snoc_last, add_comm]
      exact ha

/-- Indicator of a snoc fibre as a product: `1_{E_{r+1}(snoc y a)} =
1_{E_r(y)} · 1_{2S}(·+a)`. -/
theorem ind215_extSet38_snoc219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {r : ℕ}
    (y : Fin r → ZMod N) (a : ZMod N) :
    ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a))
      = fun x => ind215 (Sub38ExtensionEnergy.extSet38 S r y) x
          * ind215 (Sub38ExtensionEnergy.twoS38 S) (x + a) := by
  classical
  funext x
  unfold ind215
  by_cases hx : x ∈ Sub38ExtensionEnergy.extSet38 S r y <;>
    by_cases ha : x + a ∈ Sub38ExtensionEnergy.twoS38 S <;>
    simp [hx, ha, mem_extSet38_snoc219]

/-- Fourier expansion of a snoc fibre coefficient (convolution + shift). -/
theorem fourierCoeff_extSet38_snoc219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {r : ℕ} (y : Fin r → ZMod N) (a : ZMod N) (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a))) ψ
      = ∑ χ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) χ
            * ((ψ - χ) a
              * fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)) := by
  classical
  rw [ind215_extSet38_snoc219, fourierCoeff_mul219]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [fourierCoeff_shift219]

/-! ## §3. The all-fibres second moment `A_r(ψ)` and its outside bound -/

/-- All-fibres second moment at level `r`: `A_r(ψ) = Σ_{y∈univ^r}|Ê_y(ψ)|²`
(the sum in Sub217 `sum_norm_sq_fourier_ext_le217`). -/
noncomputable def A219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) : ℝ :=
  ∑ y : Fin r → ZMod N,
    ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2

theorem A219_nonneg219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) : 0 ≤ A219 S r ψ := by
  unfold A219
  exact Finset.sum_nonneg (fun y _ => sq_nonneg _)

/-- **Recursion**: `A_{r+1}(ψ) = N Σ_χ |T̂(ψ-χ)|² A_r(χ)` where `T=2S`.
Proof: snoc-reindex `y=(y',a)`, Fourier-expand in `a` (§2), Parseval
over `a` (character orthogonality kills cross terms `χ≠χ'`). -/
theorem A219_succ219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) :
    A219 S (r + 1) ψ
      = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
            * A219 S r χ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  -- Parseval over the last coordinate, for fixed `y'`.
  have hParseval : ∀ y' : Fin r → ZMod N,
      (∑ a : ZMod N,
          ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y' a))) ψ‖ ^ 2)
        = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ‖ ^ 2
              * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 := by
    intro y'
    set F : ZMod N → ℂ := fun a =>
      fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y' a))) ψ
      with hFdef
    set c : AddChar (ZMod N) ℂ → ℂ := fun χ =>
      fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ
        * fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ) with hcdef
    have hFexpand : F = fun a => ∑ χ : AddChar (ZMod N) ℂ, c χ * (ψ - χ) a := by
      funext a
      rw [hFdef]
      simp only []
      rw [fourierCoeff_extSet38_snoc219 y' a ψ]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hcdef]
      simp only []
      ring
    have hFhat : ∀ θ : AddChar (ZMod N) ℂ, fourierCoeff F θ = c (ψ - θ) := by
      intro θ
      rw [hFexpand, fourierCoeff_sum219]
      have step1 : (∑ χ : AddChar (ZMod N) ℂ,
            fourierCoeff (fun a => c χ * (ψ - χ) a) θ)
          = ∑ χ : AddChar (ZMod N) ℂ,
              c χ * (if θ = ψ - χ then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [fourierCoeff_const_mul219, fourierCoeff_char219]
      rw [step1]
      have step2 : ∀ χ : AddChar (ZMod N) ℂ,
          c χ * (if θ = ψ - χ then (1 : ℂ) else 0)
            = if χ = ψ - θ then c χ else 0 := by
        intro χ
        by_cases hχ : χ = ψ - θ
        · have hθ : θ = ψ - χ := by rw [hχ]; abel
          rw [if_pos hθ, if_pos hχ, mul_one]
        · have hθ : θ ≠ ψ - χ := by
            intro hh
            apply hχ
            rw [hh]; abel
          rw [if_neg hθ, if_neg hχ, mul_zero]
      rw [Finset.sum_congr rfl (fun χ _ => step2 χ)]
      simp
    have hsumθ : (∑ θ : AddChar (ZMod N) ℂ, ‖fourierCoeff F θ‖ ^ 2)
        = ∑ χ : AddChar (ZMod N) ℂ, ‖c χ‖ ^ 2 := by
      rw [Finset.sum_congr rfl (fun θ _ => by rw [hFhat θ])]
      exact Equiv.sum_comp (Equiv.subLeft ψ) (fun χ => ‖c χ‖ ^ 2)
    have hPar : (∑ χ : AddChar (ZMod N) ℂ, ‖c χ‖ ^ 2)
        = (N : ℝ)⁻¹ * ∑ a : ZMod N, ‖F a‖ ^ 2 := by
      have h := fourier_parseval F
      rw [ZMod.card N, hsumθ] at h
      exact h
    have hsuma : (∑ a : ZMod N, ‖F a‖ ^ 2)
        = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ, ‖c χ‖ ^ 2 := by
      calc (∑ a : ZMod N, ‖F a‖ ^ 2)
          = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ a : ZMod N, ‖F a‖ ^ 2) := by
            rw [mul_inv_cancel_left₀ hNne]
        _ = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ, ‖c χ‖ ^ 2 := by rw [← hPar]
    have hgoal_eq : (∑ a : ZMod N,
          ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y' a))) ψ‖ ^ 2)
        = ∑ a : ZMod N, ‖F a‖ ^ 2 := rfl
    rw [hgoal_eq, hsuma]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    show ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ
          * fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
        = ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ‖ ^ 2
          * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
    rw [norm_mul, mul_pow]
  -- Snoc reindex and summation over `y'`.
  have hreindex : A219 S (r + 1) ψ
      = ∑ y' : Fin r → ZMod N, ∑ a : ZMod N,
          ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y' a))) ψ‖ ^ 2 := by
    unfold A219
    have h := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) => ZMod N))
      (fun y : Fin (r + 1) → ZMod N =>
        ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) y)) ψ‖ ^ 2)
    rw [← h, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.snocEquiv_apply]
  calc A219 S (r + 1) ψ
      = ∑ y' : Fin r → ZMod N, ∑ a : ZMod N,
          ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y' a))) ψ‖ ^ 2 :=
        hreindex
    _ = ∑ y' : Fin r → ZMod N, (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ‖ ^ 2
            * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 :=
        Finset.sum_congr rfl (fun y' _ => hParseval y')
    _ = (N : ℝ) * ∑ y' : Fin r → ZMod N, ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ‖ ^ 2
            * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ, ∑ y' : Fin r → ZMod N,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ‖ ^ 2
            * ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 := by
        congr 1
        exact Finset.sum_comm
    _ = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
            * A219 S r χ := by
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        unfold A219
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        ring

/-- Total over characters: `Σ_χ A_r(χ) = |S|^{r+1}/N` (Parseval per fibre
+ Sub214 first moment over `univ^r`). -/
theorem sum_A219 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) (r : ℕ) :
    (∑ χ : AddChar (ZMod N) ℂ, A219 S r χ) = (S.card : ℝ) ^ (r + 1) / (N : ℝ) := by
  classical
  unfold A219
  rw [Finset.sum_comm]
  calc (∑ y : Fin r → ZMod N, ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) χ‖ ^ 2)
      = ∑ y : Fin r → ZMod N,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) / (N : ℝ) :=
        Finset.sum_congr rfl (fun y _ => sum_norm_sq_coeff_ind215 _)
    _ = (∑ y : Fin r → ZMod N,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) / (N : ℝ) := by
        rw [Finset.sum_div]
    _ = (S.card : ℝ) ^ (r + 1) / (N : ℝ) := by
        congr 1
        exact Sub214OffDiag.sum_card_extSet38_univ_cast214 hNodd S r

/-- Crude bound `A_r(ψ) ≤ |S|^{r+2}/N²` (Sub217 `sum_norm_sq_fourier_ext_le217`). -/
theorem A219_le_crude219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) :
    A219 S r ψ ≤ (S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2 := by
  unfold A219
  exact sum_norm_sq_fourier_ext_le217 S r ψ

/-- **Outside bound by induction**: if the η-large spectrum of `S`
(density normalization) is contained in `closure(D)`, then for
`2ψ ∉ closure(D)`, `A_r(ψ) ≤ (r+1)η²|S|^{r+2}/N²`. Gain `(r+1)η²`
over the crude bound: at each induction step either `2χ∉closure`
(IH gain) or `2(ψ-χ)∉closure` (`|T̂|²≤α²η²` gain against
`Σ_χA_r(χ)=|S|^{r+1}/N`). -/
theorem A219_le_of_not_mem_closure219 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {η : ℝ} (_hη : 0 ≤ η)
    (hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
    (r : ℕ) (ψ : AddChar (ZMod N) ℂ)
    (hψ : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    A219 S r ψ ≤ ((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hμ_of_not_mem : ∀ χ : AddChar (ZMod N) ℂ,
      χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) →
        ‖fourierCoeff (densityOfSubset S) χ‖ ≤ η := by
    intro χ hχ
    by_contra hc
    push Not at hc
    exact hχ (hspan χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hc.le⟩))
  have hSsq_of_not_mem : ∀ χ : AddChar (ZMod N) ℂ,
      χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) →
        ‖fourierCoeff (ind215 S) χ‖ ^ 2 ≤ η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
    intro χ hχ
    have hle : ‖fourierCoeff (ind215 S) χ‖ ≤ ((S.card : ℝ) / (N : ℝ)) * η := by
      rw [norm_fourierCoeff_ind215_eq]
      exact mul_le_mul_of_nonneg_left (hμ_of_not_mem χ hχ) hαnn
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hle 2) (le_of_eq ?_)
    rw [mul_pow, div_pow]
    ring
  induction r generalizing ψ with
  | zero =>
      have hA0 : A219 S 0 ψ = ‖fourierCoeff (ind215 S) ψ‖ ^ 2 := by
        unfold A219
        simp [Sub38ExtensionEnergy.extSet38_zero]
      have hψnot : ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
        intro hmem
        exact hψ (add_mem hmem hmem)
      rw [hA0]
      simpa using hSsq_of_not_mem ψ hψnot
  | succ r ih =>
      -- doubling sum
      have hTsum : (∑ χ : AddChar (ZMod N) ℂ,
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2)
          = (S.card : ℝ) / (N : ℝ) := by
        have h1 : (∑ χ : AddChar (ZMod N) ℂ,
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2)
            = ∑ θ : AddChar (ZMod N) ℂ,
                ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2 := by
          simpa using Equiv.sum_comp (Equiv.subLeft ψ)
            (fun θ : AddChar (ZMod N) ℂ =>
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2)
        have h2 : (∑ θ : AddChar (ZMod N) ℂ,
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2)
            = ∑ φ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) φ‖ ^ 2 := by
          rw [Finset.sum_congr rfl (fun θ _ => by rw [fourierCoeff_twoS38 hNodd S θ])]
          have hbij : Function.Bijective (fun θ : AddChar (ZMod N) ℂ => θ + θ) :=
            (addChar_add_self_injective215 hNodd).bijective_of_finite
          let e : AddChar (ZMod N) ℂ ≃ AddChar (ZMod N) ℂ := Equiv.ofBijective _ hbij
          have h3 := Equiv.sum_comp e (fun φ : AddChar (ZMod N) ℂ =>
            ‖fourierCoeff (ind215 S) φ‖ ^ 2)
          simpa [e] using h3
        rw [h1, h2, sum_norm_sq_coeff_ind215]
      set CLOS : AddSubgroup (AddChar (ZMod N) ℂ) :=
        AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) with hCLOSdef
      have hsplit : (∑ χ : AddChar (ZMod N) ℂ,
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
              * A219 S r χ)
          = (∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                * A219 S r χ)
            + (∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                * A219 S r χ) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      -- Region `2χ ∈ closure`: shifted coefficient small.
      have hbound_in : (∑ χ ∈ Finset.univ.filter
            (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
              * A219 S r χ)
          ≤ (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
            * ((S.card : ℝ) ^ (r + 1) / (N : ℝ)) := by
        have hterm : ∀ χ ∈ Finset.univ.filter
              (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
              * A219 S r χ
            ≤ (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2)) * A219 S r χ := by
          intro χ hχ
          have hχmem : χ + χ ∈ CLOS := (Finset.mem_filter.mp hχ).2
          have hξnot : (ψ - χ) + (ψ - χ) ∉ CLOS := by
            intro hξ
            apply hψ
            have heq : ψ + ψ = ((ψ - χ) + (ψ - χ)) + (χ + χ) := by abel
            rw [heq]
            exact add_mem hξ hχmem
          have hsq : ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
              ≤ η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
            rw [fourierCoeff_twoS38 hNodd S (ψ - χ)]
            exact hSsq_of_not_mem _ hξnot
          exact mul_le_mul_of_nonneg_right hsq (A219_nonneg219 S r χ)
        calc (∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                * A219 S r χ)
            ≤ ∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
                (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2)) * A219 S r χ :=
              Finset.sum_le_sum hterm
          _ = (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
              * ∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
                  A219 S r χ := by
              rw [Finset.mul_sum]
          _ ≤ (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
              * ∑ χ : AddChar (ZMod N) ℂ, A219 S r χ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun χ _ _ => A219_nonneg219 S r χ))
                (by positivity)
          _ = (η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
              * ((S.card : ℝ) ^ (r + 1) / (N : ℝ)) := by
              rw [sum_A219 hNodd S r]
      -- Region `2χ ∉ closure`: IH coefficient small.
      have hbound_out : (∑ χ ∈ Finset.univ.filter
            (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
            ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
              * A219 S r χ)
          ≤ (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
            * ((S.card : ℝ) / (N : ℝ)) := by
        have hBnn : (0 : ℝ) ≤ ((r : ℝ) + 1) * η ^ 2
            * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) := by positivity
        calc (∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                * A219 S r χ)
            ≤ ∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
                ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                  * (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2)) :=
              Finset.sum_le_sum (fun χ hχ =>
                mul_le_mul_of_nonneg_left
                  (ih χ (Finset.mem_filter.mp hχ).2) (sq_nonneg _))
          _ = (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
              * ∑ χ ∈ Finset.univ.filter (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
                  ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun χ _ => by ring
          _ ≤ (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
              * ∑ χ : AddChar (ZMod N) ℂ,
                  ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun χ _ _ => sq_nonneg _)) hBnn
          _ = (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
              * ((S.card : ℝ) / (N : ℝ)) := by rw [hTsum]
      -- Assemble.
      have hpow : (S.card : ℝ) ^ (r + 1 + 2)
          = (S.card : ℝ) ^ (r + 1) * (S.card : ℝ) * (S.card : ℝ) := by
        rw [show r + 1 + 2 = (r + 1) + 1 + 1 from rfl, pow_succ, pow_succ]
      have hpow2 : (S.card : ℝ) ^ (r + 2)
          = (S.card : ℝ) ^ (r + 1) * (S.card : ℝ) := by
        rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ]
      have heq : (N : ℝ) * ((η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
            * ((S.card : ℝ) ^ (r + 1) / (N : ℝ))
            + (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
              * ((S.card : ℝ) / (N : ℝ)))
          = ((r : ℝ) + 1 + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 1 + 2) / (N : ℝ) ^ 2) := by
        rw [hpow, hpow2]
        field_simp
        ring
      calc A219 S (r + 1) ψ
          = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
              ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                * A219 S r χ := A219_succ219 S r ψ
        _ = (N : ℝ) * ((∑ χ ∈ Finset.univ.filter
                (fun χ : AddChar (ZMod N) ℂ => χ + χ ∈ CLOS),
                ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                  * A219 S r χ)
              + (∑ χ ∈ Finset.univ.filter
                (fun χ : AddChar (ZMod N) ℂ => χ + χ ∉ CLOS),
                ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
                  * A219 S r χ)) := by rw [hsplit]
        _ ≤ (N : ℝ) * ((η ^ 2 * ((S.card : ℝ) ^ 2 / (N : ℝ) ^ 2))
              * ((S.card : ℝ) ^ (r + 1) / (N : ℝ))
              + (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
                * ((S.card : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hbound_in hbound_out) hNpos.le
        _ = ((r : ℝ) + 1 + 1) * η ^ 2
              * ((S.card : ℝ) ^ (r + 1 + 2) / (N : ℝ) ^ 2) := heq
        _ = (((r + 1 : ℕ) : ℝ) + 1) * η ^ 2
              * ((S.card : ℝ) ^ (r + 1 + 2) / (N : ℝ) ^ 2) := by push_cast; ring_nf

/-! ## §4. From `A_r` to `B_{r,ψ}` outside the Chang span -/

/-- `B_{r,ψ} ≤ A_r(ψ)/τ(r)` (good fibres have `|E_y|≥τ(r)`; Sub217 §1 pattern). -/
theorem specB219_le_A219_div219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K r ψ
      ≤ A219 S r ψ / Sub44Propagation.tau44 τ₁ K r := by
  classical
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
          / Sub44Propagation.tau44 τ₁ K r :=
    fun y hy => div_le_div_of_nonneg_left (sq_nonneg _) hτpos
      (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  unfold specB215 A219
  calc (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2
            / Sub44Propagation.tau44 τ₁ K r :=
        Finset.sum_le_sum hterm
    _ = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
          / Sub44Propagation.tau44 τ₁ K r := by rw [Finset.sum_div]
    _ ≤ (∑ y : Fin r → ZMod N,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ‖ ^ 2)
          / Sub44Propagation.tau44 τ₁ K r :=
        (div_le_div_iff_of_pos_right hτpos).mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => sq_nonneg _))

/-- **Intermediate outside bound**: `Σ_{∉M_D}B² ≤ ((r+1)η²|S|^{r+2}/N²/τ(r))·(#good_r/N)`
via `B_ψ≤A_r(ψ)/τ(r)` outside (§3), `Σ_outB²≤maxB·Σ_outB`, and Sub216
`Σ_outB ≤ #good_r/N`. -/
theorem sum_sq_out_le219 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (D : Finset (AddChar (ZMod N) ℂ)) {η : ℝ} (_hη : 0 ≤ η)
    (hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      ≤ ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
          / Sub44Propagation.tau44 τ₁ K r)
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) := by
  classical
  have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hAbnn : (0 : ℝ) ≤ ((r : ℝ) + 1) * η ^ 2
      * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) := by positivity
  have hBbound : ∀ ψ ∈ outSet216 D,
      specB215 S τ₁ K r ψ
        ≤ (((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
          / Sub44Propagation.tau44 τ₁ K r := by
    intro ψ hψ
    rw [outSet216_eq, Finset.mem_filter] at hψ
    have hψ2 : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
      intro hc
      exact hψ.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hc⟩)
    refine le_trans (specB219_le_A219_div219 hτ₁pos hKpos hr ψ) ?_
    exact (div_le_div_iff_of_pos_right hτpos).mpr
      (A219_le_of_not_mem_closure219 hNodd S D _hη hspan r ψ hψ2)
  calc (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
      = ∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ * specB215 S τ₁ K r ψ :=
        Finset.sum_congr rfl (fun ψ _ => pow_two _)
    _ ≤ ∑ ψ ∈ outSet216 D,
          ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
            / Sub44Propagation.tau44 τ₁ K r) * specB215 S τ₁ K r ψ :=
        Finset.sum_le_sum (fun ψ hψ =>
          mul_le_mul_of_nonneg_right (hBbound ψ hψ) (specB215_nonneg S τ₁ K r ψ))
    _ = ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
          / Sub44Propagation.tau44 τ₁ K r)
        * ∑ ψ ∈ outSet216 D, specB215 S τ₁ K r ψ := by
        rw [Finset.mul_sum]
    _ ≤ ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
          / Sub44Propagation.tau44 τ₁ K r)
        * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_out_specB216_le hSpos hτ₁pos hKpos r D)
          (div_nonneg hAbnn hτpos.le)

/-! ## §5. The tiny threshold `η219` and its Chang set `D219` -/

/-- Per-level threshold term: `η_r²` must be `≤ τ(r)³#good_r/(16(r+1)N²|S|^{r+1})`
for §4's bound to close to the SumSqB target. -/
noncomputable def term219 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (r : ℕ) : ℝ :=
  (Sub44Propagation.tau44 τ₁ K r) ^ 3
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
    / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1))

theorem term219_nonneg219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ) : 0 ≤ term219 S τ₁ K r := by
  unfold term219
  refine div_nonneg ?_ (by positivity)
  exact mul_nonneg (pow_nonneg (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le 3)
    (Nat.cast_nonneg _)

/-- `term219 ≤ 1/16` when `τ(r)≤|S|` and `|S|≤N` (so `η219≤1/2`). -/
theorem term219_le219 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ}
    (hτle : Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ)) :
    term219 S τ₁ K r ≤ 1 / 16 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hGle : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 τ₁ K) r
    exact_mod_cast h
  have hdenpos : (0 : ℝ) < 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2
      * (S.card : ℝ) ^ (r + 1) := by positivity
  have hnum : (Sub44Propagation.tau44 τ₁ K r) ^ 3
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ (r + 3) := by
    calc (Sub44Propagation.tau44 τ₁ K r) ^ 3
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ (S.card : ℝ) ^ 3 * (S.card : ℝ) ^ r :=
          mul_le_mul (pow_le_pow_left₀ hτnn hτle 3) hGle (Nat.cast_nonneg _)
            (pow_nonneg hspos.le 3)
      _ = (S.card : ℝ) ^ (r + 3) := by
          rw [← pow_add, show (3 + r) = (r + 3) by omega]
  have hpow3 : (S.card : ℝ) ^ (r + 3) = (S.card : ℝ) ^ (r + 1) * (S.card : ℝ) ^ 2 := by
    rw [show r + 3 = (r + 1) + 2 from rfl, pow_add]
  calc term219 S τ₁ K r
      ≤ (S.card : ℝ) ^ (r + 3)
          / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2 * (S.card : ℝ) ^ (r + 1)) :=
        (div_le_div_iff_of_pos_right hdenpos).mpr hnum
    _ = (S.card : ℝ) ^ 2 / (16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2) := by
        rw [hpow3]
        field_simp
    _ ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ)
          < 16 * ((r : ℝ) + 1) * (N : ℝ) ^ 2)]
        have h1 : (S.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ hspos.le hSleN 2
        have h2 : (N : ℝ) ^ 2 ≤ ((r : ℝ) + 1) * (N : ℝ) ^ 2 :=
          le_mul_of_one_le_left (pow_nonneg hNpos.le 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) r])
        nlinarith [h1, h2]

/-- **Existence of the tiny threshold and its Chang set**: one `η,D` for all
levels `1≤r<kf`, with `η² ≤ min_r term219(r)`, `η≤1/2`, `D` dissociated
(BernsteinChang at threshold `η`), large spectrum in `closure(D)`. -/
theorem exists_eta_D219 {kf N : ℕ} [NeZero N] (_hNodd : Odd N) (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (τ₁ K : ℝ) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hkf : 2 ≤ kf)
    (hτle : ∀ r : ℕ, Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ)) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ χ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (densityOfSubset S) χ‖ ≤ η)
      ∧ (∀ χ : AddChar (ZMod N) ℂ,
          η ≤ ‖fourierCoeff (densityOfSubset S) χ‖ →
            χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
      ∧ ∀ r : ℕ, 1 ≤ r → r < kf → η ^ 2 ≤ term219 S τ₁ K r := by
  classical
  set Tset : Finset ℕ := (Finset.range kf).filter (fun r => 1 ≤ r) with hTsetdef
  have h1mem : 1 ∈ Tset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_refl 1⟩
  have hTne : Tset.Nonempty := ⟨1, h1mem⟩
  set terms : Finset ℝ := Tset.image (term219 S τ₁ K) with htermsdef
  have htermsne : terms.Nonempty := hTne.image _
  set m : ℝ := terms.min' htermsne with hmdef
  have hmnn : 0 ≤ m := by
    have hmem : m ∈ terms := Finset.min'_mem _ _
    obtain ⟨r0, _, hr0eq⟩ := Finset.mem_image.mp hmem
    have hnn : (0 : ℝ) ≤ term219 S τ₁ K r0 := term219_nonneg219 hτ₁pos hKpos r0
    rwa [hr0eq] at hnn
  have hmle : ∀ r : ℕ, 1 ≤ r → r < kf → m ≤ term219 S τ₁ K r := by
    intro r hr1 hrk
    have hmem : term219 S τ₁ K r ∈ terms :=
      Finset.mem_image.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hr1⟩, rfl⟩
    exact Finset.min'_le _ _ hmem
  set η : ℝ := Real.sqrt m with hηdef
  have hηnn : 0 ≤ η := Real.sqrt_nonneg m
  have hηsq : η ^ 2 = m := Real.sq_sqrt hmnn
  have hηle : η ≤ 1 / 2 := by
    by_contra hc
    push Not at hc
    have hlt : (1 / 2 : ℝ) ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have hmle1 := hmle 1 (le_refl 1) (by omega)
    have hterm1 := term219_le219 hSpos hτ₁pos hKpos (hτle 1) hSleN (r := 1)
    nlinarith [hlt, hmle1, hterm1, hηsq]
  obtain ⟨D, _hDsub, hDdis, hspanD, _hcard⟩ :=
    exists_dissociated_span_largeSpectrum_card_le (Finset.card_pos.mp hSpos) hηnn
  refine ⟨η, D, hηnn, hηle, hDdis, ?_, ?_, ?_⟩
  · intro χ hχ
    by_contra hc
    push Not at hc
    exact hχ (hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hc.le⟩))
  · intro χ hχle
    exact hspanD χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχle⟩)
  · intro r hr1 hrk
    rw [hηsq]
    exact hmle r hr1 hrk

/-! ## §6. Main abstract theorem and produced assembly -/

/-- **SumSqB219 (abstract)**: for odd `N`, any nonempty `S`, `τ₁,K>0` with
`τ(r)≤|S|`, `|S|≤N`, levels `1≤r<kf`: there is a single tiny-η Chang set
`D219` with `Σ_{∉M_D}B² ≤ ατ(r)²#good_r²/(16N⁴)` at every level, hence
`TailGain217` for `D219`. No `InitFirstOrWeak196`/`τ₁` lower bound used. -/
theorem exists_D_sumSqB219 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (hSpos : 0 < S.card) (τ₁ K : ℝ)
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (hkf : 2 ≤ kf)
    (hτle : ∀ r : ℕ, Sub44Propagation.tau44 τ₁ K r ≤ (S.card : ℝ))
    (hSleN : (S.card : ℝ) ≤ (N : ℝ)) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 S) ψ‖ ≤ (((S.card : ℝ) / (N : ℝ))) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
            ≤ (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) S τ₁ K D := by
  classical
  obtain ⟨η, D, hηnn, hηle, hDdis, hμout, hmem_of_ge, hη2le⟩ :=
    exists_eta_D219 hNodd S hSpos τ₁ K hτ₁pos hKpos hkf hτle hSleN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hspos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg hspos.le hNpos.le
  have hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) := by
    intro χ hχ
    exact hmem_of_ge χ (Finset.mem_filter.mp hχ).2
  have hSumSq : ∀ r : ℕ, 1 ≤ r → r < kf →
      (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
        ≤ (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
          / (16 * (N : ℝ) ^ 4) := by
    intro r hr1 _hrk
    have hτpos : 0 < Sub44Propagation.tau44 τ₁ K r :=
      Sub44Propagation.tau44_pos hτ₁pos hKpos r
    have hτne : Sub44Propagation.tau44 τ₁ K r ≠ 0 := hτpos.ne'
    have hsne : (S.card : ℝ) ≠ 0 := hspos.ne'
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hr1ne : ((r : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      positivity
    have hpow2 : (S.card : ℝ) ^ (r + 2)
        = (S.card : ℝ) ^ (r + 1) * (S.card : ℝ) := by
      rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ]
    calc (∑ ψ ∈ outSet216 D, (specB215 S τ₁ K r ψ) ^ 2)
        ≤ ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
            / Sub44Propagation.tau44 τ₁ K r)
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) :=
          sum_sq_out_le219 hNodd hSpos hτ₁pos hKpos hr1 D hηnn hspan
      _ ≤ ((((r : ℝ) + 1) * term219 S τ₁ K r * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
            / Sub44Propagation.tau44 τ₁ K r)
          * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) := by
          have heq1 : ((((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
                / Sub44Propagation.tau44 τ₁ K r)
              * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ))
              = η ^ 2 * ((((r : ℝ) + 1) * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
                / Sub44Propagation.tau44 τ₁ K r)
                * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) := by
            ring
          have heq2 : ((((r : ℝ) + 1) * term219 S τ₁ K r
                * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
                / Sub44Propagation.tau44 τ₁ K r)
              * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ))
              = term219 S τ₁ K r * ((((r : ℝ) + 1)
                  * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2))
                  / Sub44Propagation.tau44 τ₁ K r)
                * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / (N : ℝ)) := by
            ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hη2le r hr1 _hrk)
              (div_nonneg (mul_nonneg (by positivity) (by positivity)) hτpos.le))
            (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      _ = (((S.card : ℝ) / (N : ℝ)) * (Sub44Propagation.tau44 τ₁ K r) ^ 2
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) ^ 2)
          / (16 * (N : ℝ) ^ 4) := by
          unfold term219
          rw [hpow2]
          field_simp
  refine ⟨η, D, hηnn, hηle, hDdis, ?_, ?_, hSumSq, ?_⟩
  · intro ψ hψ
    rw [norm_fourierCoeff_ind215_eq]
    exact mul_le_mul_of_nonneg_left (hμout ψ hψ) hαnn
  · intro ψ hψ
    rw [norm_fourierCoeff_ind215_eq]
    calc ((S.card : ℝ) / (N : ℝ)) * ‖fourierCoeff (densityOfSubset S) ψ‖
        ≤ ((S.card : ℝ) / (N : ℝ)) * η :=
          mul_le_mul_of_nonneg_left (hμout ψ hψ) hαnn
      _ ≤ ((S.card : ℝ) / (N : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hηle hαnn
      _ = ((S.card : ℝ) / (N : ℝ)) / 2 := by ring
  · intro r hr1 hrk
    exact tailCS_le_of_sumSqB217_level hτ₁pos hKpos r D (hSumSq r hr1 hrk)

/-- **Produced assembly**: at a produced tuple, a single tiny-η Chang set
`D219` (dissociated, `‖Ŝ‖≤α/2` outside its closure — in fact `≤α·η219`)
with `SumSqB217` level inequalities and `TailGain217`, levels `1≤r<kf`.
No `InitFirstOrWeak196` needed. ⚠ `SignedMain216(D219)` not claimed. -/
theorem tailGain217_at_produced219 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D := by
  classical
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hk2 : 2 ≤ kf := (hk88_of_threshold215 hprod.1).2
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτ₁pos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have h2K1 : (1 : ℝ) ≤ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith [hexp1]
  have hτle : ∀ r : ℕ, Sub44Propagation.tau44
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) r ≤ ((X''.image f).card : ℝ) := by
    intro r
    refine le_trans ?_ Sub57FinalAssembly.tau1Canon_le_card
    unfold Sub44Propagation.tau44
    exact div_le_self (Sub57FinalAssembly.tau1Canon_pos hSpos).le (one_le_pow₀ h2K1)
  have hSleN : ((X''.image f).card : ℝ) ≤ (N : ℝ) := by
    have hle : (X''.image f).card ≤ N := by
      have h := Finset.card_le_card (Finset.subset_univ (X''.image f))
      simpa [ZMod.card N] using h
    exact_mod_cast hle
  exact exists_D_sumSqB219 hNodd (X''.image f) hSpos _
    _ hτ₁pos hKpos hk2 hτle hSleN

end Erdos787Analytic.Sub219ModelSq

#print axioms Erdos787Analytic.Sub219ModelSq.fourierCoeff_mul219
#print axioms Erdos787Analytic.Sub219ModelSq.A219_succ219
#print axioms Erdos787Analytic.Sub219ModelSq.A219_le_of_not_mem_closure219
#print axioms Erdos787Analytic.Sub219ModelSq.exists_eta_D219
#print axioms Erdos787Analytic.Sub219ModelSq.exists_D_sumSqB219
#print axioms Erdos787Analytic.Sub219ModelSq.tailGain217_at_produced219
