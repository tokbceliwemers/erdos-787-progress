import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub217TailGain

/-!
# Sub221: per-fibre bound for good fibres — exact constants, sufficient
extra hypotheses, and a finite counterexample

Scratch only: `C:\Temp\opencode\sub221_perfibre.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub221_perfibre.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Imports `Erdos787Analytic.Sub218SignedMain` and
`Erdos787Analytic.Sub217TailGain` (built oleans present).

## Verdict

`TriplePerFibre218` (Sub218: `|M_D|·Triple_y ≥ (3/4)|S||E_y|²` for **every**
good `y`, **every** `r ≥ 1`) is **false** as stated, even with
`τ₁ = tau1Canon S`, a moderate `K`, `D` a Chang generator for `S`, and
`r = 2 < kf`-style level: §4 gives the explicit instance
`N = 15`, `S = {0,1,3,6,9,12}`, `D = {ψ₅}`, `K = 20` (indeed any
`K ≥ 2`, including the produced-formula `K = 8exp(363·kf)`), `r = 2`,
`y = (1,1)`, for which `E_y = {1}`, `Triple_y = 1`, `|M_D| ≤ 3`,
`|S| = 6`, so the required inequality would read `9/2 ≤ 3`, false.
Python verification (`C:\Temp\opencode\sub221_search.py`,
`sub221_search2.py`, exact integer counts, no FFT): for this `S` the
`1/2`-large spectrum is exactly `{0,5,10}` (indices), i.e. `span(D)`,
and `|μ̂_S(ψ)| ≤ 1/6 ≤ 1/2` for `ψ ∉ span(D)` — `D` is a Chang
generator in the Sub215 `exists_chang215` sense (dissociated singleton
generating the large-spectrum span, tail `≤ α/2` outside). The same
family `N = 3h`, `S = {multiples of 3} ∪ {1}` gives
`R_y = 3/(h+1) → 0` at the repeated tuple `(1,1)`
(`h = 7,9,11,15,21`: `R = 0.375, 0.30, 0.25, 0.1875, 0.136`).

The mechanism is repetition plus coset sparsity: for a constant tuple
`y = (a₀,…,a₀)`, `E_y = E_{(a₀)}` is independent of `r`, while
`τ(r) = τ₁/(2K)^(r-1) → 0`; hence at `r = 2` (already when
`2K ≥ τ₁`) the fibre `E_{(a₀)}` is good however small it is. If
`E_{(a₀)}` is concentrated in one `ann(M_D)`-coset `q` whose
`2S`-count `d_{2q} = |S ∩ q|` is below average, then
`R_y = |M_D|·d_{2q}/|S| < 3/4`. Goodness (`|E_y| ≥ τ(r)`) and the Chang
property (`|Ŝ(ψ)| ≤ α/2` outside `M_D`) do **not** control the coset
counts `|S ∩ q|` for `q` an `ann(M_D)`-coset: those are governed by
`ψ ∈ M_D`, where `|Ŝ(ψ)|` can be as large as `α` (here `|S ∩ (1+ann)|`
is `1` against average `2`).

What is proved (§§1–3), with exact constants:

* (§1) **Main-term identity.** For odd `N`, any `T`,
  `(|M_D|/N)·Triple(T) = α|T|² + Re(errPart_{M_D∖{0}}(T))`, i.e. the
  per-fibre ratio `R_T = |M_D|Triple/(|S||T|²)` has main term exactly
  `1` (from Sub218 `errPart215_mainSet215_eq_triple218` and Sub216
  `errPart_zero216`). So `R_T ≥ 3/4` iff
  `Re(errPart) ≥ -(1/4)α|T|²`.
* (§2) **Subgroup Parseval over `M_D`**: `Σ_{ψ∈M_D} |T̂(ψ)|² =
  (|M_D|/N²)·Q_D(T)` where `Q_D(T) = #{(a,b) ∈ T² : b - a ∈ ann(M_D)}`
  (the coset second moment `Σ_q e_q²`). Consequently the absolute
  Fourier bound gives `R_T ≥ 2 - |M_D|·Q_D(T)/|T|²`. **Sufficient
  extra hypothesis (Fourier form):**
  `|M_D|·Q_D(T) ≤ (5/4)|T|²` (near-uniformity of `T` over
  `ann(M_D)`-cosets; note `Q_D(T) ≥ |T|²/|M_D|` always, so `5/4` is
  the sharp window). Under it, per-fibre holds at that `T`
  (`perFibre_of_diffCount_le221`). In the counterexample
  `Q_D({1}) = 1` against `(5/4)/|M_D| ≤ 5/8`… precisely the
  hypothesis fails since `|M_D| ≥ 2` (§4).
* (§3) **Hit-coset form.** `Triple(T) = Σ_{a,b∈T} |2S ∩ (a+b+ann)|`
  (`tripleCount218_eq_sum_hit221`). **Sufficient extra hypothesis
  (coset form):** `|2S ∩ (a+b+ann)| ≥ (3/4)|S|/|M_D|` for every
  `a,b ∈ T` (stated multiplied out), under which per-fibre holds
  (`perFibre_of_hitCount_ge221`). In the counterexample the single
  hit coset has count `1 < (3/4)·6/3 = 3/2`.

So the summed `TripleTau218` (Sub218) cannot be proved fibre-by-fibre
from Chang + goodness + `τ₁ = tau1Canon` alone: any per-fibre proof
must add a hypothesis of the above coset-uniformity / hit-coset type
for the fibres `E_y` (equivalently a signed lower bound
`Re(errPart_{M_D∖{0}}(E_y)) ≥ -(1/4)α|E_y|²`; in the counterexample
`(|M|/N)·Triple - α|T|² = 1/5 - 2/5 = -1/5 < -(1/4)(2/5)`), or else
use the summed form where bad repeated fibres are a negligible
fraction of `good_r` at produced scale. Note the counterexample does
**not** satisfy the literal `ProducedTuple209` package (in particular
`kf ≥ 2^88`, the threshold/`N ≈ |2•Xp - 2•Xp|` embedding bounds):
it shows the per-fibre route needs the extra coset hypothesis
beyond Chang + goodness + canonical `τ₁` at the stated (∀`r`)
quantification; whether produced-scale `Freiman`/`hp1` inputs imply
that hypothesis for `1 ≤ r < kf` is exactly the remaining summed
input `TripleTau218` of Sub218, in coset form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub221PerFibre

set_option maxRecDepth 8192

/-! ## §0. Splitting a subgroup sum at `0` -/

theorem sum_mainSet215_eq_zero_add_filter221 {N : ℕ} [NeZero N] {β : Type*} [AddCommMonoid β]
    (D : Finset (AddChar (ZMod N) ℂ)) (f : AddChar (ZMod N) ℂ → β) :
    (∑ ψ ∈ mainSet215 D, f ψ)
      = f 0 + ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), f ψ := by
  classical
  have hunion : ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) ∪ {0}
      = mainSet215 D := by
    ext ψ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro (⟨hM, _⟩ | rfl)
      · exact hM
      · exact zero_mem_mainSet215 D
    · intro hM
      by_cases h0 : ψ = 0
      · subst h0
        exact Or.inr rfl
      · exact Or.inl ⟨hM, h0⟩
  have hdisj : Disjoint ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) {0} := by
    rw [Finset.disjoint_singleton_right]
    simp
  calc (∑ ψ ∈ mainSet215 D, f ψ)
      = ∑ ψ ∈ ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) ∪ {0}, f ψ := by
        rw [hunion]
    _ = (∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), f ψ) + f 0 := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
    _ = f 0 + ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0), f ψ := by
        rw [add_comm]

/-! ## §1. Exact main term: `(|M_D|/N)·Triple(T) = α|T|² + Re(err_{M∖0})` -/

theorem errPart_mainSet215_eq_zero_add_filter221 {N : ℕ} [NeZero N]
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    errPart215 S T (mainSet215 D)
      = errPart215 S T {0}
        + errPart215 S T ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)) := by
  classical
  unfold errPart215
  rw [sum_mainSet215_eq_zero_add_filter221 D
    (fun ψ => fourierCoeff (ind215 S) (ψ + ψ)
      * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2)]
  rw [Finset.sum_singleton, mul_add]

/-- **Exact main term.** `(|M_D|/N)·Triple(T) = α|T|² +
Re(errPart_{M_D∖{0}}(T))`. Hence the per-fibre ratio
`|M_D|·Triple(T)/(|S||T|²)` has main term exactly `1`: it is `≥ 3/4`
iff `Re(errPart) ≥ -(1/4)α|T|²`. -/
theorem mul_card_div_N_tripleCount218_eq221 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) :
    ((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D
      = ((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2
        + (errPart215 S T
            ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
  classical
  have h218 := errPart215_mainSet215_eq_triple218 hNodd S T D
  have hsplit := errPart_mainSet215_eq_zero_add_filter221 S T D
  rw [errPart_zero216] at hsplit
  rw [hsplit] at h218
  have hre := congrArg Complex.re h218
  simpa only [Complex.add_re, Complex.ofReal_re] using hre.symm

/-! ## §2. Subgroup Parseval over `M_D` and the Fourier sufficient condition -/

/-- Coset second moment `Q_D(T) = #{(a,b) ∈ T² : b - a ∈ ann(M_D)}`. -/
noncomputable def diffCount221 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) : ℕ :=
  ((T ×ˢ T).filter (fun p => p.2 - p.1 ∈ annihilator216 D)).card

/-- **Subgroup Parseval over `M_D`**: `Σ_{ψ∈M_D} |T̂(ψ)|² =
(|M_D|/N²)·Q_D(T)`. Proof: expand `|T̂|² = T̂·conj(T̂)` as double sums
and use Sub216 orthogonality `sum_mainSet216`. -/
theorem sum_norm_sq_fourier_mainSet221 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ ψ ∈ mainSet215 D, ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      = (((mainSet215 D).card : ℝ) / (N : ℝ) ^ 2) * (diffCount221 T D : ℝ) := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  -- Complex form first.
  have hcomplex : (∑ ψ ∈ mainSet215 D,
        fourierCoeff (ind215 T) ψ * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ))
      = (((mainSet215 D).card : ℂ) / (N : ℂ) ^ 2) * (diffCount221 T D : ℂ) := by
    have hexp : ∀ ψ : AddChar (ZMod N) ℂ,
        fourierCoeff (ind215 T) ψ * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)
          = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
            * ∑ a ∈ T, ∑ b ∈ T, ψ (b - a) := by
      intro ψ
      have hterm : ∀ a ∈ T, ∀ b ∈ T,
          (starRingEnd ℂ) (ψ a) * ψ b = ψ (b - a) := by
        intro a _ b _
        have hconj : (starRingEnd ℂ) (ψ a) = ψ (-a) := by
          simpa using (AddChar.map_neg_eq_conj ψ a).symm
        rw [hconj, ← AddChar.map_add_eq_mul]
        congr 1
        abel
      calc fourierCoeff (ind215 T) ψ * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)
          = (((N : ℂ))⁻¹ * ∑ a ∈ T, (starRingEnd ℂ) (ψ a))
              * (((N : ℂ))⁻¹ * ∑ b ∈ T, ψ b) := by
            rw [conj_fourierCoeff_ind215216, fourierCoeff_ind215_eq_sum216]
        _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
              * ((∑ a ∈ T, (starRingEnd ℂ) (ψ a)) * (∑ b ∈ T, ψ b)) := by ring
        _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
              * ∑ a ∈ T, ∑ b ∈ T, (starRingEnd ℂ) (ψ a) * ψ b := by
            rw [Finset.sum_mul_sum]
        _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
              * ∑ a ∈ T, ∑ b ∈ T, ψ (b - a) := by
            congr 1
            exact Finset.sum_congr rfl (fun a ha =>
              Finset.sum_congr rfl (fun b hb => hterm a ha b hb))
    have hswap : (∑ ψ ∈ mainSet215 D, ∑ a ∈ T, ∑ b ∈ T, ψ (b - a))
        = ∑ a ∈ T, ∑ b ∈ T, ∑ ψ ∈ mainSet215 D, ψ (b - a) := by
      calc (∑ ψ ∈ mainSet215 D, ∑ a ∈ T, ∑ b ∈ T, ψ (b - a))
          = ∑ a ∈ T, ∑ ψ ∈ mainSet215 D, ∑ b ∈ T, ψ (b - a) := Finset.sum_comm
        _ = ∑ a ∈ T, ∑ b ∈ T, ∑ ψ ∈ mainSet215 D, ψ (b - a) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
    have hcard : ((diffCount221 T D : ℕ) : ℂ)
        = ∑ a ∈ T, ∑ b ∈ T, (if b - a ∈ annihilator216 D then (1 : ℂ) else 0) := by
      unfold diffCount221
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_product]
    have hfactor : (∑ a ∈ T, ∑ b ∈ T,
          (if b - a ∈ annihilator216 D then ((mainSet215 D).card : ℂ) else 0))
        = ((mainSet215 D).card : ℂ) * (diffCount221 T D : ℂ) := by
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b - a ∈ annihilator216 D <;> simp [hb]
    calc (∑ ψ ∈ mainSet215 D,
          fourierCoeff (ind215 T) ψ * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ))
        = ∑ ψ ∈ mainSet215 D, ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
            * ∑ a ∈ T, ∑ b ∈ T, ψ (b - a) :=
          Finset.sum_congr rfl (fun ψ _ => hexp ψ)
      _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
            * ∑ ψ ∈ mainSet215 D, ∑ a ∈ T, ∑ b ∈ T, ψ (b - a) := by
          rw [Finset.mul_sum]
      _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
            * ∑ a ∈ T, ∑ b ∈ T, ∑ ψ ∈ mainSet215 D, ψ (b - a) := by rw [hswap]
      _ = ((N : ℂ))⁻¹ * ((N : ℂ))⁻¹
            * ∑ a ∈ T, ∑ b ∈ T,
                (if b - a ∈ annihilator216 D then ((mainSet215 D).card : ℂ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact sum_mainSet216 D (b - a)
      _ = (((mainSet215 D).card : ℂ) / (N : ℂ) ^ 2) * (diffCount221 T D : ℂ) := by
          rw [hfactor]
          field_simp
  apply Complex.ofReal_injective
  have hψ : ∀ ψ : AddChar (ZMod N) ℂ,
      ((‖fourierCoeff (ind215 T) ψ‖ ^ 2 : ℝ) : ℂ)
        = fourierCoeff (ind215 T) ψ
          * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ) := by
    intro ψ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have step1 : (((∑ ψ ∈ mainSet215 D, ‖fourierCoeff (ind215 T) ψ‖ ^ 2) : ℝ) : ℂ)
      = ∑ ψ ∈ mainSet215 D,
          fourierCoeff (ind215 T) ψ
            * (starRingEnd ℂ) (fourierCoeff (ind215 T) ψ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun ψ _ => hψ ψ)
  rw [step1, hcomplex]
  push_cast
  ring

/-- **Per-fibre bound from the coset second-moment hypothesis.**
If `|M_D|·Q_D(T) ≤ (5/4)|T|²` (near-uniform distribution of `T` over
`ann(M_D)`-cosets; `Q_D(T) ≥ |T|²/|M_D|` always by Cauchy–Schwarz
over cosets), then `(3/4)|S||T|² ≤ |M_D|·Triple(T)`. Proof: §1 main
term (ratio `1`) minus the absolute error over `M_D∖{0}`, bounded by
`N²α·Σ_{ψ∈M_D∖{0}}|T̂(ψ)|²` (Sub215 `norm_errPart215_le`,
`|Ŝ| ≤ α` from Sub217), and §2 subgroup Parseval. The resulting
lower bound is exactly `R_T ≥ 2 - |M_D|Q_D(T)/|T|²`. -/
theorem perFibre_of_diffCount_le221 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ))
    (hQ : ((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ)
      ≤ (5 / 4) * (T.card : ℝ) ^ 2) :
    (3 / 4) * (S.card : ℝ) * (T.card : ℝ) ^ 2
      ≤ ((mainSet215 D).card : ℝ) * tripleCount218 S T D := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmain := mul_card_div_N_tripleCount218_eq221 hNodd S T D
  have hbound : ‖errPart215 S T
        ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))‖
      ≤ (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ))
          * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
              ‖fourierCoeff (ind215 T) ψ‖ ^ 2) := by
    refine le_trans (norm_errPart215_le S T _) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
        ≤ ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            (((S.card : ℝ) / (N : ℝ)) * ‖fourierCoeff (ind215 T) ψ‖ ^ 2) :=
          Finset.sum_le_sum (fun ψ _ =>
            mul_le_mul_of_nonneg_right
              (Sub217TailGain.norm_fourierCoeff_ind215_le217 S (ψ + ψ)) (sq_nonneg _))
      _ = ((S.card : ℝ) / (N : ℝ))
            * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
                ‖fourierCoeff (ind215 T) ψ‖ ^ 2 := by
          rw [Finset.mul_sum]
  have hre_ge : -((N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ))
        * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            ‖fourierCoeff (ind215 T) ψ‖ ^ 2))
      ≤ (errPart215 S T
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re := by
    have habs := Complex.abs_re_le_norm (errPart215 S T
      ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)))
    have h2 := neg_abs_le (errPart215 S T
      ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re
    linarith [habs, h2, hbound]
  have hsumM := sum_norm_sq_fourier_mainSet221 T D
  have hsplit := sum_mainSet215_eq_zero_add_filter221 D
    (fun ψ => ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
  have hT0 : ‖fourierCoeff (ind215 T) 0‖ ^ 2 = (((T.card : ℝ) / (N : ℝ))) ^ 2 := by
    rw [fourierCoeff_ind215_zero, norm_div]
    simp
  have hfilter_eq : (∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      = (((mainSet215 D).card : ℝ) / (N : ℝ) ^ 2) * (diffCount221 T D : ℝ)
        - (((T.card : ℝ) / (N : ℝ))) ^ 2 := by
    linarith [hsumM, hsplit, hT0]
  have heqbound : (N : ℝ) ^ 2 * (((S.card : ℝ) / (N : ℝ))
        * ∑ ψ ∈ (mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
            ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      = ((S.card : ℝ) / (N : ℝ)) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ))
        - ((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2 := by
    rw [hfilter_eq]
    field_simp
  have hge : (2 * (((S.card : ℝ) / (N : ℝ))) * (T.card : ℝ) ^ 2
        - ((S.card : ℝ) / (N : ℝ)) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ)))
      ≤ ((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D := by
    linarith [hmain, hre_ge, heqbound]
  have hmul := mul_le_mul_of_nonneg_left hge hNpos.le
  have heqL : (N : ℝ) * (2 * (((S.card : ℝ) / (N : ℝ))) * (T.card : ℝ) ^ 2
        - ((S.card : ℝ) / (N : ℝ)) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ)))
      = 2 * (S.card : ℝ) * (T.card : ℝ) ^ 2
        - (S.card : ℝ) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ)) := by
    field_simp
  have heqR : (N : ℝ) * (((mainSet215 D).card : ℝ) / (N : ℝ) * tripleCount218 S T D)
      = ((mainSet215 D).card : ℝ) * tripleCount218 S T D := by
    field_simp
  rw [heqL, heqR] at hmul
  have hQn : (S.card : ℝ) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ))
      ≤ (5 / 4) * (S.card : ℝ) * (T.card : ℝ) ^ 2 := by
    calc (S.card : ℝ) * (((mainSet215 D).card : ℝ) * (diffCount221 T D : ℝ))
        ≤ (S.card : ℝ) * ((5 / 4) * (T.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)
      _ = (5 / 4) * (S.card : ℝ) * (T.card : ℝ) ^ 2 := by ring
  linarith [hmul, hQn]

/-! ## §3. Hit-coset form of the triple count and its sufficient condition -/

/-- Hit-coset count `|2S ∩ (a+b+ann(M_D))|`, as
`#{t ∈ 2S : a+b-t ∈ ann(M_D)}`. -/
noncomputable def hitCount221 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) (a b : ZMod N) : ℕ :=
  ((Sub38ExtensionEnergy.twoS38 S).filter
    (fun t => a + b - t ∈ annihilator216 D)).card

/-- **`Triple(T) = Σ_{a,b∈T} |2S ∩ (a+b+ann)|`** (reordering the
defining triple sum). -/
theorem tripleCount218_eq_sum_hit221 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ)) :
    tripleCount218 S T D
      = ∑ a ∈ T, ∑ b ∈ T, (hitCount221 S D a b : ℝ) := by
  classical
  have hinner : ∀ a ∈ T, ∀ b ∈ T, (hitCount221 S D a b : ℝ)
      = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
    intro a _ b _
    unfold hitCount221
    rw [Finset.card_filter]
    push_cast
    rfl
  have hswap : (∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
        (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0))
      = ∑ a ∈ T, ∑ b ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
    calc (∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ a ∈ T, ∑ b ∈ T,
          (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0))
        = ∑ a ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ b ∈ T,
            (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ a ∈ T, ∑ b ∈ T, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
            (if a + b - t ∈ annihilator216 D then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  unfold tripleCount218
  rw [hswap]
  exact Finset.sum_congr rfl (fun a ha =>
    Finset.sum_congr rfl (fun b hb => (hinner a ha b hb).symm))

/-- **Per-fibre bound from the hit-coset hypothesis.** If every hit
coset satisfies `|2S ∩ (a+b+ann)| ≥ (3/4)|S|/|M_D|` for `a,b ∈ T`
(stated multiplied out as `(3/4)|S| ≤ |M_D|·hitCount`), then
`(3/4)|S||T|² ≤ |M_D|·Triple(T)`. This is the coset form of the
extra hypothesis that Chang + goodness do not supply (§4). -/
theorem perFibre_of_hitCount_ge221 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (D : Finset (AddChar (ZMod N) ℂ))
    (hhit : ∀ a ∈ T, ∀ b ∈ T,
      (3 / 4) * (S.card : ℝ) ≤ ((mainSet215 D).card : ℝ) * (hitCount221 S D a b : ℝ)) :
    (3 / 4) * (S.card : ℝ) * (T.card : ℝ) ^ 2
      ≤ ((mainSet215 D).card : ℝ) * tripleCount218 S T D := by
  classical
  rw [tripleCount218_eq_sum_hit221]
  calc (3 / 4) * (S.card : ℝ) * (T.card : ℝ) ^ 2
      = ∑ a ∈ T, ∑ b ∈ T, ((3 / 4) * (S.card : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ a ∈ T, ∑ b ∈ T,
          (((mainSet215 D).card : ℝ) * (hitCount221 S D a b : ℝ)) :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hhit a ha b hb))
    _ = ((mainSet215 D).card : ℝ)
          * ∑ a ∈ T, ∑ b ∈ T, (hitCount221 S D a b : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]

/-! ## §4. Finite counterexample: `N = 15`, `S = {0,1,3,6,9,12}`, `D = {ψ₅}`

`ζ = e^{2πi/15}`, `γ = zmodChar`, `ψ₅ = 5•γ`. Then `15•γ = 0`,
`3•ψ₅ = 0`, `closure(D) = {0, ψ₅, 2•ψ₅}` (by `closure_induction`),
`ψ₅ ∈ M_D`, and doubling injectivity (Sub215, odd `15`) gives
`M_D ⊆ {0, ψ₅, 2•ψ₅}`, so `|M_D| ≤ 3`. Also `ann(M_D)` excludes
`2,5,8,11,14` (witness `ψ₅`, `ψ₅(x) = ζ^{5·val x} ≠ 1` since
`15 ∤ 5·val x`). `2S = {0,2,3,6,9,12}` and `E_{(1,1)} = {1}` by
finite case analysis (`decide` on concrete `ZMod 15` computation);
`τ₁ = tau1Canon S = 13/6` (`midRepSum44 S = 26` by `decide`), so at
`K = 20`, `τ(2) = 13/240 ≤ 1 = |E_y|`: `(1,1)` is good at `r = 2`.
`Triple_y = 1` (only `t = 2` hits `ann`). Hence
`(3/4)|S||E_y|² = 9/2 > 3 ≥ |M_D|·Triple_y`: `TriplePerFibre218`
fails. Python (`sub221_search.py`): the `1/2`-large spectrum of this
`S` is exactly `{0,5,10} = span(D)` and `|μ̂_S| ≤ 1/6` outside it, so
`D` is a Chang generator for `S` in the Sub215 sense. -/

noncomputable def zeta15 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (15 : ℂ))

theorem zeta15_prim : IsPrimitiveRoot zeta15 15 :=
  Complex.isPrimitiveRoot_exp 15 (by norm_num)

noncomputable def gamma15 : AddChar (ZMod 15) ℂ :=
  AddChar.zmodChar 15 zeta15_prim.pow_eq_one

theorem gamma15_apply (x : ZMod 15) : gamma15 x = zeta15 ^ x.val :=
  AddChar.zmodChar_apply _ x

noncomputable def psi5 : AddChar (ZMod 15) ℂ := 5 • gamma15

theorem gamma15_nsmul15 : (15 : ℕ) • gamma15 = 0 := by
  ext x
  rw [AddChar.nsmul_apply, gamma15_apply]
  simp only [AddChar.zero_apply]
  calc (zeta15 ^ x.val) ^ 15 = (zeta15 ^ 15) ^ x.val := by
        rw [← pow_mul, mul_comm x.val 15, pow_mul]
    _ = 1 := by rw [zeta15_prim.pow_eq_one, one_pow]

theorem psi5_three : (3 : ℕ) • psi5 = 0 := by
  unfold psi5
  rw [← mul_nsmul]
  norm_num
  exact gamma15_nsmul15

theorem psi5_apply (x : ZMod 15) : psi5 x = zeta15 ^ (5 * x.val) := by
  unfold psi5
  rw [AddChar.nsmul_apply, gamma15_apply, ← pow_mul, mul_comm]

theorem psi5_apply_ne_one {x : ZMod 15} (hx : ¬ (15 ∣ 5 * x.val)) : psi5 x ≠ 1 := by
  rw [psi5_apply]
  intro h
  exact hx ((zeta15_prim.pow_eq_one_iff_dvd (5 * x.val)).mp h)

-- helper identities
theorem psi5_add_self : psi5 + psi5 = (2 : ℕ) • psi5 := (two_nsmul psi5).symm

theorem psi5_add_two : psi5 + (2 : ℕ) • psi5 = 0 := by
  calc psi5 + (2 : ℕ) • psi5 = (1 : ℕ) • psi5 + (2 : ℕ) • psi5 := by
        rw [one_nsmul]
    _ = ((1 + 2 : ℕ)) • psi5 := (add_nsmul _ _ _).symm
    _ = (3 : ℕ) • psi5 := rfl
    _ = 0 := psi5_three

theorem two_add_psi5 : (2 : ℕ) • psi5 + psi5 = 0 := by
  rw [add_comm]
  exact psi5_add_two

theorem two_add_two_psi5 : (2 : ℕ) • psi5 + (2 : ℕ) • psi5 = psi5 := by
  calc (2 : ℕ) • psi5 + (2 : ℕ) • psi5 = ((2 + 2 : ℕ)) • psi5 := (add_nsmul _ _ _).symm
    _ = ((3 + 1 : ℕ)) • psi5 := rfl
    _ = (3 : ℕ) • psi5 + (1 : ℕ) • psi5 := add_nsmul _ _ _
    _ = psi5 := by rw [psi5_three, one_nsmul, zero_add]

theorem neg_psi5 : -psi5 = (2 : ℕ) • psi5 := by
  have h := eq_neg_of_add_eq_zero_right psi5_add_two
  -- h : 2 • psi5 = -psi5
  exact h.symm

theorem neg_two_psi5 : -((2 : ℕ) • psi5) = psi5 := by
  have h := eq_neg_of_add_eq_zero_right two_add_psi5
  exact h.symm

noncomputable def D15 : Finset (AddChar (ZMod 15) ℂ) := {psi5}

theorem psi5_closure_subset : ∀ x ∈ AddSubgroup.closure (↑D15 : Set (AddChar (ZMod 15) ℂ)),
    x = 0 ∨ x = psi5 ∨ x = (2 : ℕ) • psi5 := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
      have hx2 : x = psi5 := by simpa [D15] using hx
      subst hx2
      exact Or.inr (Or.inl rfl)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · left; simp
      · right; left; simp
      · right; right; simp
      · right; left; simp
      · right; right; exact psi5_add_self
      · left; exact psi5_add_two
      · right; right; simp
      · left; exact two_add_psi5
      · right; left; exact two_add_two_psi5
  | neg x _ hx =>
      rcases hx with rfl | rfl | rfl
      · left; simp
      · right; right; exact neg_psi5
      · right; left; exact neg_two_psi5

theorem psi5_mem_mainSet : psi5 ∈ mainSet215 D15 := by
  have hmem : psi5 ∈ AddSubgroup.closure (↑D15 : Set (AddChar (ZMod 15) ℂ)) :=
    AddSubgroup.subset_closure (by simp [D15])
  simp only [mainSet215, Finset.mem_filter, Finset.mem_univ, true_and]
  exact add_mem hmem hmem

theorem mainSet_subset : mainSet215 D15 ⊆ {0, psi5, (2 : ℕ) • psi5} := by
  intro ψ hψ
  have h2mem : ψ + ψ ∈ AddSubgroup.closure (↑D15 : Set (AddChar (ZMod 15) ℂ)) :=
    (Finset.mem_filter.mp hψ).2
  have hinj := addChar_add_self_injective215 (show Odd 15 by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases psi5_closure_subset (ψ + ψ) h2mem with h | h | h
  · left
    exact hinj (by simpa using h)
  · right; right
    exact hinj (h.trans two_add_two_psi5.symm)
  · right; left
    exact hinj (h.trans psi5_add_self.symm)

theorem card_mainSet_le_three : (mainSet215 D15).card ≤ 3 := by
  refine le_trans (Finset.card_le_card mainSet_subset) ?_
  have h1 := Finset.card_insert_le (0 : AddChar (ZMod 15) ℂ) ({psi5, (2 : ℕ) • psi5} : Finset (AddChar (ZMod 15) ℂ))
  have h2 := Finset.card_insert_le psi5 ({(2 : ℕ) • psi5} : Finset (AddChar (ZMod 15) ℂ))
  simp at h2
  omega

theorem psi5_ne_zero : psi5 ≠ 0 := by
  intro h
  have h1 : psi5 1 = 1 := by rw [h]; simp
  rw [psi5_apply] at h1
  have hdvd : (15 : ℕ) ∣ 5 * (1 : ZMod 15).val :=
    (zeta15_prim.pow_eq_one_iff_dvd _).mp h1
  have hv : (1 : ZMod 15).val = 1 := rfl
  rw [hv] at hdvd
  norm_num at hdvd

theorem two_le_card_mainSet : 2 ≤ (mainSet215 D15).card := by
  have hsub : ({0, psi5} : Finset (AddChar (ZMod 15) ℂ)) ⊆ mainSet215 D15 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_mainSet215 D15
    · exact psi5_mem_mainSet
  have hnot : (0 : AddChar (ZMod 15) ℂ) ∉ ({psi5} : Finset (AddChar (ZMod 15) ℂ)) := by
    simp only [Finset.mem_singleton]
    exact fun h => psi5_ne_zero h.symm
  have hcard : ({0, psi5} : Finset (AddChar (ZMod 15) ℂ)).card = 2 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
  calc (2 : ℕ) = ({0, psi5} : Finset (AddChar (ZMod 15) ℂ)).card := hcard.symm
    _ ≤ (mainSet215 D15).card := Finset.card_le_card hsub

def S15 : Finset (ZMod 15) := {0, 1, 3, 6, 9, 12}

theorem S15_card : S15.card = 6 := by decide

theorem twoS15_eq : Sub38ExtensionEnergy.twoS38 S15 = {0, 2, 3, 6, 9, 12} := by decide

theorem S15_mem_cases {a : ZMod 15} (ha : a ∈ S15) :
    a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 6 ∨ a = 9 ∨ a = 12 := by
  simpa [S15] using ha

def y15 : Fin 2 → ZMod 15 := fun _ => 1

theorem extSet15_eq : Sub38ExtensionEnergy.extSet38 S15 2 y15 = {1} := by
  ext a
  simp only [Finset.mem_singleton]
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨haS, hall⟩
    have hmem : (1 : ZMod 15) + a ∈ Sub38ExtensionEnergy.twoS38 S15 := hall 0
    rcases S15_mem_cases haS with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      rw [twoS15_eq] at hmem
      exact (by decide : ¬ ((1 + 0 : ZMod 15) ∈ ({0, 2, 3, 6, 9, 12} : Finset (ZMod 15)))) hmem
    · rfl
    · exfalso
      rw [twoS15_eq] at hmem
      exact (by decide : ¬ ((1 + 3 : ZMod 15) ∈ ({0, 2, 3, 6, 9, 12} : Finset (ZMod 15)))) hmem
    · exfalso
      rw [twoS15_eq] at hmem
      exact (by decide : ¬ ((1 + 6 : ZMod 15) ∈ ({0, 2, 3, 6, 9, 12} : Finset (ZMod 15)))) hmem
    · exfalso
      rw [twoS15_eq] at hmem
      exact (by decide : ¬ ((1 + 9 : ZMod 15) ∈ ({0, 2, 3, 6, 9, 12} : Finset (ZMod 15)))) hmem
    · exfalso
      rw [twoS15_eq] at hmem
      exact (by decide : ¬ ((1 + 12 : ZMod 15) ∈ ({0, 2, 3, 6, 9, 12} : Finset (ZMod 15)))) hmem
  · intro ha
    subst ha
    refine ⟨by decide, fun j => ?_⟩
    show y15 j + (1 : ZMod 15) ∈ Sub38ExtensionEnergy.twoS38 S15
    have hyj : y15 j = 1 := rfl
    rw [hyj, twoS15_eq]
    decide

theorem midRepSum15_nat :
    (∑ z ∈ S15, Sub44Propagation.rep44 S15 (z + z)) = 26 := by decide

theorem tau1Canon15 : Sub57FinalAssembly.tau1Canon S15 = 13 / 6 := by
  have hmid : Sub44Propagation.midRepSum44 S15 = 26 := by
    have hnatcast : (((∑ z ∈ S15, Sub44Propagation.rep44 S15 (z + z)) : ℕ) : ℝ) = 26 := by
      rw [midRepSum15_nat]
      norm_num
    unfold Sub44Propagation.midRepSum44
    rw [← Nat.cast_sum]
    exact hnatcast
  unfold Sub57FinalAssembly.tau1Canon
  rw [hmid, S15_card]
  norm_num

theorem y15_goodTuples : y15 ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S15) 2 := by
  apply Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
  · intro i
    show (1 : ZMod 15) ∈ S15
    decide
  · intro i j _
    exact ⟨1, by decide, rfl⟩

theorem y15_good : y15 ∈ goodPrefixes S15
    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S15) 20) 2 := by
  rw [mem_goodPrefixes_succ]
  refine ⟨y15_goodTuples, ?_⟩
  rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38, extSet15_eq, tau1Canon15]
  simp only [Finset.card_singleton, Nat.cast_one]
  unfold Sub44Propagation.tau44
  norm_num

theorem not_mem_annihilator_of_psi5_ne {x : ZMod 15} (hx : psi5 x ≠ 1) :
    x ∉ annihilator216 D15 := by
  intro hall
  apply hx
  have hall2 := (Finset.mem_filter.mp hall).2
  exact hall2 psi5 psi5_mem_mainSet

theorem triple15 : tripleCount218 S15 (Sub38ExtensionEnergy.extSet38 S15 2 y15) D15 = 1 := by
  have ht0 : (1 + 1 - (0 : ZMod 15)) ∉ annihilator216 D15 := by
    have e : (1 + 1 - (0 : ZMod 15)) = 2 := by decide
    rw [e]
    apply not_mem_annihilator_of_psi5_ne
    apply psi5_apply_ne_one
    decide
  have ht2 : (1 + 1 - (2 : ZMod 15)) ∈ annihilator216 D15 := by
    have e : (1 + 1 - (2 : ZMod 15)) = 0 := by decide
    rw [e]
    exact zero_mem_annihilator218 D15
  have ht3 : (1 + 1 - (3 : ZMod 15)) ∉ annihilator216 D15 := by
    have e : (1 + 1 - (3 : ZMod 15)) = 14 := by decide
    rw [e]
    apply not_mem_annihilator_of_psi5_ne
    apply psi5_apply_ne_one
    decide
  have ht6 : (1 + 1 - (6 : ZMod 15)) ∉ annihilator216 D15 := by
    have e : (1 + 1 - (6 : ZMod 15)) = 11 := by decide
    rw [e]
    apply not_mem_annihilator_of_psi5_ne
    apply psi5_apply_ne_one
    decide
  have ht9 : (1 + 1 - (9 : ZMod 15)) ∉ annihilator216 D15 := by
    have e : (1 + 1 - (9 : ZMod 15)) = 8 := by decide
    rw [e]
    apply not_mem_annihilator_of_psi5_ne
    apply psi5_apply_ne_one
    decide
  have ht12 : (1 + 1 - (12 : ZMod 15)) ∉ annihilator216 D15 := by
    have e : (1 + 1 - (12 : ZMod 15)) = 5 := by decide
    rw [e]
    apply not_mem_annihilator_of_psi5_ne
    apply psi5_apply_ne_one
    decide
  rw [extSet15_eq]
  unfold tripleCount218
  rw [twoS15_eq]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [ite_eq_right ht0, ite_eq_left ht2, ite_eq_right ht3, ite_eq_right ht6, ite_eq_right ht9, ite_eq_right ht12]
  norm_num

theorem triple15_singleton : tripleCount218 S15 ({1} : Finset (ZMod 15)) D15 = 1 := by
  rw [← extSet15_eq]
  exact triple15

theorem not_triplePerFibre : ¬ TriplePerFibre218 S15 (Sub57FinalAssembly.tau1Canon S15) 20 D15 := by
  intro hper
  have hineq := hper 2 (by norm_num) y15 y15_good
  rw [extSet15_eq, triple15_singleton, S15_card] at hineq
  simp only [Finset.card_singleton] at hineq
  norm_num at hineq
  have hMleR : ((mainSet215 D15).card : ℝ) ≤ 3 := by
    exact_mod_cast card_mainSet_le_three
  linarith


/-- Goodness of `(1,1)` at `r = 2` for **every** `K ≥ 2` (in
particular the produced-formula value): `τ(2) = τ₁/(2K) = (13/6)/(2K)
≤ 1 = |E_y|`. -/
theorem y15_good_of_Kge221 {K : ℝ} (hK : (2 : ℝ) ≤ K) :
    y15 ∈ goodPrefixes S15
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S15) K) 2 := by
  rw [mem_goodPrefixes_succ]
  refine ⟨y15_goodTuples, ?_⟩
  rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38, extSet15_eq, tau1Canon15]
  simp only [Finset.card_singleton, Nat.cast_one]
  unfold Sub44Propagation.tau44
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [div_le_one (by linarith : (0 : ℝ) < 2 * K)]
  linarith

/-- **Counterexample for every `K ≥ 2`**: `TriplePerFibre218` fails
at `τ₁ = tau1Canon S15`, any such `K` (including produced-formula
`K`), level `r = 2`, `y = (1,1)`. -/
theorem not_triplePerFibre_of_Kge221 {K : ℝ} (hK : (2 : ℝ) ≤ K) :
    ¬ TriplePerFibre218 S15 (Sub57FinalAssembly.tau1Canon S15) K D15 := by
  intro hper
  have hineq := hper 2 (by norm_num) y15 (y15_good_of_Kge221 hK)
  rw [extSet15_eq, triple15_singleton, S15_card] at hineq
  simp only [Finset.card_singleton] at hineq
  norm_num at hineq
  have hMleR : ((mainSet215 D15).card : ℝ) ≤ 3 := by
    exact_mod_cast card_mainSet_le_three
  linarith

/-- In the counterexample, `Q_D({1}) = 1`: the only pair is `(1,1)`,
and `1 - 1 = 0 ∈ ann(M_D)`. -/
theorem diffCount15_singleton221 : diffCount221 ({1} : Finset (ZMod 15)) D15 = 1 := by
  unfold diffCount221
  rw [Finset.filter_true_of_mem]
  · simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_singleton] at hp
    rw [hp.2, hp.1]
    simpa using zero_mem_annihilator218 D15

/-- In the counterexample, the hit-coset count at the unique pair is
`hitCount(1,1) = 1` (from `Triple({1}) = 1` and §3). -/
theorem hitCount15_singleton221 : hitCount221 S15 D15 1 1 = 1 := by
  have h := tripleCount218_eq_sum_hit221 S15 ({1} : Finset (ZMod 15)) D15
  rw [triple15_singleton] at h
  simp only [Finset.sum_singleton] at h
  exact_mod_cast h.symm

/-- The Fourier extra hypothesis of §2 **fails** on the counterexample
fibre: `|M_D|·Q_D({1}) = |M_D| ≥ 2 > 5/4`. -/
theorem not_diffCount_hyp15 :
    ¬ (((mainSet215 D15).card : ℝ) * (diffCount221 ({1} : Finset (ZMod 15)) D15 : ℝ)
      ≤ (5 / 4) * ((({1} : Finset (ZMod 15)).card : ℝ)) ^ 2) := by
  intro hle
  rw [diffCount15_singleton221] at hle
  simp only [Finset.card_singleton, Nat.cast_one] at hle
  norm_num at hle
  have hge : (2 : ℝ) ≤ ((mainSet215 D15).card : ℝ) := by
    exact_mod_cast two_le_card_mainSet
  linarith

/-- The hit-coset extra hypothesis of §3 **fails** on the counterexample
fibre: `(3/4)|S| = 9/2 > 3 ≥ |M_D|·hitCount(1,1)`. -/
theorem not_hitCount_hyp15 :
    ¬ ((3 / 4) * (S15.card : ℝ)
      ≤ ((mainSet215 D15).card : ℝ) * (hitCount221 S15 D15 1 1 : ℝ)) := by
  intro hle
  rw [hitCount15_singleton221, S15_card] at hle
  norm_num at hle
  have hle3 : ((mainSet215 D15).card : ℝ) ≤ 3 := by
    exact_mod_cast card_mainSet_le_three
  linarith

end Erdos787Analytic.Sub221PerFibre

#print axioms Erdos787Analytic.Sub221PerFibre.mul_card_div_N_tripleCount218_eq221
#print axioms Erdos787Analytic.Sub221PerFibre.sum_norm_sq_fourier_mainSet221
#print axioms Erdos787Analytic.Sub221PerFibre.perFibre_of_diffCount_le221
#print axioms Erdos787Analytic.Sub221PerFibre.tripleCount218_eq_sum_hit221
#print axioms Erdos787Analytic.Sub221PerFibre.perFibre_of_hitCount_ge221
#print axioms Erdos787Analytic.Sub221PerFibre.not_triplePerFibre
#print axioms Erdos787Analytic.Sub221PerFibre.not_triplePerFibre_of_Kge221
#print axioms Erdos787Analytic.Sub221PerFibre.not_diffCount_hyp15
#print axioms Erdos787Analytic.Sub221PerFibre.not_hitCount_hyp15
