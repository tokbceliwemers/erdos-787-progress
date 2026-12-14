import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub168Iteration162

/-!
# Sub256 scratch: per-fibre iteration162 route — diagonal regime,
# hp1-for-E_y ⇒ pairSet implication, and the E162 budget obstruction.

Scratch only: C:\Temp\opencode\sub256_perfibre_iter162.lean
Built against in-tree oleans from proofs\analytic. No in-tree edits.
Companion report: C:\Temp\opencode\sub256_perfibre_iter162.md

Lemmas:
* `diag_fibre256`: diagonal regime |E| ≤ K ⇒ |E|² ≤ K·pairSet S E (E ⊆ S),
  via in-tree `Sub241cPairstep.card_le_pairSet241c` (pairs (a,a)).
* `hp1Ey_implies_fibre256`: IF the (stronger) P40/midRep hp1 bound held for
  E_y itself in ZMod N, THEN the needed pairSet bound follows, via
  `Sub44Propagation.midRepSum44_le_pairEnergy38` (Odd N) and
  `Sub255FibreUniform.pairSet_ext`. This isolates the target mismatch:
  iteration162/hp1 controls midRepSum44(E_y) (midpoints in E_y), the
  fibre-uniform hypothesis needs pairSet S E_y (midpoints in S).
* `E162_gt_363kf_of_le_le256`: budget obstruction — if 1 ≤ ℓ and kf ≤ ℓ
  (kf ≥ 1), then 363·kf < E162 ℓ. Hence the first-form conversion
  `hp1_first_363k_166` (which needs E162 ℓ ≤ 363·kf) can never fire when
  ℓ(E_y) ≥ kf; a fortiori ℓ(E_y) ≫ log kf (the level-0 scale) is excluded
  only by the density floor α ≥ 1/(34·Mdbl^4), which goodness does not give.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub252MainTerm
open Erdos787Analytic.Sub255FibreUniform

namespace Erdos787Analytic.Sub259PerFibreIter162

/-- **Diagonal regime (unconditional).** For `E ⊆ S` in `ZMod N` and `0 < K`,
if `(E.card : ℝ) ≤ K` then `(E.card)^2 ≤ K * pairSet241c S E`.
Proof: `|E|² = |E|·|E| ≤ K·|E| ≤ K·pairSet S E` by `card_le_pairSet241c`. -/
theorem diag_fibre256 {N : ℕ} [NeZero N] {S E : Finset (ZMod N)} (hES : E ⊆ S)
    {K : ℝ} (hK0 : 0 ≤ K) (hcard : (E.card : ℝ) ≤ K) :
    (E.card : ℝ) ^ 2 ≤ K * pairSet241c S E := by
  have hdiag : (E.card : ℝ) ≤ pairSet241c S E := card_le_pairSet241c hES
  have hnn : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
  calc (E.card : ℝ) ^ 2 = (E.card : ℝ) * (E.card : ℝ) := by ring
    _ ≤ K * (E.card : ℝ) := mul_le_mul_of_nonneg_right hcard hnn
    _ ≤ K * pairSet241c S E := mul_le_mul_of_nonneg_left hdiag hK0

/-- **hp1-for-E_y ⇒ needed pairSet bound (same modulus).** Assume Odd N and
the stronger bound `(E.card)^2 / K ≤ midRepSum44 E` for
`E = extSet38 S r y`. Then `(E.card)^2 ≤ K * pairSet241c S E` (for `0 < K`).
This is the implication the prime-lift route (a)+(b) would need, with
`midRepSum44 E` in place of `P40` of a prime lift; the gap is that no
in-tree theorem supplies the hypothesis for fibres (and for random-like
fibres it is false, Sub215 §4) nor identifies a prime-lift midRep with
`midRepSum44 E` in `ZMod N`. -/
theorem hp1Ey_implies_fibre256 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {r : ℕ} (y : Fin r → ZMod N) {K : ℝ} (hK : 0 < K)
    (h : ((extSet38 S r y).card : ℝ) ^ 2 / K
      ≤ Sub44Propagation.midRepSum44 (extSet38 S r y)) :
    ((extSet38 S r y).card : ℝ) ^ 2 ≤ K * pairSet241c S (extSet38 S r y) := by
  have hmidle : Sub44Propagation.midRepSum44 (extSet38 S r y)
      ≤ pairSet241c S (extSet38 S r y) := by
    rw [pairSet_ext]
    exact midRepSum44_le_pairEnergy38 hNodd r y
  have h2 : ((extSet38 S r y).card : ℝ) ^ 2 / K ≤ pairSet241c S (extSet38 S r y) :=
    le_trans h hmidle
  have h3 := (div_le_iff₀ hK).mp h2
  rwa [mul_comm] at h3

/-- **Budget obstruction.** `E162 ℓ = E161 ℓ = 4·Loss161 ℓ + ℓ + 5` with
`Loss161 ℓ = 2100000·(ℓ+1)^4`. If `1 ≤ ℓ` and `(kf:ℝ) ≤ ℓ` with `1 ≤ kf`,
then `363·kf < E162 ℓ`. Hence `hp1_first_363k_166`'s hypothesis
`E162 ℓ ≤ 363·kf` forces `ℓ < kf` (in fact `ℓ^4 ≲ kf`), whereas goodness
only gives `τ44 τ₁ K r ≤ |E_y|`, i.e. an upper bound on `ℓ(E_y)` of size
`≈ log(P/τ₁) + (r-1)·log(2K)` — far above `kf` for `r ≥ 1`, `K = 8exp(363kf)`. -/
theorem E162_gt_363kf_of_le_le256 {ℓ kf : ℝ} (hℓ1 : 1 ≤ ℓ) (hkf1 : 1 ≤ kf)
    (hℓkf : kf ≤ ℓ) : 363 * kf < Erdos787Analytic.Sub168Iteration162.E162 ℓ := by
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hℓ4 : ℓ ≤ ℓ ^ 4 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hLoss : (2100000 : ℝ) * ℓ ^ 4
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ := by
    unfold Erdos787Analytic.Sub161HstepDischarge.Loss161
    have h1 : ℓ ^ 4 ≤ (ℓ + 1) ^ 4 :=
      pow_le_pow_left₀ hℓnn (by linarith) 4
    nlinarith [h1]
  have hE : (8400000 : ℝ) * ℓ ≤ Erdos787Analytic.Sub168Iteration162.E162 ℓ := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
    nlinarith [hLoss, hℓ4, hℓnn]
  have hkfpos : (0 : ℝ) < kf := by linarith
  calc 363 * kf ≤ 363 * ℓ := mul_le_mul_of_nonneg_left hℓkf (by norm_num)
    _ < (8400000 : ℝ) * ℓ := by nlinarith [hℓnn, hkfpos, hℓkf, hℓ1]
    _ ≤ Erdos787Analytic.Sub168Iteration162.E162 ℓ := hE

/-- Contrapositive form: the first-form budget `E162 ℓ ≤ 363·kf` (for
`1 ≤ kf`, `1 ≤ ℓ`) forces `ℓ < kf`. This is the precise necessary condition
that route (b) would have to prove for `ℓ = ℓ160 (E_y^lift)` from goodness —
no in-tree good-prefix lemma gives it (goodness gives only `τ(r) ≤ |E_y|`). -/
theorem lt_kf_of_E162_le256 {ℓ kf : ℝ} (hℓ1 : 1 ≤ ℓ) (hkf1 : 1 ≤ kf)
    (h : Erdos787Analytic.Sub168Iteration162.E162 ℓ ≤ 363 * kf) : ℓ < kf := by
  by_contra hcon
  push_neg at hcon
  have := E162_gt_363kf_of_le_le256 hℓ1 hkf1 hcon
  linarith

end Erdos787Analytic.Sub259PerFibreIter162

#print axioms Erdos787Analytic.Sub259PerFibreIter162.diag_fibre256
#print axioms Erdos787Analytic.Sub259PerFibreIter162.hp1Ey_implies_fibre256
#print axioms Erdos787Analytic.Sub259PerFibreIter162.E162_gt_363kf_of_le_le256
#print axioms Erdos787Analytic.Sub259PerFibreIter162.lt_kf_of_E162_le256
