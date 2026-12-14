import Erdos787Analytic.SubGaussianMFold
import Erdos787Analytic.BoundedMGF
import Erdos787Analytic.SubGaussianTailOn

/-!
# Sampler Bernstein tail for bounded summands

`mgf_fin_prod_le_of_bounded` is the `m`-fold single-`λ` moment bound: for
`|λ| ≤ 1`, the exponential moment of a sum of `m` independent centred
bounded coordinates is at most `exp ((∑ 2 v i) λ² / 2)`.  Feeding the result
to `tail_of_subgaussianOn` gives `sampler_bernstein_tail`, a proved
finite-probability tail inequality in the form of the sampler's empirical
tail bound.

The empirical variance refinement (empirical Bernstein) and the analytic
inputs of the 1/13 synthesis are not proved here.
-/

namespace Erdos787Analytic

/-- `m`-fold single-`λ` moment bound for centred bounded coordinates. -/
theorem mgf_fin_prod_le_of_bounded {Ω : Type*} [Fintype Ω] (m : ℕ)
    (w : Fin m → Ω → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hw1 : ∀ i, ∑ a, w i a = 1)
    (Z : Fin m → Ω → ℝ) (hZ : ∀ i a, |Z i a| ≤ 1)
    (hmean : ∀ i, ∑ a, w i a * Z i a = 0)
    (v : Fin m → ℝ) (hv : ∀ i, v i = ∑ a, w i a * Z i a ^ 2)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∑ x, productWeight w x * Real.exp (lam * sumCoordinate Z x) ≤
      Real.exp ((∑ i, 2 * v i) * lam ^ 2 / 2) := by
  induction m with
  | zero =>
      simp [productWeight, sumCoordinate]
  | succ m ih =>
      have htail : ∑ y : Fin m → Ω,
            productWeight (fun i : Fin m => w i.succ) y *
              Real.exp (lam * sumCoordinate (fun i : Fin m => Z i.succ) y) ≤
          Real.exp ((∑ i : Fin m, 2 * v i.succ) * lam ^ 2 / 2) :=
        ih (fun i : Fin m => w i.succ) (fun i a => hw i.succ a)
          (fun i => hw1 i.succ)
          (fun i => Z i.succ) (fun i a => hZ i.succ a)
          (fun i => hmean i.succ) (fun i => v i.succ) (fun i => hv i.succ)
      have hhead := exp_moment_le_of_bounded (w 0) (hw 0) (hw1 0) (Z 0)
        (hZ 0) (hmean 0) (v 0) (hv 0) hlam
      rw [show (∑ i : Fin (m + 1), 2 * v i) =
          2 * v 0 + ∑ i : Fin m, 2 * v i.succ by rw [Fin.sum_univ_succ]]
      rw [show (∑ x : Fin (m + 1) → Ω,
            productWeight w x * Real.exp (lam * sumCoordinate Z x)) =
          ∑ p : Ω × (Fin m → Ω),
            (w 0 p.1 * productWeight (fun i : Fin m => w i.succ) p.2) *
              Real.exp (lam * (Z 0 p.1 +
                sumCoordinate (fun i : Fin m => Z i.succ) p.2)) by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Ω))]
        apply Fintype.sum_congr
        intro p
        have he : (Fin.consEquiv (fun _ => Ω)) p = Fin.cons p.1 p.2 := rfl
        rw [he]
        simp only [productWeight, sumCoordinate]
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]]
      rw [Fintype.sum_prod_type]
      have hfac : ∀ a b,
          w 0 a * productWeight (fun i : Fin m => w i.succ) b *
              Real.exp (lam * (Z 0 a +
                sumCoordinate (fun i : Fin m => Z i.succ) b)) =
            (w 0 a * Real.exp (lam * Z 0 a)) *
              (productWeight (fun i : Fin m => w i.succ) b *
                Real.exp (lam * sumCoordinate (fun i : Fin m => Z i.succ) b)) := by
        intro a b
        rw [mul_add, Real.exp_add]
        ring
      simp only [hfac]
      rw [show (∑ a, ∑ b, (w 0 a * Real.exp (lam * Z 0 a)) *
            (productWeight (fun i : Fin m => w i.succ) b *
              Real.exp (lam * sumCoordinate (fun i : Fin m => Z i.succ) b))) =
          (∑ a, w 0 a * Real.exp (lam * Z 0 a)) *
            (∑ b, productWeight (fun i : Fin m => w i.succ) b *
              Real.exp (lam * sumCoordinate (fun i : Fin m => Z i.succ) b)) by
        exact (Finset.sum_mul_sum ..).symm]
      calc
        (∑ a, w 0 a * Real.exp (lam * Z 0 a)) *
            (∑ b, productWeight (fun i : Fin m => w i.succ) b *
              Real.exp (lam * sumCoordinate (fun i : Fin m => Z i.succ) b)) ≤
            Real.exp (lam ^ 2 * v 0) *
              Real.exp ((∑ i : Fin m, 2 * v i.succ) * lam ^ 2 / 2) :=
          mul_le_mul hhead htail
            (Finset.sum_nonneg fun b _ =>
              mul_nonneg (Finset.prod_nonneg fun i _ => hw i.succ (b i))
                (Real.exp_pos _).le)
            (Real.exp_pos _).le
        _ = Real.exp ((2 * v 0 + ∑ i : Fin m, 2 * v i.succ) * lam ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- The sampler's tail inequality for bounded summands. -/
theorem sampler_bernstein_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (m : ℕ)
    (w : Fin m → Ω → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hw1 : ∀ i, ∑ a, w i a = 1)
    (Z : Fin m → Ω → ℝ) (hZ : ∀ i a, |Z i a| ≤ 1)
    (hmean : ∀ i, ∑ a, w i a * Z i a = 0)
    (v : Fin m → ℝ) (hv : ∀ i, v i = ∑ a, w i a * Z i a ^ 2)
    {t : ℝ} (ht : 0 < t) (hσ : 0 < ∑ i, 2 * v i) (htσ : t ≤ ∑ i, 2 * v i) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω => t ≤ sumCoordinate Z x),
        productWeight w x ≤
      Real.exp (-(t ^ 2) / (2 * (∑ i, 2 * v i))) := by
  refine tail_of_subgaussianOn (L := 1) (productWeight w)
    (fun x => Finset.prod_nonneg fun i _ => hw i (x i)) (sumCoordinate Z)
    hσ ht ?_ ?_
  · rw [abs_of_pos (div_pos ht hσ), div_le_one hσ]
    exact htσ
  · intro lam hlam
    exact mgf_fin_prod_le_of_bounded m w hw hw1 Z hZ hmean v hv hlam

end Erdos787Analytic
