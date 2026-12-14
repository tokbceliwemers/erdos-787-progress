import Erdos787Analytic.SubGaussianProduct

/-!
# `m`-fold sub-Gaussian product bound

This module iterates the two-fold product step of `SubGaussianProduct` to
`m` independent coordinates: for weights `w i` on a finite type `Ω` and
coordinate variables `Z i`, sub-Gaussian parameters add over the product
space `Fin m → Ω`.

The full empirical Bernstein inequality for the sampler is not proved here.
-/

namespace Erdos787Analytic

/-- Product weight on `Fin m → Ω`. -/
noncomputable def productWeight {Ω : Type*} {m : ℕ}
    (w : Fin m → Ω → ℝ) : (Fin m → Ω) → ℝ :=
  fun x => ∏ i, w i (x i)

/-- Sum of coordinate variables on `Fin m → Ω`. -/
noncomputable def sumCoordinate {Ω : Type*} {m : ℕ}
    (Z : Fin m → Ω → ℝ) : (Fin m → Ω) → ℝ :=
  fun x => ∑ i, Z i (x i)

/-- Sub-Gaussian parameters add over `m` independent coordinates. -/
theorem subGaussianMGF_fin_prod {Ω : Type*} [Fintype Ω] (m : ℕ)
    (w : Fin m → Ω → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (Z : Fin m → Ω → ℝ) (σ : Fin m → ℝ)
    (h : ∀ i, SubGaussianMGF (w i) (Z i) (σ i)) :
    SubGaussianMGF (productWeight w) (sumCoordinate Z) (∑ i, σ i) := by
  induction m with
  | zero =>
      intro lam
      simp [productWeight, sumCoordinate]
  | succ m ih =>
      have htail : SubGaussianMGF (productWeight (fun i : Fin m => w i.succ))
          (sumCoordinate (fun i : Fin m => Z i.succ)) (∑ i : Fin m, σ i.succ) :=
        ih (fun i : Fin m => w i.succ) (fun i a => hw i.succ a)
          (fun i => Z i.succ) (fun i => σ i.succ) (fun i => h i.succ)
      have hprod := subGaussianMGF_prod (w 0) (hw 0)
        (productWeight fun i : Fin m => w i.succ)
        (fun y => Finset.prod_nonneg fun i _ => hw i.succ (y i))
        (Z 0) (sumCoordinate fun i : Fin m => Z i.succ) (h 0) htail
      intro lam
      have hlam := hprod lam
      rw [show (∑ i : Fin (m + 1), σ i) = σ 0 + ∑ i : Fin m, σ i.succ by
        rw [Fin.sum_univ_succ]]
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
      exact hlam

end Erdos787Analytic
