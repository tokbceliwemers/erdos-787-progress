import Erdos787Analytic.Sub410Iteration
import Erdos787Analytic.Sub411ArbitraryBox

/-! Unconditional KM input: the uniform step of Sub411 is exactly
`UniformStep407 B407` of Sub410 (argument order only), so the
finite-increment induction of Sub410 yields
`∃ C, 0 < C ∧ KMInput230le265 C` with no record, no `hmany`,
and no other terminal assumption. -/

open Erdos787Analytic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub405Local403.Local

namespace Erdos787Analytic.Sub412KMFinal

theorem uniformStep412 : UniformStep407 B407 := by
  intro r Ns A d0 hd0 hRmax hsub hdens
  exact arbitrary_box_step407 hd0 hsub hdens hRmax

theorem B407_nonneg412 : 0 ≤ B407 := by
  have ha : (0 : ℝ) ≤ Acoef272 K63_278 :=
    le_trans zero_le_one (Acoef272_ge_one _)
  have hb : (0 : ℝ) ≤ Lb272 K63_278 := Lb272_nonneg _
  have hLc : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]; linarith
  unfold B407
  positivity

/-- **Unconditional KM input.** No hypotheses. -/
theorem exists_KMInput412 : ∃ C : ℝ, 0 < C ∧ KMInput230le265 C :=
  kmInput_uncond407 B407_nonneg412 uniformStep412

end Erdos787Analytic.Sub412KMFinal
