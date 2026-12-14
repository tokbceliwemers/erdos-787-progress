import Erdos787Analytic.Sub184StageProd
import Erdos787Analytic.Sub188Scaled

/-!
# Sub195: composition Sub184 (produced-tuple final bound) + Sub188 (scaling)

Scratch only: `C:\Temp\opencode\sub195_compose.lean`. No in-tree file edited.
No `sorry`/`native_decide`.

## Theorem

`scaled_transfer_produced195` (end of file) is the end composition:
from exactly the five hypotheses

* `hx : 640000 ≤ x`,
* `hx61` (verbatim scale package of
  `Sub184StageProd.final_conditional_produced184_exp`,
  `Sub184StageProd.lean:1985-1988`),
* `hMboundReal` (verbatim `Mr`-bound hyp, `Sub184StageProd.lean:1990-1994`),
* `hP1prod184`, `hRepprod184` — the hypothesis *types* verbatim from
  `final_conditional_produced184_exp` (`Sub184StageProd.lean:1995-2006`,
  binders there named `hP1prod`/`hRepprod`; only the binder names gain the
  `184` suffix here),

it proves

* `HasOneThirteenthTransferScaled (1/51200) (1/1024) x Mr`, and
* `((1/51200)/4) * x^(14/13) * (log x)^(-(22/13)) ≤ Mr`.

## FLAG: which `ProducedTuple`

Both `hP1prod184` and `hRepprod184` quantify over
`Erdos787Analytic.Sub184StageProd.ProducedTuple184` — the definition in the
tree module `Erdos787Analytic.Sub184StageProd`
(`Sub184StageProd.lean:1713-1745`, byte-identical to the verified scratch
`C:\Temp\opencode\sub184_stageprod.lean`), **not** Sub188's `Produced188`
and not any Sub181-stage-union predicate.  This is the only form in which
`final_conditional_produced184_exp` consumes them, so the composed theorem
inherits exactly that restricted (produced-tuple) form; no ∀-tuple `hP1`/
`hRep` hypothesis is assumed.

## Proof (verbatim/adapted blocks)

1. `final_interval` step: `final_conditional_produced184_exp` at
   `c = 1/800` (the maximal allowed `0 < c ≤ 1/800`) gives
   `((1/800)/4) * x^(14/13) * (log x)^(-(22/13)) ≤ Mr`, i.e. the
   `(1/3200) * X ≤ Mr` bound for
   `X = x^(14/13) * (log x)^(-(22/13))`.
2. `hXid`: `X = (2 * oneThirteenthScale x) * (x / log x)` — verbatim
   `Sub188Scaled.scaled_transfer188` (`Sub188Scaled.lean:888-906`).
3. ∀k transfer: `Sub188Scaled.k_le_32_scale188` (`Sub188Scaled.lean:711-716`:
   threshold antecedent ⇒ `k ≤ 32 * oneThirteenthScale x`) plus the
   verbatim arithmetic of `scaled_transfer188` (`Sub188Scaled.lean:907-924`)
   passes from the scale form to
   `HasOneThirteenthTransferScaled (1/51200) (1/1024) x Mr`, since
   `(1/51200) * 32 = (1/3200) / 2`.
4. Final bound: `sub3_one_thirteenth_lower_bound_of_scaled`, verbatim as in
   `scaled_transfer_and_lower_bound188` (`Sub188Scaled.lean:963-964`).
-/

namespace Erdos787Analytic.Sub195Compose

theorem scaled_transfer_produced195 {x Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1prod184 : ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRepprod184 : ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x Mr ∧
      ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := by
    have hL2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
    linarith
  -- Step 1: Sub184 final bound at `c = 1/800`, i.e. `(1/3200) * X ≤ Mr`.
  have hfinal : ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
    Erdos787Analytic.Sub184StageProd.final_conditional_produced184_exp
      (c := (1 / 800 : ℝ)) hx hx61 (by norm_num) (by norm_num) hMboundReal
      hP1prod184 hRepprod184
  -- Step 2: `X = (2 * scale) * (x / log x)` (verbatim from `scaled_transfer188`).
  have hXid : x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
      = (2 * oneThirteenthScale x) * (x / Real.log x) := by
    have hx13 : x ^ (1 / 13 : ℝ) * x = x ^ (14 / 13 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      norm_num
    have hy9 : (Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)
        = (Real.log x) ^ (-(22 / 13) : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hxdiv : x / Real.log x = x * (Real.log x) ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, Real.rpow_neg_one]
    unfold oneThirteenthScale
    rw [hxdiv]
    calc x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
        = (x ^ (1 / 13 : ℝ) * x)
          * ((Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)) := by
          rw [hx13, hy9]
      _ = (2 * ((1 / 2) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)))
          * (x * (Real.log x) ^ (-1 : ℝ)) := by ring
  -- Step 3: ∀k scaled transfer (verbatim arithmetic of `scaled_transfer188`,
  -- with `final_interval_bound188` replaced by `hfinal` and
  -- `k_le_32_scale188` taken from `Sub188Scaled`).
  have hscaled : HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x Mr := by
    intro k hthr
    have hk32 := Erdos787Analytic.Sub188Scaled.k_le_32_scale188 hx hx61 hthr
    have hxLpos : (0 : ℝ) < x / Real.log x := div_pos hxpos hLpos
    have hle : (1 / 51200 : ℝ) * ((k : ℝ) * (x / Real.log x))
        ≤ ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
          * (Real.log x) ^ (-(22 / 13) : ℝ) := by
      calc (1 / 51200 : ℝ) * ((k : ℝ) * (x / Real.log x))
          ≤ (1 / 51200 : ℝ) * ((32 * oneThirteenthScale x) * (x / Real.log x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hk32 hxLpos.le) (by norm_num)
        _ = ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
              * (Real.log x) ^ (-(22 / 13) : ℝ) := by
            have e : ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
                  * (Real.log x) ^ (-(22 / 13) : ℝ)
                = ((1 / 800 : ℝ) / 4)
                  * (x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)) := by ring
            rw [e, hXid]; ring
    exact le_trans hle hfinal
  -- Step 4: final explicit bound (verbatim from `scaled_transfer_and_lower_bound188`).
  refine ⟨hscaled, ?_⟩
  exact sub3_one_thirteenth_lower_bound_of_scaled (by norm_num) (by linarith)
    (a1_two_le_log_of_640000_le hx) hx61.2.1 (by norm_num) le_rfl hscaled

end Erdos787Analytic.Sub195Compose

#print axioms Erdos787Analytic.Sub195Compose.scaled_transfer_produced195
