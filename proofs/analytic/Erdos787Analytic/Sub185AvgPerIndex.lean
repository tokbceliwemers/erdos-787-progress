import Erdos787Analytic.Sub180KhypAvg

/-!
# Sub185: `AvgPerIndex180` — bridge from `AvgCondStep163`, obstruction, produced variant

Scratch only; imports the in-tree `Sub180KHypAvg` (Sub180) and `MidpointCount`.

## §1 Bridge (proved)
`AvgCondStep163 X Ã` for a family `X Ã : Fin (k+1) → Finset (ZMod N)` at
step `m = k` is, after the definitional identifications
`blockRest163 = ∘ Fin.castSucc`, `partialGood163 = prodGoodTuples (∘castSucc)`,
`fiber163 = filter … ∀ j, past j + x ∈ 2Ã_last`, `stepBetaProd163 = ∏ β`,
exactly `AvgPerIndex180`'s summed body with constant `stepConst163 k ∈ {1, 3/4}`
in place of `1/4`.  Hence `avgLastStep185_of_avgCondStep163` and the
universal `avgPerIndex180_of_forall_avgCondStep163`.

## §2 Obstruction (proved): the *unconditional* statement is false
`AvgPerIndex180` as stated in Sub180 quantifies over **all** families with no
density/σ/maximality input.  At `ZMod 3`, `k = 2`,
`X = ![{0,1},{0,1},{0}]`, `Ã = ![{0},{2},{0}]` (so `2Ã₁={1}`, `2Ã₂={0}`):
both pair densities into the last block are `1/2`, there are `2` good pasts,
but every fibre is empty — the averaged LHS is `1/8 > 0 = RHS`.
Hence `¬ AvgPerIndex180 3`, `¬ AvgCondStep163` at this family, and the same
family satisfies the density floors `|Xᵢ|/3 ≥ 1/3`, `|2Ãⱼ|/3 ≥ 1/3`,
`βᵢⱼ ≥ 1/3` (`i<j`, in fact `=1/2`), so floors at those constants do not
imply the step.  (Its `sigmaAudit163` is large: the `(0,2)`-term alone is
`1`, so `sigmaAudit163 ≥ 1 > v163 3 = 1/12`; see `sigmaAudit185_z3_gt`.
So this does **not** refute `GraphAvgOfSmall163`.)

## §3 Produced variant (proved conditional on the single named audit input)
The weakest produced-input variant discharged here is, for a family with the
`Ã`-maximality exclusion `¬ CarrierInc163 X Ã` (cf. in-tree
`gram_of_amax163`), `AvgLastStep185 X Ã` (the `1/4` summed last step).
It follows from the single bundled named hypothesis `AuditSigma185`
(the in-tree verbatim interfaces `GraphAvgOfSmall163` / `CarrierOfLarge163`,
bundled universally) by the `gram_of_amax163` case split:
`σ ≤ v163` gives `AvgCondStep163` (named sigma-step input), hence the last
step by §1; `v163 < σ` gives `CarrierInc163`, contradicting maximality.
A tailored weaker form is also isolated: `SmallSigmaLastStep185`
(`¬CarrierInc → σ ≤ v163 (k+1) → AvgLastStep185`), which is implied by
`AuditSigma185` (§1) and implies the produced variant when combined with
the carrier interface.  No pointwise `KHyp176` and no Parseval
`σ ≲ √((N/|X|)(N/|2Ã|))` bound is used.

## §4 Pairwise σ-control (proved) and the remaining gap
`rowDevSq_le185`: for an edge `p=(i,j)`,
`E_{x∈Xᵢ}[(E_{y∈Xⱼ} J_p(x,y))²] ≤ sigmaAudit163 X Ã`
(the `ℓ²` row-degree deviation is controlled by the HS audit surrogate;
proof: the deviation average equals the average off-diagonal of the
transposed Gram kernel, Cauchy–Schwarz bounds it by `√(E K̃²)`, and
`E_{y,y'}K̃² = E_{x,x'}K²` — the Frobenius equality of `MMᵀ` and `MᵀM` —
whose `p`-term is `≤ σ²`).  Corollaries `colDevSq_le185` (column form) and
`covRowDev185`/`covColDev185` (`|E[a_p a_q]| ≤ σ`, `|E[b_p b_q]| ≤ σ` for
edges sharing an `i`- resp. `j`-vertex — the normalised covariances
`|Cov(A_p,A_q)|/(β_pβ_q)` of pair events) follow by Cauchy–Schwarz.
The `gram163_eq`/`CentredHS163` route is a different `χ`-indexed object
(it needs the `#χ` factor of `tail_of_centred163` and, in-tree, the false
in general `ProdCompare139`); `σ`-small for `sigmaAudit163` is attacked
here directly through `K163`.  Pairwise control does not by itself control
the multi-edge monomials / good-past conditioning in `AvgLastStep185` for
`k ≥ 3`; that multi-edge step is exactly the named input
`SmallSigmaLastStep185` / `AuditSigma185` above.  A random search (20,000 families, `K=3`,
`N ≤ 101`, python/numpy, scratch `search185b.py`) found no family with
`sigmaAudit163 ≤ v163 3` and last-step ratio `< 3/4` (128 families had
ratio `< 3/4`, all with `σ ≥ 0.77`; among 5,001 families with `σ ≤ 1/12`
the smallest ratio was `0.9898`), so no `σ`-small obstruction was found;
the gap is a proof gap, not a known counterexample to `GraphAvgOfSmall163`.

## §5 Bonferroni summed over pasts (proved reduction)
`avgLastStep185_of_bonferroniAvg185`: in-tree `bonferroni176` at each good
past, summed over pasts, reduces `AvgLastStep185` to the summed truncated
inequality `BonferroniAvg185 X Ã t` (any `t`).  For small `t` that input is
stronger than the conclusion; for `2t+2 > k` it is full
inclusion–exclusion, i.e. equivalent to it; §4 controls only its
`|S| ≤ 2` covariance terms.  The remaining multi-edge input is §3's
named hypothesis, stated verbatim there.
-/

namespace Erdos787Analytic

namespace Sub185AvgPerIndex

open Finset
open Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub99SamplerProduct
open Erdos787Analytic.Sub163GramCentred
open Erdos787Analytic.Sub163GramDichotomy
open Erdos787Analytic.Sub180KHyp
open Erdos787Analytic.Sub176Bonferroni

/-! ## §1. Identifications and the bridge `AvgCondStep163 → AvgPerIndex180` -/

theorem stepConst163_ge185 (m : ℕ) : (1 / 4 : ℝ) ≤ stepConst163 m := by
  by_cases hm : m = 0
  · have heq : stepConst163 m = 1 := by simp [stepConst163, hm]
    rw [heq]; norm_num
  · have heq : stepConst163 m = 3 / 4 := by simp [stepConst163, hm]
    rw [heq]; norm_num

theorem blockRest163_castSucc185 {N k : ℕ} (W : Fin (k + 1) → Finset (ZMod N))
    (hm : k ≤ k + 1) :
    blockRest163 W hm = W ∘ Fin.castSucc := by
  funext i
  rfl

theorem partialGood163_castSucc185 {N k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (hm : k ≤ k + 1) :
    partialGood163 X Ã hm =
      prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc) := by
  unfold partialGood163
  rw [blockRest163_castSucc185 X hm, blockRest163_castSucc185 Ã hm]

theorem fiber163_last185 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hm : k < k + 1) (u : Fin k → ZMod N) :
    fiber163 X Ã k hm u =
      (X (Fin.last k)).filter (fun x => ∀ j : Fin k,
        u j + x ∈ twoMulFinset (Ã (Fin.last k))) := by
  have hidx : (⟨k, hm⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
  unfold fiber163
  rw [hidx]

theorem stepBetaProd163_last185 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N))
    (hm : k < k + 1) :
    stepBetaProd163 X Ã k hm =
      ∏ j : Fin k, pairDensity X Ã (Fin.castSucc j) (Fin.last k) := by
  have hidx : (⟨k, hm⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
  unfold stepBetaProd163
  rw [hidx]
  apply Finset.prod_congr rfl
  intro j _
  have hj : Fin.castLE hm.le j = Fin.castSucc j := Fin.ext rfl
  rw [hj]

/-- The summed last-step body of `AvgPerIndex180` for one family
`X Ã : Fin (k+1) → …` (constant `1/4`). -/
def AvgLastStep185 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N)) : Prop :=
  (1 / 4 : ℝ) * (∏ j : Fin k,
      pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
      ((X (Fin.last k)).card : ℝ) *
      ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) ≤
    ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
      (((X (Fin.last k)).filter
        (fun x => ∀ j : Fin k,
          past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ)

/-- **Bridge:** `AvgCondStep163 X Ã` (step `m=k`, constant
`stepConst163 k ≥ 1/4`) implies `AvgLastStep185 X Ã`. -/
theorem avgLastStep185_of_avgCondStep163 {N k : ℕ}
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (h : AvgCondStep163 X Ã) :
    AvgLastStep185 X Ã := by
  have hm : k < k + 1 := Nat.lt_succ_self k
  have hstep := h k hm
  have hXcard : ((X ⟨k, hm⟩).card : ℝ) = ((X (Fin.last k)).card : ℝ) := by
    have hidx : (⟨k, hm⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
    rw [hidx]
  have hsumEq :
      (∑ u ∈ partialGood163 X Ã hm.le, ((fiber163 X Ã k hm u).card : ℝ)) =
        ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k,
              past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
    rw [partialGood163_castSucc185 X Ã hm.le]
    apply Finset.sum_congr rfl
    intro u _
    rw [fiber163_last185 X Ã hm u]
  rw [hsumEq, stepBetaProd163_last185 X Ã hm,
    partialGood163_castSucc185 X Ã hm.le, hXcard] at hstep
  have hprodnn : (0 : ℝ) ≤ ∏ j : Fin k,
      pairDensity X Ã (Fin.castSucc j) (Fin.last k) :=
    Finset.prod_nonneg fun j _ => pairDensity_nonneg X Ã _ _
  have hnn : (0 : ℝ) ≤ (∏ j : Fin k,
        pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
        ((X (Fin.last k)).card : ℝ) *
        ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) :=
    mul_nonneg (mul_nonneg hprodnn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  unfold AvgLastStep185
  calc (1 / 4 : ℝ) * (∏ j : Fin k,
          pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
          ((X (Fin.last k)).card : ℝ) *
          ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)
      = (1 / 4 : ℝ) * ((∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)) := by
        ring
    _ ≤ stepConst163 k * ((∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ)) :=
        mul_le_mul_of_nonneg_right (stepConst163_ge185 k) hnn
    _ = stepConst163 k * (∏ j : Fin k,
            pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
            ((X (Fin.last k)).card : ℝ) *
            ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) := by
        ring
    _ ≤ ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (((X (Fin.last k)).filter
            (fun x => ∀ j : Fin k,
              past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := hstep

/-- **Universal bridge:** if every family satisfies `AvgCondStep163`, then
the Sub180 hypothesis `AvgPerIndex180` holds.  (Its negation for the
unconditional statement is §2; the hypothesis here is therefore not
satisfiable for all families — see `not_avgPerIndex180_185`.) -/
theorem avgPerIndex180_of_forall_avgCondStep163 {N : ℕ}
    (h : ∀ {K : ℕ} (X Ã : Fin K → Finset (ZMod N)), AvgCondStep163 X Ã) :
    AvgPerIndex180 N := by
  intro k X Ã
  exact avgLastStep185_of_avgCondStep163 X Ã (h X Ã)

/-! ## §2. Obstruction at `ZMod 3`: unconditional `AvgPerIndex180` is false -/

/-- Counterexample blocks: `X₀=X₁={0,1}`, `X₂={0}` over `ZMod 3`. -/
def X185z3 : Fin 3 → Finset (ZMod 3) := ![{0, 1}, {0, 1}, {0}]

/-- Counterexample targets: `Ã₀={0}`, `Ã₁={2}` (so `2Ã₁={1}`), `Ã₂={0}`. -/
def A185z3 : Fin 3 → Finset (ZMod 3) := ![{0}, {2}, {0}]

theorem twoMul185z3_1 : twoMulFinset (A185z3 1) = {1} := by decide

theorem twoMul185z3_2 : twoMulFinset (A185z3 2) = {0} := by decide

theorem pairDensity185z3_01 : pairDensity X185z3 A185z3 0 1 = 1 / 2 := by
  have hfilt :
      (((X185z3 0 ×ˢ X185z3 1).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A185z3 1))).card = 2) := by decide
  have hc0 : (X185z3 0).card = 2 := by decide
  have hc1 : (X185z3 1).card = 2 := by decide
  unfold pairDensity
  rw [hfilt, hc0, hc1]
  norm_num

theorem pairDensity185z3_cast0_last :
    pairDensity X185z3 A185z3 (Fin.castSucc (0 : Fin 2)) (Fin.last 2) = 1 / 2 := by
  have hfilt :
      (((X185z3 (Fin.castSucc (0 : Fin 2)) ×ˢ X185z3 (Fin.last 2)).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A185z3 (Fin.last 2)))).card = 1) := by
    decide
  have hc0 : (X185z3 (Fin.castSucc (0 : Fin 2))).card = 2 := by decide
  have hc1 : (X185z3 (Fin.last 2)).card = 1 := by decide
  unfold pairDensity
  rw [hfilt, hc0, hc1]
  norm_num

theorem pairDensity185z3_cast1_last :
    pairDensity X185z3 A185z3 (Fin.castSucc (1 : Fin 2)) (Fin.last 2) = 1 / 2 := by
  have hfilt :
      (((X185z3 (Fin.castSucc (1 : Fin 2)) ×ˢ X185z3 (Fin.last 2)).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A185z3 (Fin.last 2)))).card = 1) := by
    decide
  have hc0 : (X185z3 (Fin.castSucc (1 : Fin 2))).card = 2 := by decide
  have hc1 : (X185z3 (Fin.last 2)).card = 1 := by decide
  unfold pairDensity
  rw [hfilt, hc0, hc1]
  norm_num

theorem pairDensity185z3_02 : pairDensity X185z3 A185z3 0 2 = 1 / 2 := by
  have hfilt :
      (((X185z3 0 ×ˢ X185z3 2).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A185z3 2))).card = 1) := by decide
  have hc0 : (X185z3 0).card = 2 := by decide
  have hc1 : (X185z3 2).card = 1 := by decide
  unfold pairDensity
  rw [hfilt, hc1, hc0]
  norm_num

theorem pairDensity185z3_12 : pairDensity X185z3 A185z3 1 2 = 1 / 2 := by
  have hfilt :
      (((X185z3 1 ×ˢ X185z3 2).filter
        (fun p => p.1 + p.2 ∈ twoMulFinset (A185z3 2))).card = 1) := by decide
  have hc0 : (X185z3 1).card = 2 := by decide
  have hc1 : (X185z3 2).card = 1 := by decide
  unfold pairDensity
  rw [hfilt, hc1, hc0]
  norm_num

theorem prodGood185z3past_card :
    (prodGoodTuples (X185z3 ∘ Fin.castSucc) (A185z3 ∘ Fin.castSucc)).card = 2 := by
  decide

theorem fiberSum185z3 :
    (∑ past ∈ prodGoodTuples (X185z3 ∘ Fin.castSucc) (A185z3 ∘ Fin.castSucc),
      (((X185z3 (Fin.last 2)).filter
        (fun x => ∀ j : Fin 2,
          past j + x ∈ twoMulFinset (A185z3 (Fin.last 2)))).card : ℝ)) = 0 := by
  have hnat : (∑ past ∈ prodGoodTuples (X185z3 ∘ Fin.castSucc)
        (A185z3 ∘ Fin.castSucc),
        ((X185z3 (Fin.last 2)).filter
          (fun x => ∀ j : Fin 2,
            past j + x ∈ twoMulFinset (A185z3 (Fin.last 2)))).card) = 0 := by
    decide
  have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
  push_cast at h
  exact h

theorem X185z3_last_card :
    ((X185z3 (Fin.last 2)).card : ℝ) = 1 := by
  have h : (X185z3 (Fin.last 2)).card = 1 := by decide
  rw [h]; norm_num

/-- **The averaged last step fails at the `ZMod 3` family:** LHS `=1/8`,
RHS `=0`. -/
theorem not_avgLastStep185_z3 : ¬ AvgLastStep185 X185z3 A185z3 := by
  intro h
  unfold AvgLastStep185 at h
  rw [Fin.prod_univ_two, pairDensity185z3_cast0_last,
    pairDensity185z3_cast1_last, X185z3_last_card, prodGood185z3past_card,
    fiberSum185z3] at h
  norm_num at h

/-- **Unconditional `AvgPerIndex180` is false** (at `N=3`, `k=2`). -/
theorem not_avgPerIndex180_185 : ¬ AvgPerIndex180 3 := by
  intro h
  exact not_avgLastStep185_z3 (h 2 X185z3 A185z3)

/-- `AvgCondStep163` also fails at this family (step `m=2`, constant `3/4`),
via the §1 identifications. -/
theorem not_avgCondStep185_z3 : ¬ AvgCondStep163 X185z3 A185z3 := by
  intro h
  have hm : 2 < 3 := by norm_num
  have hstep := h 2 hm
  have hsumEq :
      (∑ u ∈ partialGood163 X185z3 A185z3 hm.le,
        ((fiber163 X185z3 A185z3 2 hm u).card : ℝ)) = 0 := by
    rw [partialGood163_castSucc185 X185z3 A185z3 hm.le]
    have hfiber : ∀ u : Fin 2 → ZMod 3,
        fiber163 X185z3 A185z3 2 hm u =
          (X185z3 (Fin.last 2)).filter (fun x => ∀ j : Fin 2,
            u j + x ∈ twoMulFinset (A185z3 (Fin.last 2))) :=
      fun u => fiber163_last185 X185z3 A185z3 hm u
    simp only [hfiber]
    exact fiberSum185z3
  have hconst : stepConst163 2 = 3 / 4 := by simp [stepConst163]
  have hXcard : ((X185z3 ⟨2, hm⟩).card : ℝ) = ((X185z3 (Fin.last 2)).card : ℝ) := by
    have hidx : (⟨2, hm⟩ : Fin 3) = Fin.last 2 := Fin.ext rfl
    rw [hidx]
  rw [hsumEq, hconst, stepBetaProd163_last185 X185z3 A185z3 hm,
    partialGood163_castSucc185 X185z3 A185z3 hm.le, hXcard,
    Fin.prod_univ_two, pairDensity185z3_cast0_last,
    pairDensity185z3_cast1_last, prodGood185z3past_card, X185z3_last_card] at hstep
  norm_num at hstep

/-- `sigmaAudit163` is large at the counterexample family: the `p=(0,2)`
term alone is `1` (for `x,x' ∈ {0,1}`, `K_p(x,x')² = 1`), so
`sigmaAudit163 ≥ 1 > v163 3 = 1/12`.  Hence this family does not refute
`GraphAvgOfSmall163`. -/
theorem sigmaAudit185_z3_gt : v163 3 < sigmaAudit163 X185z3 A185z3 := by
  set p : CollisionPair 3 := ⟨0, 2, by decide⟩ with hpdef
  have hβ : pairDensity X185z3 A185z3 p.i p.j = 1 / 2 := pairDensity185z3_02
  have hXj : X185z3 p.j = {0} := by decide
  have hXi_card : (X185z3 p.i).card = 2 := by decide
  have hJ2 : ∀ x ∈ X185z3 p.i, ∀ x' ∈ X185z3 p.i,
      (K163 X185z3 A185z3 p x x') ^ 2 = 1 := by
    intro x hx x' hx'
    have hJsq : ∀ u ∈ X185z3 p.i, (J163 X185z3 A185z3 p u 0) ^ 2 = 1 := by
      intro u hu
      have hu01 : u = 0 ∨ u = 1 := by
        have hXi_eq : X185z3 p.i = ({0, 1} : Finset (ZMod 3)) := by
          rw [hpdef]; decide
        have hu' : u ∈ ({0, 1} : Finset (ZMod 3)) := by
          rwa [hXi_eq] at hu
        simpa using hu'
      have htwo : twoMulFinset (A185z3 p.j) = {0} := twoMul185z3_2
      rcases hu01 with rfl | rfl
      · have hmem : (0 : ZMod 3) + 0 ∈ twoMulFinset (A185z3 p.j) := by
          rw [htwo]; simp
        unfold J163
        rw [ite_eq_right (by norm_num [hβ] : ¬ pairDensity X185z3 A185z3 p.i p.j = 0),
          ite_eq_left hmem, hβ]
        norm_num
      · have hmem : ¬ ((1 : ZMod 3) + 0 ∈ twoMulFinset (A185z3 p.j)) := by
          rw [htwo]; decide
        unfold J163
        rw [ite_eq_right (by norm_num [hβ] : ¬ pairDensity X185z3 A185z3 p.i p.j = 0),
          ite_eq_right hmem, hβ]
        norm_num
    have hK : K163 X185z3 A185z3 p x x' =
        J163 X185z3 A185z3 p x 0 * J163 X185z3 A185z3 p x' 0 := by
      unfold K163
      rw [hXj]
      simp
    rw [hK, mul_pow, hJsq x hx, hJsq x' hx']
    norm_num
  have hterm : (∑ x ∈ X185z3 p.i, ∑ x' ∈ X185z3 p.i,
        (K163 X185z3 A185z3 p x x') ^ 2) /
      (((X185z3 p.i).card : ℝ) * ((X185z3 p.i).card : ℝ)) = 1 := by
    have hsum : (∑ x ∈ X185z3 p.i, ∑ x' ∈ X185z3 p.i,
          (K163 X185z3 A185z3 p x x') ^ 2) = 4 := by
      have h1 : ∀ x ∈ X185z3 p.i, ∀ x' ∈ X185z3 p.i,
          (K163 X185z3 A185z3 p x x') ^ 2 = 1 := hJ2
      rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (h1 x hx))]
      simp only [Finset.sum_const, hXi_card]
      norm_num
    rw [hsum, hXi_card]
    norm_num
  have htermnn : ∀ q : CollisionPair 3,
      0 ≤ (∑ x ∈ X185z3 q.i, ∑ x' ∈ X185z3 q.i,
          (K163 X185z3 A185z3 q x x') ^ 2) /
        (((X185z3 q.i).card : ℝ) * ((X185z3 q.i).card : ℝ)) := by
    intro q
    apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => sq_nonneg _
  have hσsq : (1 : ℝ) ≤ (sigmaAudit163 X185z3 A185z3) ^ 2 := by
    have hsumge : (∑ x ∈ X185z3 p.i, ∑ x' ∈ X185z3 p.i,
          (K163 X185z3 A185z3 p x x') ^ 2) /
        (((X185z3 p.i).card : ℝ) * ((X185z3 p.i).card : ℝ)) ≤
        ∑ q : CollisionPair 3, (∑ x ∈ X185z3 q.i, ∑ x' ∈ X185z3 q.i,
            (K163 X185z3 A185z3 q x x') ^ 2) /
          (((X185z3 q.i).card : ℝ) * ((X185z3 q.i).card : ℝ)) :=
      Finset.single_le_sum (fun q _ => htermnn q) (Finset.mem_univ p)
    rw [hterm] at hsumge
    unfold sigmaAudit163
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ => htermnn q)]
    exact hsumge
  have hv : v163 3 = 1 / 12 := by unfold v163; norm_num
  rw [hv]
  by_contra hnot
  push Not at hnot
  have hσnn := sigmaAudit163_nonneg X185z3 A185z3
  have hsqle : (sigmaAudit163 X185z3 A185z3) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hσnn hnot 2
  norm_num at hsqle
  linarith

/-- Density floors at the constants realised by the counterexample. -/
def DensityFloors185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) : Prop :=
  (∀ i, (1 / 3 : ℝ) ≤ ((X i).card : ℝ) / (N : ℝ)) ∧
  (∀ j, (1 / 3 : ℝ) ≤ ((twoMulFinset (Ã j)).card : ℝ) / (N : ℝ)) ∧
  (∀ i j, i < j → (1 / 3 : ℝ) ≤ pairDensity X Ã i j)

/-- The counterexample family satisfies `DensityFloors185`
(`|Xᵢ| ∈ {2,1}`, `|2Ãⱼ| = 1`, `β₀₁=β₀₂=β₁₂=1/2`). -/
theorem densityFloors185_z3 : DensityFloors185 X185z3 A185z3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hc : ∀ i : Fin 3, 1 ≤ (X185z3 i).card := by decide
    have hcR : (1 : ℝ) ≤ ((X185z3 i).card : ℝ) := by exact_mod_cast hc i
    have hN : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hN]
    linarith
  · intro j
    have hc : ∀ j : Fin 3, 1 ≤ (twoMulFinset (A185z3 j)).card := by decide
    have hcR : (1 : ℝ) ≤ ((twoMulFinset (A185z3 j)).card : ℝ) := by
      exact_mod_cast hc j
    have hN : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hN]
    linarith
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · show (1 / 3 : ℝ) ≤ pairDensity X185z3 A185z3 0 1
      rw [pairDensity185z3_01]; norm_num
    · show (1 / 3 : ℝ) ≤ pairDensity X185z3 A185z3 0 2
      rw [pairDensity185z3_02]; norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · show (1 / 3 : ℝ) ≤ pairDensity X185z3 A185z3 1 2
      rw [pairDensity185z3_12]; norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- **Density floors (at these constants) do not imply the averaged step.** -/
theorem not_avgLastStep_of_densityFloors185 :
    ¬ ∀ (X Ã : Fin 3 → Finset (ZMod 3)),
      DensityFloors185 X Ã → AvgLastStep185 X Ã := by
  intro h
  exact not_avgLastStep185_z3 (h X185z3 A185z3 densityFloors185_z3)

/-! ## §3. Produced variant: maximal families + the single named audit input -/

/-- **Produced-input variant of `AvgPerIndex180`** (weakest form proved
here): the summed last step, but only for `Ã`-maximal families, i.e. those
with no carrier increment (`¬ CarrierInc163 X Ã`, the exclusion in in-tree
`gram_of_amax163`). -/
def AvgPerIndex185 (N : ℕ) : Prop :=
  ∀ (k : ℕ) (X Ã : Fin (k + 1) → Finset (ZMod N)),
    ¬ CarrierInc163 X Ã → AvgLastStep185 X Ã

/-- Sigma-step interface, verbatim in-tree `GraphAvgOfSmall163`
(`sigmaAudit163 ≤ v163 → AvgCondStep163`). -/
def SigmaStep185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) : Prop :=
  sigmaAudit163 X Ã ≤ v163 K → AvgCondStep163 X Ã

theorem sigmaStep185_iff_graphAvg185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) :
    SigmaStep185 X Ã ↔ GraphAvgOfSmall163 X Ã :=
  Iff.rfl

/-- Carrier interface, verbatim in-tree `CarrierOfLarge163`
(`v163 < sigmaAudit163 → CarrierInc163`). -/
def SigmaCarrier185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N)) : Prop :=
  v163 K < sigmaAudit163 X Ã → CarrierInc163 X Ã

theorem sigmaCarrier185_iff_carrierOfLarge185 {N K : ℕ}
    (X Ã : Fin K → Finset (ZMod N)) :
    SigmaCarrier185 X Ã ↔ CarrierOfLarge163 X Ã :=
  Iff.rfl

/-- **The single remaining named hypothesis** (bundled universal form of
the two in-tree audit interfaces): for every family, `σ`-small gives the
averaged step `AvgCondStep163`, and `σ`-large gives a carrier increment.
This is audit §3 eq. (22)'s small-`σ` alternative plus §2's C-branch, taken
as one named input; it is **not** discharged in this file (see §4 for the
pairwise part that is proved). -/
def AuditSigma185 (N : ℕ) : Prop :=
  (∀ {K : ℕ} (X Ã : Fin K → Finset (ZMod N)), SigmaStep185 X Ã) ∧
  (∀ {K : ℕ} (X Ã : Fin K → Finset (ZMod N)), SigmaCarrier185 X Ã)

/-- Tailored weaker named hypothesis: `σ`-small (plus maximality) gives
only the `1/4` averaged *last* step, not all steps at `3/4`.  This is the
weakest sigma-input that the produced variant needs. -/
def SmallSigmaLastStep185 (N : ℕ) : Prop :=
  ∀ {k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N)),
    ¬ CarrierInc163 X Ã → sigmaAudit163 X Ã ≤ v163 (k + 1) →
      AvgLastStep185 X Ã

/-- `AuditSigma185` implies the tailored weaker hypothesis, via §1. -/
theorem smallSigmaLastStep185_of_auditSigma185 {N : ℕ}
    (hD : AuditSigma185 N) : SmallSigmaLastStep185 N := by
  intro k X Ã _hmax hσ
  exact avgLastStep185_of_avgCondStep163 X Ã (hD.1 X Ã hσ)

/-- **Produced discharge:** maximality + tailored sigma-step + carrier
interface ⇒ `AvgPerIndex185`.  Case split on `σ ≤ v163 (k+1)` exactly as in
`gram_of_amax163`: large `σ` gives `CarrierInc163`, contradicting
`Ã`-maximality. -/
theorem avgPerIndex185_of_smallSigma {N : ℕ}
    (hS : SmallSigmaLastStep185 N)
    (hC : ∀ {K : ℕ} (X Ã : Fin K → Finset (ZMod N)), SigmaCarrier185 X Ã) :
    AvgPerIndex185 N := by
  intro k X Ã hmax
  by_cases hσ : sigmaAudit163 X Ã ≤ v163 (k + 1)
  · exact hS X Ã hmax hσ
  · exact absurd (hC X Ã (not_le.mp hσ)) hmax

/-- **Produced discharge from `AuditSigma185`:** for every maximal family,
`AvgCondStep163` holds. -/
theorem avgCondStep185_of_auditSigma185 {N K : ℕ}
    (hD : AuditSigma185 N) (X Ã : Fin K → Finset (ZMod N))
    (hmax : ¬ CarrierInc163 X Ã) : AvgCondStep163 X Ã := by
  by_cases hσ : sigmaAudit163 X Ã ≤ v163 K
  · exact hD.1 X Ã hσ
  · exact absurd (hD.2 X Ã (not_le.mp hσ)) hmax

/-- **Produced variant of `AvgPerIndex180` from `AuditSigma185`.** -/
theorem avgPerIndex185_of_auditSigma185 {N : ℕ} (hD : AuditSigma185 N) :
    AvgPerIndex185 N :=
  avgPerIndex185_of_smallSigma (smallSigmaLastStep185_of_auditSigma185 hD) hD.2

/-- Gram bound for maximal produced families from `AuditSigma185`
(the conclusion of in-tree `gram_of_amax163`, via `graph_count163`). -/
theorem gram185_of_auditSigma185 {N K : ℕ} [NeZero N]
    (hD : AuditSigma185 N) (X Ã : Fin K → Finset (ZMod N))
    (hmax : ¬ CarrierInc163 X Ã) :
    GramProductBound X Ã (pairDensity X Ã) :=
  graph_count163 (avgCondStep185_of_auditSigma185 hD X Ã hmax)

/-! ## §4. Pairwise `σ`-control: row-degree deviations

For an edge `p=(i,j)`, let `a_p(x) = E_{y∈X_j} J_p(x,y)` (so
`a_p(x) = (d_p(x)-β_p)/β_p` when `β_p ≠ 0`, `d_p` the row degree).
The theorem below is the pairwise input that `sigmaAudit163` *does*
control: `E_{x∈X_i} a_p(x)² ≤ sigmaAudit163 X Ã`.  Its proof is the
Frobenius equality `E_{y,y'}K̃² = E_{x,x'}K²` for the transposed Gram
kernel `K̃(y,y') = E_x J(x,y)J(x,y')`, plus Cauchy–Schwarz.
Higher (multi-edge) monomials are not controlled by this argument;
that is the remaining gap isolated in §3. -/

/-- Transposed Gram kernel for edge `p`: `K̃(y,y') = E_{x∈X_i} J_p(x,y)J_p(x,y')`. -/
noncomputable def gramAlt185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (y y' : ZMod N) : ℝ :=
  (∑ x ∈ X p.i, J163 X Ã p x y * J163 X Ã p x y') / ((X p.i).card : ℝ)

/-- Quadruple monomial `J(x,y)J(x,y')J(x',y)J(x',y')`. -/
noncomputable def quad185 {N K : ℕ} (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (x x' y y' : ZMod N) : ℝ :=
  J163 X Ã p x y * J163 X Ã p x y' * J163 X Ã p x' y * J163 X Ã p x' y'

/-- **Row-deviation bound from `sigmaAudit163`:**
`E_{x∈X_i}[(E_{y∈X_j} J_p(x,y))²] ≤ sigmaAudit163 X Ã`. -/
theorem rowDevSq_le185 {N K : ℕ} [NeZero N] (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (hi : (X p.i).Nonempty) (hj : (X p.j).Nonempty) :
    ((∑ x ∈ X p.i, ((∑ y ∈ X p.j, J163 X Ã p x y) / ((X p.j).card : ℝ)) ^ 2) /
      ((X p.i).card : ℝ)) ≤ sigmaAudit163 X Ã := by
  classical
  set A := X p.i with hAdef
  set B := X p.j with hBdef
  set aR : ℝ := (A.card : ℝ) with haRdef
  set bR : ℝ := (B.card : ℝ) with hbRdef
  have ha_pos : 0 < aR := by
    rw [haRdef]; exact_mod_cast Finset.card_pos.mpr hi
  have hb_pos : 0 < bR := by
    rw [hbRdef]; exact_mod_cast Finset.card_pos.mpr hj
  have ha_ne : aR ≠ 0 := ha_pos.ne'
  have hb_ne : bR ≠ 0 := hb_pos.ne'
  -- Quadruple-sum reorder: `(y,y',x,x')` order = `(x,x',y,y')` order.
  have hQ : (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, ∑ x' ∈ A, quad185 X Ã p x x' y y') =
      ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, ∑ y' ∈ B, quad185 X Ã p x x' y y' := by
    calc (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, ∑ x' ∈ A, quad185 X Ã p x x' y y')
        = ∑ y ∈ B, ∑ x ∈ A, ∑ y' ∈ B, ∑ x' ∈ A, quad185 X Ã p x x' y y' := by
          apply Finset.sum_congr rfl
          intro y _
          exact Finset.sum_comm
      _ = ∑ x ∈ A, ∑ y ∈ B, ∑ y' ∈ B, ∑ x' ∈ A, quad185 X Ã p x x' y y' :=
          Finset.sum_comm
      _ = ∑ x ∈ A, ∑ y ∈ B, ∑ x' ∈ A, ∑ y' ∈ B, quad185 X Ã p x x' y y' := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          exact Finset.sum_comm
      _ = ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, ∑ y' ∈ B, quad185 X Ã p x x' y y' := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
  -- `K163` in average form.
  have hKeq : ∀ x x' : ZMod N, K163 X Ã p x x' =
      (∑ y ∈ B, J163 X Ã p x y * J163 X Ã p x' y) / bR := by
    intro x x'
    unfold K163
    rw [hbRdef, hBdef, div_eq_inv_mul, mul_comm]
  -- Squares expanded to quadruple sums.
  have hTtSq : ∀ y y' : ZMod N, (gramAlt185 X Ã p y y') ^ 2 =
      (∑ x ∈ A, ∑ x' ∈ A, quad185 X Ã p x x' y y') / (aR ^ 2) := by
    intro y y'
    unfold gramAlt185
    rw [hAdef, haRdef, div_pow]
    congr 1
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro x' _
    unfold quad185
    ring
  have hKSq : ∀ x x' : ZMod N, (K163 X Ã p x x') ^ 2 =
      (∑ y ∈ B, ∑ y' ∈ B, quad185 X Ã p x x' y y') / (bR ^ 2) := by
    intro x x'
    rw [hKeq x x', div_pow]
    congr 1
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro y' _
    unfold quad185
    ring
  -- Average of `K̃²` equals the `p`-term of `sigmaAudit163²`.
  have hAvgTtSq :
      ((∑ y ∈ B, ∑ y' ∈ B, (gramAlt185 X Ã p y y') ^ 2) / (bR * bR)) =
        (∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) / (aR * aR) := by
    have hL : (∑ y ∈ B, ∑ y' ∈ B, (gramAlt185 X Ã p y y') ^ 2) =
        (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, ∑ x' ∈ A, quad185 X Ã p x x' y y') /
          (aR ^ 2) := by
      simp only [hTtSq, Finset.sum_div]
    have hR : (∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) =
        (∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, ∑ y' ∈ B, quad185 X Ã p x x' y y') /
          (bR ^ 2) := by
      simp only [hKSq, Finset.sum_div]
    rw [hL, hR, hQ]
    field_simp
  -- `E_x a_p(x)²` equals the average of `K̃` over `B × B`.
  have hEdev :
      ((∑ x ∈ A, ((∑ y ∈ B, J163 X Ã p x y) / bR) ^ 2) / aR) =
        ((∑ y ∈ B, ∑ y' ∈ B, gramAlt185 X Ã p y y') / (bR * bR)) := by
    have hnum : (∑ x ∈ A, (∑ y ∈ B, J163 X Ã p x y) ^ 2) =
        ∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, J163 X Ã p x y * J163 X Ã p x y' := by
      calc (∑ x ∈ A, (∑ y ∈ B, J163 X Ã p x y) ^ 2)
          = ∑ x ∈ A, ∑ y ∈ B, ∑ y' ∈ B, J163 X Ã p x y * J163 X Ã p x y' := by
            apply Finset.sum_congr rfl
            intro x _
            rw [pow_two, Finset.sum_mul_sum]
        _ = ∑ y ∈ B, ∑ x ∈ A, ∑ y' ∈ B, J163 X Ã p x y * J163 X Ã p x y' :=
            Finset.sum_comm
        _ = ∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, J163 X Ã p x y * J163 X Ã p x y' := by
            apply Finset.sum_congr rfl
            intro y _
            exact Finset.sum_comm
    have hL : ((∑ x ∈ A, ((∑ y ∈ B, J163 X Ã p x y) / bR) ^ 2) / aR) =
        (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, J163 X Ã p x y * J163 X Ã p x y') /
          (aR * (bR * bR)) := by
      have step1 : (∑ x ∈ A, ((∑ y ∈ B, J163 X Ã p x y) / bR) ^ 2) =
          (∑ x ∈ A, (∑ y ∈ B, J163 X Ã p x y) ^ 2) / (bR ^ 2) := by
        simp only [div_pow, ← Finset.sum_div]
      rw [step1, hnum]
      field_simp
    have hR2 : ((∑ y ∈ B, ∑ y' ∈ B, gramAlt185 X Ã p y y') / (bR * bR)) =
        (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, J163 X Ã p x y * J163 X Ã p x y') /
          (aR * (bR * bR)) := by
      have step2 : (∑ y ∈ B, ∑ y' ∈ B, gramAlt185 X Ã p y y') =
          (∑ y ∈ B, ∑ y' ∈ B, ∑ x ∈ A, J163 X Ã p x y * J163 X Ã p x y') / aR := by
        simp only [gramAlt185, hAdef, haRdef, Finset.sum_div]
      rw [step2]
      field_simp
    rw [hL, hR2]
  -- Cauchy–Schwarz: `(average of K̃)² ≤ average of K̃²`.
  have hCS : (((∑ y ∈ B, ∑ y' ∈ B, gramAlt185 X Ã p y y') / (bR * bR)) ^ 2) ≤
      ((∑ y ∈ B, ∑ y' ∈ B, (gramAlt185 X Ã p y y') ^ 2) / (bR * bR)) := by
    have hprod : (∑ y ∈ B, ∑ y' ∈ B, gramAlt185 X Ã p y y') =
        ∑ z ∈ B ×ˢ B, gramAlt185 X Ã p z.1 z.2 :=
      (Finset.sum_product B B (fun z => gramAlt185 X Ã p z.1 z.2)).symm
    have hprod2 : (∑ y ∈ B, ∑ y' ∈ B, (gramAlt185 X Ã p y y') ^ 2) =
        ∑ z ∈ B ×ˢ B, (gramAlt185 X Ã p z.1 z.2) ^ 2 :=
      (Finset.sum_product B B (fun z => (gramAlt185 X Ã p z.1 z.2) ^ 2)).symm
    have hcard : (((B ×ˢ B).card : ℝ)) = bR * bR := by
      rw [Finset.card_product, hbRdef]
      push_cast
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B ×ˢ B) (fun _ => (1 : ℝ))
      (fun z => gramAlt185 X Ã p z.1 z.2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hprod, hprod2]
    have hbb : (0 : ℝ) < (bR * bR) ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hbb]
    calc (∑ z ∈ B ×ˢ B, gramAlt185 X Ã p z.1 z.2) ^ 2
        ≤ (((B ×ˢ B).card : ℝ)) *
            ∑ z ∈ B ×ˢ B, (gramAlt185 X Ã p z.1 z.2) ^ 2 := hcs
      _ = (bR * bR) *
            (∑ z ∈ B ×ˢ B, (gramAlt185 X Ã p z.1 z.2) ^ 2) := by rw [hcard]
      _ = ((∑ z ∈ B ×ˢ B, (gramAlt185 X Ã p z.1 z.2) ^ 2) / (bR * bR)) *
            (bR * bR) ^ 2 := by
          field_simp
  -- The `p`-term is `≤ σ²`, and conclude by `abs_le_of_sq_le_sq`.
  have htermnn : ∀ q : CollisionPair K,
      0 ≤ (∑ x ∈ X q.i, ∑ x' ∈ X q.i, (K163 X Ã q x x') ^ 2) /
        (((X q.i).card : ℝ) * ((X q.i).card : ℝ)) := by
    intro q
    apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => sq_nonneg _
  have hterm_le :
      ((∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) / (aR * aR)) ≤
        (sigmaAudit163 X Ã) ^ 2 := by
    have hsingle : ((∑ x ∈ X p.i, ∑ x' ∈ X p.i, (K163 X Ã p x x') ^ 2) /
          (((X p.i).card : ℝ) * ((X p.i).card : ℝ))) ≤
        ∑ q : CollisionPair K, (∑ x ∈ X q.i, ∑ x' ∈ X q.i,
            (K163 X Ã q x x') ^ 2) /
          (((X q.i).card : ℝ) * ((X q.i).card : ℝ)) :=
      Finset.single_le_sum (fun q _ => htermnn q) (Finset.mem_univ p)
    unfold sigmaAudit163
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ => htermnn q)]
    exact hsingle
  have hsq : (((∑ x ∈ A, ((∑ y ∈ B, J163 X Ã p x y) / bR) ^ 2) / aR)) ^ 2 ≤
      (sigmaAudit163 X Ã) ^ 2 := by
    rw [hEdev]
    refine le_trans hCS ?_
    rw [hAvgTtSq]
    exact hterm_le
  have hnn : 0 ≤ ((∑ x ∈ A, ((∑ y ∈ B, J163 X Ã p x y) / bR) ^ 2) / aR) :=
    div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) ha_pos.le
  have habs := abs_le_of_sq_le_sq hsq (sigmaAudit163_nonneg X Ã)
  rw [abs_of_nonneg hnn] at habs
  exact habs

/-- **Column-deviation bound:** the symmetric form of `rowDevSq_le185`,
`E_{y∈X_j}[(E_{x∈X_i} J_p(x,y))²] ≤ sigmaAudit163 X Ã`.  Here the
average-of-`K` step needs no Frobenius equality: the column deviation
average is exactly the average of `K_p` over `X_i × X_i`, and Cauchy–Schwarz
bounds its square by the `p`-term of `sigmaAudit163²`. -/
theorem colDevSq_le185 {N K : ℕ} [NeZero N] (X Ã : Fin K → Finset (ZMod N))
    (p : CollisionPair K) (hi : (X p.i).Nonempty) (hj : (X p.j).Nonempty) :
    ((∑ y ∈ X p.j, ((∑ x ∈ X p.i, J163 X Ã p x y) / ((X p.i).card : ℝ)) ^ 2) /
      ((X p.j).card : ℝ)) ≤ sigmaAudit163 X Ã := by
  classical
  set A := X p.i with hAdef
  set B := X p.j with hBdef
  set aR : ℝ := (A.card : ℝ) with haRdef
  set bR : ℝ := (B.card : ℝ) with hbRdef
  have ha_pos : 0 < aR := by
    rw [haRdef]; exact_mod_cast Finset.card_pos.mpr hi
  have hb_pos : 0 < bR := by
    rw [hbRdef]; exact_mod_cast Finset.card_pos.mpr hj
  have ha_ne : aR ≠ 0 := ha_pos.ne'
  have hb_ne : bR ≠ 0 := hb_pos.ne'
  have hKeq : ∀ x x' : ZMod N, K163 X Ã p x x' =
      (∑ y ∈ B, J163 X Ã p x y * J163 X Ã p x' y) / bR := by
    intro x x'
    unfold K163
    rw [hbRdef, hBdef, div_eq_inv_mul, mul_comm]
  have hnumCol : (∑ y ∈ B, (∑ x ∈ A, J163 X Ã p x y) ^ 2) =
      ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, J163 X Ã p x y * J163 X Ã p x' y := by
    calc (∑ y ∈ B, (∑ x ∈ A, J163 X Ã p x y) ^ 2)
        = ∑ y ∈ B, ∑ x ∈ A, ∑ x' ∈ A, J163 X Ã p x y * J163 X Ã p x' y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ x ∈ A, ∑ y ∈ B, ∑ x' ∈ A, J163 X Ã p x y * J163 X Ã p x' y :=
          Finset.sum_comm
      _ = ∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, J163 X Ã p x y * J163 X Ã p x' y := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
  have hEdevCol :
      ((∑ y ∈ B, ((∑ x ∈ A, J163 X Ã p x y) / aR) ^ 2) / bR) =
        ((∑ x ∈ A, ∑ x' ∈ A, K163 X Ã p x x') / (aR * aR)) := by
    have hKsum : (∑ x ∈ A, ∑ x' ∈ A, K163 X Ã p x x') =
        (∑ x ∈ A, ∑ x' ∈ A, ∑ y ∈ B, J163 X Ã p x y * J163 X Ã p x' y) / bR := by
      simp only [hKeq, Finset.sum_div]
    have step1 : (∑ y ∈ B, ((∑ x ∈ A, J163 X Ã p x y) / aR) ^ 2) =
        (∑ y ∈ B, (∑ x ∈ A, J163 X Ã p x y) ^ 2) / (aR ^ 2) := by
      simp only [div_pow, ← Finset.sum_div]
    rw [hKsum, step1, hnumCol]
    field_simp
  have hCS : (((∑ x ∈ A, ∑ x' ∈ A, K163 X Ã p x x') / (aR * aR)) ^ 2) ≤
      ((∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) / (aR * aR)) := by
    have hprod : (∑ x ∈ A, ∑ x' ∈ A, K163 X Ã p x x') =
        ∑ z ∈ A ×ˢ A, K163 X Ã p z.1 z.2 :=
      (Finset.sum_product A A (fun z => K163 X Ã p z.1 z.2)).symm
    have hprod2 : (∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) =
        ∑ z ∈ A ×ˢ A, (K163 X Ã p z.1 z.2) ^ 2 :=
      (Finset.sum_product A A (fun z => (K163 X Ã p z.1 z.2) ^ 2)).symm
    have hcard : (((A ×ˢ A).card : ℝ)) = aR * aR := by
      rw [Finset.card_product, haRdef]
      push_cast
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1 : ℝ))
      (fun z => K163 X Ã p z.1 z.2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hprod, hprod2]
    have haa : (0 : ℝ) < (aR * aR) ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ haa]
    calc (∑ z ∈ A ×ˢ A, K163 X Ã p z.1 z.2) ^ 2
        ≤ (((A ×ˢ A).card : ℝ)) *
            ∑ z ∈ A ×ˢ A, (K163 X Ã p z.1 z.2) ^ 2 := hcs
      _ = (aR * aR) *
            (∑ z ∈ A ×ˢ A, (K163 X Ã p z.1 z.2) ^ 2) := by rw [hcard]
      _ = ((∑ z ∈ A ×ˢ A, (K163 X Ã p z.1 z.2) ^ 2) / (aR * aR)) *
            (aR * aR) ^ 2 := by
          field_simp
  have htermnn : ∀ q : CollisionPair K,
      0 ≤ (∑ x ∈ X q.i, ∑ x' ∈ X q.i, (K163 X Ã q x x') ^ 2) /
        (((X q.i).card : ℝ) * ((X q.i).card : ℝ)) := by
    intro q
    apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => sq_nonneg _
  have hterm_le :
      ((∑ x ∈ A, ∑ x' ∈ A, (K163 X Ã p x x') ^ 2) / (aR * aR)) ≤
        (sigmaAudit163 X Ã) ^ 2 := by
    have hsingle : ((∑ x ∈ X p.i, ∑ x' ∈ X p.i, (K163 X Ã p x x') ^ 2) /
          (((X p.i).card : ℝ) * ((X p.i).card : ℝ))) ≤
        ∑ q : CollisionPair K, (∑ x ∈ X q.i, ∑ x' ∈ X q.i,
            (K163 X Ã q x x') ^ 2) /
          (((X q.i).card : ℝ) * ((X q.i).card : ℝ)) :=
      Finset.single_le_sum (fun q _ => htermnn q) (Finset.mem_univ p)
    unfold sigmaAudit163
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ => htermnn q)]
    exact hsingle
  have hsq : (((∑ y ∈ B, ((∑ x ∈ A, J163 X Ã p x y) / aR) ^ 2) / bR)) ^ 2 ≤
      (sigmaAudit163 X Ã) ^ 2 := by
    rw [hEdevCol]
    exact le_trans hCS hterm_le
  have hnn : 0 ≤ ((∑ y ∈ B, ((∑ x ∈ A, J163 X Ã p x y) / aR) ^ 2) / bR) :=
    div_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg _) hb_pos.le
  have habs := abs_le_of_sq_le_sq hsq (sigmaAudit163_nonneg X Ã)
  rw [abs_of_nonneg hnn] at habs
  exact habs

/-- **Pairwise covariance bound, shared `i`-vertex:** for edges `p,q` with
`p.i = q.i`, `|E_{x∈X_{p.i}}[a_p(x) a_q(x)]| ≤ sigmaAudit163 X Ã`, where
`a_p(x) = E_{y∈X_{p.j}} J_p(x,y)`.  Expanding `J=(f-β)/β`, the left side is
`|Cov(A_p,A_q)|/(β_pβ_q)` for the pair events `A_p,A_q` over the uniform
product space.  Proof: Cauchy–Schwarz over `X_{p.i}` + `rowDevSq_le185`. -/
theorem covRowDev185 {N K : ℕ} [NeZero N] (X Ã : Fin K → Finset (ZMod N))
    (p q : CollisionPair K) (hpq : p.i = q.i)
    (hi : (X p.i).Nonempty) (hjp : (X p.j).Nonempty) (hjq : (X q.j).Nonempty) :
    |((∑ x ∈ X p.i,
        (((∑ y ∈ X p.j, J163 X Ã p x y) / ((X p.j).card : ℝ)) *
          ((∑ y ∈ X q.j, J163 X Ã q x y) / ((X q.j).card : ℝ)))) /
      ((X p.i).card : ℝ))| ≤ sigmaAudit163 X Ã := by
  have ha_pos : (0 : ℝ) < ((X p.i).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hi
  have hσnn := sigmaAudit163_nonneg X Ã
  have hSp := rowDevSq_le185 X Ã p hi hjp
  have hSq0 := rowDevSq_le185 X Ã q (by rw [← hpq]; exact hi) hjq
  rw [← hpq] at hSq0
  have hSp_le : (∑ x ∈ X p.i, ((∑ y ∈ X p.j, J163 X Ã p x y) /
        ((X p.j).card : ℝ)) ^ 2) ≤
      sigmaAudit163 X Ã * ((X p.i).card : ℝ) :=
    (div_le_iff₀ ha_pos).mp hSp
  have hSq_le : (∑ x ∈ X p.i, ((∑ y ∈ X q.j, J163 X Ã q x y) /
        ((X q.j).card : ℝ)) ^ 2) ≤
      sigmaAudit163 X Ã * ((X p.i).card : ℝ) :=
    (div_le_iff₀ ha_pos).mp hSq0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (X p.i)
    (fun x => (∑ y ∈ X p.j, J163 X Ã p x y) / ((X p.j).card : ℝ))
    (fun x => (∑ y ∈ X q.j, J163 X Ã q x y) / ((X q.j).card : ℝ))
  have hprod : (∑ x ∈ X p.i, ((∑ y ∈ X p.j, J163 X Ã p x y) /
        ((X p.j).card : ℝ)) ^ 2) *
      (∑ x ∈ X p.i, ((∑ y ∈ X q.j, J163 X Ã q x y) /
        ((X q.j).card : ℝ)) ^ 2) ≤
      (sigmaAudit163 X Ã * ((X p.i).card : ℝ)) *
        (sigmaAudit163 X Ã * ((X p.i).card : ℝ)) :=
    mul_le_mul hSp_le hSq_le
      (Finset.sum_nonneg fun x _ => sq_nonneg _)
      (mul_nonneg hσnn ha_pos.le)
  have hSsq : (∑ x ∈ X p.i,
        (((∑ y ∈ X p.j, J163 X Ã p x y) / ((X p.j).card : ℝ)) *
          ((∑ y ∈ X q.j, J163 X Ã q x y) / ((X q.j).card : ℝ)))) ^ 2 ≤
      (sigmaAudit163 X Ã) ^ 2 * (((X p.i).card : ℝ)) ^ 2 := by
    have heq : (sigmaAudit163 X Ã * ((X p.i).card : ℝ)) *
        (sigmaAudit163 X Ã * ((X p.i).card : ℝ)) =
        (sigmaAudit163 X Ã) ^ 2 * (((X p.i).card : ℝ)) ^ 2 := by ring
    rw [← heq]
    exact le_trans hcs hprod
  have hle2 : (((∑ x ∈ X p.i,
        (((∑ y ∈ X p.j, J163 X Ã p x y) / ((X p.j).card : ℝ)) *
          ((∑ y ∈ X q.j, J163 X Ã q x y) / ((X q.j).card : ℝ)))) /
      ((X p.i).card : ℝ)) ^ 2) ≤ (sigmaAudit163 X Ã) ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos ha_pos 2)]
    exact hSsq
  exact abs_le_of_sq_le_sq hle2 hσnn

/-- **Pairwise covariance bound, shared `j`-vertex:** for edges `p,q` with
`p.j = q.j`, `|E_{y∈X_{p.j}}[b_p(y) b_q(y)]| ≤ sigmaAudit163 X Ã`, where
`b_p(y) = E_{x∈X_{p.i}} J_p(x,y)` (column deviations).  Proof:
Cauchy–Schwarz over `X_{p.j}` + `colDevSq_le185`. -/
theorem covColDev185 {N K : ℕ} [NeZero N] (X Ã : Fin K → Finset (ZMod N))
    (p q : CollisionPair K) (hpq : p.j = q.j)
    (hip : (X p.i).Nonempty) (hiq : (X q.i).Nonempty) (hj : (X p.j).Nonempty) :
    |((∑ y ∈ X p.j,
        (((∑ x ∈ X p.i, J163 X Ã p x y) / ((X p.i).card : ℝ)) *
          ((∑ x ∈ X q.i, J163 X Ã q x y) / ((X q.i).card : ℝ)))) /
      ((X p.j).card : ℝ))| ≤ sigmaAudit163 X Ã := by
  have hb_pos : (0 : ℝ) < ((X p.j).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hj
  have hσnn := sigmaAudit163_nonneg X Ã
  have hSp := colDevSq_le185 X Ã p hip hj
  have hSq0 := colDevSq_le185 X Ã q hiq (by rw [← hpq]; exact hj)
  rw [← hpq] at hSq0
  have hSp_le : (∑ y ∈ X p.j, ((∑ x ∈ X p.i, J163 X Ã p x y) /
        ((X p.i).card : ℝ)) ^ 2) ≤
      sigmaAudit163 X Ã * ((X p.j).card : ℝ) :=
    (div_le_iff₀ hb_pos).mp hSp
  have hSq_le : (∑ y ∈ X p.j, ((∑ x ∈ X q.i, J163 X Ã q x y) /
        ((X q.i).card : ℝ)) ^ 2) ≤
      sigmaAudit163 X Ã * ((X p.j).card : ℝ) :=
    (div_le_iff₀ hb_pos).mp hSq0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (X p.j)
    (fun y => (∑ x ∈ X p.i, J163 X Ã p x y) / ((X p.i).card : ℝ))
    (fun y => (∑ x ∈ X q.i, J163 X Ã q x y) / ((X q.i).card : ℝ))
  have hprod : (∑ y ∈ X p.j, ((∑ x ∈ X p.i, J163 X Ã p x y) /
        ((X p.i).card : ℝ)) ^ 2) *
      (∑ y ∈ X p.j, ((∑ x ∈ X q.i, J163 X Ã q x y) /
        ((X q.i).card : ℝ)) ^ 2) ≤
      (sigmaAudit163 X Ã * ((X p.j).card : ℝ)) *
        (sigmaAudit163 X Ã * ((X p.j).card : ℝ)) :=
    mul_le_mul hSp_le hSq_le
      (Finset.sum_nonneg fun y _ => sq_nonneg _)
      (mul_nonneg hσnn hb_pos.le)
  have hSsq : (∑ y ∈ X p.j,
        (((∑ x ∈ X p.i, J163 X Ã p x y) / ((X p.i).card : ℝ)) *
          ((∑ x ∈ X q.i, J163 X Ã q x y) / ((X q.i).card : ℝ)))) ^ 2 ≤
      (sigmaAudit163 X Ã) ^ 2 * (((X p.j).card : ℝ)) ^ 2 := by
    have heq : (sigmaAudit163 X Ã * ((X p.j).card : ℝ)) *
        (sigmaAudit163 X Ã * ((X p.j).card : ℝ)) =
        (sigmaAudit163 X Ã) ^ 2 * (((X p.j).card : ℝ)) ^ 2 := by ring
    rw [← heq]
    exact le_trans hcs hprod
  have hle2 : (((∑ y ∈ X p.j,
        (((∑ x ∈ X p.i, J163 X Ã p x y) / ((X p.i).card : ℝ)) *
          ((∑ x ∈ X q.i, J163 X Ã q x y) / ((X q.i).card : ℝ)))) /
      ((X p.j).card : ℝ)) ^ 2) ≤ (sigmaAudit163 X Ã) ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hb_pos 2)]
    exact hSsq
  exact abs_le_of_sq_le_sq hle2 hσnn

/-! ## §5. Bonferroni summed over pasts: exact reduction, and its gap

In-tree `bonferroni176` (odd truncation) applied at each good past `u` to
the events `E_j(u) = {x : u_j + x ∈ 2Ã_last}` in `X_last`, then summed over
good pasts, shows: the averaged last step follows from the corresponding
*truncated* averaged inequality (`BonferroniAvg185`) for any `t`.
This is a genuine reduction but not a discharge: for small `t` the
truncated hypothesis is stronger than the conclusion (truncation
`≤ fibre` pointwise), for `2t+2 > k` it is the full inclusion–exclusion
identity (`inclusionExclusion176`), i.e. equivalent to the conclusion,
and at the §2 `ZMod 3` family it fails for every `t` (its LHS is
`≤ 0` there, by the same pointwise bound).  Neither `sigmaAudit163 ≤ v163`
nor density floors are shown to imply the truncated inequality for a
fixed small `t`; the pairwise controls of §4 bound only the `|S| ≤ 2`
covariance terms in its expansion.  The multi-edge content is exactly
the named input of §3. -/

/-- Summed truncated Bonferroni lower bound (level `t`) for the last step:
the `AvgLastStep185` LHS is `≤` the alternating sum over `s ≤ 2t+1` of
summed joint-complement fibre counts. -/
def BonferroniAvg185 {N k : ℕ} (X Ã : Fin (k + 1) → Finset (ZMod N)) (t : ℕ) :
    Prop :=
  (1 / 4 : ℝ) * (∏ j : Fin k,
      pairDensity X Ã (Fin.castSucc j) (Fin.last k)) *
      ((X (Fin.last k)).card : ℝ) *
      ((prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc)).card : ℝ) ≤
    ∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
      (∑ S ∈ Finset.univ.powersetCard s,
        ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          (((X (Fin.last k)).filter
            (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ))

/-- **Bonferroni reduction:** `BonferroniAvg185 X Ã t` (any `t`) implies
`AvgLastStep185 X Ã`, by `bonferroni176` summed over good pasts. -/
theorem avgLastStep185_of_bonferroniAvg185 {N k : ℕ} [NeZero N]
    (X Ã : Fin (k + 1) → Finset (ZMod N)) (t : ℕ)
    (h : BonferroniAvg185 X Ã t) : AvgLastStep185 X Ã := by
  classical
  -- Pointwise (per past) Bonferroni bound, in fibre form.
  have hb : ∀ past : Fin k → ZMod N,
      (∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
        (∑ S ∈ Finset.univ.powersetCard s,
          (((X (Fin.last k)).filter
            (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ))) ≤
        (((X (Fin.last k)).filter
          (fun x => ∀ j : Fin k,
            past j + x ∈ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
    intro past
    have h176 := bonferroni176 Finset.univ
      (fun j => Finset.univ.filter
        (fun x : ZMod N => past j + x ∈ twoMulFinset (Ã (Fin.last k))))
      (X (Fin.last k)) t
    simpa using h176
  -- Swap the truncated sum with the sum over pasts.
  have hswap :
      (∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
        (∑ S ∈ Finset.univ.powersetCard s,
          ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
            (((X (Fin.last k)).filter
              (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ))) =
        ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
          ∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
            (∑ S ∈ Finset.univ.powersetCard s,
              (((X (Fin.last k)).filter
                (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ)) := by
    calc (∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
          (∑ S ∈ Finset.univ.powersetCard s,
            ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
              (((X (Fin.last k)).filter
                (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ)))
        = ∑ s ∈ Finset.range (2 * t + 2),
            ∑ S ∈ Finset.univ.powersetCard s,
              ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
                (-1 : ℝ) ^ s *
                  (((X (Fin.last k)).filter
                    (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum]
      _ = ∑ s ∈ Finset.range (2 * t + 2),
            ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
              ∑ S ∈ Finset.univ.powersetCard s,
                (-1 : ℝ) ^ s *
                  (((X (Fin.last k)).filter
                    (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm
      _ = ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
            ∑ s ∈ Finset.range (2 * t + 2),
              ∑ S ∈ Finset.univ.powersetCard s,
                (-1 : ℝ) ^ s *
                  (((X (Fin.last k)).filter
                    (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ) :=
          Finset.sum_comm
      _ = ∑ past ∈ prodGoodTuples (X ∘ Fin.castSucc) (Ã ∘ Fin.castSucc),
            ∑ s ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ s *
              (∑ S ∈ Finset.univ.powersetCard s,
                (((X (Fin.last k)).filter
                  (fun x => ∀ j ∈ S, past j + x ∉ twoMulFinset (Ã (Fin.last k)))).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro past _
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
  unfold AvgLastStep185
  unfold BonferroniAvg185 at h
  refine le_trans h ?_
  rw [hswap]
  exact Finset.sum_le_sum fun past _ => hb past

end Sub185AvgPerIndex

end Erdos787Analytic

