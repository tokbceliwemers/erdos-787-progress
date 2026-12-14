import Erdos787Analytic.Sub242InitFirst

/-!
# Sub243: `TraceAlt242` — singleton/diagonal traces, covering range, exact remainder

Scratch only: `C:\Temp\opencode\sub243_tracealt.lean`. Built against in-tree
oleans (Sub161/Sub162/Sub168/Sub186/Sub190/Sub192/Sub196/Sub242 exist);
no in-tree file edited. Verify with
`lake env lean C:\Temp\opencode\sub243_tracealt.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What is proved here

`TraceAlt242` (Sub242, def at Sub242InitFirst.lean:461-501) is, at every
init160-shaped tuple (components (1)-(11)+(5') verbatim), the disjunction

* **first form** `|T0|²exp(−E162 ℓ)/8 ≤ P40 T0`, or
* **trace form**: `∃ Γ B Tr s D`, `Inv161 Γ0 Γ B`, `Tr ⊆ B ∩ T0` nonempty,
  `Γ.card = Γ0.card + s`, `(s:ℝ) ≤ 1000(ℓ+1)²`,
  `|T0|exp(−D) ≤ |Tr|`, `D ≤ Loss161 ℓ`,
  `exp(−(ℓ+2s)) ≤ |Tr|/|B|`, and weak-at-trace
  `(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40 Tr`, where `ℓ = ℓ160 T0`.

Two elementary traces discharge it in a large range, neither of which is
the Alt1-threshold route audited in Sub242 §1 (their bracket/threshold
obstructions do not apply to a singleton or to the diagonal `P40 ≥ |T|`):

1. **Singleton trace** (`singleton_trace243`, `traceAlt242_of_log_le_loss`):
   if `log |T0| ≤ Loss161 ℓ`, take `Γ = Γ0`, `B = Tr = {y0}` for any
   `y0 ∈ T_init`, `s = 0`, `D = log |T0|`.  `Inv161` holds with deviation
   `0` (every signed sum is constant on a singleton, and
   `devBound161 Γ0 Γ0 = 1/42`), `β_Tr = 1`, the size floor is equality
   `|T0|exp(−log|T0|) = 1`, and weak is `1/Dalt196(|Γ0|) ≤ 1 = P40{y0}`
   since `Dalt196 ≥ 256/43 > 1`.  No Alt1, no threshold, no β ≤ 1/2.
2. **Diagonal first form** (`first_of_card_le_exp243`): if
   `|T0| ≤ 8·exp(E162 ℓ)` then `|T0| ≥ |T0|²exp(−E162ℓ)/8` (rearranged)
   and `|T0| ≤ P40 T0` (`card_le_P40`), giving the first disjunct.
   Contrapositively, failure of the first form forces
   `log|T0| > E162 ℓ + log 8` (`log_card_gt_of_not_first243`).

Corollary (`traceAlt242_of_card_le_101`): every init tuple with
`|T0| ≤ 101` satisfies the `TraceAlt242` conclusion (via (2), since
`log 101 ≤ 101 ≤ Loss161 ℓ ≤ E162ℓ`-range; in fact via (1) directly).
In particular **there is no finite counterexample at small primes**
`p ≤ 101` (where `|T0| ≤ p ≤ 101`): the singleton trace always works
there because `Loss161 ℓ ≥ 2.1·10⁶` while `log|T0| ≤ log 101`.

## Exact remaining shape (not proved here)

What remains is the regime

* `log|T0| > E162 ℓ + log 8` (hence `> Loss161 ℓ`, since
  `E162 ℓ = 4·Loss161 ℓ + ℓ + 5`), and
* `P40 T0 < |T0|²exp(−E162ℓ)/8` (first form genuinely fails; this needs
  a midpoint-poor `T0` with `log|T0| ≫ ℓ⁴`, `ℓ = log(2p/|T0|)`), and
* no Bohr-cell diagonal trace as in `traceAlt242_of_cell_numeric243`
  (§8): for every `s` with `(s:ℝ) ≤ 1000(ℓ+1)²` and `4^{|Γ0|+s} < p`,
  `⌈|T0|exp(−Loss161 ℓ)⌉₊ > Dalt196(|Γ0|+s)` (the cell-fraction bound
  itself is automatic at permitted sizes by `cell_frac243`, §7, and a
  dissociated extension of the permitted size exists by
  `exists_dissociated_extension243`, §5, whenever `4^{|Γ0|+s} < p`).

The trichotomy route proposed in the task (optimal `α0 := α_T` at every
trace) does **not** close this regime as stated, for two proved reasons
recorded in §Audit below: at any aligned trace `α_T|M| = β·(|B||M|/p) ≤
(1−dev)⁻² ≤ 64/49 < 4` (Parseval, `kappa_le_of_align243`), so the
`α_T|M| ≥ 4` vacuous-uniformity threshold can never fire at an aligned
trace; and a half character `ψ ∉ M`, `ψ+ψ ∈ M` (which exists whenever
`signedSpan108 Γ` is not 2-divisible, e.g. `Γ = {γ}`, `p > 3`) violates
`α_T`-uniformity at every aligned trace (`half_violates_uniformity243`),
while the dyadic half chain (Sub148) shows such half steps can continue
for `K ≫ 1000(ℓ+1)²` steps with `α_T|M|` staying `< 4`.  Hence an
`α_T`-Alt1 induction has no termination measure from the stated inputs;
the remaining regime above is exactly where new input (first-form
geometry of `T0`, or a genuinely different trace) is needed.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases

namespace Erdos787Analytic.Sub243TraceAlt

/-! ## §0. Elementary facts: `Dalt196 ≥ 1`, `P40` of a singleton, `ℓ160 ≥ 0` -/

/-- `1 ≤ Dalt196 d` for every `d` (in fact `Dalt196 d ≥ 256/43`). -/
theorem one_le_Dalt196_243 (d : ℕ) : (1 : ℝ) ≤ Dalt196 d := by
  have h1 : (1 : ℝ) ≤ (210 * ((d : ℝ) + 1)) ^ d := by
    apply one_le_pow₀
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  unfold Dalt196
  have h := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 256 / 43 by norm_num)
  norm_num at h ⊢
  linarith [h]

/-- `P40 {y0} = 1`. -/
theorem p40_singleton243 {p : ℕ} (y0 : ZMod p) :
    P40 ({y0} : Finset (ZMod p)) = 1 := by
  have hmem : ∀ q ∈ ({y0} : Finset (ZMod p)) ×ˢ ({y0} : Finset (ZMod p)),
      q.1 + q.2 = y0 + y0 := by
    intro q hq
    rw [Finset.mem_product] at hq
    obtain ⟨h1, h2⟩ := hq
    rw [Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  unfold P40 rep40
  rw [Finset.sum_singleton, Finset.filter_true_of_mem hmem]
  simp

/-- `0 ≤ ℓ160 T0` when `0 < |T0|/p ≤ 1/2`. -/
theorem ell160_nonneg243 {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
    (hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ))
    (hαle : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 := by
  have hℓdef : Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
      = Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
  rw [hℓdef]
  apply Real.log_nonneg
  rw [one_le_div hαpos]
  linarith [hαle]

/-- `Loss161 ℓ ≥ 0`, and `Loss161 ℓ = 2100000·(ℓ+1)⁴` (definitional). -/
theorem loss161_eq243 (ℓ : ℝ) :
    Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ = 2100000 * (ℓ + 1) ^ 4 := rfl

/-! ## §1. Singleton trace: `TraceAlt242` conclusion when `log|T0| ≤ Loss161 ℓ` -/

/-- **Singleton trace** (`singleton_trace243`).  For dissociated `Γ0`,
`y0 ∈ T0`, `0 < |T0|/p ≤ 1/2`, and `log|T0| ≤ Loss161 ℓ`, the trace data
`Γ = Γ0`, `B = Tr = {y0}`, `s = 0`, `D = log|T0|` satisfies every clause
of the `TraceAlt242` existential (Sub242:490-501).  `Inv161` at deviation
`0` on the singleton; floors are equalities/`β = 1`; weak is
`1/Dalt196 ≤ 1 = P40{y0}`. -/
theorem singleton_trace243 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)} {y0 : ZMod p}
    (hdis : DissociatedSet Γ0) (hy0 : y0 ∈ T0)
    (hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ))
    (hαle : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hlog : Real.log ((T0.card : ℝ))
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) :
    ∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
      Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
      Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
      Γ.card = Γ0.card + s ∧
      (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
      (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
      D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
      Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
          + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
      (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
        ≤ ((P40 Tr : ℕ) : ℝ)) := by
  have hT0ne : T0.Nonempty := ⟨y0, hy0⟩
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hℓnn : (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    ell160_nonneg243 hαpos hαle
  refine ⟨Γ0, {y0}, {y0}, 0, Real.log ((T0.card : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Inv161 Γ0 Γ0 {y0} at deviation 0.
    refine ⟨hdis, Finset.Subset.refl Γ0, 0, le_refl 0, ?_, ?_⟩
    · rw [Erdos787Analytic.Sub161HstepDischarge.devBound161_self]
      norm_num
    · intro η _hη
      refine ⟨η y0, AddChar.norm_apply η y0, ?_⟩
      intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
  · exact Finset.Subset.refl _
  · exact Finset.singleton_subset_iff.mpr hy0
  · exact Finset.singleton_nonempty _
  · simp
  · simp only [Nat.cast_zero]
    have h1 : (0 : ℝ) ≤ (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 := by
      positivity
    linarith [h1]
  · -- Size floor with equality: |T0| * exp(-log|T0|) = 1 = |{y0}|.
    have hexp : Real.exp (-Real.log ((T0.card : ℝ))) = ((T0.card : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hcardpos]
    rw [hexp, mul_inv_cancel₀ hcardpos.ne']
    simp
  · exact hlog
  · -- β-floor: exp(-(ℓ+0)) ≤ 1 = |{y0}|/|{y0}|.
    simp only [Nat.cast_zero, mul_zero, add_zero, Finset.card_singleton,
      Nat.cast_one, div_one]
    have h := Real.exp_le_exp.mpr
      (show -(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ≤ 0 by linarith [hℓnn])
    simpa using h
  · -- Weak: (1²·(1/1))/Dalt196(|Γ0|) ≤ 1 = P40{y0}.
    rw [p40_singleton243]
    simp only [Finset.card_singleton, Nat.cast_one, div_one, one_pow, Nat.cast_one]
    have hDpos : (0 : ℝ) < Dalt196 Γ0.card := Dalt196_pos _
    have hD1 : (1 : ℝ) ≤ Dalt196 Γ0.card := one_le_Dalt196_243 _
    rw [div_le_one hDpos]
    simpa using hD1

/-! ## §2. Diagonal first form and its contrapositive -/

/-- **Diagonal first form** (`first_of_card_le_exp243`).  If
`|T0| ≤ 8·exp(E162 ℓ)` then the first-form inequality
`|T0|²exp(−E162ℓ)/8 ≤ P40 T0` holds, via `|T0| ≤ P40 T0`
(`card_le_P40`) and rearrangement. -/
theorem first_of_card_le_exp243 {p : ℕ} [Fact p.Prime]
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hcard : (T0.card : ℝ)
      ≤ 8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hexppos : (0 : ℝ) < Real.exp (Erdos787Analytic.Sub168Iteration162.E162
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := Real.exp_pos _
  have hP : (T0.card : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast card_le_P40 T0
  refine le_trans ?_ hP
  rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  rw [mul_inv_le_iff₀ hexppos]
  calc (T0.card : ℝ) ^ 2
      = (T0.card : ℝ) * (T0.card : ℝ) := by ring
    _ ≤ (T0.card : ℝ) * (8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) :=
        mul_le_mul_of_nonneg_left hcard hcardpos.le
    _ = (T0.card : ℝ) * 8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by ring

/-- **Contrapositive** (`log_card_gt_of_not_first243`): if the first form
fails at `T0`, then `E162 ℓ + log 8 < log|T0|`.  In particular the
remaining regime (first form false) has `log|T0| > E162 ℓ`. -/
theorem log_card_gt_of_not_first243 {p : ℕ} [Fact p.Prime]
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hnotfirst : ¬ ((T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ))) :
    Erdos787Analytic.Sub168Iteration162.E162
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) + Real.log 8
      < Real.log ((T0.card : ℝ)) := by
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  by_contra hcon
  push Not at hcon
  apply hnotfirst
  apply first_of_card_le_exp243 hT0ne
  have hlog8 : Real.log 8 + Erdos787Analytic.Sub168Iteration162.E162
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
      = Real.log (8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hle : Real.log ((T0.card : ℝ))
      ≤ Real.log (8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) := by
    rw [← hlog8]
    linarith [hcon]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hle

/-! ## §3. `TraceAlt242` conclusion under `log|T0| ≤ Loss161 ℓ`, and small cards -/

/-- **`traceAlt242_of_log_le_loss`**: at every init160-shaped tuple
(components (1)-(11)+(5') verbatim from Sub242's `TraceAlt242` def) with
`log|T0| ≤ Loss161 ℓ`, the `TraceAlt242` conclusion holds (right
disjunct, singleton trace). -/
theorem traceAlt242_of_log_le_loss :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      Real.log ((T0.card : ℝ))
        ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 _hpodd hT0ne hαle hdis _hspec _hspan _hcardle
    _hcentre _hphase _hβ _hαinit _hfloor _hsubB hsubT0 hne hlog
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hcardpos hpposR
  obtain ⟨y0, hy0⟩ := hne
  exact Or.inr (singleton_trace243 hdis (hsubT0 hy0) hαpos hαle hlog)

/-- **Small-card corollary** (`traceAlt242_of_card_le_101`): at every
init tuple with `|T0| ≤ 101`, the `TraceAlt242` conclusion holds.
Proof: `log|T0| ≤ |T0| ≤ 101 ≤ 2100000 ≤ Loss161 ℓ` (using `ℓ ≥ 0`),
then `traceAlt242_of_log_le_loss`.  Hence no counterexample with
`p ≤ 101` exists (there `|T0| ≤ p ≤ 101`). -/
theorem traceAlt242_of_card_le_101 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      (T0.card : ℝ) ≤ 101 →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hcard101
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hcardpos hpposR
  have hℓnn : (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    ell160_nonneg243 hαpos hαle
  have hlogle : Real.log ((T0.card : ℝ)) ≤ (T0.card : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hcardpos
    linarith [h]
  have hLossge : (2100000 : ℝ)
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) := by
    rw [loss161_eq243]
    have h1 : (1 : ℝ) ≤ (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 4 := by
      apply one_le_pow₀
      linarith [hℓnn]
    nlinarith [h1]
  have hlog : Real.log ((T0.card : ℝ))
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) := by
    linarith [hlogle, hcard101, hLossge]
  exact traceAlt242_of_log_le_loss Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan
    hcardle hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hlog

/-! ## §4. Audit of the proposed optimal-`α0` route: Parseval bound and half characters

At an aligned trace `(Γ, B, T)` (`AlignInv159 dev Γ B`, `dev ≤ 1/8`,
`T ⊆ B`), Parseval for `μ̂_B` gives `|M|·|B|/p ≤ (1−dev)⁻²`, since every
`η ∈ M = signedSpan108 Γ` has `‖μ̂_B η‖ ≥ 1−dev`.  Hence
`α_T|M| = β·(|B||M|/p) ≤ 64/49 < 4`: the threshold `α_T|M| ≥ 4` at which
`α_T`-uniformity would be vacuous (Sub186 `alt1_of_threshold186`) can
never occur at an aligned trace.  Moreover any half character
`ψ ∉ M`, `ψ+ψ ∈ M` violates `α_T`-uniformity at every such trace
(`‖μ̂_T(ψ+ψ)‖ ≥ 7/8 > α_T|M|/4`).  So the proposed induction
("Alt1(α_T) ⇒ weak; else sector/spec/half ⇒ successor") has no
termination from threshold, and the dyadic half chain of Sub148 shows
half steps can run for `K ≫ 1000(ℓ+1)²` steps. -/

set_option maxHeartbeats 800000 in
/-- Alignment lower-bounds every signed-span Fourier coefficient:
`1 − dev ≤ ‖μ̂_B η‖` for `η ∈ signedSpan108 Γ`. -/
theorem muHat_norm_ge_of_mem_signedSpan243 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)} {dev : ℝ}
    {η : AddChar (ZMod p) ℂ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hBne : B.Nonempty) (hη : η ∈ signedSpan108 Γ) :
    1 - dev ≤ ‖fourierCoeff (densityOfSubset B) η‖ := by
  obtain ⟨φ, hφ, hdevφ⟩ := hAlign η hη
  have h1 := Erdos787Analytic.Sub159AlignedTrichotomy.norm_muHat_sub_conj_le159
    hBne hφ hdevφ
  have hnormφ : ‖(starRingEnd ℂ) φ‖ = 1 := by
    rw [Complex.norm_conj]
    exact hφ
  have h3 := norm_sub_norm_le ((starRingEnd ℂ) φ)
    (fourierCoeff (densityOfSubset B) η)
  rw [hnormφ, norm_sub_rev] at h3
  linarith [h3, h1]

set_option maxHeartbeats 800000 in
/-- **Parseval κ-bound** (`kappa_le_of_align243`): at an aligned trace,
`|signedSpan108 Γ|·|B|/p ≤ 1/(1−dev)²`. -/
theorem kappa_le_of_align243 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)} {dev : ℝ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev1 : dev < 1) (hBne : B.Nonempty) :
    ((signedSpan108 Γ).card : ℝ) * (B.card : ℝ) / (p : ℝ)
      ≤ 1 / (1 - dev) ^ 2 := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have h1dev : (0 : ℝ) < 1 - dev := by linarith [hdev1]
  have hsumM : ((signedSpan108 Γ).card : ℝ) * (1 - dev) ^ 2
      ≤ ∑ ψ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ψ‖ ^ 2 := by
    calc ((signedSpan108 Γ).card : ℝ) * (1 - dev) ^ 2
        = ∑ η ∈ signedSpan108 Γ, (1 - dev) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ η ∈ signedSpan108 Γ, ‖fourierCoeff (densityOfSubset B) η‖ ^ 2 :=
          Finset.sum_le_sum fun η hη =>
            pow_le_pow_left₀ h1dev.le
              (muHat_norm_ge_of_mem_signedSpan243 hAlign hBne hη) 2
      _ ≤ ∑ ψ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ψ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun ψ _ _ => pow_nonneg (norm_nonneg _) 2)
  rw [sum_norm_sq_muHat196 hBne] at hsumM
  have h2 : ((signedSpan108 Γ).card : ℝ) * (1 - dev) ^ 2 * (B.card : ℝ)
      ≤ (p : ℝ) := (le_div_iff₀ hBpos).mp hsumM
  refine (div_le_div_iff₀ hpposR (pow_pos h1dev 2)).mpr ?_
  have heq : ((signedSpan108 Γ).card : ℝ) * (B.card : ℝ) * (1 - dev) ^ 2
      = ((signedSpan108 Γ).card : ℝ) * (1 - dev) ^ 2 * (B.card : ℝ) := by ring
  rw [heq]
  linarith [h2]

set_option maxHeartbeats 800000 in
/-- **Threshold impossible at aligned traces**:
`α_T·|M| ≤ 64/49 < 4` whenever `AlignInv159 dev Γ B` with `dev ≤ 1/8`
and `T ⊆ B`.  Hence `alt1_of_threshold186`'s hypothesis (at parameter
`α_T`) is vacuous in the aligned regime. -/
theorem alpha_mul_card_le_of_align243 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)} {dev : ℝ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (_hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hTB : T ⊆ B) (hTne : T.Nonempty) :
    ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ≤ 64 / 49 := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hBne : B.Nonempty := hTne.mono hTB
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hκ : ((signedSpan108 Γ).card : ℝ) * (B.card : ℝ) / (p : ℝ) ≤ 64 / 49 := by
    refine le_trans (kappa_le_of_align243 hAlign (by linarith [hdev8]) hBne) ?_
    have hsq : (49 : ℝ) / 64 ≤ (1 - dev) ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 7 / 8 by norm_num)
        (show (7 : ℝ) / 8 ≤ 1 - dev by linarith [hdev8]) 2
      have h2 : (7 / 8 : ℝ) ^ 2 = 49 / 64 := by norm_num
      rwa [h2] at h
    refine le_trans
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 49 / 64) hsq) ?_
    norm_num
  have hαleκ : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)
      ≤ ((signedSpan108 Γ).card : ℝ) * (B.card : ℝ) / (p : ℝ) := by
    have hTB' : (T.card : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / (p : ℝ) :=
      (div_le_div_iff_of_pos_right hpposR).mpr
        (by exact_mod_cast Finset.card_le_card hTB)
    have hmul : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)
        ≤ ((B.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) :=
      mul_le_mul_of_nonneg_right hTB' (Nat.cast_nonneg _)
    have heq2 : ((B.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)
        = ((signedSpan108 Γ).card : ℝ) * (B.card : ℝ) / (p : ℝ) := by ring
    rwa [heq2] at hmul
  exact le_trans hαleκ hκ

/-- **Half characters violate `α_T`-uniformity at every aligned trace**:
if `ψ ∉ M`, `ψ+ψ ∈ M`, then `α_T|M|/4 < ‖μ̂_T(ψ+ψ)‖`.  (In fact
`‖μ̂_T(ψ+ψ)‖ ≥ 7/8` while `α_T|M|/4 ≤ 16/49`.) -/
theorem half_violates_uniformity243 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)} {dev : ℝ}
    {ψ : AddChar (ZMod p) ℂ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hTB : T ⊆ B) (hTne : T.Nonempty)
    (_hψM : ψ ∉ signedSpan108 Γ) (h2ψM : ψ + ψ ∈ signedSpan108 Γ) :
    ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4
      < ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ := by
  have hαM := alpha_mul_card_le_of_align243 hAlign hdev0 hdev8 hTB hTne
  have hAlignT : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ T :=
    Erdos787Analytic.Sub159AlignedTrichotomy.alignInv_subset159 hTB hAlign
  have hμ := muHat_norm_ge_of_mem_signedSpan243 hAlignT hTne h2ψM
  linarith [hαM, hμ, hdev8]

/-! ## §5. Dissociated extensions: span card bound and greedy insertion -/

/-- `|signedSpan108 Γ| ≤ 4^|Γ|` (signed sums are parametrized by pairs
of subsets). -/
theorem card_signedSpan108_le_four_pow243 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) :
    (signedSpan108 Γ).card ≤ 4 ^ Γ.card := by
  have hsub : signedSpan108 Γ
      ⊆ (Γ.powerset ×ˢ Γ.powerset).image
          (fun q => (∑ γ ∈ q.1, γ) - (∑ γ ∈ q.2, γ)) := by
    intro ψ hψ
    obtain ⟨P, hP, N, hN, _hd, hξ⟩ := mem_signedSpan108.mp hψ
    rw [hξ]
    exact Finset.mem_image.mpr ⟨(P, N),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hP,
        Finset.mem_powerset.mpr hN⟩, rfl⟩
  calc (signedSpan108 Γ).card
      ≤ ((Γ.powerset ×ˢ Γ.powerset).image
          (fun q => (∑ γ ∈ q.1, γ) - (∑ γ ∈ q.2, γ))).card :=
        Finset.card_le_card hsub
    _ ≤ (Γ.powerset ×ˢ Γ.powerset).card := Finset.card_image_le
    _ = 4 ^ Γ.card := by
        rw [Finset.card_product, Finset.card_powerset, ← mul_pow]
        norm_num

/-- **Dissociated extension to prescribed size**: if
`4^(|Γ0|+s) < p` then some dissociated `Λ ⊇ Γ0` has `|Λ| = |Γ0|+s`.
(Greedy insertion of characters outside the signed span, using
`|span| ≤ 4^|Λ| < p` at each step and
`dissociated_insert_of_notMem_signedSpan143`.) -/
theorem exists_dissociated_extension243 {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (hdis0 : DissociatedSet Γ0) (s : ℕ)
    (hbound : (4 : ℕ) ^ (Γ0.card + s) < p) :
    ∃ Λ : Finset (AddChar (ZMod p) ℂ),
      DissociatedSet Λ ∧ Γ0 ⊆ Λ ∧ Λ.card = Γ0.card + s := by
  have key : ∀ k : ℕ, k ≤ s → ∃ Λ : Finset (AddChar (ZMod p) ℂ),
      DissociatedSet Λ ∧ Γ0 ⊆ Λ ∧ Λ.card = Γ0.card + k := by
    intro k
    induction k with
    | zero =>
      intro _hk
      exact ⟨Γ0, hdis0, Finset.Subset.refl Γ0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Λ, hdisΛ, hΓ0Λ, hΛcard⟩ := ih (by omega)
      have hspanlt : (signedSpan108 Λ).card < p := by
        have h1 : (signedSpan108 Λ).card ≤ 4 ^ Λ.card :=
          card_signedSpan108_le_four_pow243 Λ
        have h2 : (4 : ℕ) ^ Λ.card < p := by
          rw [hΛcard]
          refine lt_trans ?_ hbound
          apply Nat.pow_lt_pow_right (by norm_num)
          omega
        omega
      obtain ⟨χ, hχ⟩ : ∃ χ : AddChar (ZMod p) ℂ, χ ∉ signedSpan108 Λ := by
        by_contra hcon
        push Not at hcon
        have huniv : signedSpan108 Λ = Finset.univ :=
          Finset.eq_univ_of_forall hcon
        have hcard : Fintype.card (AddChar (ZMod p) ℂ) = p := by
          rw [AddChar.card_eq, ZMod.card p]
        have h3 : (signedSpan108 Λ).card
            = Fintype.card (AddChar (ZMod p) ℂ) := by
          rw [huniv, Finset.card_univ]
        omega
      have hχΛ : χ ∉ Λ := fun hχΛ =>
        hχ (Erdos787Analytic.Sub143TracedTrichotomy.subset_signedSpan108143
          Λ hχΛ)
      refine ⟨insert χ Λ,
        Erdos787Analytic.Sub143TracedTrichotomy.dissociated_insert_of_notMem_signedSpan143
          hdisΛ hχ,
        hΓ0Λ.trans (Finset.subset_insert χ Λ), ?_⟩
      rw [Finset.card_insert_of_notMem hχΛ, hΛcard]
      omega
  exact key s le_rfl

/-! ## §6. Bohr-cell traces: alignment, deviation budget, translate averaging -/

/-- The cell deviation `|Λ|·ρ0160 Λ ≤ 1/42 ≤ devBound161 Γ0 Λ`
(`devBound161 ≥ 1/42` since its second term is nonnegative). -/
theorem card_mul_rho0160_le_devBound243 {p : ℕ} [Fact p.Prime]
    {Γ0 Λ : Finset (AddChar (ZMod p) ℂ)} :
    (Λ.card : ℝ) * Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ
      ≤ Erdos787Analytic.Sub161HstepDischarge.devBound161 Γ0 Λ := by
  have hle42 : (Λ.card : ℝ) * Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ
      ≤ 1 / 42 := by
    have hr : Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ
        = 1 / (42 * ((Λ.card : ℝ) + 1)) := rfl
    rw [hr, mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ)
      < 42 * ((Λ.card : ℝ) + 1))]
    have hdnn : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
    linarith [hdnn]
  refine le_trans hle42 ?_
  unfold Erdos787Analytic.Sub161HstepDischarge.devBound161
  have hterm : (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0
      * (1 - (1 / 2 : ℝ) ^ (Λ.card - Γ0.card)) := by
    apply mul_nonneg (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Γ0)
    have hpow : (1 / 2 : ℝ) ^ (Λ.card - Γ0.card) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hpow]
  linarith [hterm]

/-- **Cell alignment**: a translate `x + bohrSet Λ (rho0160 Λ)` is
aligned for `Λ` at deviation `|Λ|·rho0160 Λ` (signed sums deviate by at
most `|Λ|ρ` on the Bohr set, `norm_sub_one_le_of_mem_signedSpan108`). -/
theorem align_cell243 {p : ℕ} [Fact p.Prime]
    {Λ : Finset (AddChar (ZMod p) ℂ)} {x : ZMod p} :
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      ((Λ.card : ℝ) * Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) Λ
      ((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image
        (fun b => x + b)) := by
  intro η hη
  refine ⟨η x, AddChar.norm_apply η x, ?_⟩
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hdev := Erdos787Analytic.Sub108LocalizedGamma.norm_sub_one_le_of_mem_signedSpan108
    (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Λ) hη hb
  have heq : η x * η b - η x = η x * (η b - 1) := by ring
  rw [AddChar.map_add_eq_mul, heq, norm_mul, AddChar.norm_apply, one_mul]
  exact hdev

/-- **Translate averaging**: some translate of any `U ⊆ ZMod p` meets
`T0` in at least the average `|T0||U|/p` points.  Double counting:
`Σ_x |T0 ∩ (x+U)| = |T0||U|` since each `y ∈ T0` lies in exactly `|U|`
translates. -/
theorem exists_cell_translate243 {p : ℕ} [Fact p.Prime]
    {T0 : Finset (ZMod p)} {Λ : Finset (AddChar (ZMod p) ℂ)} :
    ∃ x : ZMod p,
      (T0.card : ℝ)
          * ((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).card : ℝ)
          / (p : ℝ)
        ≤ ((T0 ∩ (bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image
            (fun b => x + b)).card : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  set U : Finset (ZMod p) :=
    bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) with hUdef
  have hcardx : ∀ x : ZMod p,
      (T0 ∩ U.image (fun b => x + b)).card
        = ∑ y ∈ T0, (if y - x ∈ U then 1 else 0) := by
    intro x
    have hset : T0 ∩ U.image (fun b => x + b)
        = T0.filter (fun y => y - x ∈ U) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hyT, b, hb, hbx⟩
        refine ⟨hyT, ?_⟩
        have e : x + b - x = b := by abel
        rw [← hbx, e]
        exact hb
      · rintro ⟨hyT, hyU⟩
        refine ⟨hyT, y - x, hyU, by abel⟩
    rw [hset, Finset.card_filter]
  have hinner : ∀ y : ZMod p,
      (∑ x ∈ Finset.univ, (if y - x ∈ U then (1 : ℕ) else 0)) = U.card := by
    intro y
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun x _ => y - x) (fun x hx => ?_) (fun a _ b _ hab => ?_)
      (fun b hb => ?_)
    · exact (Finset.mem_filter.mp hx).2
    · have ea : a = y - (y - a) := by abel
      have eb : b = y - (y - b) := by abel
      rw [ea, eb, hab]
    · refine ⟨y - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      have e : y - (y - b) = b := by abel
      rw [e]
      exact hb
  have hsumN : (∑ x : ZMod p, (T0 ∩ U.image (fun b => x + b)).card)
      = T0.card * U.card := by
    calc (∑ x : ZMod p, (T0 ∩ U.image (fun b => x + b)).card)
        = ∑ x ∈ Finset.univ, ∑ y ∈ T0, (if y - x ∈ U then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun x _ => hcardx x
      _ = ∑ y ∈ T0, ∑ x ∈ Finset.univ, (if y - x ∈ U then (1 : ℕ) else 0) :=
          Finset.sum_comm
      _ = ∑ _y ∈ T0, U.card :=
          Finset.sum_congr rfl fun y _ => hinner y
      _ = T0.card * U.card := by
          simp [Finset.sum_const]
  have hsumR : (∑ x : ZMod p, ((T0 ∩ U.image (fun b => x + b)).card : ℝ))
      = (T0.card : ℝ) * (U.card : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsumN
    push_cast at h
    exact h
  by_contra hcon
  push Not at hcon
  have hlt : (∑ x : ZMod p, ((T0 ∩ U.image (fun b => x + b)).card : ℝ))
      < ∑ _x ∈ Finset.univ,
          ((T0.card : ℝ) * (U.card : ℝ) / (p : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun x _hx => hcon x)
  have hconst : (∑ _x ∈ (Finset.univ : Finset (ZMod p)),
        ((T0.card : ℝ) * (U.card : ℝ) / (p : ℝ)))
      = (T0.card : ℝ) * (U.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card p]
    rw [mul_div_cancel₀ _ hpposR.ne']
  rw [hconst, hsumR] at hlt
  exact absurd hlt (lt_irrefl _)

/-! ## §7. Cell fraction at permitted sizes: `exp(−Loss) ≤ (ρ0160 Λ/10)^|Λ|` -/

/-- **Cell fraction bound** (`cell_frac243`).  For `ℓ ≥ 0` and
`|Λ| ≤ 8ℓ + 1000(ℓ+1)²` (the permitted TraceAlt size range),
`exp(−Loss161 ℓ) ≤ ((rho0160 Λ)/10)^|Λ|`.  Proof:
`|Λ|·log(420(|Λ|+1)) ≤ 1008(ℓ+1)²·16(ℓ+1) ≤ 16128(ℓ+1)⁴ ≤ Loss161 ℓ`,
using `log(420(|Λ|+1)) ≤ log423780 + 2log(ℓ+1) ≤ 14 + 2ℓ ≤ 16(ℓ+1)`. -/
theorem cell_frac243 {p : ℕ} [Fact p.Prime]
    {Λ : Finset (AddChar (ZMod p) ℂ)} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hd : (Λ.card : ℝ) ≤ 8 * ℓ + 1000 * (ℓ + 1) ^ 2) :
    Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ))
      ≤ ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10) ^ Λ.card := by
  have hdnn : (0 : ℝ) ≤ (Λ.card : ℝ) := Nat.cast_nonneg _
  have hℓ1sq : (1 : ℝ) ≤ (ℓ + 1) ^ 2 := by
    have h : (1 : ℝ) ≤ ℓ + 1 := by linarith [hℓ]
    nlinarith [h, sq_nonneg (ℓ + 1)]
  have hℓle : ℓ ≤ (ℓ + 1) ^ 2 := by nlinarith [sq_nonneg ℓ, hℓ]
  have hd1008 : (Λ.card : ℝ) ≤ 1008 * (ℓ + 1) ^ 2 := by linarith [hd, hℓle]
  have hd1 : (Λ.card : ℝ) + 1 ≤ 1009 * (ℓ + 1) ^ 2 := by linarith [hd1008, hℓ1sq]
  have hXpos : (0 : ℝ) < 420 * ((Λ.card : ℝ) + 1) := by positivity
  have h420 : 420 * ((Λ.card : ℝ) + 1) ≤ 423780 * (ℓ + 1) ^ 2 := by
    linarith [hd1]
  have hlog423780 : Real.log 423780 ≤ 14 := by
    calc Real.log 423780 ≤ Real.log ((2 : ℝ) ^ 19) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 19 * Real.log 2 := by
          rw [Real.log_pow]
          norm_num
      _ ≤ 14 := by linarith [Real.log_two_lt_d9]
  have hlogℓ1 : Real.log (ℓ + 1) ≤ ℓ := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ℓ + 1 by linarith [hℓ])
    linarith [h]
  have hlogle : Real.log (420 * ((Λ.card : ℝ) + 1)) ≤ 16 * (ℓ + 1) := by
    have h1 : Real.log (420 * ((Λ.card : ℝ) + 1)) ≤ Real.log (423780 * (ℓ + 1) ^ 2) :=
      Real.log_le_log hXpos h420
    have h2 : Real.log (423780 * (ℓ + 1) ^ 2)
        = Real.log 423780 + 2 * Real.log (ℓ + 1) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith [hℓ] : (ℓ + 1) ≠ 0)),
        Real.log_pow]
      norm_num
    linarith [h1, h2.le, hlog423780, hlogℓ1, hℓ]
  have hlognn : (0 : ℝ) ≤ Real.log (420 * ((Λ.card : ℝ) + 1)) :=
    Real.log_nonneg (by linarith [hdnn])
  have hlogprod : (Λ.card : ℝ) * Real.log (420 * ((Λ.card : ℝ) + 1))
      ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ := by
    rw [loss161_eq243]
    calc (Λ.card : ℝ) * Real.log (420 * ((Λ.card : ℝ) + 1))
        ≤ (1008 * (ℓ + 1) ^ 2) * (16 * (ℓ + 1)) :=
          mul_le_mul hd1008 hlogle hlognn (by positivity)
      _ = 16128 * (ℓ + 1) ^ 3 := by ring
      _ ≤ 16128 * (ℓ + 1) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [hℓ] : (1 : ℝ) ≤ ℓ + 1)
              (by norm_num : 3 ≤ 4)) (by norm_num)
      _ ≤ 2100000 * (ℓ + 1) ^ 4 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hr : Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ
      = 1 / (42 * ((Λ.card : ℝ) + 1)) := rfl
  have heq1 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10
      = 1 / (420 * ((Λ.card : ℝ) + 1)) := by
    rw [hr, div_div]
    congr 1
    ring
  have heq2 : (1 / (420 * ((Λ.card : ℝ) + 1))) ^ Λ.card
      = Real.exp (-((Λ.card : ℝ) * Real.log (420 * ((Λ.card : ℝ) + 1)))) := by
    rw [show (-((Λ.card : ℝ) * Real.log (420 * ((Λ.card : ℝ) + 1))))
        = (Λ.card : ℝ) * (-Real.log (420 * ((Λ.card : ℝ) + 1))) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hXpos, one_div]
  rw [heq1, heq2]
  exact Real.exp_le_exp.mpr (by linarith [hlogprod])

/-! ## §8. Bohr-cell diagonal trace and its numeric form -/

set_option maxHeartbeats 1600000 in
/-- **Bohr-cell diagonal trace** (`traceAlt242_of_cell243`).  At every
init tuple, given dissociated `Λ ⊇ Γ0` with `|Λ| = |Γ0|+s`,
`(s:ℝ) ≤ 1000(ℓ+1)²`, the cell fraction
`exp(−Loss) ≤ ((rho0160 Λ)/10)^|Λ|`, and
`⌈|T0|exp(−Loss)⌉₊ ≤ Dalt196(|Λ|)`, the `TraceAlt242` conclusion holds
(right disjunct): take `x` from translate averaging
(`exists_cell_translate243`), `Tr' ⊆ T0 ∩ (x + bohrSet Λ (rho0160 Λ))`
of size `⌈|T0|exp(−Loss)⌉₊`, `B = Tr'`, `Γ = Λ`, `D = Loss161 ℓ`.
Alignment of `Λ` on `Tr'` is by `align_cell243` restricted to the
subset, at deviation `|Λ|·rho0160 Λ ≤ devBound161 Γ0 Λ`
(`card_mul_rho0160_le_devBound243`); weak is diagonal
(`P40 Tr' ≥ |Tr'| ≥ |Tr'|²/Dalt196(|Λ|)`). -/
theorem traceAlt242_of_cell243 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      ∀ (Λ : Finset (AddChar (ZMod p) ℂ)) (s : ℕ),
        DissociatedSet Λ → Γ0 ⊆ Λ → Λ.card = Γ0.card + s →
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 →
        Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))
          ≤ ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10) ^ Λ.card →
        ((⌈(T0.card : ℝ) * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))⌉₊ : ℝ))
          ≤ Dalt196 Λ.card →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 _hpodd hT0ne hαle _hdis _hspec _hspan _hcardle
    _hcentre _hphase _hβ _hαinit _hfloor _hsubB _hsubT0 _hne
    Λ s hΛdis hΓ0Λ hΛcard hs hfrac hm1
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hcardpos hpposR
  have hℓnn : (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    ell160_nonneg243 hαpos hαle
  set ℓ : ℝ := Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 with hℓdef
  set L : ℝ := Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ with hLdef
  obtain ⟨x, hxavg⟩ := exists_cell_translate243 (T0 := T0) (Λ := Λ)
  -- Bohr lower bound for the cell.
  have hρle2 : Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ ≤ 2 := by
    have h := Erdos787Analytic.Sub160AlignedIteration.rho0160_le_one_div_42 Λ
    linarith [h]
  have hBohr : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10)
        ^ Λ.card) * (p : ℝ)
      ≤ ((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).card : ℝ) := by
    have h := pow_card_mul_le_card_bohrSet (Γ := Λ)
      (ρ := Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)
      (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Λ) hρle2
    rwa [ZMod.card p] at h
  have hfrac' : ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10)
        ^ Λ.card
      ≤ ((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).card : ℝ)
        / (p : ℝ) := (le_div_iff₀ hpposR).mpr hBohr
  have hfull : (T0.card : ℝ) * Real.exp (-L)
      ≤ ((T0 ∩ (bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image
          (fun b => x + b)).card : ℝ) := by
    calc (T0.card : ℝ) * Real.exp (-L)
        ≤ (T0.card : ℝ) * (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ) / 10)
            ^ Λ.card) :=
          mul_le_mul_of_nonneg_left hfrac hcardpos.le
      _ ≤ (T0.card : ℝ)
            * (((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).card : ℝ)
              / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac' hcardpos.le
      _ = (T0.card : ℝ)
            * ((bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).card : ℝ)
            / (p : ℝ) := by rw [mul_div_assoc]
      _ ≤ ((T0 ∩ (bohrSet Λ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image
            (fun b => x + b)).card : ℝ) := hxavg
  set m1 : ℕ := ⌈(T0.card : ℝ) * Real.exp (-L)⌉₊ with hm1def
  have hm1le : m1 ≤ (T0 ∩ (bohrSet Λ
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image
        (fun b => x + b)).card :=
    Nat.ceil_le.mpr hfull
  obtain ⟨Tr', hTr'sub, hTr'card⟩ := Finset.exists_subset_card_eq hm1le
  have hm1pos : 0 < m1 :=
    Nat.ceil_pos.mpr (mul_pos hcardpos (Real.exp_pos _))
  have hTr'posR : (0 : ℝ) < (Tr'.card : ℝ) := by
    rw [hTr'card]
    exact_mod_cast hm1pos
  have hTr'T0 : Tr' ⊆ T0 :=
    hTr'sub.trans Finset.inter_subset_left
  have hTr'cell : Tr' ⊆ (bohrSet Λ
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ)).image (fun b => x + b) :=
    hTr'sub.trans Finset.inter_subset_right
  refine Or.inr ⟨Λ, Tr', Tr', s, L, ?_, Finset.Subset.refl Tr', hTr'T0, ?_,
    hΛcard, hs, ?_, le_refl L, ?_, ?_⟩
  · -- Inv161 Γ0 Λ Tr' at deviation |Λ|·ρ0160 Λ.
    refine ⟨hΛdis, hΓ0Λ, (Λ.card : ℝ)
      * Erdos787Analytic.Sub160AlignedIteration.rho0160 Λ, ?_, ?_, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Λ)
    · exact card_mul_rho0160_le_devBound243
    · exact Erdos787Analytic.Sub159AlignedTrichotomy.alignInv_subset159
        hTr'cell align_cell243
  · exact Finset.card_pos.mp (by rw [hTr'card]; exact hm1pos)
  · -- Size floor: |T0|exp(-L) ≤ m1 = |Tr'|.
    rw [hTr'card]
    exact Nat.le_ceil _
  · -- β-floor: β = 1.
    have hβ1 : (Tr'.card : ℝ) / (Tr'.card : ℝ) = 1 :=
      div_self hTr'posR.ne'
    rw [hβ1]
    have h := Real.exp_le_exp.mpr
      (show -(ℓ + 2 * (s : ℝ)) ≤ 0 by
        have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        linarith [hℓnn, hsnn])
    simpa using h
  · -- Weak by diagonal: |Tr'|²/Dalt196(|Λ|) ≤ |Tr'| ≤ P40 Tr'.
    have hDpos : (0 : ℝ) < Dalt196 Λ.card := Dalt196_pos _
    have hm1R : ((m1 : ℝ)) ≤ Dalt196 Λ.card := hm1
    have hstep1 : ((Tr'.card : ℝ) ^ 2 * ((Tr'.card : ℝ) / (Tr'.card : ℝ)))
          / Dalt196 Λ.card ≤ (Tr'.card : ℝ) := by
      rw [div_self hTr'posR.ne', mul_one, div_le_iff₀ hDpos, hTr'card, pow_two]
      exact mul_le_mul_of_nonneg_left hm1R (Nat.cast_nonneg _)
    refine le_trans hstep1 ?_
    exact_mod_cast card_le_P40 Tr'

set_option maxHeartbeats 1600000 in
/-- **Numeric cell trace** (`traceAlt242_of_cell_numeric243`): the cell
trace at maximum permitted size.  Given `s` with
`(s:ℝ) ≤ 1000(ℓ+1)²`, `4^(|Γ0|+s) < p` (so a dissociated extension
`Λ` exists by `exists_dissociated_extension243`), and
`⌈|T0|exp(−Loss)⌉₊ ≤ Dalt196(|Γ0|+s)`, the `TraceAlt242` conclusion
holds.  The cell-fraction hypothesis is discharged by `cell_frac243`
using component (4) `|Γ0| ≤ 8ℓ`. -/
theorem traceAlt242_of_cell_numeric243 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      ∀ (s : ℕ),
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 →
        (4 : ℕ) ^ (Γ0.card + s) < p →
        ((⌈(T0.card : ℝ) * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))⌉₊ : ℝ))
          ≤ Dalt196 (Γ0.card + s) →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne s hs h4p hm1
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardpos : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hcardpos hpposR
  have hℓnn : (0 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    ell160_nonneg243 hαpos hαle
  obtain ⟨Λ, hΛdis, hΓ0Λ, hΛcard⟩ :=
    exists_dissociated_extension243 Γ0 hdis s h4p
  have hdΛ : (Λ.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 := by
    have heq : (Λ.card : ℝ) = (Γ0.card : ℝ) + (s : ℝ) := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hΛcard
    linarith [heq, hcardle, hs]
  have hfrac := cell_frac243 hℓnn hdΛ
  have hm1Λ : ((⌈(T0.card : ℝ) * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))⌉₊ : ℝ))
      ≤ Dalt196 Λ.card := by
    rw [hΛcard]
    exact hm1
  exact traceAlt242_of_cell243 Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan
    hcardle hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne
    Λ s hΛdis hΓ0Λ hΛcard hs hfrac hm1Λ

/-! ## §9. Combined sufficient conditions and the exact remaining shape -/

set_option maxHeartbeats 1600000 in
/-- **Combined sufficient conditions** (`traceAlt242_of_checks243`): at
every init tuple, the `TraceAlt242` conclusion holds provided any one of
(i) `log|T0| ≤ Loss161 ℓ` (singleton trace, §3),
(ii) `|T0| ≤ 8·exp(E162 ℓ)` (diagonal first form, §2), or
(iii) `∃ s ≤ 1000(ℓ+1)²` (real bound) with `4^(|Γ0|+s) < p` and
`⌈|T0|exp(−Loss)⌉₊ ≤ Dalt196(|Γ0|+s)` (Bohr-cell diagonal trace, §8;
the cell fraction is automatic by `cell_frac243`).
The complement — `log|T0| > E162ℓ + log 8` (by
`log_card_gt_of_not_first243` applied contrapositively to (ii) when the
first form fails), `⌈|T0|e^{−Loss}⌉₊ > Dalt196(|Γ0|+s)` for all permitted
`s` with `4^(|Γ0|+s) < p`, and `P40 T0 < |T0|²e^{−E162ℓ}/8` — is the
exact remaining shape for `TraceAlt242` not discharged here. -/
theorem traceAlt242_of_checks243 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
        (T0 : Finset (ZMod p)),
      Odd p →
      T0.Nonempty →
      ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
      DissociatedSet Γ0 →
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) →
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
      (T0.card : ℝ)
        * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
      (Real.log ((T0.card : ℝ))
        ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
      ∨ (T0.card : ℝ)
        ≤ 8 * Real.exp (Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
      ∨ (∃ s : ℕ,
          (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
          (4 : ℕ) ^ (Γ0.card + s) < p ∧
          ((⌈(T0.card : ℝ) * Real.exp (-(Erdos787Analytic.Sub161HstepDischarge.Loss161
              (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))⌉₊ : ℝ))
            ≤ Dalt196 (Γ0.card + s))) →
      (((T0.card : ℝ) ^ 2 *
          Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((P40 T0 : ℕ) : ℝ)) ∨
      (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
        Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
        Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
        Γ.card = Γ0.card + s ∧
        (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
        (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
        D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
            + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
        (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
          ≤ ((P40 Tr : ℕ) : ℝ)))) := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hcheck
  rcases hcheck with hlog | hcard | ⟨s, hs, h4p, hm1⟩
  · exact traceAlt242_of_log_le_loss Γ0 z0 T0 hpodd hT0ne hαle hdis hspec hspan
      hcardle hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hlog
  · exact Or.inl (first_of_card_le_exp243 hT0ne hcard)
  · exact traceAlt242_of_cell_numeric243 Γ0 z0 T0 hpodd hT0ne hαle hdis hspec
      hspan hcardle hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne s hs h4p hm1

end Erdos787Analytic.Sub243TraceAlt

#print axioms Erdos787Analytic.Sub243TraceAlt.one_le_Dalt196_243
#print axioms Erdos787Analytic.Sub243TraceAlt.p40_singleton243
#print axioms Erdos787Analytic.Sub243TraceAlt.ell160_nonneg243
#print axioms Erdos787Analytic.Sub243TraceAlt.singleton_trace243
#print axioms Erdos787Analytic.Sub243TraceAlt.first_of_card_le_exp243
#print axioms Erdos787Analytic.Sub243TraceAlt.log_card_gt_of_not_first243
#print axioms Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_log_le_loss
#print axioms Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_card_le_101
#print axioms Erdos787Analytic.Sub243TraceAlt.muHat_norm_ge_of_mem_signedSpan243
#print axioms Erdos787Analytic.Sub243TraceAlt.kappa_le_of_align243
#print axioms Erdos787Analytic.Sub243TraceAlt.alpha_mul_card_le_of_align243
#print axioms Erdos787Analytic.Sub243TraceAlt.half_violates_uniformity243
#print axioms Erdos787Analytic.Sub243TraceAlt.card_signedSpan108_le_four_pow243
#print axioms Erdos787Analytic.Sub243TraceAlt.exists_dissociated_extension243
#print axioms Erdos787Analytic.Sub243TraceAlt.card_mul_rho0160_le_devBound243
#print axioms Erdos787Analytic.Sub243TraceAlt.align_cell243
#print axioms Erdos787Analytic.Sub243TraceAlt.exists_cell_translate243
#print axioms Erdos787Analytic.Sub243TraceAlt.cell_frac243
#print axioms Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_cell243
#print axioms Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_cell_numeric243
#print axioms Erdos787Analytic.Sub243TraceAlt.traceAlt242_of_checks243
