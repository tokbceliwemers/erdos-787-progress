import Erdos787Analytic.Sub349Ex73Adj

open Erdos787Analytic
open Erdos787Analytic.Sub349Ex73Adj
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub281Km6

namespace Erdos787Analytic.Sub373AuditRepair

/-- Empty set is nice at every δ (all clauses vacuous or density 0). -/
theorem nice_empty (δ : ℝ) (N : Fin 1 → ℕ)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    (hinj : Function.Injective N) :
    IsNice810 δ N (∅ : Finset (Fin 1 → ℤ)) := by
  refine ⟨hprime, hinj, Finset.empty_subset _, ?_, ?_, ?_⟩
  · intro x hx
    exact absurd hx (Finset.notMem_empty x)
  · simp [density261]
  · intro z hz
    exact absurd hz (Finset.notMem_empty z)

/-- `hRepairAdjusted275` (Sub349 form, the Sub361 `hRepairAdjusted275` field
type) is FALSE: at `r=1, N=3, δ=10, A₀=∅, m'=2 ≤ shrunkM265 10 3 = 2`, the
conclusion would need `9 = 4*2+1 ≤ δ'*3` with `δ' ≤ 1/2`, impossible. -/
theorem not_hRepairAdjusted275 : ¬ hRepairAdjusted275 := by
  intro h
  have hnice : IsNice810 (10 : ℝ) (fun _ : Fin 1 => 3) (∅ : Finset (Fin 1 → ℤ)) := by
    apply nice_empty
    · intro i; exact ⟨by norm_num, by norm_num⟩
    · intro a b _
      fin_cases a <;> fin_cases b <;> rfl
  have hm' : ∀ i : Fin 1, (fun _ : Fin 1 => 2) i ≤ shrunkM265 (10 : ℝ) (fun _ : Fin 1 => 3) i := by
    intro i
    show 2 ≤ ⌊(10 : ℝ) * 3 / 12⌋₊
    norm_num
  obtain ⟨v, M, δ', _hδ'pos, hδ'le, hmargin, -, -, -, -, -, -, -⟩ :=
    h hnice hm'
  have h0 := hmargin 0
  norm_num at h0
  linarith

#print axioms Erdos787Analytic.Sub373AuditRepair.not_hRepairAdjusted275

end Erdos787Analytic.Sub373AuditRepair
