import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub224: closing `hHyp223` at `r=1` for large `τ₁`, exact reduction for general `r`

Scratch only: `C:\Temp\opencode\sub224_closeavg.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub224_closeavg.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Erdos787Analytic.Sub223AvgPairEighth` (built olean; Sub223's
identities `Σ_{univ^r}pair = Σ_d B(d)A(d)^r`, `ΣB = midRepSum44 S =
2|S|·tau1Canon S`, weighted transfer `sum_pair_div_ge223`, pairwise
split `sum_pair_good_ge_const223`), `Sub220TripleTau` (`AvgPairEighth220`)
and `Sub214OffDiag` (built oleans present).

## Verdict

`hHyp223` in the `M = |S|` form
`Σ_{good_r}pair(E_y) ≥ (1/8)·α·τ(r)·#good_r·|S|`
(Sub223 `avgPairEighth220_of_sum_pair_ge_card223`) is **proved at
`r = 1` under the explicit large-`τ₁` hypothesis**
`τ₁ ≥ |S|/3 + α|S|/48` (`hHyp223_r1_of_large_tau224`, hence the level-1
`AvgPairEighth` inequality `avgPairEighth_level1_of_large_tau224`), by:

* `Q₁ := Σ_{t∈S}pair(E_{(t)}) = Σ_{(a,b):a+b∈2S}|E_a∩E_b|`
  (`Q1_eq_sum_T224`), inclusion–exclusion
  `|E_a∩E_b| ≥ |E_a|+|E_b|-|S|` summed over pairs gives
  `Q₁ ≥ 2R₂ - midRep·|S|` (`Q1_ge223`/`Q1_ge223'`), where
  `R₂ = Σ_{t∈S}|E_t|² ≥ midRep²/|S|` (Cauchy, `R2_ge223`) and
  `midRep = 2τ₁|S|` (Sub223), so `Q₁ ≥ 2τ₁|S|(4τ₁-|S|)`;
* threshold split over `t∈S` (Sub223 `sum_pair_good_ge_const223` at
  `s=0` + `Σ_{goodTuples_1}|E| = midRep`, `sum_goodTuples1_card_eq223`):
  `Σ_{good_1}pair ≥ Q₁ - τ₁·midRep ≥ 2τ₁|S|(3τ₁-|S|)`;
* `τ₁ ≥ |S|/3 + α|S|/48` turns this into `≥ ατ₁|S|²/8 ≥
  (1/8)ατ₁#good_1|S|` using `#good_1 ≤ |S|$ (Sub214).

No `InitFirstOrWeak196` is used (`τ₁ = tau1Canon S > 0` from
`S` nonempty; `midRep = 2|S|τ₁` is definitional via Sub223).

**Coverage / limits (honest):** the large-`τ₁` case is narrow:
subgroup-like `S` (`τ₁/|S| = 1/2`) is covered, but interval
(`τ₁/|S| ≈ 1/4`, numerics `sub223_numeric2.py`: `τ₁=12.5, |S|=50`)
and periodic999 (`τ₁/|S| ≈ 0.28`) are **not**. For general `r` the
proved reduction (`sum_pair_good_ge_Q1224`)
`Σ_{good_r}pair ≥ Q₁ - τ(r)|S|^{r+1}` (Sub223 constant-tuple bound +
`Σ_{pairwise}|E| ≤ Σ_{univ}|E| = |S|^{r+1}`, Sub214) reduces
`AvgPairEighth220` to the exact remaining inequality
`Q₁ ≥ τ(r)|S|^{r+1} + ατ(r)#good_r|S|/8`
(`avgPairEighth220_of_Q1_ge224`), which is **false as a sufficient
condition at `r ≥ 2` at produced scale** (constant tuples lose the
factor `N_r(T_{a,b})/|T_{a,b}|`): interval, `r=2`: `Q₁≈L³/4` vs
needed `ατ(2)#good_2·L/8 ≈ L⁵/(128KN)`, ratio `αL/(32K) ≫ 1` at
produced scale (`L=|S| ≥ exp(kf^13/1024·(log terms))` from
`oneThirteenthThreshold`, `K = 8exp(363kf)`). So for `r ≥ 2` the
missing input is a lower bound on the full clique counts
`N_r(T_{a,b}) = #{pairwise tuples in T_{a,b}}`, not on `Q₁`.

Also proved: the diagonal case `α·τ(r) ≤ 8` at any level
(`avgPairEighth_level_of_alpha_tau_le224`, Sub214 per-fibre
`pair/|E| ≥ 1`).

So `AvgPairEighth220` at produced tuples, levels `1 ≤ r < kf`, is
**not** proved in full here; level `1` is proved under
`τ₁ ≥ |S|/3 + α|S|/48`, all levels are reduced to the displayed
`Q₁` inequality (sufficient, and false as stated for `r ≥ 2` — the
sharp remaining input is the clique-count bound in the header), and
the small-`ατ(r)` case is proved unconditionally.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub223AvgPairEighth
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub224CloseAvg

set_option maxRecDepth 8192

/-! ## §1. Level-1 fibres, pair count of pairs -/

/-- Membership in a level-1 fibre, first form. -/
theorem mem_Efib223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a x : ZMod N) :
    x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
      ↔ x ∈ S ∧ a + x ∈ Sub38ExtensionEnergy.twoS38 S := by
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨hxS, hall⟩
    exact ⟨hxS, hall 0⟩
  · rintro ⟨hxS, hall⟩
    exact ⟨hxS, fun _ => hall⟩

/-- Level-1 fibre as a filter, and its cardinality as an indicator sum. -/
theorem Efib223_eq_filter {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a : ZMod N) :
    Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
      = S.filter (fun x => a + x ∈ Sub38ExtensionEnergy.twoS38 S) := by
  ext x
  rw [mem_Efib223, Finset.mem_filter]

/-- Level-0 pair energy is the number of pairs with sum in `2S`. -/
theorem pairEnergy_zero_eq_card_pairs223 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (y : Fin 0 → ZMod N) :
    Sub38ExtensionEnergy.pairEnergy38 S 0 y
      = ((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card := by
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [Sub38ExtensionEnergy.extSet38_zero]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact exists_mem_twoS223 S p.1 p.2

/-- `Σ_{t∈S}|E_{(t)}| = midRepSum44 S` (odd `N`): both sides count pairs
`(t,a)∈S²` with `t+a∈2S`. -/
theorem sum_card_Efib_eq_midRep223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = Sub44Propagation.midRepSum44 S := by
  classical
  have hcard : ∀ t : ZMod N,
      (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card
        = ∑ a ∈ S, (if t + a ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0) := by
    intro t
    rw [Efib223_eq_filter, Finset.card_filter]
  have hnat : (∑ t ∈ S, (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card)
      = ((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun t _ => hcard t)
  have hc1 : (((∑ t ∈ S, (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℕ)) : ℝ)
      = (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    exact_mod_cast hnat
  have hc2 : (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [pairEnergy_zero_eq_card_pairs223]
  push_cast at hc1
  rw [hc1, hc2]
  exact (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
    (y := (0 : Fin 0 → ZMod N))).symm

/-- `midRepSum44 S = 2|S|·tau1Canon S` for nonempty `S` (odd `N`). -/
theorem midRep_eq223 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) :
    Sub44Propagation.midRepSum44 S
      = 2 * (S.card : ℝ) * Sub57FinalAssembly.tau1Canon S := by
  have h1 := sum_B223_eq_midRep223 hNodd S
  have h2 := sum_B223_eq_two_card_tau1Canon223 hNodd hSpos
  rw [← h1, h2]

/-! ## §2. `Q₁`: inclusion–exclusion lower bound -/

/-- Second moment of level-1 fibres over `S`: `R₂ = Σ_{t∈S}|E_t|²`. -/
noncomputable def R2224 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : ℝ :=
  ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2

/-- `R₂ ≥ midRep²/|S|` (Cauchy over `t∈S`). -/
theorem R2_ge223 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) :
    (Sub44Propagation.midRepSum44 S) ^ 2 ≤ (S.card : ℝ) * R2224 S := by
  classical
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun _ => (1 : ℝ))
    (fun t => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
  simp only [one_pow, one_mul] at hCauchy
  rw [sum_card_Efib_eq_midRep223 hNodd S] at hCauchy
  have hcard1 : (∑ _t ∈ S, (1 : ℝ)) = (S.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard1] at hCauchy
  unfold R2224
  exact hCauchy

/-- `Q₁ := Σ_{t∈S}pair(E_{(t)})` as a sum over pairs of intersection sizes. -/
theorem Q1_eq_sum_T224 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1))
            ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2))).card : ℝ) := by
  classical
  -- Indicator expansion of the pair sum over `t ∈ S`, extended to `a,b ∈ S`.
  have hexp : ∀ t ∈ S,
      ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
        = ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℝ) else 0) := by
    intro t _
    have hnat := pairEnergy38_eq_sum_indicator223 S 1 (fun _ => t)
    have hcast : ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
        = ∑ a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t),
            ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t),
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) := by
      rw [hnat]
      push_cast
      rfl
    rw [hcast]
    set E := Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t) with hEdef
    have hsub : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S 1 _
    have hinter : S ∩ E = E := Finset.inter_eq_right.mpr hsub
    have hinner : ∀ a ∈ S,
        (∑ b ∈ S, (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0))
          = if a ∈ E then (∑ b ∈ E,
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) else 0 := by
      intro a _
      by_cases haE : a ∈ E
      · rw [ite_eq_left haE]
        have hterm : ∀ b ∈ S,
            (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                then (1 : ℝ) else 0)
              = if b ∈ E then
                  (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)
                else 0 := by
          intro b _
          by_cases hbE : b ∈ E <;> by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
            simp [haE, hbE, hab]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, hinter]
      · rw [ite_eq_right haE]
        apply Finset.sum_eq_zero
        intro b _
        simp [haE]
    calc (∑ a ∈ E, ∑ b ∈ E,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))
        = ∑ a ∈ S ∩ E, (∑ b ∈ E,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) := by
          rw [hinter]
      _ = ∑ a ∈ S, (if a ∈ E then (∑ b ∈ E,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0)) else 0) := by
          rw [Finset.sum_ite_mem S E
            (fun a => ∑ b ∈ E,
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0))]
      _ = ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun a ha => (hinner a ha).symm)
  have hinner : ∀ a ∈ S, ∀ b ∈ S,
      (∑ t ∈ S, (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                    ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                then (1 : ℝ) else 0))
        = if a + b ∈ Sub38ExtensionEnergy.twoS38 S
          then (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)
          else 0 := by
    intro a haS b hbS
    by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S
    · rw [ite_eq_left hab]
      have hsumcard : (∑ t ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℝ) else 0))
          = ((S.filter (fun t =>
              a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsumcard]
      congr 2
      ext t
      simp only [Finset.mem_filter, Finset.mem_inter, mem_Efib223]
      constructor
      · rintro ⟨htS, ⟨-, hta⟩, ⟨-, htb⟩, -⟩
        exact ⟨⟨htS, by rwa [add_comm] at hta⟩, ⟨htS, by rwa [add_comm] at htb⟩⟩
      · rintro ⟨⟨htS, hta⟩, ⟨-, htb⟩⟩
        exact ⟨htS, ⟨haS, by rwa [add_comm] at hta⟩, ⟨hbS, by rwa [add_comm] at htb⟩, hab⟩
    · rw [ite_eq_right hab]
      apply Finset.sum_eq_zero
      intro t _
      rw [ite_eq_right (fun h => hab h.2.2)]
  calc (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      = ∑ t ∈ S, ∑ a ∈ S, ∑ b ∈ S,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hexp
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ t ∈ S,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ S,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S
            then (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
                ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ)
            else 0) :=
        Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ = ∑ p ∈ S ×ˢ S,
          (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1))
                ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2))).card : ℝ)
            else 0) := by
        rw [Finset.sum_product]
    _ = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1))
            ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2))).card : ℝ) :=
        (Finset.sum_filter _ _).symm

/-- Inclusion–exclusion: `|E_a| + |E_b| - |S| ≤ |E_a ∩ E_b|` (reals). -/
theorem card_inter_ge223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)
      + ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)
      - (S.card : ℝ)
      ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ) := by
  have hunion : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
        ∪ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card ≤ S.card := by
    apply Finset.card_le_card
    apply Finset.union_subset
    · exact Sub38ExtensionEnergy.extSet38_subset S 1 _
    · exact Sub38ExtensionEnergy.extSet38_subset S 1 _
  have hui := Finset.card_union_add_card_inter
    (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
    (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
  have hc : (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)
        + ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
      ≤ (S.card : ℝ)
        + (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℝ) := by
    have h1 : (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card
          + (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℕ) : ℝ)
        ≤ (((S.card
          + ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
              ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card
          + (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card
        ≤ S.card + (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card))
    push_cast at h1
    linarith [h1]
  linarith [hc]

/-- Sum of `|E_a|` over pairs with `a+b∈2S` equals `R₂` (each coordinate). -/
theorem sum_Efib_over_pairs223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ))
      = R2224 S
    ∧ (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)).card : ℝ))
      = R2224 S := by
  classical
  have hcard : ∀ a : ZMod N,
      (S.filter (fun b => a + b ∈ Sub38ExtensionEnergy.twoS38 S)).card
        = (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card := by
    intro a
    congr 1
    ext x
    rw [Finset.mem_filter, mem_Efib223]
  have h1 : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ))
      = R2224 S := by
    rw [Finset.sum_filter, Finset.sum_product]
    unfold R2224
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard a, pow_two]
  have h2 : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)).card : ℝ))
      = R2224 S := by
    rw [Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_comm]
    unfold R2224
    apply Finset.sum_congr rfl
    intro b _
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard2 : (S.filter (fun a => a + b ∈ Sub38ExtensionEnergy.twoS38 S)).card
        = (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card := by
      rw [← hcard b]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp [add_comm]
    rw [hcard2, pow_two]
  exact ⟨h1, h2⟩

/-- **Inclusion–exclusion bound for `Q₁`** (odd `N`):
`2R₂ - midRep·|S| ≤ Q₁`. -/
theorem Q1_ge223 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    2 * R2224 S - Sub44Propagation.midRepSum44 S * (S.card : ℝ)
      ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
  classical
  rw [Q1_eq_sum_T224]
  have hsumcard : (((S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      = Sub44Propagation.midRepSum44 S := by
    have hnat : ((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card
        = ∑ t ∈ S, (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.card_filter]
      congr 1
      rw [Efib223_eq_filter]
    have hc : ((((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℕ) : ℝ)
        = ((∑ t ∈ S, (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hc
    rw [hc]
    exact sum_card_Efib_eq_midRep223 hNodd S
  obtain ⟨hE1, hE2⟩ := sum_Efib_over_pairs223 S
  have hterm : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ)
        + ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2)).card : ℝ)
        - (S.card : ℝ)
        ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1))
            ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.2))).card : ℝ) :=
    fun p _ => card_inter_ge223 S p.1 p.2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hE1, hE2] at hsum
  have hconst : (∑ _p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S), (S.card : ℝ))
      = Sub44Propagation.midRepSum44 S * (S.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hsumcard]
  rw [hconst] at hsum
  linarith [hsum]

/-- `Q₁ ≥ 2τ₁|S|(4τ₁-|S|)` for `τ₁ = tau1Canon S` (odd `N`, `S` nonempty). -/
theorem Q1_ge_tau223 {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) :
    2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
        * (4 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ))
      ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
  have hmid := midRep_eq223 hNodd hSpos
  have hR2 := R2_ge223 hNodd hSpos
  have hQ := Q1_ge223 hNodd S
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hR2' : 4 * (Sub57FinalAssembly.tau1Canon S) ^ 2 * (S.card : ℝ) ≤ R2224 S := by
    refine le_of_mul_le_mul_left ?_ hsposR
    calc (S.card : ℝ) * (4 * (Sub57FinalAssembly.tau1Canon S) ^ 2 * (S.card : ℝ))
        = (2 * (S.card : ℝ) * Sub57FinalAssembly.tau1Canon S) ^ 2 := by ring
      _ = (Sub44Propagation.midRepSum44 S) ^ 2 := by rw [← hmid]
      _ ≤ (S.card : ℝ) * R2224 S := hR2
  rw [hmid] at hQ
  have heq : 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
        * (4 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ))
      = 2 * (4 * (Sub57FinalAssembly.tau1Canon S) ^ 2 * (S.card : ℝ))
        - (2 * (S.card : ℝ) * Sub57FinalAssembly.tau1Canon S) * (S.card : ℝ) := by ring
  rw [heq]
  linarith [hQ, hR2']

/-! ## §3. `hHyp223` at `r=1` for large `τ₁`, and its level-1 conclusion -/

/-- `Σ_{y∈goodTuples_1}|E_y| = midRepSum44 S` (odd `N`). -/
theorem sum_goodTuples1_card_eq223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = Sub44Propagation.midRepSum44 S := by
  classical
  have himage : goodTuples (Sub31ZModConfig.midpointGoodPred S) 1
      = S.image (fun t => (fun _ : Fin 1 => t)) := by
    ext y
    constructor
    · intro hy
      have hyS := (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
      refine Finset.mem_image.mpr ⟨y 0, hyS 0, ?_⟩
      funext i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
    · intro hy
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
      exact Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
        (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩)
  rw [himage, Finset.sum_image]
  · exact sum_card_Efib_eq_midRep223 hNodd S
  · intro x _ y _ hxy
    have h0 := congrFun hxy (0 : Fin 1)
    simpa using h0

/-- **Level-1 pair sum bound**: `Σ_{good_1}pair ≥ 2τ₁|S|(3τ₁-|S|)`
for `τ₁ = tau1Canon S` (odd `N`, `S` nonempty, `K>0`). -/
theorem sum_pair_good1_ge223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K) :
    2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
        * (3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ) := by
  classical
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hsplit := sum_pair_good_ge_const223 hτpos hKpos (S := S)
    (τ₁ := Sub57FinalAssembly.tau1Canon S) (K := K) 0
  have htau1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (0 + 1)
      = Sub57FinalAssembly.tau1Canon S := by
    simp [Sub44Propagation.tau44]
  rw [htau1, sum_goodTuples1_card_eq223 hNodd S] at hsplit
  have hmid := midRep_eq223 hNodd hSpos
  have hQ := Q1_ge_tau223 hNodd hSpos
  have heq : 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
        * (3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ))
      = 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
          * (4 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ))
        - Sub57FinalAssembly.tau1Canon S
          * (2 * (S.card : ℝ) * Sub57FinalAssembly.tau1Canon S) := by ring
  rw [heq, ← hmid]
  linarith [hsplit, hQ]

/-- **hHyp223 (`M=|S|`) at level `r=1` under large `τ₁`**:
if `τ₁ ≥ |S|/3 + α|S|/48` then
`Σ_{good_1}pair ≥ (1/8)·α·τ₁·#good_1·|S|`. -/
theorem hHyp223_r1_of_large_tau224 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K)
    (hτge : (S.card : ℝ) / 3
        + (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)) / 48
      ≤ Sub57FinalAssembly.tau1Canon S) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon S
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
        * (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ) := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg hsposR.le hNposR.le
  have hgoodle : ((goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ (S.card : ℝ) := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1
    simp only [pow_one] at h
    exact_mod_cast h
  have h3 : ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) / 16
      ≤ 3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ) := by linarith [hτge]
  have hmain := sum_pair_good1_ge223 hNodd hSpos hKpos
  have htarget1 : (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub57FinalAssembly.tau1Canon S
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
        * (S.card : ℝ)
      ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ) * (S.card : ℝ) := by
    have hfac : (0 : ℝ) ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hgoodle hfac
    calc (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon S
          * ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
          * (S.card : ℝ)
        = ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
            * ((1 / 8) * ((S.card : ℝ) / (N : ℝ))
              * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)) := by ring
      _ ≤ (S.card : ℝ) * ((1 / 8) * ((S.card : ℝ) / (N : ℝ))
            * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)) := hmul
      _ = (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon S
            * (S.card : ℝ) * (S.card : ℝ) := by ring
  have htarget2 : (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ) * (S.card : ℝ)
      ≤ 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
          * (3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ)) := by
    have hfac2 : (0 : ℝ) ≤ 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ) := by
      positivity
    have hmul2 := mul_le_mul_of_nonneg_left h3 hfac2
    have heq : (2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ))
          * (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) / 16)
        = (1 / 8) * ((S.card : ℝ) / (N : ℝ))
          * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ) * (S.card : ℝ) := by ring
    rw [← heq]
    calc (2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ))
          * (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) / 16)
        ≤ (2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ))
          * (3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ)) := hmul2
      _ = 2 * Sub57FinalAssembly.tau1Canon S * (S.card : ℝ)
          * (3 * Sub57FinalAssembly.tau1Canon S - (S.card : ℝ)) := by ring
  linarith [htarget1, htarget2, hmain]

/-- **Level-1 `AvgPairEighth` under large `τ₁`** (the `r=1` case of
`AvgPairEighth220`): `(1/8)ατ(1)#good_1 ≤ Σ_{good_1}pair/|E|`. -/
theorem avgPairEighth_level1_of_large_tau224 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K)
    (hτge : (S.card : ℝ) / 3
        + (((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ)) / 48
      ≤ Sub57FinalAssembly.tau1Canon S) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K 1
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have htau1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K 1
      = Sub57FinalAssembly.tau1Canon S := by
    simp [Sub44Propagation.tau44]
  rw [htau1]
  have hW := sum_pair_div_ge223 (S := S)
    (τ₁ := Sub57FinalAssembly.tau1Canon S) (K := K) (r := 1)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 y))
  have hHyp := hHyp223_r1_of_large_tau224 hNodd hSpos hKpos hτge
  have heq : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon S
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      = ((1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub57FinalAssembly.tau1Canon S
          * ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
          * (S.card : ℝ)) / (S.card : ℝ) := by
    rw [mul_div_cancel_right₀ _ hsposR.ne']
  rw [heq]
  exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hHyp) hW

/-! ## §4. Diagonal case and the general-`r` reduction to `Q₁` -/

/-- **Diagonal case**: if `α·τ(r) ≤ 8` then the level-`r` pair bound
holds unconditionally (per-fibre `pair/|E| ≥ 1`, Sub214). -/
theorem avgPairEighth_level_of_alpha_tau_le224 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hSpos : 0 < S.card)
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (r : ℕ)
    (hατ : ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r ≤ 8) :
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNposR.le
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (1 : ℝ) ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    fun y hy => Sub214OffDiag.one_le_pair_div_card214 hSpos hτ₁pos hKpos hy
  have hsum1 : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r, (1 : ℝ))
        = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hconst]
    exact Finset.sum_le_sum hterm
  have htarget : (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    have hprodnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 τ₁ K r :=
      mul_nonneg hαnn hτnn
    have hmul := mul_le_mul_of_nonneg_right hατ (Nat.cast_nonneg
      ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card))
    calc (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (1 / 8) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
      _ ≤ (1 / 8) * (8
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
              = (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring
            _ ≤ 8 * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := hmul
      _ = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring
  exact le_trans htarget hsum1

/-- **General-`r` reduction to `Q₁`** (odd `N`, `1 ≤ r`):
`Σ_{good_r}pair ≥ Q₁ - τ(r)·|S|^{r+1}`, where
`Q₁ = Σ_{t∈S}pair(E_{(t)})`. (Sub223 constant-tuple split +
`Σ_{pairwise}|E| ≤ Σ_{univ}|E| = |S|^{r+1}`.) -/
theorem sum_pair_good_ge_Q1224 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      - Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ (r + 1)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hsplit := sum_pair_good_ge_const223 hτ₁pos hKpos (S := S)
    (τ₁ := τ₁) (K := K) s
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s + 1)).le
  have hEle : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) ^ (s + 1 + 1) := by
    have hle : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ y ∈ (Finset.univ : Finset (Fin (s + 1) → ZMod N)),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => Nat.cast_nonneg _)
    rw [Sub214OffDiag.sum_card_extSet38_univ_cast214 hNodd S (s + 1)] at hle
    exact hle
  have hmul := mul_le_mul_of_nonneg_left hEle hτnn
  linarith [hsplit, hmul]

/-- **Exact remaining inequality (general `r`)**: if
`Q₁ ≥ τ(r)·|S|^{r+1} + α·τ(r)·#good_r·|S|/8` at every level
`1 ≤ r < kf`, then `AvgPairEighth220` holds. (This sufficient
condition is false at `r ≥ 2` at produced scale — constant tuples
lose `N_r(T_{a,b})/|T_{a,b}|`; see header. The `r=1` case under large
`τ₁` is proved above without this hypothesis.) -/
theorem avgPairEighth220_of_Q1_ge224 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hQ : ∀ r : ℕ, 1 ≤ r → r < kf →
      Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ (r + 1)
        + (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ)
        ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)) :
    Erdos787Analytic.Sub220TripleTau.AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  apply avgPairEighth220_of_sum_pair_ge_card223 hSpos
  intro r hr1 hrkf
  have hred := sum_pair_good_ge_Q1224 (S := S) hNodd hτ₁pos hKpos r hr1
  have hqr := hQ r hr1 hrkf
  linarith [hred, hqr]

end Erdos787Analytic.Sub224CloseAvg

#print axioms Erdos787Analytic.Sub224CloseAvg.sum_card_Efib_eq_midRep223
#print axioms Erdos787Analytic.Sub224CloseAvg.R2_ge223
#print axioms Erdos787Analytic.Sub224CloseAvg.Q1_eq_sum_T224
#print axioms Erdos787Analytic.Sub224CloseAvg.card_inter_ge223
#print axioms Erdos787Analytic.Sub224CloseAvg.sum_Efib_over_pairs223
#print axioms Erdos787Analytic.Sub224CloseAvg.Q1_ge223
#print axioms Erdos787Analytic.Sub224CloseAvg.Q1_ge_tau223
#print axioms Erdos787Analytic.Sub224CloseAvg.sum_goodTuples1_card_eq223
#print axioms Erdos787Analytic.Sub224CloseAvg.sum_pair_good1_ge223
#print axioms Erdos787Analytic.Sub224CloseAvg.hHyp223_r1_of_large_tau224
#print axioms Erdos787Analytic.Sub224CloseAvg.avgPairEighth_level1_of_large_tau224
#print axioms Erdos787Analytic.Sub224CloseAvg.avgPairEighth_level_of_alpha_tau_le224
#print axioms Erdos787Analytic.Sub224CloseAvg.sum_pair_good_ge_Q1224
#print axioms Erdos787Analytic.Sub224CloseAvg.avgPairEighth220_of_Q1_ge224
