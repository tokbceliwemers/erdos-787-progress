import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub223: `AvgPairEighth220` — autocorrelation identity route, with corrections

Scratch only: `C:\Temp\opencode\sub223_avgpaireighth.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub223_avgpaireighth.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Erdos787Analytic.Sub220TripleTau` (definition of
`AvgPairEighth220`) and `Sub214OffDiag` (built oleans present).

## Verdict (summary)

The suggested route in the task statement is **corrected in two places**
and then does not close unconditionally with the stated bad-fibre bound.
What is proved:

1. **Exact pair identity over all tuples (§1, `sum_pair_univ223`)**, the
   pair analogue of Sub214 `sum_sq_card_extSet38_univ214`:
   ```
   Σ_{y∈(ZMod N)^r} pair(E_y)
     = Σ_{(a,b)∈S², a+b∈2S} |(2S-a) ∩ (2S-b)|^r .
   ```

2. **Autocorrelation grouping (§2, `sum_pair_univ_eq_sum_BA223`)**:
   with `A(d) = #{x∈2S : x-d∈2S}` and
   `B(d) = #{a∈S : a-d∈S ∧ 2a-d∈2S}`,
   ```
   Σ_{y∈(ZMod N)^r} pair(E_y) = Σ_d B(d)·A(d)^r .
   ```
   **Correction to the task sketch:** `B(d) = A(d)` is false in general
   (the sketch's dilate count drops the condition `a-d∈S`). Proved here:
   `B(d) ≤ A(d)` (`B_le_A223`, via the injection `a ↦ 2a-d`), hence
   `Σ_d B(d)A(d)^r ≤ Σ_d A(d)^{r+1}`; and §4 gives a finite
   counterexample `N=9, S={0,1,2}, d=2`: `A(2)=2`, `B(2)=1`
   (`A223_ne_B223_counterexample223`, by `decide`). Consequently the
   energy lower bound `Σ_d A(d)² ≥ |S|⁴/|S-S|` (§2,
   `energy_A223_ge`) is an **upper** bound direction for
   `Σ_{y}pair(E_y)` at `r=1` (`Σ B(d)A(d) ≤ Σ A(d)²`), not a lower bound
   for it; it cannot be quoted as `Σ_{all}pair ≥ |S|³/(2Dd)` without an
   additional comparison `B(d) ≳ A(d)` on the support of `A`, which is
   false pointwise (same counterexample: `B(2)=1 < A(2)=2`, and for
   `S={0,1,3}` in a large odd modulus `B(d)=0<A(d)` for every `d≠0`
   with `A(d)>0` in the `d=2` fibre computed in the analysis).

3. **Bad-fibre subtraction over `univ^r` does not close** (analysis +
   numerics; the obstruction is recorded here rather than as a Lean
   theorem): `univ^r ∖ good_r` contains all non-pairwise tuples, for
   which `pair(E_y) ≤ τ(r)|E_y|` is false; and even over the pairwise
   tuples the bound `Σ_{bad}pair ≤ τ(r)Σ_{all}|E_y| = τ(r)|S|^{r+1}`
   loses a factor `≈1/α` against the true bad mass for random-like `S`
   (where `pair(E_y) ≈ α|E_y|²`, not `|E_y|²`). Numerics
   (`sub223_numeric2.py`, exact counts): interval50/`N=1009`:
   `Σ_{all}pair=52100`, `τ₁²N=157656` (the sketch's `τ₁²N` bad bound
   exceeds the total); random64/`N=201`: `Q:=Σ_{t∈S}pair(E_t)=10954`
   vs `2τ₁²|S|=13407` (bad subtraction over `S` is negative), while
   `AvgPairEighth` itself holds with ratio `2.53`. So the exact
   remaining input is a lower bound on `Σ_{good_r}pair(E_y)` at the
   scale `α·τ(r)·#good_r·M_r` for a fibre bound `M_r`
   (`max_{good_r}|E_y|`, or `|S|`), which is **not** obtained by
   subtracting bad fibres from the univ^r total.

4. **Weighted transfer (§3)** and the resulting conditional theorem:
   for any fibre bound `M` (`|E_y| ≤ M` on `good_r`, `M>0`),
   `Σ_{good}pair/|E| ≥ (Σ_{good}pair)/M`. Hence `AvgPairEighth220`
   follows from the explicit numeric hypothesis
   `hHyp223 : (1/8)α·τ(r)·#good_r·M_r ≤ Σ_{good_r}pair(E_y)`
   (`avgPairEighth220_of_sum_pair_ge223`), with `M_r = |S|` as a special
   case. This hypothesis is the exact remaining inequality after the
   autocorrelation identities; it is **not** proved here, and the
   `M_r=|S|` form is stronger than `AvgPairEighth220` by the factor
   `|S|/avg|E_y|` (for random-like `S` the usable scale is
   `M_r ≈ α|S|`, see header numerics). No `InitFirstOrWeak196` is used.

So `AvgPairEighth220` at produced tuples is **not** proved
unconditionally here; §1–§2 are the exact identities the task asked to
verify (with the `B(d)=A(d)` claim corrected to `B(d)≤A(d)` plus a
counterexample), §3 is the proved weighted reduction to the precise
remaining numeric hypothesis. §5 additionally proves
`Σ_d B(d) = midRepSum44 S` (hence `= 2|S|τ₁` for `τ₁=tau1Canon S`) and
the exact pairwise threshold split
`Σ_{good}pair ≥ Σ_{t∈S}pair(E_{(t)}) - τ(r)Σ_{pairwise}|E|`, whose bad
term is shown by the same numerics to lose `≈1/α` for random-like `S`
(so it does not close the remaining hypothesis either).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub220TripleTau
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub223AvgPairEighth

set_option maxRecDepth 8192

/-! ## §1. Exact pair identity over all tuples -/

/-- The pair condition `∃z∈S, a+b=z+z` is `a+b∈2S`. -/
theorem exists_mem_twoS223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    (∃ z ∈ S, a + b = z + z) ↔ a + b ∈ Sub38ExtensionEnergy.twoS38 S := by
  simp only [Sub38ExtensionEnergy.twoS38, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzz⟩
    exact ⟨z, hz, hzz.symm⟩
  · rintro ⟨z, hz, hzz⟩
    exact ⟨z, hz, hzz.symm⟩

/-- `pairEnergy38` as a double indicator sum over `E_y`. -/
theorem pairEnergy38_eq_sum_indicator223 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) :
    Sub38ExtensionEnergy.pairEnergy38 S r y
      = ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S r y,
            (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0) := by
  classical
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a + b ∈ Sub38ExtensionEnergy.twoS38 S
  · have hex : ∃ z ∈ S, a + b = z + z := (exists_mem_twoS223 S a b).mpr h
    simp [hex, h]
  · have hnex : ¬ (∃ z ∈ S, a + b = z + z) := fun hh => h ((exists_mem_twoS223 S a b).mp hh)
    simp [hnex, h]

/-- **Exact pair identity over all tuples** (pair analogue of Sub214
`sum_sq_card_extSet38_univ214`):
`Σ_{y} pair(E_y) = Σ_{(a,b)∈S², a+b∈2S} |(2S-a)∩(2S-b)|^r`. -/
theorem sum_pair_univ223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        Sub38ExtensionEnergy.pairEnergy38 S r y
      = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.1))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.2))).card ^ r := by
  classical
  have hexp : ∀ y : Fin r → ZMod N,
      Sub38ExtensionEnergy.pairEnergy38 S r y
        = ∑ a ∈ S, ∑ b ∈ S,
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℕ) else 0) := by
    intro y
    set E := Sub38ExtensionEnergy.extSet38 S r y with hEdef
    have hsub : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S r y
    have hinter : S ∩ E = E := Finset.inter_eq_right.mpr hsub
    have hstep : (∑ a ∈ E, ∑ b ∈ E,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0))
        = ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℕ) else 0) := by
      have hinner : ∀ a ∈ S,
          (∑ b ∈ S, (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℕ) else 0))
            = if a ∈ E then (∑ b ∈ E,
                (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0)) else 0 := by
        intro a _
        by_cases haE : a ∈ E
        · rw [ite_eq_left haE]
          have hterm : ∀ b ∈ S,
              (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                  then (1 : ℕ) else 0)
                = if b ∈ E then
                    (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0)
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
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0))
          = ∑ a ∈ S ∩ E, (∑ b ∈ E,
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0)) := by
            rw [hinter]
        _ = ∑ a ∈ S, (if a ∈ E then (∑ b ∈ E,
              (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0)) else 0) := by
            rw [Finset.sum_ite_mem S E
              (fun a => ∑ b ∈ E,
                (if a + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0))]
        _ = ∑ a ∈ S, ∑ b ∈ S,
              (if (a ∈ E ∧ b ∈ E ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
                then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl (fun a ha => (hinner a ha).symm)
    rw [pairEnergy38_eq_sum_indicator223, hstep]
    apply Finset.sum_congr rfl
    intro a haS
    apply Finset.sum_congr rfl
    intro b hbS
    have haEiff : a ∈ E ↔ ∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S := by
      rw [hEdef, Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
      exact ⟨fun h => h.2, fun h => ⟨haS, h⟩⟩
    have hbEiff : b ∈ E ↔ ∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S := by
      rw [hEdef, Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
      exact ⟨fun h => h.2, fun h => ⟨hbS, h⟩⟩
    by_cases h1 : ∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S <;>
      by_cases h2 : ∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
      by_cases h3 : a + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
      simp [h1, h2, h3, haEiff, hbEiff]
  have hinner : ∀ a ∈ S, ∀ b ∈ S,
      (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
              ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S)
              ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
          then (1 : ℕ) else 0))
        = if a + b ∈ Sub38ExtensionEnergy.twoS38 S
          then (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
              ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).card ^ r
          else 0 := by
    intro a _ b _
    by_cases hab : a + b ∈ Sub38ExtensionEnergy.twoS38 S
    · rw [ite_eq_left hab, ← Finset.card_filter]
      have hset : Finset.univ.filter
            (fun y : Fin r → ZMod N =>
              (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S)
                ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
          = Fintype.piFinset
              (fun _ => ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
                ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset, Finset.mem_inter, Finset.mem_image]
        constructor
        · intro h j
          constructor
          · exact ⟨y j + a, h.1 j, by simp⟩
          · exact ⟨y j + b, h.2.1 j, by simp⟩
        · intro h
          refine ⟨fun j => ?_, fun j => ?_, hab⟩
          · obtain ⟨t, ht, ht_eq⟩ := (h j).1
            have hteq : y j + a = t := by
              rw [← ht_eq]; simp
            rw [hteq]; exact ht
          · obtain ⟨t, ht, ht_eq⟩ := (h j).2
            have hteq : y j + b = t := by
              rw [← ht_eq]; simp
            rw [hteq]; exact ht
      rw [hset, Fintype.card_piFinset]
      simp
    · rw [ite_eq_right hab]
      apply Finset.sum_eq_zero
      intro y _
      rw [ite_eq_right (fun h => hab h.2.2)]
  calc (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          Sub38ExtensionEnergy.pairEnergy38 S r y)
      = ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ∑ a ∈ S, ∑ b ∈ S,
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hexp y)
    _ = ∑ a ∈ S, ∑ b ∈ S,
          ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ a + b ∈ Sub38ExtensionEnergy.twoS38 S)
              then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ S,
          (if a + b ∈ Sub38ExtensionEnergy.twoS38 S
            then (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
                ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).card ^ r
            else 0) :=
        Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ = ∑ p ∈ S ×ˢ S,
          (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.1))
                ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.2))).card ^ r
            else 0) := by
        rw [Finset.sum_product]
    _ = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.1))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.2))).card ^ r :=
        (Finset.sum_filter _ _).symm

/-! ## §2. Autocorrelation `A(d)`, `B(d)`: grouping, `B ≤ A`, energy -/

/-- Autocorrelation fibre of `2S`: `Aset(d) = {x∈2S : x-d∈2S}`. -/
noncomputable def Aset223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) :
    Finset (ZMod N) :=
  (Sub38ExtensionEnergy.twoS38 S).filter
    (fun x => x - d ∈ Sub38ExtensionEnergy.twoS38 S)

noncomputable def A223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) : ℕ :=
  (Aset223 S d).card

/-- Pair count at difference `d`:
`Bset(d) = {a∈S : a-d∈S ∧ 2a-d∈2S}` (pairs `(a,a-d)` with sum in `2S`). -/
noncomputable def Bset223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) :
    Finset (ZMod N) :=
  S.filter (fun a => a - d ∈ S ∧ a + a - d ∈ Sub38ExtensionEnergy.twoS38 S)

noncomputable def B223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (d : ZMod N) : ℕ :=
  (Bset223 S d).card

/-- Difference set of `2S` (support of `A`). -/
noncomputable def diff223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Finset (ZMod N) :=
  (Sub38ExtensionEnergy.twoS38 S ×ˢ Sub38ExtensionEnergy.twoS38 S).image
    (fun p => p.1 - p.2)

/-- Difference set of `S`. -/
noncomputable def diffS223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Finset (ZMod N) :=
  (S ×ˢ S).image (fun p => p.1 - p.2)

/-- `|(2S-a)∩(2S-b)| = A(a-b)` (translation by `+a`). -/
theorem inter_card_eq_A223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
      ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).card
      = A223 S (a - b) := by
  classical
  have hinj : Function.Injective (fun t : ZMod N => t + a) := by
    intro x y h
    have h2 := congrArg (· - a) h
    simpa using h2
  have hmem1 : ∀ x : ZMod N,
      x ∈ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a)
        ↔ x + a ∈ Sub38ExtensionEnergy.twoS38 S := by
    intro x
    constructor
    · intro h
      obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp h
      rw [← htx]
      simpa using ht
    · intro h
      exact Finset.mem_image.mpr ⟨x + a, h, by simp⟩
  have hmem2 : ∀ x : ZMod N,
      x ∈ (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b)
        ↔ x + a + (b - a) ∈ Sub38ExtensionEnergy.twoS38 S := by
    intro x
    constructor
    · intro h
      obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp h
      rw [← htx]
      have heq : t - b + a + (b - a) = t := by abel
      rw [heq]
      exact ht
    · intro h
      exact Finset.mem_image.mpr ⟨x + a + (b - a), h, by abel⟩
  have himage : (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
        ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).image
        (fun t => t + a)
      = Aset223 S (a - b) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_inter] at hx
      exact Finset.mem_filter.mpr ⟨(hmem1 x).mp hx.1, by
        have h2 := (hmem2 x).mp hx.2
        have heq : x + a - (a - b) = x + a + (b - a) := by abel
        rw [heq]
        exact h2⟩
    · intro hy
      rw [Aset223, Finset.mem_filter] at hy
      obtain ⟨hy1, hy2⟩ := hy
      apply Finset.mem_image.mpr
      refine ⟨y - a, ?_, by simp⟩
      rw [Finset.mem_inter]
      constructor
      · rw [hmem1]
        have heq : y - a + a = y := by abel
        rw [heq]
        exact hy1
      · rw [hmem2]
        have heq : y - a + a + (b - a) = y - (a - b) := by abel
        rw [heq]
        exact hy2
  unfold A223
  rw [← himage, Finset.card_image_of_injective _ hinj]

/-- **`B(d) ≤ A(d)`** (odd `N`), via the injection `a ↦ 2a-d` from
`Bset(d)` into `Aset(d)`. This corrects the sketch's `B(d)=A(d)`. -/
theorem B_le_A223 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) (d : ZMod N) :
    B223 S d ≤ A223 S d := by
  classical
  unfold B223 A223
  apply Finset.card_le_card_of_injOn (fun a => a + a - d)
  · intro a ha
    obtain ⟨haS, hadS, h2a⟩ : a ∈ S ∧ a - d ∈ S ∧ a + a - d ∈ Sub38ExtensionEnergy.twoS38 S :=
      Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨h2a, ?_⟩
    have heq : a + a - d - d = (a - d) + (a - d) := by abel
    show a + a - d - d ∈ Sub38ExtensionEnergy.twoS38 S
    rw [heq]
    exact Finset.mem_image.mpr ⟨a - d, hadS, rfl⟩
  · intro x _ y _ hxy
    have h2 : x + x = y + y := by
      have hh := congrArg (· + d) hxy
      simp only [] at hh
      have e1 : x + x - d + d = x + x := by abel
      have e2 : y + y - d + d = y + y := by abel
      rw [e1, e2] at hh
      exact hh
    exact injective_add_self_of_odd hNodd h2

/-- `Σ_d A(d) = |S|²` (odd `N`): double-count pairs in `2S`. -/
theorem sum_A223 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    ∑ d : ZMod N, A223 S d = S.card ^ 2 := by
  classical
  have hT : (Sub38ExtensionEnergy.twoS38 S).card = S.card :=
    Sub214OffDiag.twoS38_card214 hNodd S
  have hexp : ∀ d : ZMod N, A223 S d
      = ∑ x ∈ Sub38ExtensionEnergy.twoS38 S,
          (if x - d ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0) := by
    intro d
    unfold A223 Aset223
    rw [Finset.card_filter]
  have hinner : ∀ x ∈ Sub38ExtensionEnergy.twoS38 S,
      (∑ d : ZMod N, (if x - d ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0))
        = S.card := by
    intro x _
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter
          (fun d : ZMod N => x - d ∈ Sub38ExtensionEnergy.twoS38 S)
        = (Sub38ExtensionEnergy.twoS38 S).image (fun t => x - t) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨x - d, h, by simp⟩
      · rintro ⟨t, ht, rfl⟩
        have heq : x - (x - t) = t := by abel
        rw [heq]
        exact ht
    rw [hset, Finset.card_image_of_injective]
    · exact hT
    · intro u v huv
      have hh := congrArg (fun z => x - z) huv
      simp only [] at hh
      have e1 : x - (x - u) = u := by abel
      have e2 : x - (x - v) = v := by abel
      rw [e1, e2] at hh
      exact hh
  calc (∑ d : ZMod N, A223 S d)
      = ∑ d : ZMod N, ∑ x ∈ Sub38ExtensionEnergy.twoS38 S,
          (if x - d ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun d _ => hexp d)
    _ = ∑ x ∈ Sub38ExtensionEnergy.twoS38 S, ∑ d : ZMod N,
          (if x - d ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ _x ∈ Sub38ExtensionEnergy.twoS38 S, S.card :=
        Finset.sum_congr rfl hinner
    _ = S.card ^ 2 := by
        rw [Finset.sum_const, hT, smul_eq_mul, pow_two]

/-- Support of `A` is contained in the difference set of `2S`. -/
theorem A223_eq_zero_of_not_mem_diff223 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {d : ZMod N} (hd : d ∉ diff223 S) : A223 S d = 0 := by
  classical
  unfold A223 Aset223
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hxmem
  apply hd
  rw [diff223]
  exact Finset.mem_image.mpr ⟨(x, x - d), Finset.mem_product.mpr ⟨hx, hxmem⟩, by ring⟩

/-- `diff(2S) = 2·diff(S)` (dilate by `2`), hence same cardinality (odd `N`). -/
theorem diff223_eq_image_diffS223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    diff223 S = (diffS223 S).image (fun d => d + d) := by
  classical
  ext d
  constructor
  · intro hd
    unfold diff223 at hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    unfold Sub38ExtensionEnergy.twoS38 at hx hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    refine ⟨a - b, ?_, by ring⟩
    unfold diffS223
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haS, hbS⟩, rfl⟩
  · intro hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    unfold diffS223 at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨haS, hbS⟩ := Finset.mem_product.mp hab
    unfold diff223
    apply Finset.mem_image.mpr
    refine ⟨(a + a, b + b), Finset.mem_product.mpr ⟨?_, ?_⟩, by ring⟩
    · exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
    · exact Finset.mem_image.mpr ⟨b, hbS, rfl⟩

theorem card_diff223 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (diff223 S).card = (diffS223 S).card := by
  rw [diff223_eq_image_diffS223, Finset.card_image_of_injective]
  intro x y h
  exact injective_add_self_of_odd hNodd h

/-- **Energy lower bound for `A`**: `|S|⁴ ≤ |S-S| · Σ_d A(d)²` (odd `N`),
by Cauchy–Schwarz over the support of `A`. Note this bounds `ΣA²`, and
`Σ_{all}pair = Σ_d B(d)A(d)^r ≤ ΣA^{r+1}` by `B_le_A223`, so this is the
wrong direction for lower-bounding `Σ_{all}pair` without `B ≳ A`. -/
theorem energy_A223_ge223 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    ((S.card : ℝ) ^ 2) ^ 2
      ≤ ((diffS223 S).card : ℝ) * ∑ d : ZMod N, (A223 S d : ℝ) ^ 2 := by
  classical
  have hsumdiff : ∑ d ∈ diff223 S, A223 S d = S.card ^ 2 := by
    have h := sum_A223 hNodd S
    rw [← h]
    exact Finset.sum_subset (Finset.subset_univ _)
      (fun d _ hd => A223_eq_zero_of_not_mem_diff223 S hd)
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (diff223 S)
    (fun _ => (1 : ℝ)) (fun d => (A223 S d : ℝ))
  have hsumR : ∑ d ∈ diff223 S, (A223 S d : ℝ) = (S.card : ℝ) ^ 2 := by
    have hc : (((∑ d ∈ diff223 S, A223 S d : ℕ)) : ℝ)
        = (((S.card ^ 2 : ℕ)) : ℝ) := by exact_mod_cast hsumdiff
    push_cast at hc
    exact hc
  simp only [one_pow, one_mul] at hCauchy
  have hcard1 : (∑ _x ∈ diff223 S, (1 : ℝ)) = ((diffS223 S).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_diff223 hNodd S]
  rw [hsumR, hcard1] at hCauchy
  have hle : (∑ d ∈ diff223 S, (A223 S d : ℝ) ^ 2)
      ≤ ∑ d : ZMod N, (A223 S d : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun d _ _ => sq_nonneg _)
  calc ((S.card : ℝ) ^ 2) ^ 2
      ≤ ((diffS223 S).card : ℝ) * ∑ d ∈ diff223 S, (A223 S d : ℝ) ^ 2 := hCauchy
    _ ≤ ((diffS223 S).card : ℝ) * ∑ d : ZMod N, (A223 S d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- **Grouping identity**: `Σ_{y∈univ^r}pair(E_y) = Σ_d B(d)·A(d)^r`. -/
theorem sum_pair_univ_eq_sum_BA223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        Sub38ExtensionEnergy.pairEnergy38 S r y
      = ∑ d : ZMod N, B223 S d * A223 S d ^ r := by
  classical
  have hcardfiber : ∀ d : ZMod N,
      ((S ×ˢ S).filter (fun p : ZMod N × ZMod N =>
          p.1 - p.2 = d ∧ p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card
        = B223 S d := by
    intro d
    unfold B223 Bset223
    symm
    apply Finset.card_bij (fun a _ => (a, a - d))
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      obtain ⟨haS, hadS, h2a⟩ := ha
      refine ⟨Finset.mem_product.mpr ⟨haS, hadS⟩, ?_, ?_⟩
      · simp
      · have heq : a + (a - d) = a + a - d := by abel
        rw [heq]
        exact h2a
    · intro x _ y _ hxy
      have := congrArg Prod.fst hxy
      simpa using this
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1S, hp2S⟩, hpdiff, hpsum⟩ := hp
      refine ⟨p.1, Finset.mem_filter.mpr ⟨hp1S, ?_, ?_⟩, ?_⟩
      · have hp2eq : p.2 = p.1 - d := by
          have h1 : p.1 = d + p.2 := (sub_eq_iff_eq_add.mp hpdiff)
          rw [h1]
          abel
        rw [hp2eq] at hp2S
        exact hp2S
      · have hp2eq : p.2 = p.1 - d := by
          have h1 : p.1 = d + p.2 := (sub_eq_iff_eq_add.mp hpdiff)
          rw [h1]
          abel
        rw [hp2eq] at hpsum
        have heq : p.1 + (p.1 - d) = p.1 + p.1 - d := by abel
        rw [heq] at hpsum
        exact hpsum
      · have hp2eq : p.2 = p.1 - d := by
          have h1 : p.1 = d + p.2 := (sub_eq_iff_eq_add.mp hpdiff)
          rw [h1]
          abel
        exact Prod.ext rfl hp2eq.symm
  have hAcard : ∀ p : ZMod N × ZMod N,
      (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.1))
        ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.2))).card
        = A223 S (p.1 - p.2) :=
    fun p => inter_card_eq_A223 S p.1 p.2
  calc (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          Sub38ExtensionEnergy.pairEnergy38 S r y)
      = ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.1))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - p.2))).card ^ r :=
        sum_pair_univ223 S r
    _ = ∑ p ∈ S ×ˢ S,
          (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then A223 S (p.1 - p.2) ^ r else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
        · rw [ite_eq_left h, ite_eq_left h, hAcard p]
        · rw [ite_eq_right h, ite_eq_right h]
    _ = ∑ d : ZMod N, ∑ p ∈ (S ×ˢ S).filter (fun p : ZMod N × ZMod N => p.1 - p.2 = d),
          (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then A223 S (p.1 - p.2) ^ r else 0) := by
        rw [Finset.sum_fiberwise_of_maps_to
          (g := fun p : ZMod N × ZMod N => p.1 - p.2)
          (fun p _ => Finset.mem_univ _)]
    _ = ∑ d : ZMod N, B223 S d * A223 S d ^ r := by
        apply Finset.sum_congr rfl
        intro d _
        have hterm : ∀ p ∈ (S ×ˢ S).filter (fun p : ZMod N × ZMod N => p.1 - p.2 = d),
            (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
              then A223 S (p.1 - p.2) ^ r else 0)
              = if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
                then A223 S d ^ r else 0 := by
          intro p hp
          have hpd : p.1 - p.2 = d := (Finset.mem_filter.mp hp).2
          by_cases h : p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
          · rw [ite_eq_left h, ite_eq_left h, hpd]
          · rw [ite_eq_right h, ite_eq_right h]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        rw [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, hcardfiber d]
        simp [mul_comm]

/-- Corollary (`r=1`): `Σ_{all}pair ≤ Σ_d A(d)²` (from `B≤A`). -/
theorem sum_pair_univ_le_sum_A_sq223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    ∑ y : Fin 1 → ZMod N, Sub38ExtensionEnergy.pairEnergy38 S 1 y
      ≤ ∑ d : ZMod N, A223 S d ^ 2 := by
  have h := sum_pair_univ_eq_sum_BA223 hNodd S 1
  rw [h]
  apply Finset.sum_le_sum
  intro d _
  have hBA := B_le_A223 hNodd S d
  have hpow1 : A223 S d ^ 1 = A223 S d := pow_one _
  calc B223 S d * A223 S d ^ 1 ≤ A223 S d * A223 S d ^ 1 :=
        Nat.mul_le_mul_right _ hBA
    _ = A223 S d ^ 2 := by rw [pow_one, pow_two]

/-! ## §3. Weighted transfer and the exact remaining hypothesis -/

/-- If `E_y = ∅` then `pair(E_y) = 0`. -/
theorem pairEnergy38_eq_zero_of_card_eq_zero223 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N)
    (hE : (Sub38ExtensionEnergy.extSet38 S r y).card = 0) :
    Sub38ExtensionEnergy.pairEnergy38 S r y = 0 := by
  have hEe : Sub38ExtensionEnergy.extSet38 S r y = ∅ := Finset.card_eq_zero.mp hE
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [hEe]
  simp

/-- **Weighted transfer**: for any fibre bound `M>0` on `good_r`,
`(Σ_{good}pair)/M ≤ Σ_{good}pair/|E_y|`. -/
theorem sum_pair_div_ge223 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    {r : ℕ} {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ M) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) / M
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y hy
  by_cases hE0 : (Sub38ExtensionEnergy.extSet38 S r y).card = 0
  · have hpair0 := pairEnergy38_eq_zero_of_card_eq_zero223 S r y hE0
    simp [hpair0, hE0]
  · have hEposR : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hE0
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hEposR (hM y hy)

/-- **Conditional `AvgPairEighth220`**: from the explicit numeric
hypothesis `hHyp223` (a lower bound on `Σ_{good_r}pair(E_y)` at scale
`target·M_r`, for fibre bounds `M_r`). With `M_r = |S|` this is the
`|S|`-scale form discussed in the header; it is **not** proved here. -/
theorem avgPairEighth220_of_sum_pair_ge223 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (M : ℕ → ℝ) (hMpos : ∀ r : ℕ, 0 < M r)
    (hMbound : ∀ r : ℕ, ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ M r)
    (hHyp : ∀ r : ℕ, 1 ≤ r → r < kf →
      (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) * M r
        ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) :
    AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  have hM := hMpos r
  have hMw := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r) hM
    (hMbound r)
  have htarget : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ((1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) * M r) / M r := by
    rw [mul_div_cancel_right₀ _ hM.ne']
  rw [htarget]
  exact le_trans ((div_le_div_iff_of_pos_right hM).mpr (hHyp r hr1 hrkf)) hMw

/-- Specialisation with the crude fibre bound `M_r = |S|` (needs `S`
nonempty for `M_r>0`): the `|S|`-scale numeric hypothesis implies
`AvgPairEighth220`. -/
theorem avgPairEighth220_of_sum_pair_ge_card223 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hSpos : 0 < S.card)
    (hHyp : ∀ r : ℕ, 1 ≤ r → r < kf →
      (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          * (S.card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) :
    AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  apply avgPairEighth220_of_sum_pair_ge223 (fun _ => (S.card : ℝ))
  · intro _
    exact_mod_cast hSpos
  · intro r y hy
    exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y)
  · exact hHyp

/-! ## §4. Finite counterexample to `B(d) = A(d)` -/

/-- `S = {0,1,2} ⊆ ZMod 9`, `d = 2`: `A(2) = 2` but `B(2) = 1`.
Hence the sketch's identification `B(d) = A(d)` is false; only
`B(d) ≤ A(d)` holds in general (`B_le_A223`). -/
theorem A223_ne_B223_counterexample223 :
    A223 ({0, 1, 2} : Finset (ZMod 9)) 2 ≠ B223 ({0, 1, 2} : Finset (ZMod 9)) 2 := by
  decide

theorem A223_counterexample223_value :
    A223 ({0, 1, 2} : Finset (ZMod 9)) 2 = 2 := by
  decide

theorem B223_counterexample223_value :
    B223 ({0, 1, 2} : Finset (ZMod 9)) 2 = 1 := by
  decide

/-! ## §5. `Σ_d B(d) = midRepScale` and the pairwise threshold split -/

/-- `Σ_d B(d) = pairEnergy38 S 0` (level-0 pair energy), from the
grouping identity at `r = 0`. -/
theorem sum_B223_eq_pairEnergy_zero223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    ∑ d : ZMod N, B223 S d
      = Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) := by
  have h := sum_pair_univ_eq_sum_BA223 hNodd S 0
  simp only [pow_zero, mul_one] at h
  rw [← h, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  exact (Subsingleton.elim _ _).symm

/-- Real form: `Σ_d B(d) = midRepSum44 S` (odd `N`). In particular, for
`τ₁ = tau1Canon S = midRepSum44 S / (2|S|)`, `Σ_d B(d) = 2|S|·τ₁`. -/
theorem sum_B223_eq_midRep223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ d : ZMod N, (B223 S d : ℝ)) = Sub44Propagation.midRepSum44 S := by
  have hnat := sum_B223_eq_pairEnergy_zero223 hNodd S
  have hc : (((∑ d : ZMod N, B223 S d : ℕ)) : ℝ)
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hc
  rw [hc]
  exact (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
    (y := (0 : Fin 0 → ZMod N))).symm

/-- `Σ_d B(d) = 2|S|·τ₁` for `τ₁ = tau1Canon S` (needs `S` nonempty). -/
theorem sum_B223_eq_two_card_tau1Canon223 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) :
    (∑ d : ZMod N, (B223 S d : ℝ))
      = 2 * (S.card : ℝ) * Sub57FinalAssembly.tau1Canon S := by
  rw [sum_B223_eq_midRep223 hNodd S]
  have hScard : ((S.card : ℝ)) ≠ 0 := by exact_mod_cast hSpos.ne'
  unfold Sub57FinalAssembly.tau1Canon
  field_simp

/-- **Pairwise threshold split** (level `s+1`): the good-prefix pair sum
is at least the pairwise-tuple pair sum minus `τ(s+1)` times the
pairwise extension sum. (The bad term is over *pairwise* tuples with
`|E_y| < τ(s+1)` only; non-pairwise tuples do not enter.) -/
theorem sum_pair_good_ge223 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (s : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
        ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ))
      - Sub44Propagation.tau44 τ₁ K (s + 1)
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1),
          ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ) := by
  classical
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1) with hGTdef
  set τv : ℝ := Sub44Propagation.tau44 τ₁ K (s + 1) with hτdef
  have hgoodfilter : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)
      = GT.filter (fun y => τv
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not GT
    (fun y => τv ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ))
  have hbadle : (∑ y ∈ GT.filter
        (fun y => ¬ τv ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ))
      ≤ τv * ∑ y ∈ GT,
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
    have hterm : ∀ y ∈ GT.filter
          (fun y => ¬ τv ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ)
          ≤ τv * ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
      intro y hy
      have hylt : ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) < τv :=
        lt_of_not_ge (Finset.mem_filter.mp hy).2
      have hpairle : ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) ^ 2 := by
        have hnat := Sub38ExtensionEnergy.pairEnergy38_le_sq S (s + 1) y
        have hc : ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ)
            ≤ (((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hc
        exact hc
      refine le_trans hpairle ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hylt.le (Nat.cast_nonneg _)
    calc (∑ y ∈ GT.filter
            (fun y => ¬ τv ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ))
        ≤ ∑ y ∈ GT.filter
            (fun y => ¬ τv ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            τv * ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ τv * ∑ y ∈ GT,
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ => by
              have hτnn : (0 : ℝ) ≤ τv :=
                (Sub44Propagation.tau44_pos hτ₁pos hKpos (s + 1)).le
              exact mul_nonneg hτnn (Nat.cast_nonneg _))
  rw [hgoodfilter]
  linarith [hsplit, hbadle]

/-- The fibre of a constant tuple `(t,…,t)` (`s+1` entries) is the
level-1 fibre `E_{(t)}`. -/
theorem extSet38_const223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (s : ℕ) (t : ZMod N) :
    Sub38ExtensionEnergy.extSet38 S (s + 1) (fun _ => t)
      = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t) := by
  classical
  ext a
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS,
    Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨haS, hall⟩
    refine ⟨haS, fun j => hall 0⟩
  · rintro ⟨haS, hall⟩
    refine ⟨haS, fun j => hall 0⟩

/-- Constant tuples are pairwise tuples, so the pairwise-tuple pair sum
at level `s+1` is at least the level-1 constant-tuple sum
`Q₁ = Σ_{t∈S} pair(E_{(t)})`. -/
theorem sum_pair_goodTuples_ge_const223 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (s : ℕ) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
          ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ) := by
  classical
  have hconstpair : ∀ t : ZMod N,
      Sub38ExtensionEnergy.pairEnergy38 S (s + 1) (fun _ => t)
        = Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) := by
    intro t
    unfold Sub38ExtensionEnergy.pairEnergy38
    rw [extSet38_const223]
  have himage : (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      = ∑ z ∈ S.image (fun t => (fun _ : Fin (s + 1) => t)),
          ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) z : ℕ) : ℝ) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t _
      rw [hconstpair t]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin (s + 1))
      simpa using h0
  rw [himage]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hz
    exact Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩)
  · intro y _ _
    exact Nat.cast_nonneg _

/-- Combined pairwise bound: `Σ_{good}pair ≥ Q₁ - τ(s+1)·Σ_{pairwise}|E|`
at level `s+1`, where `Q₁ = Σ_{t∈S}pair(E_{(t)})`. (Numerically this
bound is vacuous for random-like `S` — e.g. random100/`N=2003`:
`Q₁=1708 < τ₁·midRep≈1824` at `s=0` — because the threshold-bad bound
`pair ≤ τ|E|` loses the factor `≈1/α` there; it is recorded as the
exact pairwise reduction, not as a sufficient estimate.) -/
theorem sum_pair_good_ge_const223 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) (s : ℕ) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      - Sub44Propagation.tau44 τ₁ K (s + 1)
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
            ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1),
          ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ) := by
  have h1 := sum_pair_goodTuples_ge_const223 S s
  have h2 := sum_pair_good_ge223 hτ₁pos hKpos (S := S) (τ₁ := τ₁) (K := K) s
  linarith [h1, h2]

end Erdos787Analytic.Sub223AvgPairEighth

#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_univ223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.B_le_A223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_A223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.energy_A223_ge223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_univ_eq_sum_BA223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_univ_le_sum_A_sq223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_div_ge223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.avgPairEighth220_of_sum_pair_ge223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.avgPairEighth220_of_sum_pair_ge_card223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.A223_ne_B223_counterexample223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_B223_eq_midRep223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_B223_eq_two_card_tau1Canon223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_good_ge223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_goodTuples_ge_const223
#print axioms Erdos787Analytic.Sub223AvgPairEighth.sum_pair_good_ge_const223
