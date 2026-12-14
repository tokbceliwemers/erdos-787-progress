import Erdos787Analytic.Sub527Row

/-!
# Sub491 — Dens490 averaged form ⇒ kept-mass Row489 ⇒ trim kept branch

Scratch only: `C:\Temp\opencode\sub491_dens490.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub529Dens490`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub491_dens490.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Context and what is (not) proved

Sub527Row.Dens490 packages (i) pointwise fibre densities
`d_a ∈ γ0[1-εeq, 1+εeq]` on `Φ(B0)`, (ii) a **per-`(x,b)`** within-fibre
midpoint correlation lower bound, and (iii) tuple Gram upper bounds at
orders `m = 2, 2k` for **all** tuples (including repeated entries).
Clause (ii) (and the pointwise form of (i)) is false worst-case
(Sub525Dens: fat-Cantor digit example; within-fibre clause refuted on
`ZMod 9`; Sub510 fibre example), so Sub527's
`row489_of_dens490490` (pointwise Row489 for every `x ∈ X0`) rests on a
hypothesis that cannot be supplied pointwise.  This file proves the
**kept-mass weakening** actually consumed by the Sub438 trim interface
(`trim438_spec438`, η = 1/(10000d), d = 9216k²): it is enough that the
row mean `rowMean(x) = rowCount(x)/(γ0|X0|)` exceed `1 - 1/d` on a set
of mass `≥ (1-η)|X0|`, provided the averaged row (discNorm) lower bound
and a pointwise row **upper** bound hold.  The Markov/deficit argument
is abstract (§1) and instantiated at §2.

Two honest flags, proved below:

* **The upper row bound is necessary and is not implied by the averaged
  lower bound.**  `avg_alone_not_kept491` (§6): rows `(100, 0)` on
  `Fin 2` have average `50 ≥ 1` but kept fraction `1/2`.  Sub527's
  tuple clause at `m = 2` does **not** supply the needed `m = 1` upper
  bound in a usable form: with a repeated tuple `(x,x)` it bounds
  `rowCount(x) ≤ (1+εeq)γ0²|X0|` (`rowCount_le_of_dens490_tuple491`),
  and combined with Row489 it forces
  `γ0 ≥ (1-1/d)/(1+εeq) ≈ 1` (`gamma0_ge_of_dens490_tuple_row491`) —
  i.e. Dens490 + Row489 is only realisable at `γ0 ≈ 1`.  The upper
  clause of `Dens490Avg491` below is therefore stated explicitly as
  the order-1 (m = 1) row upper bound
  `rowCount(x) ≤ (1+εup)γ0|X0|`, to be supplied by the
  hno/Janson/Fourier route (separate task, not proved here).
* **Scale.**  Markov gives bad mass `≤ d·(δ+εup)·|X0|`.  Trim needs
  bad mass `≤ η|X0|` with `η = 1/(10000d)`, i.e.
  `d(δ+εup) ≤ 1/(10000d)`, i.e. `δ, εup ≲ 1/(20000d²)` (`budget491`).
  Sub527's budget `εeq ≤ 1/(10000d)` is one factor of `d` too weak for
  the Markov route (its pointwise correlation clause bypasses Markov).
  Deriving the averaged pair lower bound
  `M = #{(x,y) : mid x y ∈ X0} ≥ γ0(1-δ)|X0|²` (equivalently
  `discNorm442 ≥ 1-δ`, §5 iff) from hno/Janson491 is **not** done here;
  `Dens490Avg491` isolates exactly that interface.  §3 shows the
  fibre-averaged form (averaged over **all** pairs `(x,y)`, a weakening
  of Sub525's per-`x` FibreAvg490) implies the averaged pair bound.

Bridge: Sub527 `Dens490` (with `0 < γ0 ≤ 1`, `εeq ≤ 1`) does imply
`Dens490Avg491` with `δ = 1-(1-εeq)²`, `εup = εeq`
(`dens490avg_of_dens490527`, §7) — so the kept-mass theorem is a strict
weakening of Sub527's pointwise conclusion from (a strengthening of)
the same averaged inputs, but see the `γ0 ≈ 1` flag above.

## Contents

* §1 abstract Markov: average `≥ 1-δ` + pointwise `≤ 1+εup` ⇒
  bad-card `≤ d(δ+εup)|X0|`, kept-card `≥ (1-d(δ+εup))|X0|`.
* §2 `Dens490Avg491` (averaged pair lower + order-1 row upper) ⇒
  kept491 mass ⇒ trim-mass form under `budget491` budget.
* §3 `Dens490FibAvg491` (pair-averaged fibre density + pair-averaged
  within-fibre L1 + row upper) ⇒ `Dens490Avg491` with
  `δtot = δ + ε2/γ0` (triangle inequality over all pairs).
* §4 trim kept branch for the constant same-centre families
  (`X'' i = kept491sub`), the kept branch of `trim438_spec438`.
* §5 `discNorm442 ≥ 1-δ` iff the averaged pair lower bound.
* §6 necessity counterexample (average alone insufficient).
* §7 Sub527 `Dens490` audit: repeated-tuple upper bound,
  `γ0 ≈ 1` consequence, and the bridge to `Dens490Avg491`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub527Row

namespace Erdos787Analytic.Sub529Dens490

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Definitions: row mean, kept/bad, averaged Dens490 packages -/

/-- Row mean at `x` for the same-centre kernel, as a ratio of counts:
`rowCount(x) / (|X0|·γ0)` (equals `𝔼_y f0 x y` by
`weightedExpect_f0kernel489` when `X0` is nonempty). -/ 
noncomputable def rowMeanZ491 {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ)
    (x : ZMod N) : ℝ :=
  (rowCount489 X0 W0 x : ℝ) / ((X0.card : ℝ) * γ0)

/-- Kept rows (Sub519 threshold): row mean `≥ 1 - 1/(9216k²)`. -/
noncomputable def kept491 {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) :
    Finset (ZMod N) :=
  X0.filter (fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
    rowMeanZ491 X0 W0 γ0 x)

/-- Bad rows: row mean `< 1 - 1/(9216k²)` (filter of the negation). -/
noncomputable def bad491 {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) :
    Finset (ZMod N) :=
  X0.filter (fun x => ¬(1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
    rowMeanZ491 X0 W0 γ0 x))

/-- **Dens490Avg491** (averaged interface): the averaged pair lower
bound (`M = Σ_x rowCount(x) ≥ γ0(1-δ)|X0|²`, i.e. discNorm `≥ 1-δ`)
together with the pointwise order-1 row upper bound
`rowCount(x) ≤ (1+εup)γ0|X0|`.  Both clauses are needed (§6 shows the
average alone is insufficient); neither is derived from hno/Janson
here — this packages exactly what that route must supply. -/
def Dens490Avg491 {N : ℕ} (X0 : Finset (ZMod N)) (γ0 δ εup : ℝ) : Prop :=
  γ0 * (1 - δ) * (X0.card : ℝ) ^ 2 ≤
      ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) ∧
    ∀ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) ≤
      (1 + εup) * γ0 * (X0.card : ℝ)

/-- **Dens490FibAvg491** (fibre-averaged form): averaged over **all**
pairs `(x,y) ∈ X0²` (weaker than Sub525's per-`x` FibreAvg490),
`E[d(mid-fibre)] ≥ γ0(1-δ)` and the within-fibre L1 defect
`Σ|1_{X0}(mid x y) - d(mid-fibre)| ≤ ε2|X0|²`, plus the same
order-1 row upper bound as `Dens490Avg491`. -/
def Dens490FibAvg491 {r N : ℕ} [NeZero N] (hNodd : Odd N)
    (γ : Fin r → AddChar (ZMod N) ℂ) (S X0 : Finset (ZMod N))
    (γ0 δ ε2 εup : ℝ) : Prop :=
  γ0 * (1 - δ) * (X0.card : ℝ) ^ 2 ≤
      ∑ x ∈ X0, ∑ y ∈ X0,
        densS490 γ S (coordMap γ (midZ490 hNodd x y)) ∧
    (∑ x ∈ X0, ∑ y ∈ X0,
      |(if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
        densS490 γ S (coordMap γ (midZ490 hNodd x y))|) ≤
      ε2 * (X0.card : ℝ) ^ 2 ∧
    ∀ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) ≤
      (1 + εup) * γ0 * (X0.card : ℝ)

/-! ## §1. Abstract Markov bound for the bad set -/

/-- **Abstract kept-mass Markov bound.**  If a real row function `r`
on a finset `s` has average `≥ 1-δ` and pointwise upper bound
`r ≤ 1+εup` (`εup ≥ 0`), then the bad set
`{x : r x < 1 - 1/dR}` has card `≤ dR(δ+εup)|s|`, and the kept set has
card `≥ (1 - dR(δ+εup))|s|`.  Proof: deficit sum
`Σ(1-r) ≤ δ|s|`; on kept rows `1-r ≥ -εup`; on bad rows
`1-r > 1/dR`; combine. -/
theorem kept_card_ge_of_avg_upper491 {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {dR δ εup : ℝ} (hdR : 0 < dR) (hε : 0 ≤ εup)
    (havg : (1 - δ) * (s.card : ℝ) ≤ ∑ x ∈ s, r x)
    (hup : ∀ x ∈ s, r x ≤ 1 + εup) :
    (1 - dR * (δ + εup)) * (s.card : ℝ) ≤
        ((s.filter (fun x => 1 - 1 / dR ≤ r x)).card : ℝ) ∧
      ((s.filter (fun x => ¬(1 - 1 / dR ≤ r x))).card : ℝ) ≤
        dR * (δ + εup) * (s.card : ℝ) := by
  classical
  set p : ι → Prop := fun x => 1 - 1 / dR ≤ r x with hpdef
  set K : Finset ι := s.filter p with hKdef
  set B : Finset ι := s.filter (fun x => ¬p x) with hBdef
  have hcardNB : K.card + B.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) p
  have hsumSplit : (∑ x ∈ K, (1 - r x)) + (∑ x ∈ B, (1 - r x)) =
      ∑ x ∈ s, (1 - r x) :=
    Finset.sum_filter_add_sum_filter_not s p (fun x => 1 - r x)
  have hsum1 : ∑ x ∈ s, (1 - r x) = (s.card : ℝ) - ∑ x ∈ s, r x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdef : ∑ x ∈ s, (1 - r x) ≤ δ * (s.card : ℝ) := by
    rw [hsum1]
    have e : (1 - δ) * (s.card : ℝ) = (s.card : ℝ) - δ * (s.card : ℝ) := by
      ring
    rw [e] at havg
    linarith
  have hKge : -εup * (K.card : ℝ) ≤ ∑ x ∈ K, (1 - r x) := by
    have h1 : (∑ x ∈ K, (-εup)) ≤ ∑ x ∈ K, (1 - r x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hxK : x ∈ s ∧ p x := Finset.mem_filter.mp hx
      have hxr : r x ≤ 1 + εup := hup x hxK.1
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have e : (K.card : ℝ) * (-εup) = -εup * (K.card : ℝ) := by ring
    rwa [e] at h1
  have hKcardle : (K.card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hKge2 : -εup * (s.card : ℝ) ≤ ∑ x ∈ K, (1 - r x) := by
    have hmul : εup * (K.card : ℝ) ≤ εup * (s.card : ℝ) :=
      mul_le_mul_of_nonneg_left hKcardle hε
    linarith
  have hBge : (B.card : ℝ) / dR ≤ ∑ x ∈ B, (1 - r x) := by
    have h1 : (∑ x ∈ B, (1 / dR)) ≤ ∑ x ∈ B, (1 - r x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hxB : x ∈ s ∧ ¬p x := Finset.mem_filter.mp hx
      have hlt : r x < 1 - 1 / dR := not_le.mp hxB.2
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have e : (B.card : ℝ) * (1 / dR) = (B.card : ℝ) / dR := mul_one_div _ _
    rwa [e] at h1
  have hBbound : (B.card : ℝ) / dR ≤ (δ + εup) * (s.card : ℝ) := by
    have e : (δ + εup) * (s.card : ℝ) =
        δ * (s.card : ℝ) + εup * (s.card : ℝ) := by ring
    rw [e]
    linarith [hsumSplit, hdef, hKge2, hBge]
  have hBcard : (B.card : ℝ) ≤ dR * (δ + εup) * (s.card : ℝ) := by
    rw [div_le_iff₀ hdR] at hBbound
    have e : dR * (δ + εup) * (s.card : ℝ) =
        (δ + εup) * (s.card : ℝ) * dR := by ring
    rw [e]
    exact hBbound
  have hKcardR : (K.card : ℝ) + (B.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast hcardNB
  refine ⟨?_, ?_⟩
  · have e : (1 - dR * (δ + εup)) * (s.card : ℝ) =
        (s.card : ℝ) - dR * (δ + εup) * (s.card : ℝ) := by ring
    rw [e]
    linarith [hKcardR, hBcard]
  · exact hBcard

/-! ## §2. Kept mass from Dens490Avg491 -/

/-- **Kept mass from the averaged Dens490 interface.**  Under
`Dens490Avg491 X0 γ0 δ εup` (`εup ≥ 0`, `γ0 > 0`, `X0` nonempty),
kept card `≥ (1 - (9216k²)(δ+εup))|X0|`. -/
theorem kept491_card491 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 δ εup : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε : 0 ≤ εup)
    (hDens : Dens490Avg491 X0 γ0 δ εup) :
    (1 - (9216 * (k : ℝ) ^ 2) * (δ + εup)) * (X0.card : ℝ) ≤
      ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdR : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  have hnR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have havg : (1 - δ) * (X0.card : ℝ) ≤
      ∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x := by
    have hsumr : (∑ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x) =
        (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
          ((X0.card : ℝ) * γ0) := by
      simp only [rowMeanZ491]
      exact (Finset.sum_div _ _ _).symm
    rw [hsumr, le_div_iff₀ (mul_pos hnR hγ0)]
    have e : (1 - δ) * (X0.card : ℝ) * ((X0.card : ℝ) * γ0) =
        γ0 * (1 - δ) * (X0.card : ℝ) ^ 2 := by ring
    rw [e]
    exact hDens.1
  have hup : ∀ x ∈ X0, rowMeanZ491 X0 (W0of X0) γ0 x ≤ 1 + εup := by
    intro x hx
    show (rowCount489 X0 (W0of X0) x : ℝ) / ((X0.card : ℝ) * γ0) ≤ 1 + εup
    rw [div_le_iff₀ (mul_pos hnR hγ0)]
    have e : (1 + εup) * ((X0.card : ℝ) * γ0) =
        (1 + εup) * γ0 * (X0.card : ℝ) := by ring
    rw [e]
    exact hDens.2 x hx
  have h := (kept_card_ge_of_avg_upper491 X0
    (rowMeanZ491 X0 (W0of X0) γ0) hdR hε havg hup).1
  exact h

/-- **Trim-mass form under budget.**  If
`(9216k²)(δ+εup) ≤ 1/(10000·9216k²)` (the `trim438_spec438` discard
budget `η = 1/(10000d)`), kept card `≥ (1-η)|X0|`. -/
theorem kept491_card_ge_trim491 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 δ εup : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε : 0 ≤ εup)
    (hDens : Dens490Avg491 X0 γ0 δ εup)
    (hbud : (9216 * (k : ℝ) ^ 2) * (δ + εup) ≤
      1 / (10000 * (9216 * (k : ℝ) ^ 2))) :
    (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ) ≤
      ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) := by
  have h := kept491_card491 hk hX0 hγ0 hε hDens
  have hnR : (0 : ℝ) ≤ (X0.card : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbud hnR
  linarith

/-- **Budget arithmetic:** `δ, εup ≤ 1/(20000d²)` each implies
`d(δ+εup) ≤ 1/(10000d)` (the trim budget above). -/
theorem budget491 {dR δ εup : ℝ} (hdR : 0 < dR)
    (hδ : δ ≤ 1 / (20000 * dR ^ 2)) (hεup : εup ≤ 1 / (20000 * dR ^ 2)) :
    dR * (δ + εup) ≤ 1 / (10000 * dR) := by
  have hdRne : dR ≠ 0 := hdR.ne'
  have hsum : δ + εup ≤ 1 / (10000 * dR ^ 2) := by
    have h2 : δ + εup ≤ 2 * (1 / (20000 * dR ^ 2)) := by linarith
    have e : (2 : ℝ) * (1 / (20000 * dR ^ 2)) = 1 / (10000 * dR ^ 2) := by
      field_simp
      ring
    rwa [e] at h2
  calc dR * (δ + εup) ≤ dR * (1 / (10000 * dR ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hdR.le
    _ = 1 / (10000 * dR) := by
        field_simp

/-! ## §3. Fibre-averaged form ⇒ averaged pair bound -/

/-- Sum of midpoint indicators over all pairs equals the total row
count sum: `Σ_{x,y} 1_{X0}(mid x y) = Σ_x rowCount(x)`. -/ 
theorem sum_ind_mid491 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (X0 : Finset (ZMod N)) :
    (∑ x ∈ X0, ∑ y ∈ X0,
      if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) =
      ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) := by
  classical
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfilter : X0.filter (fun y => midZ490 hNodd x y ∈ X0) =
      X0.filter (fun y => x + y ∈ W0of X0) :=
    Finset.filter_congr fun y _ =>
      (mem_W0of_iff_mid490 hNodd X0 x y).symm
  rw [Finset.sum_boole, hfilter]
  rfl

/-- **Fibre-averaged Dens490 ⇒ Dens490Avg491.**  Pair-averaged fibre
density lower bound + pair-averaged within-fibre L1 defect give the
averaged pair bound with total deficit `δtot = δ + ε2/γ0` (triangle
inequality summed over all pairs); the row upper clause is carried
through unchanged. -/ 
theorem dens490avg_of_fibAvg491 {r N : ℕ} [NeZero N] (hNodd : Odd N)
    {γ : Fin r → AddChar (ZMod N) ℂ} {S X0 : Finset (ZMod N)}
    {γ0 δ ε2 εup : ℝ} (hγ0 : 0 < γ0)
    (hFib : Dens490FibAvg491 hNodd γ S X0 γ0 δ ε2 εup) :
    Dens490Avg491 X0 γ0 (δ + ε2 / γ0) εup := by
  classical
  obtain ⟨hfibre, hwithin, hupper⟩ := hFib
  have hγ0ne : γ0 ≠ 0 := hγ0.ne'
  have htri : (∑ x ∈ X0, ∑ y ∈ X0,
        densS490 γ S (coordMap γ (midZ490 hNodd x y))) ≤
      (∑ x ∈ X0, ∑ y ∈ X0,
        if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) +
      (∑ x ∈ X0, ∑ y ∈ X0,
        |(if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
          densS490 γ S (coordMap γ (midZ490 hNodd x y))|) := by
    calc (∑ x ∈ X0, ∑ y ∈ X0,
          densS490 γ S (coordMap γ (midZ490 hNodd x y)))
        ≤ ∑ x ∈ X0, ∑ y ∈ X0,
            ((if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) +
              |(if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
                densS490 γ S (coordMap γ (midZ490 hNodd x y))|) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          have h1 := le_abs_self
            ((if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
              densS490 γ S (coordMap γ (midZ490 hNodd x y)))
          have h2 := neg_le_abs
            ((if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
              densS490 γ S (coordMap γ (midZ490 hNodd x y)))
          linarith
      _ = (∑ x ∈ X0, ∑ y ∈ X0,
            if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) +
          (∑ x ∈ X0, ∑ y ∈ X0,
            |(if midZ490 hNodd x y ∈ X0 then (1 : ℝ) else 0) -
              densS490 γ S (coordMap γ (midZ490 hNodd x y))|) := by
          simp only [Finset.sum_add_distrib]
  have hrw := sum_ind_mid491 hNodd X0
  refine ⟨?_, hupper⟩
  have heq : γ0 * (1 - (δ + ε2 / γ0)) * (X0.card : ℝ) ^ 2 =
      γ0 * (1 - δ) * (X0.card : ℝ) ^ 2 - ε2 * (X0.card : ℝ) ^ 2 := by
    field_simp
    ring
  rw [heq]
  linarith [hfibre, hwithin, htri, hrw]

/-- Kept mass directly from the fibre-averaged form. -/ 
theorem kept491_card_of_fibAvg491 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S X0 : Finset (ZMod N)} {γ0 δ ε2 εup : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε : 0 ≤ εup)
    (hFib : Dens490FibAvg491 hNodd γ S X0 γ0 δ ε2 εup) :
    (1 - (9216 * (k : ℝ) ^ 2) * ((δ + ε2 / γ0) + εup)) * (X0.card : ℝ) ≤
      ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) :=
  kept491_card491 hk hX0 hγ0 hε (dens490avg_of_fibAvg491 hNodd hγ0 hFib)

/-! ## §4. Trim kept branch (constant same-centre families) -/

/-- Kept rows as a finset of the subtype `↥X0` (the `X'' i` of the
trim kept branch for constant families). -/ 
noncomputable def kept491sub {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) :
    Finset ↥X0 :=
  Finset.univ.filter (fun x : ↥X0 => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
    rowMeanZ491 X0 W0 γ0 (x : ZMod N))

theorem mem_kept491sub {k N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    {x : ↥X0} :
    x ∈ kept491sub (k := k) X0 W0 γ0 ↔
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMeanZ491 X0 W0 γ0 (x : ZMod N) := by
  simp [kept491sub]

theorem card_kept491sub {k N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ} :
    (kept491sub (k := k) X0 W0 γ0).card = (kept491 (k := k) X0 W0 γ0).card := by
  classical
  refine Finset.card_bij (fun x _ => (x : ZMod N)) ?_ ?_ ?_
  · intro x hx
    rw [mem_kept491sub] at hx
    exact Finset.mem_filter.mpr ⟨x.2, hx⟩
  · intro a1 _ a2 _ h
    exact Subtype.ext h
  · intro y hy
    have hy' : y ∈ X0.filter (fun z => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMeanZ491 X0 W0 γ0 z) := hy
    obtain ⟨hyX0, hypred⟩ := Finset.mem_filter.mp hy'
    refine ⟨⟨y, hyX0⟩, ?_, rfl⟩
    rw [mem_kept491sub]
    exact hypred

/-- **Trim kept branch from Dens490Avg491.**  With
`X'' i = kept491sub` for all `i`: every kept row satisfies the
`rowMean438 ≥ 1 - 1/(9216k²)` test against the full frozen target
(the kept branch of `trim438_spec438` for the constant same-centre
kernel), and kept mass `≥ (1 - 1/(10000·9216k²))|X0|` under the
budget `hbud`.  No bad-carrier alternative arises: the kept set is
exhibited directly (compare Sub527 `trim_kept490`, which assumes
pointwise Row489). -/
theorem trim_kept491_of_avg491 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 δ εup : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε : 0 ≤ εup)
    (hDens : Dens490Avg491 X0 γ0 δ εup)
    (hbud : (9216 * (k : ℝ) ^ 2) * (δ + εup) ≤
      1 / (10000 * (9216 * (k : ℝ) ^ 2))) :
    ∃ X'' : Fin k → Finset ↥X0,
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0of X0)
            (fun _ : Fin k => γ0)) (fun _ => Finset.univ) i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ) ≤
        ((X'' i).card : ℝ) := by
  classical
  refine ⟨fun _ => kept491sub (k := k) X0 (W0of X0) γ0, ?_, ?_⟩
  · intro i x hx j _
    rw [← weightedExpect_kernel455_const490]
    have hmem : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMeanZ491 X0 (W0of X0) γ0 (x : ZMod N) :=
      mem_kept491sub.mp hx
    have hweq : weightedExpect uniformWeight
        (f0kernel489 X0 (W0of X0) γ0 x) =
        rowMeanZ491 X0 (W0of X0) γ0 (x : ZMod N) :=
      weightedExpect_f0kernel489 hX0 x
    have hgoal : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (f0kernel489 X0 (W0of X0) γ0 x) := by
      rwa [hweq] 
    exact hgoal
  · intro i
    have hcard := kept491_card_ge_trim491 hk hX0 hγ0 hε hDens hbud
    rw [card_kept491sub]
    exact hcard

/-- **Trim kept branch from the fibre-averaged form** (composition
of §3 and §4), with total deficit `δ + ε2/γ0`. -/ 
theorem trim_kept491_of_fibAvg491 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S X0 : Finset (ZMod N)} {γ0 δ ε2 εup : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε : 0 ≤ εup)
    (hFib : Dens490FibAvg491 hNodd γ S X0 γ0 δ ε2 εup)
    (hbud : (9216 * (k : ℝ) ^ 2) * ((δ + ε2 / γ0) + εup) ≤
      1 / (10000 * (9216 * (k : ℝ) ^ 2))) :
    ∃ X'' : Fin k → Finset ↥X0,
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0of X0)
            (fun _ : Fin k => γ0)) (fun _ => Finset.univ) i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ) ≤
        ((X'' i).card : ℝ) :=
  trim_kept491_of_avg491 hk hX0 hγ0 hε
    (dens490avg_of_fibAvg491 hNodd hγ0 hFib) hbud

/-! ## §5. discNorm equivalence -/

/-- **discNorm lower bound iff averaged pair lower bound.**
`1-δ ≤ discNorm442 B0 (2X0) X0 X0` iff
`γ0(1-δ)|X0|² ≤ Σ_x rowCount(x)` (the `avg` clause of
`Dens490Avg491`), via Sub527 `discNorm442_eq_avg490`. -/ 
theorem discNorm491_iff_avg491 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 δ : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    (1 - δ ≤ discNorm442 B0 (W0of X0) X0 X0) ↔
      γ0 * (1 - δ) * (X0.card : ℝ) ^ 2 ≤
        ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hpos : (0 : ℝ) < γ0 * (X0.card : ℝ) * (X0.card : ℝ) := by positivity
  have e : ∀ a : ℝ, a * (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) =
      γ0 * a * (X0.card : ℝ) ^ 2 := fun a => by ring
  rw [discNorm442_eq_avg490 hγ0eq hγ0 hX0]
  constructor
  · intro h
    rw [le_div_iff₀ hpos] at h
    rwa [e] at h
  · intro h
    rw [le_div_iff₀ hpos, e]
    exact h

/-- discNorm lower bound from `Dens490Avg491` (its `avg` clause). -/ 
theorem discNorm491_ge_of_avg491 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 δ εup : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hDens : Dens490Avg491 X0 γ0 δ εup) :
    1 - δ ≤ discNorm442 B0 (W0of X0) X0 X0 :=
  (discNorm491_iff_avg491 hγ0eq hγ0 hX0).mpr hDens.1

/-! ## §6. Necessity of the upper row bound (counterexample) -/

/-- **Average alone does not give kept mass.**  Rows `(100, 0)` on
`Fin 2` have average `50 ≥ 1` (hence `≥ 1-δ` for every `δ ≥ 0`), but
the kept set at threshold `1 - 1/9216` has card `1 < (1-η)·2` for the
trim budget `η = 1/(10000·9216)`.  So some pointwise (or L¹/L²) upper
control on rows — the `εup` clause of `Dens490Avg491` — is essential
for the Markov step; the averaged pair bound alone (discNorm
`≥ 1-δ`) is insufficient. -/ 
theorem avg_alone_not_kept491 :
    ∃ r : Fin 2 → ℝ, (∀ i, 0 ≤ r i) ∧ (1 : ℝ) ≤ (∑ i, r i) / 2 ∧
      ((Finset.univ.filter
        (fun i => 1 - 1 / (9216 * (1 : ℝ) ^ 2) ≤ r i)).card : ℝ) <
        (1 - 1 / (10000 * (9216 * (1 : ℝ) ^ 2))) * 2 := by
  classical
  refine ⟨fun i => if i = 0 then 100 else 0, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_two]
    simp
    norm_num
  · have hfilter : Finset.univ.filter
        (fun i : Fin 2 => 1 - 1 / (9216 * (1 : ℝ) ^ 2) ≤
          (if i = 0 then (100 : ℝ) else 0)) = {0} := by
      ext i
      fin_cases i <;> simp <;> norm_num
    rw [hfilter]
    simp
    norm_num

/-! ## §7. Audit of Sub527 Dens490 tuple clause; bridge -/

/-- **Repeated-tuple consequence of Sub527 `Dens490`.**  The tuple
clause at `m = 2` with both entries equal to `x` gives
`rowCount(x) ≤ (1+εeq)γ0²|X0|` (the Gram value at `(x,x)` is
`rowCount(x)/(γ0²|X0|)`). -/ 
theorem rowCount_le_of_dens490_tuple491 {k r N : ℕ} [NeZero N]
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq)
    (x : ZMod N) (hx : x ∈ X0) :
    (rowCount489 X0 (W0of X0) x : ℝ) ≤ (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := by
  classical
  have htup := hDens.2.2 2 (Or.inl rfl) (fun _ : Fin 2 => x) (fun _ => hx)
  have hfilter : X0.filter
        (fun y => ∀ i : Fin 2, midZ490 hNodd ((fun _ : Fin 2 => x) i) y ∈ X0) =
      X0.filter (fun y => x + y ∈ W0of X0) := by
    refine Finset.filter_congr fun y _ => ?_
    constructor
    · intro h
      exact (mem_W0of_iff_mid490 hNodd X0 x y).mpr (h 0)
    · intro h i
      exact (mem_W0of_iff_mid490 hNodd X0 x y).mp h
  rw [hfilter] at htup
  exact htup

/-- **`γ0 ≈ 1` forced by Dens490 + Row489.**  Combining the
repeated-tuple bound with pointwise Row489 at any `x ∈ X0` gives
`1 - 1/(9216k²) ≤ (1+εeq)γ0`.  Hence Sub527 `Dens490` together with
Row489 is realisable only when `γ0` is close to `1`; the tuple clause
cannot be the source of the order-1 row upper bound needed in §1 at
small `γ0`. -/ 
theorem gamma0_ge_of_dens490_tuple_row491 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq)
    (hRow : Row489 k X0 (W0of X0) γ0) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ (1 + εeq) * γ0 := by
  classical
  have hX0ne : X0.Nonempty := hX0
  obtain ⟨x, hx⟩ := hX0
  have htup := rowCount_le_of_dens490_tuple491 hNodd hDens x hx
  have hnR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0ne
  have hrow := hRow ⟨x, hx⟩
  rw [weightedExpect_f0kernel489 hX0ne ⟨x, hx⟩] at hrow
  rw [le_div_iff₀ (mul_pos hnR hγ0)] at hrow
  have hcomb : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (γ0 * (X0.card : ℝ)) ≤
      ((1 + εeq) * γ0) * (γ0 * (X0.card : ℝ)) := by
    have e1 : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (γ0 * (X0.card : ℝ)) =
        (1 - 1 / (9216 * (k : ℝ) ^ 2)) * ((X0.card : ℝ) * γ0) := by ring
    have e2 : ((1 + εeq) * γ0) * (γ0 * (X0.card : ℝ)) =
        (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := by ring
    rw [e1, e2]
    exact le_trans hrow htup
  exact (mul_le_mul_iff_left₀ (mul_pos hγ0 hnR)).mp hcomb

/-- **Bridge:** Sub527 `Dens490` (with `0 < γ0 ≤ 1`, `0 ≤ εeq ≤ 1`)
implies `Dens490Avg491` with `δ = 1-(1-εeq)²`, `εup = εeq`: the
average clause is the sum of Sub527's pointwise row-count lower
bound, and the upper clause is the repeated-tuple bound weakened by
`γ0² ≤ γ0`.  (Subject to the `γ0 ≈ 1` flag of the previous theorem
when combined with Row489.) -/ 
theorem dens490avg_of_dens490527 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0 : 0 < γ0) (hγ0le : γ0 ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hX0 : X0.Nonempty)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    Dens490Avg491 X0 γ0 (1 - (1 - εeq) ^ 2) εeq := by
  classical
  refine ⟨?_, ?_⟩
  · have hsumLB : (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ)) ≤
        ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) := by
      calc (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ))
          = ∑ _x ∈ X0, γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) :=
            Finset.sum_le_sum fun x hx =>
              rowCount490_ge_of_dens490 hNodd hε1 hDens x hx
    have e : γ0 * (1 - (1 - (1 - εeq) ^ 2)) * (X0.card : ℝ) ^ 2 =
        (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ)) := by ring
    rw [e]
    exact hsumLB
  · intro x hx
    have htup := rowCount_le_of_dens490_tuple491 hNodd hDens x hx
    have hγ0sq : γ0 ^ 2 ≤ γ0 := by
      nlinarith [mul_nonneg hγ0.le (sub_nonneg.mpr hγ0le)]
    have hε1nn : (0 : ℝ) ≤ 1 + εeq := by linarith
    have hnR : (0 : ℝ) ≤ (X0.card : ℝ) := Nat.cast_nonneg _
    calc (rowCount489 X0 (W0of X0) x : ℝ)
        ≤ (1 + εeq) * γ0 ^ 2 * (X0.card : ℝ) := htup
      _ ≤ (1 + εeq) * γ0 * (X0.card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hγ0sq hε1nn) hnR

#print axioms kept_card_ge_of_avg_upper491
#print axioms kept491_card491
#print axioms kept491_card_ge_trim491
#print axioms budget491
#print axioms sum_ind_mid491
#print axioms dens490avg_of_fibAvg491
#print axioms kept491_card_of_fibAvg491
#print axioms card_kept491sub
#print axioms trim_kept491_of_avg491
#print axioms trim_kept491_of_fibAvg491
#print axioms discNorm491_iff_avg491
#print axioms discNorm491_ge_of_avg491
#print axioms avg_alone_not_kept491
#print axioms rowCount_le_of_dens490_tuple491
#print axioms gamma0_ge_of_dens490_tuple_row491
#print axioms dens490avg_of_dens490527

end
end Erdos787Analytic.Sub529Dens490
