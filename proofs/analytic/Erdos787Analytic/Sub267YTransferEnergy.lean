import Erdos787Analytic.Sub253UniformHno

/-!
# Sub258 (scratch): `YTransfer253` as sums-in-`X` vs sums-in-`2X''` — energy test

Scratch only: `C:\Temp\opencode\sub258_ytransfer_energy.lean`
(report `C:\Temp\opencode\sub258_ytransfer_energy.md`, numerics
`sub258_ytransfer_energy_numeric.py`). No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub258_ytransfer_energy.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Setup (verbatim definitions)

`yPairCount253 A Y = #{(a,b)∈A² : a≠b ∧ a+b∈Y}` and
`YTransfer253 X'' Y L := ∀A⊆X'', yPairCount253 A Y ≤ L·intPairCount X'' A`
(`Sub253UniformHno:101-107`);
`intPairCount X A = #{(a,b)∈A² : a+b∈X.image (·+·)}` (`Sub252MainTerm:78-79`);
`repFun A s = #{(x,y)∈A×A : x+y=s}` (`TuranConflict:9354`, in `Erdos787Analytic`).

Reformulation (`sumCount258`, `energy258`, `partialEnergy258` below):
`R1(A) := Σ_{s∈X} r_A(s) = #{a+b∈X}`, `R2(A) := Σ_{z∈X''} r_A(z+z) = intPairCount X'' A`,
`E(A) := Σ_{s∈A+A} r_A(s)²`, `E₂(A) := Σ_{s∈2X''} r_A(s)²`, `α(A) := E₂(A)/E(A)`.

## Verdict (matched to the Lean below; details in the report)

* **Valid clean energy inequalities (proved here):**
  `R1² ≤ |X|·Σ_{s∈X}r_A(s)² ≤ |X|·E(A)` (`R1_sq_le_energy258`,
  `R1_le_sqrt258`); `E(A) ≤ E(Xp)` for `A⊆Xp` (`energy_mono258`);
  `|A|⁴ ≤ |A+A|·E(A)` (`energy_lower258`, = tree `energy_lower_bound`) and,
  under `A⊆Xp`, `|Xp+Xp|≤Dd·|Xp|`, `|A|⁴ ≤ Dd·|Xp|·E(A)`
  (`energy_lower_doubling258`); partial energy `E₂ ≤ Δ·R2` when `r_A≤Δ`
  (`partialEnergy_le258`), hence the *correct* lower bound is
  `R2 ≥ E₂/Δ`, **not** `R2 ≥ E(A)/Δ`.
* **The sketch step `R2 ≥ E(A)/Δ` is false** (numerics, report §3):
  e.g. binary cube `Xp=X''=A={0,1}^m` (base 3): `E=6^m`, `Δ_A=Δ_p=2^m`,
  `R2=2^m`, so `E/Δ=(3)^m > R2` by `(3/2)^m`; the derived prompt ratio bound
  `|X|Δ²/E=(4/3)^m` is then *below* the true ratio `R1/R2=(3/2)^m`.
  Total energy cannot lower-bound `R2`: energy splits
  `E = E_X + E₂ + E_rest` over disjoint `X`, `2X''`, rest (disjoint since
  `2Xp∩Y=∅`, `X⊆Y`), and `E₂ ≤ Δ·R2` goes the wrong way without a lower
  bound on the share `α=E₂/E`.
* **Corrected conditional ratio (proved):** if `E(A) ≤ K·E₂(A)`
  (i.e. `α(A) ≥ 1/K`, `K≥0`) and `r_A≤Δ`, then
  `R1·E(A) ≤ |X|·K·Δ²·R2` (`sumCount_mul_energy_le258`), and under doubling
  and the largeness condition `|X|·K·Δ²·Dd·|Xp| ≤ L·|A|⁴`,
  `R1 ≤ L·R2` (`sumCount_le_of_large258`).  The `Y`-count splits as
  `yPair ≤ R1 + |Y∖X|·Δ` (`yPair_le_sumCount_add258`).
* **Unconditional small regime (proved, no energy):** `R2≥|A|` (diagonal,
  Sub253 `card_le_intPairCount253`) and `yPair≤|A|²` give
  `yPair ≤ L·R2` whenever `|A|≤L` (`yPair_le_of_card_le258`).
* **Middle gap (report §2, numerics Table 2–3):** even granting the false
  `α=1` step, best case `|X|=|Xp|=Δ_p=P`, the Cauchy energy bound closes
  only for `|A| ≥ P·Dd^{-98.75}` (target `L=Dd^198`), while the small regime
  closes only for `|A|≤Dd^198`.  The gap `(Dd^198, P·Dd^{-98.75})` is
  nonempty iff `log P > 296.75·log Dd`; at produced scale
  `log|X''| ≥ kf^13/2048` (Sub227) vs `log Dd = O(log kf)`, so the gap
  log-width exceeds the whole budget `198·log Dd` by a factor
  `~2^1120` already at `kf=2^88`.  With the correct `α`, the large threshold
  worsens by `α^{-1/2}`.  **Energy alone (total `E` + doubling) therefore
  does not prove `YTransfer253 (Dd kf)^198`; the missing input is exactly a
  partial-energy/equidistribution bound `α(A) ≥ (Dd)^{-O(1)}` uniform in `A`
  (plus control of the `Y∖X` term), which is of UniformInt strength.**
-/

open Erdos787Analytic
open Erdos787Analytic.Sub253UniformHno
open Erdos787Analytic.Sub252MainTerm
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub267YTransferEnergy

/-- `R_T(A) = Σ_{s∈T} r_A(s) = #{(a,b)∈A² : a+b∈T}` (real cast). -/
noncomputable def sumCount258 (A T : Finset ℤ) : ℝ :=
  ∑ s ∈ T, (repFun A s : ℝ)

/-- Additive energy `E(A) = Σ_{s∈A+A} r_A(s)²`. -/
noncomputable def energy258 (A : Finset ℤ) : ℝ :=
  ∑ s ∈ A + A, (repFun A s : ℝ) ^ 2

/-- Partial energy on doubles `E₂(A) = Σ_{z∈X''} r_A(z+z)²` (sum over the image). -/
noncomputable def partialEnergy258 (X'' A : Finset ℤ) : ℝ :=
  ∑ s ∈ X''.image (fun z => z + z), (repFun A s : ℝ) ^ 2

/-! ## §1. Representation counts: monotonicity, vanishing, fibre identity -/

theorem repFun_mono258 {A Xp : Finset ℤ} (h : A ⊆ Xp) (s : ℤ) :
    repFun A s ≤ repFun Xp s := by
  unfold repFun
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨hp1, hp2⟩ := hp
  rw [Finset.mem_product] at hp1 ⊢
  exact ⟨⟨h hp1.1, h hp1.2⟩, hp2⟩

theorem repFun_eq_zero258 {A : Finset ℤ} {s : ℤ} (hs : s ∉ A + A) :
    repFun A s = 0 := by
  unfold repFun
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp1, hp2⟩ := hp
  rw [Finset.mem_product] at hp1
  have hmem : p.1 + p.2 ∈ A + A := Finset.add_mem_add hp1.1 hp1.2
  rw [hp2] at hmem
  exact hs hmem

/-- Fibre identity: `Σ_{s∈T} r_A(s) = #{(a,b)∈A² : a+b∈T}`. -/
theorem sumCount_eq_filterCard258 (A T : Finset ℤ) :
    sumCount258 A T =
      ((((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ T)).card : ℝ)) := by
  classical
  set P : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ T) with hPdef
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ => p.1 + p.2) ↑P ↑T := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    rw [hPdef, Finset.mem_filter] at hp
    exact hp.2
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ s ∈ T, P.filter (fun p => p.1 + p.2 = s)
      = (A ×ˢ A).filter (fun p => p.1 + p.2 = s) := by
    intro s hs
    ext p
    simp only [hPdef, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hs⟩, h.2⟩⟩
  have hnat : P.card = ∑ s ∈ T, repFun A s := by
    rw [hcard]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hfiber s hs]
    rfl
  unfold sumCount258
  simp only [← Nat.cast_sum]
  exact_mod_cast hnat.symm

/-- `R2(A) = Σ_{z∈X''} r_A(z+z) = intPairCount X'' A`. -/
theorem intPairCount_eq_sumCount258 (X'' A : Finset ℤ) :
    intPairCount X'' A = sumCount258 A (X''.image (fun z => z + z)) := by
  unfold intPairCount
  rw [sumCount_eq_filterCard258]

theorem sumCount_nonneg258 (A T : Finset ℤ) : 0 ≤ sumCount258 A T := by
  unfold sumCount258
  exact Finset.sum_nonneg fun s _ => Nat.cast_nonneg _

theorem energy_nonneg258 (A : Finset ℤ) : 0 ≤ energy258 A := by
  unfold energy258
  exact Finset.sum_nonneg fun s _ => by positivity

theorem repFun_real_le_card_Xp258 {A Xp : Finset ℤ} (h : A ⊆ Xp) (s : ℤ) :
    (repFun A s : ℝ) ≤ (Xp.card : ℝ) := by
  have h1 : (repFun A s : ℝ) ≤ (repFun Xp s : ℝ) := by
    exact_mod_cast repFun_mono258 h s
  have h2 : (repFun Xp s : ℝ) ≤ (Xp.card : ℝ) := by
    exact_mod_cast repFun_le_card Xp s
  exact le_trans h1 h2

/-! ## §2. Energy: partial sums, Cauchy upper bound on `R1`, lower bounds -/

/-- Any partial sum of squares is at most the total energy (terms outside
`A+A` vanish).  In particular partial energy on doubles `≤ E(A)`. -/
theorem sum_sq_rep_le_energy258 (A T : Finset ℤ) :
    ∑ s ∈ T, (repFun A s : ℝ) ^ 2 ≤ energy258 A := by
  have heq : ∑ s ∈ T ∩ (A + A), (repFun A s : ℝ) ^ 2
      = ∑ s ∈ T, (repFun A s : ℝ) ^ 2 := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro s hsT hsNot
    have hsNotAA : s ∉ A + A := fun hAA =>
      hsNot (Finset.mem_inter.mpr ⟨hsT, hAA⟩)
    rw [repFun_eq_zero258 hsNotAA]
    simp
  unfold energy258
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun s _ _ => by positivity)

/-- **Cauchy**: `R1(A)² = (Σ_{s∈X} r_A(s))² ≤ |X|·E(A)`. -/
theorem R1_sq_le_energy258 (A T : Finset ℤ) :
    (sumCount258 A T) ^ 2 ≤ (T.card : ℝ) * energy258 A := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun s => (repFun A s : ℝ))
  have hle : ∑ s ∈ T, (repFun A s : ℝ) ^ 2 ≤ energy258 A :=
    sum_sq_rep_le_energy258 A T
  unfold sumCount258
  refine le_trans hcs ?_
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- **Cauchy, square-root form**: `R1(A) ≤ √(|X|·E(A))`. -/
theorem R1_le_sqrt258 (A T : Finset ℤ) :
    sumCount258 A T ≤ Real.sqrt ((T.card : ℝ) * energy258 A) :=
  Real.le_sqrt_of_sq_le (R1_sq_le_energy258 A T)

/-- Total energy is monotone under subsets: `A⊆Xp ⇒ E(A) ≤ E(Xp)`. -/
theorem energy_mono258 {A Xp : Finset ℤ} (h : A ⊆ Xp) :
    energy258 A ≤ energy258 Xp := by
  unfold energy258
  have hsub : A + A ⊆ Xp + Xp := Finset.add_subset_add h h
  calc ∑ s ∈ A + A, (repFun A s : ℝ) ^ 2
      ≤ ∑ s ∈ A + A, (repFun Xp s : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast repFun_mono258 h s) 2
    _ ≤ ∑ s ∈ Xp + Xp, (repFun Xp s : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)

/-- **Energy lower bound (Cauchy)**: `|A|⁴ ≤ |A+A|·E(A)`
(tree `energy_lower_bound`, `TuranConflict:9430`). -/
theorem energy_lower258 (A : Finset ℤ) :
    (A.card : ℝ) ^ 4 ≤ ((A + A).card : ℝ) * energy258 A :=
  energy_lower_bound A

/-- **Energy lower bound under doubling**: `A⊆Xp`, `|Xp+Xp|≤Dd·|Xp|`
imply `|A|⁴ ≤ Dd·|Xp|·E(A)`, i.e. `E(A) ≥ |A|⁴/(Dd·|Xp|)`. -/
theorem energy_lower_doubling258 {A Xp : Finset ℤ} {Dd : ℝ} (hAXp : A ⊆ Xp)
    (hdouble : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    (A.card : ℝ) ^ 4 ≤ Dd * (Xp.card : ℝ) * energy258 A := by
  have hsub : A + A ⊆ Xp + Xp := Finset.add_subset_add hAXp hAXp
  have hcard : ((A + A).card : ℝ) ≤ Dd * (Xp.card : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hdouble
  calc (A.card : ℝ) ^ 4 ≤ ((A + A).card : ℝ) * energy258 A := energy_lower258 A
    _ ≤ (Dd * (Xp.card : ℝ)) * energy258 A :=
        mul_le_mul_of_nonneg_right hcard (energy_nonneg258 A)
    _ = Dd * (Xp.card : ℝ) * energy258 A := by ring

/-! ## §3. Partial energy on doubles: the correct (and only) energy lower bound for `R2` -/

theorem sumCount_le_card_mul258 {A T : Finset ℤ} {Δ : ℝ}
    (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ) :
    sumCount258 A T ≤ (T.card : ℝ) * Δ := by
  unfold sumCount258
  calc ∑ s ∈ T, (repFun A s : ℝ) ≤ ∑ _s ∈ T, Δ :=
        Finset.sum_le_sum fun s _ => hΔ s
    _ = (T.card : ℝ) * Δ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Partial-energy upper bound**: `E₂(A) ≤ Δ·R2(A)` when `r_A≤Δ`.
This is the wrong way for a lower bound on `R2` from total `E(A)`:
it gives `R2 ≥ E₂/Δ` (partial energy on doubles), never `R2 ≥ E(A)/Δ`. -/
theorem partialEnergy_le258 {X'' A : Finset ℤ} {Δ : ℝ}
    (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ) :
    partialEnergy258 X'' A ≤ Δ * intPairCount X'' A := by
  rw [intPairCount_eq_sumCount258]
  unfold partialEnergy258 sumCount258
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  calc (repFun A s : ℝ) ^ 2 = (repFun A s : ℝ) * (repFun A s : ℝ) := by ring
    _ ≤ Δ * (repFun A s : ℝ) :=
        mul_le_mul_of_nonneg_right (hΔ s) (Nat.cast_nonneg _)

theorem partialEnergy_le_energy258 (X'' A : Finset ℤ) :
    partialEnergy258 X'' A ≤ energy258 A :=
  sum_sq_rep_le_energy258 A _

/-! ## §4. `Y`-pairs split: `yPair ≤ R1 + |Y∖X|·Δ` -/

theorem yPair_le_card_sq258 (A Y : Finset ℤ) :
    yPairCount253 A Y ≤ (A.card : ℝ) ^ 2 := by
  unfold yPairCount253
  calc ((((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ))
      ≤ ((A ×ˢ A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (A.card : ℝ) ^ 2 := by
        rw [Finset.card_product]
        push_cast
        ring

theorem yPair_le_sumCount_add258 {A X Y : Finset ℤ} {Δ : ℝ} (hXY : X ⊆ Y)
    (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ) :
    yPairCount253 A Y ≤ sumCount258 A X + ((Y \ X).card : ℝ) * Δ := by
  have hy_le : yPairCount253 A Y ≤ sumCount258 A Y := by
    unfold yPairCount253
    rw [sumCount_eq_filterCard258]
    have hsub : (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)
        ⊆ (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ Y) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hsplit : sumCount258 A Y
      = sumCount258 A X + sumCount258 A (Y \ X) := by
    unfold sumCount258
    have h := Finset.sum_sdiff (s₁ := X) (s₂ := Y)
      (f := fun s => (repFun A s : ℝ)) hXY
    rw [← h, add_comm]
  have hdle : sumCount258 A (Y \ X) ≤ ((Y \ X).card : ℝ) * Δ :=
    sumCount_le_card_mul258 hΔ
  linarith [hy_le, hsplit.le, hdle]

/-- From an `R1`-bound and a `Y∖X`-term bound to a `yPair`-bound. -/
theorem yPair_le_of_sumCount_le258 {A X X'' Y : Finset ℤ} {Δ L1 L2 : ℝ}
    (hXY : X ⊆ Y) (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ)
    (hR1 : sumCount258 A X ≤ L1 * intPairCount X'' A)
    (hd : ((Y \ X).card : ℝ) * Δ ≤ L2 * intPairCount X'' A) :
    yPairCount253 A Y ≤ (L1 + L2) * intPairCount X'' A := by
  have h := yPair_le_sumCount_add258 (A := A) (X := X) (Y := Y) hXY hΔ
  have heq : (L1 + L2) * intPairCount X'' A
      = L1 * intPairCount X'' A + L2 * intPairCount X'' A := by ring
  rw [heq]
  linarith [h, hR1, hd]

/-! ## §5. Small regime (diagonal only, unconditional) -/

/-- **Small `A`**: if `|A|≤L` then `yPair ≤ L·R2`
(`yPair≤|A|²`, `R2≥|A|` diagonal).  No energy used. -/
theorem yPair_le_of_card_le258 {X'' Y A : Finset ℤ} {L : ℝ} (hA : A ⊆ X'')
    (hcard : (A.card : ℝ) ≤ L) :
    yPairCount253 A Y ≤ L * intPairCount X'' A := by
  have hdiag : (A.card : ℝ) ≤ intPairCount X'' A := card_le_intPairCount253 hA
  have hann : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hLnn : (0 : ℝ) ≤ L := le_trans hann hcard
  calc yPairCount253 A Y ≤ (A.card : ℝ) ^ 2 := yPair_le_card_sq258 A Y
    _ = (A.card : ℝ) * (A.card : ℝ) := by ring
    _ ≤ L * (A.card : ℝ) := mul_le_mul_of_nonneg_right hcard hann
    _ ≤ L * intPairCount X'' A := mul_le_mul_of_nonneg_left hdiag hLnn

/-! ## §6. Corrected conditional energy ratio (needs the `α`/`K` input) -/

/-- **Corrected ratio step (division-free)**: if `r_A≤Δ` and
`E(A) ≤ K·E₂(A)` (share `α(A)≥1/K`), `0≤K`, then
`R1·E(A) ≤ |X|·K·Δ²·R2`.  With `K=1` this is the (false in general, see
header) `α=1` sketch; in general `K=α(A)⁻¹` must be supplied. -/
theorem sumCount_mul_energy_le258 {A X X'' : Finset ℤ} {Δ K : ℝ}
    (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ) (hKnn : 0 ≤ K)
    (hK : energy258 A ≤ K * partialEnergy258 X'' A) :
    sumCount258 A X * energy258 A
      ≤ (X.card : ℝ) * K * Δ ^ 2 * intPairCount X'' A := by
  have hR1 : sumCount258 A X ≤ (X.card : ℝ) * Δ := sumCount_le_card_mul258 hΔ
  have hpart : partialEnergy258 X'' A ≤ Δ * intPairCount X'' A :=
    partialEnergy_le258 hΔ
  have hEle : energy258 A ≤ K * (Δ * intPairCount X'' A) :=
    le_trans hK (mul_le_mul_of_nonneg_left hpart hKnn)
  have hsum_nn : 0 ≤ sumCount258 A X := sumCount_nonneg258 A X
  have hcardΔ_nn : 0 ≤ (X.card : ℝ) * Δ := le_trans hsum_nn hR1
  have hmul := mul_le_mul hR1 hEle (energy_nonneg258 A) hcardΔ_nn
  calc sumCount258 A X * energy258 A
      ≤ ((X.card : ℝ) * Δ) * (K * (Δ * intPairCount X'' A)) := hmul
    _ = (X.card : ℝ) * K * Δ ^ 2 * intPairCount X'' A := by ring

/-- **Large regime (conditional)**: under doubling of `Xp`, `r_A≤Δ`,
`E(A)≤K·E₂(A)`, and largeness `|X|·K·Δ²·Dd·|Xp| ≤ L·|A|⁴`, `0<|A|`,
conclude `R1 ≤ L·R2`.  Note the largeness condition is
`|A|⁴ ≥ |X|·K·Δ²·Dd·|Xp|/L` — with `Δ≤|Xp|`, `|X|≥|Xp|` this forces
`|A|` within a `Dd^{O(1)}`-factor of `|Xp|` only when `K=α⁻¹` is
`Dd^{O(1)}`; see report §2 for the middle gap. -/
theorem sumCount_le_of_large258 {A X Xp X'' : Finset ℤ} {Δ K Dd L : ℝ}
    (hAXp : A ⊆ Xp)
    (hdouble : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ))
    (hΔ : ∀ s, (repFun A s : ℝ) ≤ Δ) (hKnn : 0 ≤ K)
    (hK : energy258 A ≤ K * partialEnergy258 X'' A)
    (hlarge : (X.card : ℝ) * K * Δ ^ 2 * (Dd * (Xp.card : ℝ))
      ≤ L * (A.card : ℝ) ^ 4)
    (ha_pos : 0 < (A.card : ℝ)) :
    sumCount258 A X ≤ L * intPairCount X'' A := by
  have hmul := sumCount_mul_energy_le258 (A := A) (X := X) (X'' := X'') hΔ hKnn hK
  have hElow := energy_lower_doubling258 hAXp hdouble
  have hsum_nn : 0 ≤ sumCount258 A X := sumCount_nonneg258 A X
  have hDdPnn : 0 ≤ Dd * (Xp.card : ℝ) :=
    le_trans (Nat.cast_nonneg _) hdouble
  have hint_nn : 0 ≤ intPairCount X'' A := intPairCount253_nonneg X'' A
  have step1 : (A.card : ℝ) ^ 4 * sumCount258 A X
      ≤ (A.card : ℝ) ^ 4 * (L * intPairCount X'' A) := by
    calc (A.card : ℝ) ^ 4 * sumCount258 A X
        ≤ (Dd * (Xp.card : ℝ) * energy258 A) * sumCount258 A X :=
          mul_le_mul_of_nonneg_right hElow hsum_nn
      _ = (Dd * (Xp.card : ℝ)) * (sumCount258 A X * energy258 A) := by ring
      _ ≤ (Dd * (Xp.card : ℝ))
            * ((X.card : ℝ) * K * Δ ^ 2 * intPairCount X'' A) :=
          mul_le_mul_of_nonneg_left hmul hDdPnn
      _ = ((X.card : ℝ) * K * Δ ^ 2 * (Dd * (Xp.card : ℝ)))
            * intPairCount X'' A := by ring
      _ ≤ (L * (A.card : ℝ) ^ 4) * intPairCount X'' A :=
          mul_le_mul_of_nonneg_right hlarge hint_nn
      _ = (A.card : ℝ) ^ 4 * (L * intPairCount X'' A) := by ring
  exact le_of_mul_le_mul_left step1 (pow_pos ha_pos 4)

end Erdos787Analytic.Sub267YTransferEnergy

#print axioms Erdos787Analytic.Sub267YTransferEnergy.repFun_mono258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.sumCount_eq_filterCard258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.intPairCount_eq_sumCount258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.sum_sq_rep_le_energy258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.R1_sq_le_energy258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.R1_le_sqrt258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.energy_mono258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.energy_lower_doubling258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.partialEnergy_le258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.yPair_le_sumCount_add258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.yPair_le_of_card_le258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.sumCount_mul_energy_le258
#print axioms Erdos787Analytic.Sub267YTransferEnergy.sumCount_le_of_large258
