import Mathlib
import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub255FibreUniform

/-!
# Sub259 (scratch): Sanders/GAP audit — formalised feasible parts

Scratch only: `C:\Temp\opencode\sub259_sanders_audit.lean`.  No edits to
`proofs/`.  Verify with `lake env lean C:\Temp\opencode\sub259_sanders_audit.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.

## What is proved here

* §1 (`ruzsa_covering_int259`, `exists_cover_of_doubling_int259`,
  `card_sub_self_le_of_doubling_int259`,
  `card_two_nsmul_sub_two_nsmul_le_int259`): the `ℤ` specialisations of the
  in-tree Ruzsa covering lemma (`TuranConflict.lean:20196`, from Mathlib's
  `Finset.ruzsa_covering_add`), Plünnecke (`TuranConflict.lean:8507`) and the
  Ruzsa triangle consequence (`TuranConflict.lean:2557`).  In particular, if
  `|Xp + Xp| ≤ Dd·|Xp|` in `ℤ` then `Xp` is covered by `≤ Dd` translates of
  `Xp - Xp`, `|Xp - Xp| ≤ Dd²|X|`, and `|2•Xp - 2•Xp| ≤ Dd⁴|Xp|`.
  (The assignment asked to prove Ruzsa covering in `ℤ` *if absent*; it is
  present in-tree, so these are corollaries, not a re-proof.)
* §2: a generic witness-set version of Sub268's partition bound
  (`pairSetMid259`, `pairCount259`, `card_sq_le_classes259`), for an arbitrary
  witness finset `W ⊆ ℤ` in place of Sub268's `X''`, any class function `cls`,
  and per-class loss `L`: `|A|² ≤ (#classes · L) · pairCount W A`.
* §3: genuine GAP data in coordinates: `gapEval259` (linear evaluation
  `v ↦ Σ v i · step i`), `gapBox259` (image of a coordinate box), the proper
  (`gapEval` injective on the box) cardinality formula `|Box| = ∏ (len i)`
  (`proper_gap_card259`), the parity-vector class function
  `parityVec259 coord a = fun i => coord a i % 2` with exactly `2^d` classes,
  and the key midpoint lemma `gap_midpoint_mem_box259`: two points of `A`
  with equal parity vectors have their (integral) midpoint in the GAP box.
* §4: the box-uniform bound that *does* follow from GAP + parity alone
  (`card_sq_le_two_pow_mul_pairCount_box259`):
  `|A|² ≤ 2^d · pairCount Box A` (midpoints allowed anywhere in the box).
  The passage from box-midpoints to `X''`-midpoints (`intPairCount X'' A`)
  is **not** implied by GAP size/density alone (see report: Behrend sphere
  in a box, cf. in-tree Sub252 §5 `uniform_doubling_false252`); the conditional
  theorem `uniform_of_concrete_gap259` therefore takes the equidistribution
  transfer `pairCount Box A ≤ R · intPairCount X'' A` as an explicit
  hypothesis `hEquid`, and concludes `UniformInt252 X'' (2^d · R)`, hence
  `FibreUniformInt255 X'' f (2^d · R)` (`fibreUniform_of_gap_model259`),
  with the explicit loss `lam = 2^d · R`.
* §5: budget-shape real lemmas (`two_pow_mul_le_exp259`, `le_K_of_log_le259`,
  `not_le_pow_of_log_lt259`): a Sanders-type loss `exp(O((log Dd)²))` fits the
  FibreUniform budget `K = 8·exp(363·kf)` eventually, but exceeds any
  `(Dd)^C0` budget (`C0 ≤ 200`) once `(log Dd)²`-coefficient beats `C0`.

Not proved (and, by the sphere obstruction, not provable from the stated
data alone): a Sanders GAP-modelling theorem in `ℤ` (absent in-tree; see
report inventory), and `hEquid` from `|Box| ≤ R·|X''|` density.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub272SandersAudit

/-! ## §1. Ruzsa covering / Plünnecke / triangle in `ℤ` (in-tree corollaries) -/

/-- **Ruzsa covering in `ℤ`** (specialisation of in-tree
`ruzsa_covering_card_mul_le_card_add`, `TuranConflict.lean:20196`, itself from
Mathlib's `Finset.ruzsa_covering_add`): for nonempty `B` there is `T ⊆ A` with
`A ⊆ T + (B - B)` and `#T * #B ≤ #(A + B)`. -/
theorem ruzsa_covering_int259 {A B : Finset ℤ} (hB : B.Nonempty) :
    ∃ T ⊆ A, A ⊆ T + (B - B) ∧ T.card * B.card ≤ (A + B).card
      ∧ ∀ a ∈ A, ∃ t ∈ T, ∃ d ∈ B - B, a = t + d :=
  Erdos787Analytic.ruzsa_covering_card_mul_le_card_add hB

/-- **Covering number from doubling in `ℤ`**: if `|Xp + Xp| ≤ Dd·|Xp|` then
`Xp` is covered by `≤ Dd` translates of `Xp - Xp` (centres in `Xp`).  This is
the "`≤Dd` translates" claim quoted in Sub250's header
(`Sub250GapFibre.lean:78-80`, there recorded as not formalised; the covering
itself is the in-tree Ruzsa lemma above). -/
theorem exists_cover_of_doubling_int259 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    ∃ T ⊆ Xp, Xp ⊆ T + (Xp - Xp) ∧ (T.card : ℝ) ≤ Dd
      ∧ ∀ a ∈ Xp, ∃ t ∈ T, ∃ d ∈ Xp - Xp, a = t + d := by
  obtain ⟨T, hTXp, hcov, hmul, hpt⟩ := ruzsa_covering_int259 hXp
  have hpos : (0 : ℝ) < (Xp.card : ℝ) := by exact_mod_cast hXp.card_pos
  have hmulR : (T.card : ℝ) * (Xp.card : ℝ) ≤ Dd * (Xp.card : ℝ) := by
    have h1 : (T.card : ℝ) * (Xp.card : ℝ) ≤ (((Xp + Xp).card : ℕ) : ℝ) := by
      exact_mod_cast hmul
    exact le_trans h1 hDd
  have hTle : (T.card : ℝ) ≤ Dd := by
    by_contra hcon
    push Not at hcon
    have hlt := mul_lt_mul_of_pos_right hcon hpos
    linarith [hmulR, hlt]
  exact ⟨T, hTXp, hcov, hTle, hpt⟩

/-- **Difference-set bound from doubling in `ℤ`**: `|Xp - Xp| ≤ Dd²·|Xp|`,
from the in-tree Ruzsa triangle consequence
`card_sub_self_mul_card_le_card_add_self_sq` (`TuranConflict.lean:2557`):
`|X - X|·|X| ≤ |X + X|²`. -/
theorem card_sub_self_le_of_doubling_int259 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    ((Xp - Xp).card : ℝ) ≤ Dd ^ 2 * (Xp.card : ℝ) := by
  have hpos : (0 : ℝ) < (Xp.card : ℝ) := by exact_mod_cast hXp.card_pos
  have htri := Erdos787Analytic.card_sub_self_mul_card_le_card_add_self_sq Xp
  have htriR : ((Xp - Xp).card : ℝ) * (Xp.card : ℝ)
      ≤ (((Xp + Xp).card : ℝ)) ^ 2 := by
    have h1 : (((Xp - Xp).card * Xp.card : ℕ) : ℝ)
        ≤ (((Xp + Xp).card * (Xp + Xp).card : ℕ) : ℝ) := by exact_mod_cast htri
    push_cast at h1
    calc ((Xp - Xp).card : ℝ) * (Xp.card : ℝ)
        ≤ ((Xp + Xp).card : ℝ) * ((Xp + Xp).card : ℝ) := h1
      _ = (((Xp + Xp).card : ℝ)) ^ 2 := by ring
  have hsq : (((Xp + Xp).card : ℝ)) ^ 2 ≤ (Dd * (Xp.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hDd 2
  have hle : ((Xp - Xp).card : ℝ) * (Xp.card : ℝ)
      ≤ (Dd ^ 2 * (Xp.card : ℝ)) * (Xp.card : ℝ) := by
    have e : (Dd * (Xp.card : ℝ)) ^ 2 = (Dd ^ 2 * (Xp.card : ℝ)) * (Xp.card : ℝ) := by ring
    rw [e] at hsq
    exact le_trans htriR hsq
  by_contra hcon
  push Not at hcon
  have hlt := mul_lt_mul_of_pos_right hcon hpos
  linarith [hle, hlt]

/-- **Plünnecke in `ℤ`** (specialisation of in-tree real form
`card_two_nsmul_sub_two_nsmul_le_real`, `TuranConflict.lean:8507`): if
`|Xp + Xp| ≤ Dd·|Xp|` then `|2•Xp - 2•Xp| ≤ Dd⁴·|Xp|`.  This is the bound
used throughout the tree to put the Freiman embedding modulus in range
`N ≤ 8·Dd⁴·|Xp| + 1`. -/
theorem card_two_nsmul_sub_two_nsmul_le_int259 {Xp : Finset ℤ} (hXp : Xp.Nonempty)
    {Dd : ℝ} (hDd : ((Xp + Xp).card : ℝ) ≤ Dd * (Xp.card : ℝ)) :
    (((2 • Xp - 2 • Xp).card : ℝ)) ≤ Dd ^ 4 * (Xp.card : ℝ) :=
  Erdos787Analytic.card_two_nsmul_sub_two_nsmul_le_real hXp hDd

/-! ## §2. Generic partition bound (witness set `W`, arbitrary classes) -/

/-- Midpoint pair set with witnesses in `W` (Sub268 `pairSetMid258` with the
witness set generalised from `X''` to `W`). -/
def pairSetMid259 (W B : Finset ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z))

/-- Midpoint pair count with witnesses in `W` (real cast).  For `W = X''`
this is definitionally the in-tree `Sub252MainTerm.intPairCount`. -/
noncomputable def pairCount259 (W B : Finset ℤ) : ℝ :=
  ((pairSetMid259 W B).card : ℝ)

theorem intPairCount_eq_pairCount259 (X A : Finset ℤ) :
    Sub252MainTerm.intPairCount X A = pairCount259 X A := rfl

/-- **Partition bound (nat form)**: same-class midpoint pair counts over
disjoint classes sum to at most the full pair count.  (Proof pattern of
Sub268 `sum_pairSetMid258_card_le_intPairCount`.) -/
theorem sum_pairSetMid259_card_le {ι : Type*} [DecidableEq ι]
    {cls : ℤ → ι} {C : Finset ι} {W A : Finset ℤ} :
    (∑ c ∈ C, (pairSetMid259 W (A.filter fun a => cls a = c)).card)
      ≤ (pairSetMid259 W A).card := by
  classical
  have hdisj : (C : Set ι).PairwiseDisjoint
      (fun c => pairSetMid259 W (A.filter fun a => cls a = c)) := by
    intro c _hc d _hd hcd
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : cls p.1 = c := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have h2 : cls p.1 = d := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).2
    exact hcd (h1.symm.trans h2)
  have hsub : C.biUnion (fun c => pairSetMid259 W (A.filter fun a => cls a = c))
      ⊆ pairSetMid259 W A := by
    intro p hp
    obtain ⟨c, _hc, hp'⟩ := Finset.mem_biUnion.mp hp
    have hpA1 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).1
    have hpA2 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpA1, hpA2⟩, (Finset.mem_filter.mp hp').2⟩
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- **Cauchy combination (generic `W`)**: if every class satisfies
`|A_c|² ≤ L · (same-class midpoint pairs with witnesses in `W`)`, then
`|A|² ≤ (#classes · L) · pairCount W A`.  (Sub268
`card_sq_le_classes_mul_intPairCount258` with `W` generalised.) -/
theorem card_sq_le_classes259 {ι : Type*} [DecidableEq ι]
    {cls : ℤ → ι} {C : Finset ι} {W A : Finset ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hmaps : ∀ a ∈ A, cls a ∈ C)
    (hclass : ∀ c ∈ C,
      ((A.filter fun a => cls a = c).card : ℝ) ^ 2
        ≤ L * ((pairSetMid259 W (A.filter fun a => cls a = c)).card : ℝ)) :
    (A.card : ℝ) ^ 2 ≤ ((C.card : ℝ) * L) * pairCount259 W A := by
  classical
  have hsumNat := sum_pairSetMid259_card_le (cls := cls) (C := C) (W := W) (A := A)
  have hsumReal : (∑ c ∈ C,
        ((pairSetMid259 W (A.filter fun a => cls a = c)).card : ℝ))
      ≤ pairCount259 W A := by
    unfold pairCount259
    rw [← Nat.cast_sum]
    exact_mod_cast hsumNat
  have hmapsTo : Set.MapsTo cls (↑A : Set ℤ) (↑C : Set ι) := by
    intro a ha
    exact Finset.mem_coe.mpr (hmaps a (Finset.mem_coe.mp ha))
  have hcardNat : A.card = ∑ c ∈ C, (A.filter fun a => cls a = c).card :=
    Finset.card_eq_sum_card_fiberwise hmapsTo
  have hcardReal : (A.card : ℝ)
      = ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) := by
    rw [hcardNat]
    push_cast
    rfl
  have hCS := _root_.sq_sum_le_card_mul_sum_sq (s := C)
    (f := fun c => ((A.filter fun a => cls a = c).card : ℝ))
  have hsumSq : (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2)
      ≤ L * (∑ c ∈ C,
          ((pairSetMid259 W (A.filter fun a => cls a = c)).card : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => hclass c hc
  calc (A.card : ℝ) ^ 2
      = (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ)) ^ 2 := by rw [hcardReal]
    _ ≤ (C.card : ℝ)
          * ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2 := hCS
    _ ≤ (C.card : ℝ)
          * (L * (∑ c ∈ C,
              ((pairSetMid259 W (A.filter fun a => cls a = c)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsumSq (Nat.cast_nonneg _)
    _ = ((C.card : ℝ) * L)
          * (∑ c ∈ C,
              ((pairSetMid259 W (A.filter fun a => cls a = c)).card : ℝ)) := by ring
    _ ≤ ((C.card : ℝ) * L) * pairCount259 W A :=
        mul_le_mul_of_nonneg_left hsumReal
          (mul_nonneg (Nat.cast_nonneg _) hL)

/-- If **every** pair of `B` has its midpoint in `W`, then
`|B|² ≤ pairCount W B` (per-class loss `1`). -/
theorem card_sq_le_pairCount_of_all_mid259 {W B : Finset ℤ}
    (h : ∀ a ∈ B, ∀ b ∈ B, ∃ z ∈ W, a + b = z + z) :
    ((B.card : ℝ) ^ 2) ≤ pairCount259 W B := by
  classical
  have hall : pairSetMid259 W B = B ×ˢ B := by
    ext p
    unfold pairSetMid259
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      exact hp.1
    · intro hp
      obtain ⟨z, hzW, hz⟩ := h p.1 hp.1 p.2 hp.2
      exact ⟨hp, Finset.mem_image.mpr ⟨z, hzW, hz.symm⟩⟩
  unfold pairCount259
  rw [hall, Finset.card_product]
  push_cast
  rw [pow_two]

/-! ## §3. GAP evaluation, proper cardinality, parity classes -/

/-- GAP evaluation: `v ↦ Σ i, v i · step i` for `v : Fin d → ℤ`. -/
def gapEval259 {d : ℕ} (step : Fin d → ℤ) (v : Fin d → ℤ) : ℤ :=
  ∑ i, v i * step i

theorem gapEval259_add {d : ℕ} (step : Fin d → ℤ) (u v : Fin d → ℤ) :
    gapEval259 step (u + v) = gapEval259 step u + gapEval259 step v := by
  unfold gapEval259
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_mul]

/-- The GAP box (image of the coordinate box `[lo,hi]` under `gapEval`). -/
def gapBox259 {d : ℕ} (step lo hi : Fin d → ℤ) : Finset ℤ :=
  (Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)).image (gapEval259 step)

/-- **Proper GAP cardinality**: if `gapEval step` is injective on the
coordinate box, then `|Box| = ∏ i, (hi i + 1 - lo i).toNat`.  (Properness is
exactly what turns `∏ (len i)` into the density count `R·|X''|`.) -/
theorem proper_gap_card259 {d : ℕ} {step lo hi : Fin d → ℤ}
    (hinj : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i))) :
    (gapBox259 step lo hi).card = ∏ i, (hi i + 1 - lo i).toNat := by
  unfold gapBox259
  rw [Finset.card_image_of_injOn hinj, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]

/-- Parity-vector class of `a` in GAP coordinates:
`fun i => coord a i % 2`. -/
def parityVec259 {d : ℕ} (coord : ℤ → Fin d → ℤ) (a : ℤ) : Fin d → ℤ :=
  fun i => coord a i % 2

theorem parityVec259_mem259 {d : ℕ} (coord : ℤ → Fin d → ℤ) (a : ℤ) :
    parityVec259 coord a ∈ Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ)) := by
  rw [Fintype.mem_piFinset]
  intro i
  have h0 : 0 ≤ coord a i % 2 := Int.emod_nonneg _ (by norm_num)
  have h2 : coord a i % 2 < 2 := Int.emod_lt _ (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  show coord a i % 2 = 0 ∨ coord a i % 2 = 1
  omega

theorem card_parity_classes259 (d : ℕ) :
    (Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ))).card = 2 ^ d := by
  rw [Fintype.card_piFinset]
  simp [Finset.prod_const, Finset.card_univ]

/-- **GAP parity midpoint lemma**: if `a, b ∈ A` have coordinates in the box,
`gapEval step (coord ·) = id` on `A`, and equal parity vectors, then the
integral midpoint of `a, b` lies in the GAP box `Box`.  (This is the
`d`-dimensional form of Sub268's interval midpoint lemma.) -/
theorem gap_midpoint_mem_box259 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {A : Finset ℤ}
    (hcoord : ∀ a ∈ A, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ gapEval259 step (coord a) = a)
    {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (hpar : parityVec259 coord a = parityVec259 coord b) :
    ∃ z ∈ gapBox259 step lo hi, a + b = z + z := by
  classical
  have hboxa : ∀ i, lo i ≤ coord a i ∧ coord a i ≤ hi i := by
    intro i
    exact Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (hcoord a ha).1) i)
  have hboxb : ∀ i, lo i ≤ coord b i ∧ coord b i ≤ hi i := by
    intro i
    exact Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (hcoord b hb).1) i)
  have hex : ∀ i, ∃ z : ℤ, coord a i + coord b i = z + z := by
    intro i
    have hpi : coord a i % 2 = coord b i % 2 := congrFun hpar i
    have hev : Even (coord a i + coord b i) := by
      rw [Int.even_iff]
      have h0a : 0 ≤ coord a i % 2 := Int.emod_nonneg _ (by norm_num)
      have h0b : 0 ≤ coord b i % 2 := Int.emod_nonneg _ (by norm_num)
      have h2a : coord a i % 2 < 2 := Int.emod_lt _ (by norm_num)
      have h2b : coord b i % 2 < 2 := Int.emod_lt _ (by norm_num)
      omega
    obtain ⟨z, hz⟩ := hev
    exact ⟨z, hz⟩
  choose m hm using hex
  have hmbox : m ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hmi := hm i
    have hai := hboxa i
    have hbi := hboxb i
    constructor <;> omega
  refine ⟨gapEval259 step m, Finset.mem_image.mpr ⟨m, hmbox, rfl⟩, ?_⟩
  have huv : coord a + coord b = m + m := by
    funext i
    rw [Pi.add_apply, Pi.add_apply]
    exact hm i
  calc a + b = gapEval259 step (coord a) + gapEval259 step (coord b) := by
        rw [(hcoord a ha).2, (hcoord b hb).2]
    _ = gapEval259 step (coord a + coord b) := (gapEval259_add step _ _).symm
    _ = gapEval259 step (m + m) := by rw [huv]
    _ = gapEval259 step m + gapEval259 step m := gapEval259_add step _ _

/-! ## §4. Box-uniform bound and the conditional GAP ⇒ Uniform/FibreUniform -/

/-- **GAP parity partition bound (box witnesses)**: under the hypothesis
that same-parity-vector pairs of `A` have a midpoint in `Box` (supplied for
genuine GAP data by `gap_midpoint_mem_box259`),
`|A|² ≤ 2^d · pairCount Box A`.  Note the witnesses are in `Box`, **not**
in `X''`; this is the correct conclusion of parity + box alone. -/
theorem card_sq_le_two_pow_mul_pairCount_box259 {d : ℕ}
    {coord : ℤ → Fin d → ℤ} {Box A : Finset ℤ}
    (hBoxMid : ∀ a ∈ A, ∀ b ∈ A,
      parityVec259 coord a = parityVec259 coord b → ∃ z ∈ Box, a + b = z + z) :
    (A.card : ℝ) ^ 2 ≤ (2 ^ d : ℝ) * pairCount259 Box A := by
  classical
  have h := card_sq_le_classes259
    (cls := parityVec259 coord)
    (C := Fintype.piFinset (fun _ : Fin d => ({0, 1} : Finset ℤ)))
    (W := Box) (A := A) (L := 1) zero_le_one
    (fun a _ => parityVec259_mem259 coord a)
    (by
      intro c _hc
      have hhelp := card_sq_le_pairCount_of_all_mid259
        (W := Box) (B := A.filter fun a => parityVec259 coord a = c)
        (by
          intro x hx y hy
          have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
          have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
          have hxc : parityVec259 coord x = c := (Finset.mem_filter.mp hx).2
          have hyc : parityVec259 coord y = c := (Finset.mem_filter.mp hy).2
          exact hBoxMid x hxA y hyA (hxc.trans hyc.symm))
      simpa [pairCount259] using hhelp)
  rw [card_parity_classes259] at h
  have hcast : (((2 ^ d : ℕ)) : ℝ) = (2 : ℝ) ^ d := by push_cast; ring
  rw [hcast] at h
  simpa using h

/-- `UniformInt252 X'' lam` (all subsets) implies the in-tree fibre-only
`FibreUniformInt255 X'' f lam` at the same loss (fibres are subsets). -/
theorem fibreUniform_of_uniform259 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {lam : ℝ}
    (hU : Sub252MainTerm.UniformInt252 X'' lam) :
    Sub255FibreUniform.FibreUniformInt255 X'' f lam := by
  refine ⟨hU X'' Finset.Subset.rfl, fun r y _ => hU _ (Finset.filter_subset _ _)⟩

/-- **Conditional GAP ⇒ UniformInt (explicit equidistribution hypothesis)**:
assume (i) same-parity-vector pairs of every `A ⊆ X''` have a midpoint in the
GAP box `Box` (true for genuine GAP data by
`gap_midpoint_mem_box259`), and (ii) the equidistribution transfer
`pairCount Box A ≤ R · intPairCount X'' A` for every `A ⊆ X''`.
Then `UniformInt252 X'' (2^d · R)`.
Hypothesis (ii) is **not** a consequence of `|Box| ≤ R·|X''|` density alone
(sphere counterexample, report §3); it is the deep input that a Sanders
modelling theorem would have to supply in averaged form. -/
theorem uniform_of_gap_model259 {d : ℕ} {coord : ℤ → Fin d → ℤ}
    {Box X'' : Finset ℤ} {R : ℝ} (_hR : 0 ≤ R)
    (hBoxMid : ∀ A ⊆ X'', ∀ a ∈ A, ∀ b ∈ A,
      parityVec259 coord a = parityVec259 coord b → ∃ z ∈ Box, a + b = z + z)
    (hEquid : ∀ A ⊆ X'', pairCount259 Box A ≤ R * Sub252MainTerm.intPairCount X'' A) :
    Sub252MainTerm.UniformInt252 X'' ((2 ^ d : ℝ) * R) := by
  intro A hA
  have h1 := card_sq_le_two_pow_mul_pairCount_box259 (hBoxMid A hA)
  have h2 := hEquid A hA
  rw [intPairCount_eq_pairCount259] at h2
  calc (A.card : ℝ) ^ 2 ≤ (2 ^ d : ℝ) * pairCount259 Box A := h1
    _ ≤ (2 ^ d : ℝ) * (R * pairCount259 X'' A) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
    _ = ((2 ^ d : ℝ) * R) * pairCount259 X'' A := by ring
    _ = ((2 ^ d : ℝ) * R) * Sub252MainTerm.intPairCount X'' A := by
        rw [intPairCount_eq_pairCount259]

/-- **GAP ⇒ FibreUniform (explicit loss `lam = 2^d · R`)**: genuine GAP data
(`gap_midpoint_mem_box259` supplies (i) for `Box = gapBox259 step lo hi`)
plus the equidistribution transfer (ii) gives
`FibreUniformInt255 X'' f (2^d · R)` — the exact hypothesis shape consumed
by in-tree `Sub255FibreUniform.countingInput_of_produced_fibreUniform`
with `lam = 2^d · R` in place of `8·exp(363·kf)`. -/
theorem fibreUniform_of_gap_model259 {N : ℕ} [NeZero N] {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
    {X'' : Finset ℤ} {f : ℤ → ZMod N} {R : ℝ} (hR : 0 ≤ R)
    (hcoord : ∀ a ∈ X'', coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ gapEval259 step (coord a) = a)
    (hEquid : ∀ A ⊆ X'',
      pairCount259 (gapBox259 step lo hi) A
        ≤ R * Sub252MainTerm.intPairCount X'' A) :
    Sub255FibreUniform.FibreUniformInt255 X'' f ((2 ^ d : ℝ) * R) :=
  fibreUniform_of_uniform259 (uniform_of_gap_model259 hR
    (fun _A hA _a ha _b hb hpar =>
      gap_midpoint_mem_box259 (fun x hx => hcoord x (hA hx)) ha hb hpar) hEquid)

/-! ## §5. Budget shapes -/

/-- `2^d · R ≤ exp(d·log 2 + E)` if `0 ≤ R ≤ exp E`. -/
theorem two_pow_mul_le_exp259 {d : ℕ} {R E : ℝ} (_hR : 0 ≤ R) (hRE : R ≤ Real.exp E) :
    (2 ^ d : ℝ) * R ≤ Real.exp ((d : ℝ) * Real.log 2 + E) := by
  have h2d : ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2d, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hRE (Real.exp_pos _).le

/-- FibreUniform budget shape: if `d·log 2 + E ≤ 363·kf + log 8` and
`R ≤ exp E`, then `2^d · R ≤ 8·exp(363·kf) = K` (the loss in in-tree
`countingInput_of_produced_fibreUniform`). -/
theorem le_K_of_log_le259 {d : ℕ} {R E : ℝ} {kf : ℕ}
    (hR : 0 ≤ R) (hRE : R ≤ Real.exp E)
    (hlog : (d : ℝ) * Real.log 2 + E ≤ 363 * (kf : ℝ) + Real.log 8) :
    (2 ^ d : ℝ) * R ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  have h1 : (2 ^ d : ℝ) * R ≤ Real.exp ((d : ℝ) * Real.log 2 + E) :=
    two_pow_mul_le_exp259 hR hRE
  have h2 : Real.exp ((d : ℝ) * Real.log 2 + E)
      ≤ Real.exp (363 * (kf : ℝ) + Real.log 8) := Real.exp_le_exp.mpr hlog
  have h3 : Real.exp (363 * (kf : ℝ) + Real.log 8)
      = 8 * Real.exp (363 * (kf : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    ring
  exact le_trans h1 (h3 ▸ h2)

/-- `(Dd)^C0` budget failure shape: if `C0·log Dd < d·log 2 + E` and
`exp E ≤ R`, then `2^d · R ≰ (Dd)^C0`.  Hence a Sanders-type loss
`exp(O((log Dd)²))` (i.e. `E ≍ (log Dd)²` with `d·log 2 + E` quadratic in
`log Dd`) exceeds every fixed `(Dd)^C0` budget once `log Dd` is large. -/
theorem not_le_pow_of_log_lt259 {Dd R E : ℝ} {d C0 : ℕ}
    (_hDd : 0 < Dd) (hRpos : 0 < R) (hRE : Real.exp E ≤ R)
    (hlt : (C0 : ℝ) * Real.log Dd < (d : ℝ) * Real.log 2 + E) :
    ¬ ((2 ^ d : ℝ) * R ≤ Dd ^ C0) := by
  intro hle
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ d : ℝ) * R) hle
  rw [Real.log_mul (by positivity) hRpos.ne', Real.log_pow] at hlog
  have hlogR : E ≤ Real.log R := by
    have := Real.log_le_log (Real.exp_pos E) hRE
    rwa [Real.log_exp] at this
  have hlogDd : Real.log (Dd ^ C0) = (C0 : ℝ) * Real.log Dd := Real.log_pow _ _
  linarith [hlog, hlogR, hlt, hlogDd]

end Erdos787Analytic.Sub272SandersAudit

#print axioms Erdos787Analytic.Sub272SandersAudit.exists_cover_of_doubling_int259
#print axioms Erdos787Analytic.Sub272SandersAudit.card_sub_self_le_of_doubling_int259
#print axioms Erdos787Analytic.Sub272SandersAudit.card_two_nsmul_sub_two_nsmul_le_int259
#print axioms Erdos787Analytic.Sub272SandersAudit.card_sq_le_classes259
#print axioms Erdos787Analytic.Sub272SandersAudit.proper_gap_card259
#print axioms Erdos787Analytic.Sub272SandersAudit.gap_midpoint_mem_box259
#print axioms Erdos787Analytic.Sub272SandersAudit.card_sq_le_two_pow_mul_pairCount_box259
#print axioms Erdos787Analytic.Sub272SandersAudit.uniform_of_gap_model259
#print axioms Erdos787Analytic.Sub272SandersAudit.fibreUniform_of_gap_model259
#print axioms Erdos787Analytic.Sub272SandersAudit.le_K_of_log_le259
#print axioms Erdos787Analytic.Sub272SandersAudit.not_le_pow_of_log_lt259
