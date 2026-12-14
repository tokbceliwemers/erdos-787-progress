import Erdos787Analytic.Sub514Freiman
import Erdos787Analytic.Sub517Stanley
import Erdos787Analytic.Sub488Sub201
import Erdos787Analytic.Sub402WeightedAt
import Erdos787Analytic.Sub253UniformHno

/-!
# Sub489 scratch: `EquidPiece488` at produced tuples — the single-piece
# reading is false, the evens mechanism gives a fully-contained-box bound,
# and the Freiman ⇒ `GAPContain485` ⇒ bound assembly modulo exactly
# `FreimanDimLemma488` + `EquidAtProduced489`.

Scratch only: `C:\Temp\opencode\sub489_gapcon.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub489_gapcon.lean` (retry once).
Namespace `Erdos787Analytic.Sub521Gapcon`. No `sorry`.

## Verdict (details in the `.md`)

* **Exact equidistribution field ( §0).** `GAPContain485`
  (`Sub498Fibreuni.lean:305-323`) has fields `d, T, step, lo, hi, pieceOf,
  coord, R, ET, ER`, properness, `Xp`-cover by translates `t + Box`
  (`t ∈ T`), `Xpp`-representation `a = pieceOf a + gapEval259 step (coord a)`,
  halving, and the equidistribution field in exactly Sub274's form
  (`Sub274BogolyubovGap.lean:301-305`):
  `∀ A ⊆ Xpp, ∀ t ∈ T, ∀ p, pairCount259 (t + Box) A_{t,p}
    ≤ R * pairCount259 Xpp A_{t,p}`,
  where `A_{t,p} = A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p)`,
  plus budgets `#T ≤ exp ET`, `R ≤ exp ER`,
  `d·log 2 + ET + ER ≤ 363·kf + log 8`.  It is a **pair-count transfer per
  parity class inside a piece**, not a density statement over the pieces
  `t + Box` and not a statement over sub-boxes of `Box`.
* **Single piece does not trivialise it (§1).** For `T = {a₀}` (the Freiman
  single GAP of Sub514) and a parity-homogeneous class `B`, every pair of
  `B` has its midpoint in `a₀ + Box` (Sub274
  `gap_midpoint_mem_translated_box260`), so
  `pairCount259 (a₀ + Box) B = |B|²` (`pairCount_box_eq_card_sq489`).
  Hence `EquidPiece488` for the single-translate datum is *equivalent* to
  `|B|² ≤ R · pairCount259 Xpp B` for every parity class `B`
  (`equidPiece488_iff489`) — a `UniformInt252`-shaped lower bound on
  `Xpp`-midpoint pairs, not the density `|Xpp ∩ (a₀+Box)|/|Xp| = |Xpp|/|Xp| ≥ 1/2`.
  Halving density alone gives only the diagonal pairs `(a,a)`, i.e.
  `pairCount259 Xpp B ≥ |B|`, sufficient exactly when `|B| ≤ R`
  (`equidPiece_of_card_le_R489`).
* **Freiman + halving do not imply it (§3).** Explicit ℤ interval datum:
  `Xp = Xpp = S = {0,1,3,4,9,10,12,13}` (Stanley₃), `Box = [0,26]`,
  `R = |Box|/|S| = 27/8`, doubling `≤ 4·|S|`, halving equality, proper
  1-dim GAP representation — but the even parity class
  `B = {0,4,10,12}` has `pairCount259 Box B = |B|² = 16` while
  `pairCount259 S B = 4` (Stanley AP-free, diagonal only), and
  `16 > (27/8)·4 = 13.5`.  So `¬EquidPiece488` for this datum
  (`not_equid489`).  The missing input is genuinely the produced-tuple
  structure, not the GAP.
* **What the evens mechanism proves (§2).** At produced data
  (`hno` + diagonal avoidance on `Xp`), a `kf`-set `K ⊆ Xp` all of whose
  pair midpoints lie in `Xp` is impossible (Sub517
  `false_of_evens_obstruction488`, quoted verbatim).  In GAP coordinates
  midpoints of same-parity points lie in the *box* (Sub274), so the
  mechanism applies cleanly only to a **fully `Xp`-contained** translated
  box: every parity class of such a box has `< kf` points
  (`card_parity_class_lt_kf_of_fully_contained489`).  A Freiman box
  *contains* `Xp` (`Xp ⊆ a₀ + Box`), the wrong inclusion; midpoints of a
  parity class land in `a₀ + Box`, not in `Xp`, and evens gives an upper
  (clique) bound, whereas equidistribution needs a lower bound on
  `Xpp`-midpoint pairs.  No proof of `EquidPiece488` at produced tuples
  from Freiman + halving + evens is obtained; the remaining input is
  isolated as `EquidAtProduced489` (§4).
* **Assembly modulo the two named inputs (§4).** Modulo
  `FreimanDimLemma488` (Sub514) and `EquidAtProduced489`:
  `GAPContain485` at every produced tuple with `kf ≥ 10^12`
  (`gapContain_of_freiman_equid489`, via Sub514
  `freiman_gapContain485_modulo_equid488`) ⇒
  `FibreUniformInt255 Xpp f (8·exp(363·kf))` (Sub498
  `fibreUniformK_of_gapContain485`) ⇒ `CountingInputProd233 kf` (Sub498
  `countingInputProd233_of_gapContain485`, i.e. Sub255
  `countingInput_of_produced_fibreUniform`) ⇒ `WeightedAt kf`
  (Sub402 `weightedAt287_of_counting287`, definitional `.2`; no literal
  `KMInput233`, which is false — Sub488 §2) ⇒ the `B287` bound for
  `g787` and for every integer host (Sub488Sub201
  `g787_lower_bound483` / `forall_int_host_bound483`, whose internal KM
  is Sub412's restricted `KMInput230le265` via Sub366/Sub401).
  This is **not** "modulo `FreimanDimLemma488` only": `EquidAtProduced489`
  remains open, and §3 shows some produced-tuple input beyond Freiman +
  halving is necessary.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub274BogolyubovGap
open scoped Pointwise

namespace Erdos787Analytic.Sub521Gapcon

set_option maxRecDepth 10000

/-! ## §0. Exact statements quoted -/

/-- **`GAPContain485` quoted** (`Sub498Fibreuni.lean:305-323`), verbatim
existential: fields `d, T, step, lo, hi, pieceOf, coord, R, ET, ER`;
properness; `Xp`-cover by translates; `Xpp`-representation; halving;
`hEquidPiece` (Sub274 form); budgets `#T ≤ exp ET`, `R ≤ exp ER`,
`d·log 2 + ET + ER ≤ 363·kf + log 8`. -/
theorem gapContain485_spec489 {kf : ℕ} {Xp Xpp : Finset ℤ} :
    Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp) ↔
      ∃ (d : ℕ) (T : Finset ℤ) (step lo hi : Fin d → ℤ) (pieceOf : ℤ → ℤ)
          (coord : ℤ → Fin d → ℤ) (R ET ER : ℝ),
        0 ≤ R ∧
        Set.InjOn (gapEval259 step)
          ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
        (∀ a ∈ Xp, ∃ t ∈ T, ∃ v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
          a = t + gapEval259 step v) ∧
        (∀ a ∈ Xpp, pieceOf a ∈ T
          ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
          ∧ a = pieceOf a + gapEval259 step (coord a)) ∧
        (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) ∧
        (∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ T, ∀ p : Fin d → ℤ,
          pairCount259 (translateBox260 t (gapBox259 step lo hi))
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
            ≤ R * pairCount259 Xpp
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) ∧
        (T.card : ℝ) ≤ Real.exp ET ∧ R ≤ Real.exp ER ∧
        (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8 :=
  Iff.rfl

/-- **Sub274 `hEquidPiece` form quoted** (`Sub274BogolyubovGap.lean:301-305`),
as the hypothesis of `uniform_of_bohr_cover260` (`:293-306`): the field is
`∀ A ⊆ X'', ∀ t ∈ T, ∀ p, pairCount259 (t + Box) A_{t,p} ≤ R · pairCount259 X'' A_{t,p}`
with `A_{t,p}` the `(pieceOf, parity)` filter. -/
theorem uniform_of_bohr_cover260_spec489 {d : ℕ} {step lo hi : Fin d → ℤ}
    {T : Finset ℤ} {pieceOf : ℤ → ℤ} {coord : ℤ → Fin d → ℤ} {X'' : Finset ℤ}
    {R : ℝ} (hR : 0 ≤ R)
    (hProper : Set.InjOn (gapEval259 step)
      ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)))
    (hrep : ∀ a ∈ X'', pieceOf a ∈ T
      ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = pieceOf a + gapEval259 step (coord a))
    (hEquidPiece : ∀ (A : Finset ℤ), A ⊆ X'' → ∀ t ∈ T, ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 t (gapBox259 step lo hi))
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
        ≤ R * pairCount259 X''
          (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) :
    Sub252MainTerm.UniformInt252 X'' (((T.card : ℝ) * (2 ^ d : ℝ)) * R) :=
  Sub274BogolyubovGap.uniform_of_bohr_cover260 hR hProper hrep hEquidPiece

/-- **`EquidPiece488` quoted** (`Sub514Freiman.lean:658-667`): Sub498's
`hEquidPiece` specialised to the single-translate datum `T = {a₀}`,
`pieceOf ≡ a₀`. -/
theorem equidPiece488_spec489 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ} :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R) ↔
      ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ ({a₀} : Finset ℤ), ∀ p : Fin d → ℤ,
        pairCount259
            (Sub274BogolyubovGap.translateBox260 t (gapBox259 step lo hi))
            (A.filter (fun a => (fun _ : ℤ => a₀) a = t
              ∧ parityVec259 coord a = p))
          ≤ R * pairCount259 Xpp
            (A.filter (fun a => (fun _ : ℤ => a₀) a = t
              ∧ parityVec259 coord a = p)) :=
  Iff.rfl

/-- **`FreimanDimLemma488` quoted** (`Sub514Freiman.lean:470-476`):
constants `C₁ = 20`, `C₂ = 50`. -/
theorem freimanDimLemma488_spec489 :
    Sub514Freiman.FreimanDimLemma488 ↔
      ∀ {X : Finset ℤ}, X.Nonempty → ∀ {K : ℝ}, 2 ≤ K →
        ((X + X).card : ℝ) ≤ K * (X.card : ℝ) →
        ∃ (d : ℕ) (a : ℤ) (c : Fin d → ℤ) (L : Fin d → ℕ),
          Sub514Freiman.IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧
          X ⊆ Sub514Freiman.gapSet488 a c L ∧
          (d : ℝ) ≤ 20 * Real.log K ∧
          ((Sub514Freiman.gapSet488 a c L).card : ℝ) ≤ K ^ 50 * (X.card : ℝ) :=
  Iff.rfl

/-- **GAP midpoint lemma quoted** (`gap_midpoint_mem_translated_box260`,
`Sub274BogolyubovGap.lean:223-270`): same-parity pairs in one translated
box have a midpoint **in the translated box** — not in `Xp`.  This is the
exact point where the evens mechanism (§2) loses `Xp` membership. -/
theorem gap_midpoint_mem_translated_box260_spec489 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {t : ℤ} {B : Finset ℤ}
    (hcoord : ∀ a ∈ B, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = t + gapEval259 step (coord a))
    {a b : ℤ} (ha : a ∈ B) (hb : b ∈ B)
    (hpar : parityVec259 coord a = parityVec259 coord b) :
    ∃ z ∈ translateBox260 t (gapBox259 step lo hi), a + b = z + z :=
  Sub274BogolyubovGap.gap_midpoint_mem_translated_box260 hcoord ha hb hpar

/-! ## §1. The single piece does not trivialise `EquidPiece488` -/

/-- `pairCount259 W B ≤ |B|²` for every witness set `W` (the pair set is a
subset of `B ×ˢ B`). -/
theorem pairCount259_le_card_sq489 (W B : Finset ℤ) :
    pairCount259 W B ≤ (B.card : ℝ) ^ 2 := by
  have hnat : (pairSetMid259 W B).card ≤ B.card ^ 2 := by
    unfold pairSetMid259
    calc ((B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z))).card
        ≤ (B ×ˢ B).card := Finset.card_filter_le _ _
      _ = B.card ^ 2 := by rw [Finset.card_product, pow_two]
  unfold pairCount259
  exact_mod_cast hnat

/-- **Box pair count on a parity class is exactly `|B|²`**: lower bound by
Sub274 `card_sq_le_pairCount_translated260` (every same-parity pair has a
box midpoint), upper bound by `pairCount259_le_card_sq489`. -/
theorem pairCount_box_eq_card_sq489 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {t : ℤ} {B : Finset ℤ}
    (hcoord : ∀ a ∈ B, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = t + gapEval259 step (coord a))
    (hpar : ∀ a ∈ B, ∀ b ∈ B, parityVec259 coord a = parityVec259 coord b) :
    pairCount259 (translateBox260 t (gapBox259 step lo hi)) B = (B.card : ℝ) ^ 2 :=
  le_antisymm (pairCount259_le_card_sq489 _ _)
    (Sub274BogolyubovGap.card_sq_le_pairCount_translated260 hcoord hpar)

/-- **Single-piece `EquidPiece488` ⟺ parity-class uniform bound**: with
`T = {a₀}`, `pieceOf ≡ a₀`, the filter condition `pieceOf a = t` is automatic
(`t = a₀`), and the box pair count is `|B|²` by
`pairCount_box_eq_card_sq489`.  Equidistribution is therefore the lower
bound `|B|² ≤ R · pairCount259 Xpp B` on `Xpp`-midpoint pairs — not a
density statement over the (single) piece. -/
theorem equidPiece488_iff489 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ}
    (hrep : ∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step (coord a)) :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R) ↔
      ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ p : Fin d → ℤ,
        ((A.filter (fun a => parityVec259 coord a = p)).card : ℝ) ^ 2
          ≤ R * pairCount259 Xpp
              (A.filter (fun a => parityVec259 coord a = p)) := by
  have hfilter : ∀ (A : Finset ℤ) (p : Fin d → ℤ) (t : ℤ), t = a₀ →
      A.filter (fun a => (fun _ : ℤ => a₀) a = t ∧ parityVec259 coord a = p)
        = A.filter (fun a => parityVec259 coord a = p) := by
    intro A p t ht
    apply Finset.filter_congr
    intro a _
    simp [ht]
  have hbox : ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ p : Fin d → ℤ,
      pairCount259 (translateBox260 a₀ (gapBox259 step lo hi))
          (A.filter (fun a => parityVec259 coord a = p))
        = ((A.filter (fun a => parityVec259 coord a = p)).card : ℝ) ^ 2 := by
    intro A hA p
    apply pairCount_box_eq_card_sq489
    · intro a ha
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      exact hrep a (hA haA)
    · intro a ha b hb
      have hpa : parityVec259 coord a = p := (Finset.mem_filter.mp ha).2
      have hpb : parityVec259 coord b = p := (Finset.mem_filter.mp hb).2
      exact hpa.trans hpb.symm
  constructor
  · intro h A hA p
    have hle := h A hA a₀ (Finset.mem_singleton_self a₀) p
    rw [hfilter A p a₀ rfl, hbox A hA p] at hle
    exact hle
  · intro h A hA t ht p
    have hta : t = a₀ := Finset.mem_singleton.mp ht
    rw [hta, hfilter A p a₀ rfl, hbox A hA p]
    exact h A hA p

/-- **Diagonal sufficient condition**: if `|Xpp| ≤ R` (so every parity
class has `|B| ≤ R`), then `EquidPiece488` holds, from the diagonal pairs
`(a,a)` (`Sub253UniformHno.card_le_intPairCount253`).  This is the only
trivial range: halving density `|Xpp| ≥ |Xp|/2` bounds `|Xpp|` from
below, never above by the budget `R`. -/
theorem equidPiece_of_card_le_R489 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ}
    (hrep : ∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step (coord a))
    (hR : 0 ≤ R) (hcard : (Xpp.card : ℝ) ≤ R) :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
      (lo := lo) (hi := hi) (coord := coord) (R := R) := by
  rw [equidPiece488_iff489 hrep]
  intro A hA p
  set B := A.filter (fun a => parityVec259 coord a = p) with hBdef
  have hBXpp : B ⊆ Xpp := (Finset.filter_subset _ _).trans hA
  have hBleR : (B.card : ℝ) ≤ R :=
    le_trans (by exact_mod_cast Finset.card_le_card hBXpp) hcard
  have hdiag : (B.card : ℝ) ≤ pairCount259 Xpp B := by
    have h := Sub253UniformHno.card_le_intPairCount253 hBXpp
    rwa [Sub272SandersAudit.intPairCount_eq_pairCount259] at h
  calc (B.card : ℝ) ^ 2 = (B.card : ℝ) * (B.card : ℝ) := by ring
    _ ≤ R * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_right hBleR (Nat.cast_nonneg _)
    _ ≤ R * pairCount259 Xpp B := mul_le_mul_of_nonneg_left hdiag hR

/-! ## §2. The evens mechanism: exactly what it proves in GAP coordinates -/

/-- **Abstract evens obstruction quoted** (`Sub517Stanley.lean:598-605`):
at produced data, a `kf`-set of `Xp` whose distinct-pair midpoints all lie
in `Xp` contradicts `hno` + diagonal avoidance. -/
theorem false_of_evens_obstruction489 {kf : ℕ} {X Y Xp K : Finset ℤ}
    (hXpX : Xp ⊆ X) (hKXp : K ⊆ Xp) (hKcard : K.card = kf)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hmid : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ z ∈ Xp, a + b = z + z) : False :=
  Sub517Stanley.false_of_evens_obstruction488 hXpX hKXp hKcard hdiag hno hmid

/-- **Evens gives an upper bound, not equidistribution**: if `|B| ≥ kf`
and `B ⊆ Xp`, not every pair of `B` can have its midpoint in `Xp`.
In particular `pairCount259 Xp B < |B|²` in that range — the opposite
direction from the lower bound `pairCount259 Xpp B ≥ |B|²/R` that
`EquidPiece488` needs. -/
theorem not_all_midpoints_in_Xp489 {kf : ℕ} {X Y Xp B : Finset ℤ}
    (hXpX : Xp ⊆ X) (hBXp : B ⊆ Xp) (hkfB : kf ≤ B.card)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    ¬ ∀ a ∈ B, ∀ b ∈ B, ∃ z ∈ Xp, a + b = z + z := by
  intro hall
  obtain ⟨K, hKB, hKcard⟩ := Finset.exists_subset_card_eq hkfB
  exact false_of_evens_obstruction489 hXpX (hKB.trans hBXp) hKcard hdiag hno
    (fun a ha b hb _ => hall a (hKB ha) b (hKB hb))

/-- **Evens bound for a fully `Xp`-contained translated box**: if the
whole translated box `t + Box` lies in `Xp`, then every parity class of
the box has `< kf` points (a `kf`-subset would be an evens obstruction:
same-parity midpoints stay in the box, hence in `Xp`).  A Freiman box
satisfies the *reverse* inclusion `Xp ⊆ a₀ + Box`, so this bound does
not apply to the Freiman parity classes; the hypothesis
`translateBox260 t Box ⊆ Xp` is exactly what is missing. -/
theorem card_parity_class_lt_kf_of_fully_contained489 {kf : ℕ}
    {X Y Xp : Finset ℤ} {d : ℕ} {step lo hi : Fin d → ℤ} {t : ℤ}
    {coord : ℤ → Fin d → ℤ} {p : Fin d → ℤ}
    (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hBoxXp : translateBox260 t (gapBox259 step lo hi) ⊆ Xp)
    (hcoord : ∀ a ∈ translateBox260 t (gapBox259 step lo hi),
      coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
        ∧ a = t + gapEval259 step (coord a)) :
    ((translateBox260 t (gapBox259 step lo hi)).filter
      (fun a => parityVec259 coord a = p)).card < kf := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨K, hKB, hKcard⟩ := Finset.exists_subset_card_eq hge
  have hKbox : K ⊆ translateBox260 t (gapBox259 step lo hi) :=
    hKB.trans (Finset.filter_subset _ _)
  have hmid : ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ∃ z ∈ Xp, a + b = z + z := by
    intro a ha b hb _
    have hpa : parityVec259 coord a = p := (Finset.mem_filter.mp (hKB ha)).2
    have hpb : parityVec259 coord b = p := (Finset.mem_filter.mp (hKB hb)).2
    obtain ⟨z, hzbox, hz⟩ := Sub274BogolyubovGap.gap_midpoint_mem_translated_box260
      (B := K) (fun x hx => hcoord x (hKbox hx)) ha hb (hpa.trans hpb.symm)
    exact ⟨z, hBoxXp hzbox, hz⟩
  exact false_of_evens_obstruction489 hXpX (hKbox.trans hBoxXp) hKcard
    hdiag hno hmid

/-! ## §3. Counterexample: Freiman GAP + halving do not imply `EquidPiece488`

The interval datum `Box = [0,26]`, `Xp = Xpp =` Stanley₃
`S = {0,1,3,4,9,10,12,13}` (`d = 1`, `step = 1`, `coord a = a`),
`R = |Box|/|S| = 27/8` (Sub514's choice).  Doubling `|S+S| = 27 ≤ 4·8`,
halving is equality, the GAP representation is proper.  The even parity
class `B = {0,4,10,12}` violates equidistribution.  Hence no argument
from Freiman containment + halving + box size alone can prove
`EquidPiece488`; produced-tuple structure (`hno`/diag on `Xp`) must enter,
and §2 shows the evens form of that structure does not reach the Freiman
parity classes. -/

/-- Stanley₃ in `ℤ`. -/
def S489 : Finset ℤ := {0, 1, 3, 4, 9, 10, 12, 13}

theorem S489_card489 : S489.card = 8 := by decide

/-- Stanley₃ is 3-AP-free (finite check). -/
theorem S489_apfree489 : ∀ a ∈ S489, ∀ b ∈ S489, ∀ z ∈ S489,
    a + b = z + z → a = b := by decide

theorem S489_bounds489 : ∀ a ∈ S489, 0 ≤ a ∧ a ≤ 26 := by decide

/-- Doubling of `S489` with constant `4`: `|S+S| = 27 ≤ 32`. -/
theorem S489_doubling489 : ((S489 + S489).card : ℝ) ≤ 4 * (S489.card : ℝ) := by
  have h : (S489 + S489).card ≤ 32 := by decide
  rw [S489_card489]
  exact_mod_cast (by linarith [h] : (S489 + S489).card ≤ 4 * 8)

def step489 : Fin 1 → ℤ := fun _ => 1
def lo489 : Fin 1 → ℤ := fun _ => 0
def hi489 : Fin 1 → ℤ := fun _ => 26
def coord489 (a : ℤ) : Fin 1 → ℤ := fun _ => a

theorem gapEval489 (v : Fin 1 → ℤ) : gapEval259 step489 v = v 0 := by
  unfold gapEval259 step489
  rw [Fin.sum_univ_one]
  simp

theorem proper489 : Set.InjOn (gapEval259 step489)
    ↑(Fintype.piFinset fun i => Finset.Icc (lo489 i) (hi489 i)) := by
  intro u _ v _ h
  have h0 : u 0 = v 0 := by
    have := h
    rw [gapEval489, gapEval489] at this
    exact this
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact h0

theorem coord489_mem489 {a : ℤ} (ha : a ∈ S489) :
    coord489 a ∈ Fintype.piFinset (fun i => Finset.Icc (lo489 i) (hi489 i)) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  exact S489_bounds489 a ha

/-- The datum satisfies Sub514's `GapRep488` (properness, `Xp`-cover by the
single translate `0 + Box`, `Xpp`-representation). -/
theorem gapRep489 : Sub514Freiman.GapRep488 (Xp := S489) (Xpp := S489)
    0 step489 lo489 hi489 coord489 := by
  refine ⟨proper489, ?_, ?_⟩
  · intro a ha
    refine ⟨coord489 a, coord489_mem489 ha, ?_⟩
    simp [gapEval489, coord489]
  · intro a ha
    refine ⟨coord489_mem489 ha, ?_⟩
    simp [gapEval489, coord489]

theorem box_card489 : (gapBox259 step489 lo489 hi489).card = 27 := by
  rw [proper_gap_card259 proper489, Fin.prod_univ_one]
  simp [hi489, lo489]

/-- Halving is equality for `Xp = Xpp = S489`. -/
theorem halving489 : (S489.card : ℝ) / 2 ≤ (S489.card : ℝ) := by
  rw [S489_card489]
  norm_num

/-- Box size bound at the doubling constant `K = 4`:
`|Box| = 27 ≤ 4^50 · |S|`. -/
theorem box_le489 : ((gapBox259 step489 lo489 hi489).card : ℝ)
    ≤ (4 : ℝ) ^ 50 * (S489.card : ℝ) := by
  rw [box_card489, S489_card489]
  norm_num

/-- **The datum does not satisfy `EquidPiece488` at `R = 27/8 = |Box|/|S|`.**
Witness: `A = S`, `t = 0`, `p ≡ 0`; the filter is the even class
`B = {0,4,10,12}`, with box pair count `|B|² = 16` (§1) and
`S`-pair count `≤ 4` (AP-free: only diagonal pairs). -/
theorem not_equid489 : ¬ Sub514Freiman.EquidPiece488 (Xpp := S489) (a₀ := 0)
    (step := step489) (lo := lo489) (hi := hi489) (coord := coord489)
    (R := 27 / 8) := by
  intro h
  have hle := h S489 (Finset.Subset.refl _) 0 (Finset.mem_singleton_self 0)
    (fun _ => 0)
  set B : Finset ℤ := S489.filter
    (fun a => (fun _ : ℤ => 0) a = 0 ∧ parityVec259 coord489 a = fun _ => 0) with hBdef
  have hBeq : B = {0, 4, 10, 12} := by decide
  have hBcard : B.card = 4 := by rw [hBeq]; decide
  have hBS : ∀ a ∈ B, a ∈ S489 := fun a ha => (Finset.mem_filter.mp ha).1
  have hcoordB : ∀ a ∈ B,
      coord489 a ∈ Fintype.piFinset (fun i => Finset.Icc (lo489 i) (hi489 i))
        ∧ a = 0 + gapEval259 step489 (coord489 a) :=
    fun a ha => ⟨coord489_mem489 (hBS a ha),
      by simp [gapEval489, coord489]⟩
  have hparB : ∀ a ∈ B, ∀ b ∈ B,
      parityVec259 coord489 a = parityVec259 coord489 b := by
    intro a ha b hb
    have hpa : parityVec259 coord489 a = (fun _ => 0) :=
      (Finset.mem_filter.mp ha).2.2
    have hpb : parityVec259 coord489 b = (fun _ => 0) :=
      (Finset.mem_filter.mp hb).2.2
    exact hpa.trans hpb.symm
  have hLHS : pairCount259 (translateBox260 0 (gapBox259 step489 lo489 hi489)) B
      = 16 := by
    rw [pairCount_box_eq_card_sq489 hcoordB hparB, hBcard]
    norm_num
  have hRHSle : pairCount259 S489 B ≤ 4 := by
    have hsub : pairSetMid259 S489 B ⊆ B.image (fun a => (a, a)) := by
      intro q hq
      obtain ⟨x, y⟩ := q
      rw [pairSetMid259, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hxB, hyB⟩, hmem⟩ := hq
      obtain ⟨z, hzS, hz⟩ := Finset.mem_image.mp hmem
      have hxy : x = y := S489_apfree489 x (hBS x hxB) y (hBS y hyB) z hzS hz.symm
      exact Finset.mem_image.mpr ⟨x, hxB, by rw [hxy]⟩
    have hnat : (pairSetMid259 S489 B).card ≤ 4 := by
      calc (pairSetMid259 S489 B).card ≤ (B.image (fun a => (a, a))).card :=
            Finset.card_le_card hsub
        _ ≤ B.card := Finset.card_image_le
        _ = 4 := hBcard
    unfold pairCount259
    exact_mod_cast hnat
  have hleB : pairCount259 (translateBox260 0 (gapBox259 step489 lo489 hi489)) B
      ≤ (27 / 8) * pairCount259 S489 B := hle
  rw [hLHS] at hleB
  have hcontra : (16 : ℝ) ≤ (27 / 8) * 4 :=
    le_trans hleB (mul_le_mul_of_nonneg_left hRHSle (by norm_num))
  norm_num at hcontra

/-- Packaged obstruction: a proper-GAP datum with halving, doubling `≤ 4`,
and box-size bound `|Box| ≤ 4^50·|S|` at which `EquidPiece488` (with
Sub514's `R = |Box|/|Xpp|`) fails. -/
theorem gapRep_halving_not_equid489 :
    Sub514Freiman.GapRep488 (Xp := S489) (Xpp := S489)
        0 step489 lo489 hi489 coord489 ∧
      (S489.card : ℝ) / 2 ≤ (S489.card : ℝ) ∧
      ((S489 + S489).card : ℝ) ≤ 4 * (S489.card : ℝ) ∧
      ((gapBox259 step489 lo489 hi489).card : ℝ)
        ≤ (4 : ℝ) ^ 50 * (S489.card : ℝ) ∧
      ¬ Sub514Freiman.EquidPiece488 (Xpp := S489) (a₀ := 0)
        (step := step489) (lo := lo489) (hi := hi489) (coord := coord489)
        (R := 27 / 8) :=
  ⟨gapRep489, halving489, S489_doubling489, box_le489, not_equid489⟩

/-! ## §4. Assembly: Freiman + `EquidAtProduced489` ⇒ bound

`EquidAtProduced489` is the remaining input, stated for every GAP datum
satisfying `GapRep488` at a produced tuple (stronger than needed — only
the Freiman datum of Sub514 is used).  §3 shows the produced-tuple
antecedent cannot be dropped.  The chain is:

`FreimanDimLemma488` (Sub514) + `EquidAtProduced489`
⇒ `GAPContain485` (Sub514 `freiman_gapContain485_modulo_equid488`)
⇒ `FibreUniformInt255` (Sub498 `fibreUniformK_of_gapContain485`)
⇒ `CountingInputProd233` (Sub498 `countingInputProd233_of_gapContain485`)
⇒ `WeightedAt` (Sub402 `weightedAt287_of_counting287`)
⇒ `B287` bound (Sub488Sub201 `g787_lower_bound483`, consuming Sub412's
restricted KM `KMInput230le265` internally via Sub366/Sub401; the literal
`KMInput233` is false, Sub488 §2). -/

/-- **Remaining equidistribution input at produced tuples**: for every
produced tuple (scale `kf ≥ 10^12`) and every single-translate GAP datum
satisfying `GapRep488`, `EquidPiece488` holds.  Not proved here (§§1–3:
single-piece reading is pair-count transfer; Freiman + halving do not
imply it; evens reaches only fully `Xp`-contained boxes). -/
def EquidAtProduced489 : Prop :=
  ∀ {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ}
    {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp Xpp d0 f →
    10 ^ 12 ≤ kf →
    ∀ {d : ℕ} {a₀ : ℤ} {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
      {R : ℝ},
      Sub514Freiman.GapRep488 (Xp := Xp) (Xpp := Xpp) a₀ step lo hi coord →
      Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R)

/-- **`GAPContain485` modulo `FreimanDimLemma488` + `EquidAtProduced489`**:
at a produced tuple with `kf ≥ 10^12`, Sub514 supplies every field except
`hEquidPiece`, which `EquidAtProduced489` supplies for that datum.
Doubling is weakened from `Dd kf` to `2·Dd kf` and `Xpp` nonemptiness is
derived from halving, as Sub514 requires. -/
theorem gapContain_of_freiman_equid489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ}
    {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d0 f) (hkf : 10 ^ 12 ≤ kf) :
    Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp) := by
  have hprod0 := hprod
  obtain ⟨_, _, _, _, _, hdouble, _, hXpne, _, hsub, hhalf, _, _, _, _, _⟩ := hprod0
  have hXpppos : (0 : ℝ) < (Xpp.card : ℝ) := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast hXpne.card_pos
    linarith [hhalf, hXppos]
  have hXppne : Xpp.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hXpppos)
  have hdbl2 : ((Xp + Xp).card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (Xp.card : ℝ) :=
    le_trans hdouble (mul_le_mul_of_nonneg_right
      (by have h := Sub69MdblBound.Dd_nonneg kf; linarith)
      (Nat.cast_nonneg _))
  obtain ⟨d, a₀, step, lo, hi, coord, R, hGapRep, _hdim, _hboxsize, _hRpos,
    _hbudget, hEquidImp⟩ :=
    Sub514Freiman.freiman_gapContain485_modulo_equid488 hDim hkf hXpne hXppne
      hsub hhalf hdbl2
  exact hEquidImp (hEquidAt hprod hkf hGapRep)

/-- **Fibre uniformity** at produced tuples, modulo the two named inputs
(Sub498 `fibreUniformK_of_gapContain485`, loss `8·exp(363·kf)`). -/
theorem fibreUniform_of_freiman_equid489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ}
    {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d0 f) (hkf : 10 ^ 12 ≤ kf) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f
      (8 * Real.exp (363 * (kf : ℝ))) :=
  Sub498Fibreuni.fibreUniformK_of_gapContain485
    (gapContain_of_freiman_equid489 hDim hEquidAt hprod hkf)

/-- **`CountingInputProd233 kf` for `kf ≥ 10^12`**, modulo the two inputs
(Sub498 `countingInputProd233_of_gapContain485`, via Sub255
`countingInput_of_produced_fibreUniform` at `K = 8·exp(363·kf)`; fibre
uniformity supplies both the level-0 (`hp1`) and averaged conjuncts, so
no KM hypothesis is consumed at this step). -/
theorem countingInput_of_freiman_equid489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489)
    {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    Sub233Assembly.CountingInputProd233 kf :=
  Sub498Fibreuni.countingInputProd233_of_gapContain485 kf
    (fun hprod => gapContain_of_freiman_equid489 hDim hEquidAt hprod hkf)

/-- **`WeightedAt kf` for `kf ≥ 10^12`**, modulo the two inputs
(Sub402 `weightedAt287_of_counting287`: definitional `.2` extraction;
the live KM for `hp1` downstream is Sub412's restricted
`KMInput230le265`, consumed inside Sub488/Sub401 — the literal
`KMInput233` of Sub233 is false, Sub488Sub201 §2). -/
theorem weightedAt_of_freiman_equid489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489)
    {kf : ℕ} (hkf : 10 ^ 12 ≤ kf) :
    Sub366Bridge.WeightedAt kf :=
  Sub402WeightedAt.weightedAt287_of_counting287
    (countingInput_of_freiman_equid489 hDim hEquidAt hkf)

/-- **Final bound for `g787`**, modulo `FreimanDimLemma488` +
`EquidAtProduced489` (Sub488Sub201 `g787_lower_bound483` at
`W = 10^12`; KM supplied internally from Sub412). -/
theorem g787_lower_bound489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub488Sub201.g787_lower_bound483
    ⟨10 ^ 12, fun kf hkf =>
      weightedAt_of_freiman_equid489 (kf := kf) hDim hEquidAt hkf⟩

/-- **Final bound for every integer host**, modulo the two inputs
(Sub488Sub201 `forall_int_host_bound483`). -/
theorem forall_int_host_bound489
    (hDim : Sub514Freiman.FreimanDimLemma488) (hEquidAt : EquidAtProduced489) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      Sub401Endpoint.B287 n ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
  Sub488Sub201.forall_int_host_bound483
    ⟨10 ^ 12, fun kf hkf =>
      weightedAt_of_freiman_equid489 (kf := kf) hDim hEquidAt hkf⟩

end Erdos787Analytic.Sub521Gapcon

#print axioms Erdos787Analytic.Sub521Gapcon.gapContain485_spec489
#print axioms Erdos787Analytic.Sub521Gapcon.equidPiece488_spec489
#print axioms Erdos787Analytic.Sub521Gapcon.freimanDimLemma488_spec489
#print axioms Erdos787Analytic.Sub521Gapcon.pairCount_box_eq_card_sq489
#print axioms Erdos787Analytic.Sub521Gapcon.equidPiece488_iff489
#print axioms Erdos787Analytic.Sub521Gapcon.equidPiece_of_card_le_R489
#print axioms Erdos787Analytic.Sub521Gapcon.not_all_midpoints_in_Xp489
#print axioms Erdos787Analytic.Sub521Gapcon.card_parity_class_lt_kf_of_fully_contained489
#print axioms Erdos787Analytic.Sub521Gapcon.gapRep_halving_not_equid489
#print axioms Erdos787Analytic.Sub521Gapcon.gapContain_of_freiman_equid489
#print axioms Erdos787Analytic.Sub521Gapcon.countingInput_of_freiman_equid489
#print axioms Erdos787Analytic.Sub521Gapcon.weightedAt_of_freiman_equid489
#print axioms Erdos787Analytic.Sub521Gapcon.g787_lower_bound489
#print axioms Erdos787Analytic.Sub521Gapcon.forall_int_host_bound489
