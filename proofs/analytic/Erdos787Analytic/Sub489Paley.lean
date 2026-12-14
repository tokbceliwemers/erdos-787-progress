import Erdos787Analytic.Sub485Prodcond
import Erdos787Analytic.Sub453Coset
import Erdos787Analytic.Sub456OutSpan
import Erdos787Analytic.Sub462Final

/-!
# Sub483 — Paley datum: centred vs uncentred in-span currency

Scratch only: `C:\Temp\opencode\sub483_paley.lean`.
Namespace `Erdos787Analytic.Sub489Paley`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub483_paley.lean` (retry once).
No edits under `proofs/`.  No placeholders.

## (1) Exact tree currency — UNCENTRED `inSum452 = inSum448`

Sub454Final (`Sub454Final.lean:146-159`):

```lean
noncomputable def term452 (W X' T : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) * relCoeff264 W χ
/-- In-span non-trivial sum (Sub449 `inSum448`). -/
noncomputable def inSum452 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0, term452 W X' T χ
```

Sub449OutSpan (`Sub449OutSpan.lean:104-117`) has the identical
`term448`/`inSum448`, and Sub456OutSpan:136-140 proves
`inSum452 γ W X' T = inSum448 γ W X' T` (`inSum452_eq_inSum448455`,
re-exported below as `tree_inSum452_eq_483`).

`OutSpanDev452` (Sub454Final:161-178) is, verbatim in substance,

```lean
def OutSpanDev452 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ ε α δB : ℝ},
    0 < ρ → 0 ≤ ε → 0 < α → 0 < δB →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    α ≤ (X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    ε ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (ε / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))
```

i.e. the sharp hypothesis consumed by `row_gain452` (via
`hin452_of_outSpanDev452`/`outspan452_core`, Sub454Final:348-538) and
ultimately by `cor442_proved` (Sub446Cor:591-619, whose own hypothesis
`hOut` is the out-of-span sum lower bound at `ε/2`) is a bound on the
**uncentred** `inSum452`, not on a centred sum.

The centred expression appears in the tree only as one summand of a
decomposition.  Sub453Coset `inSum_decomp452` (:773-784):

```lean
theorem inSum_decomp452 {r : ℕ} {γ : Fin r → AddChar G ℂ}
    {B W X' T : Finset G} :
    inSum448 γ W X' T =
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (relCoeff264 W χ - relCoeff264 B χ)) +
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 B χ)
```

i.e. `rel_W = (rel_W - rel_B) + rel_B`.  Sub458/Sub471 consume
**both** parts: part (c) is the pointwise centred bound
`‖rel_W χ - rel_B χ‖ ≤ 2^{-s}` on `spanΓ∖{0}` and part (d) is the
bound on the `rel_B` summand
`‖∑ conj(rel_T·rel_X')·rel_B‖ ≤ 2^{-s}·|G|/√(|T||X'|)`
(Sub471Sampler:171-188; `inSumBound_of_cd471`, :237-268, adds the two
to bound the uncentred `inSum448`).  Centred smallness alone is
therefore **not** the tree currency: (d) is an independent conjunct,
and at the Paley datum below (c) holds with `0` while (d) fails
with value `10`.

## (2) Paley datum (Sub485Prodcond §2-§7, reused)

`G = ZMod 11 × ZMod 23`, `Γ = {χ}` pullback from `ZMod 11`,
`ρ = 1/2`, `B = {0}×ZMod 23`, `W = X' = T = {0}×Q`,
`Q` Paley `(23,11,5)`.  On `spanΓ∖{0}` every relevant coefficient is
`1`: `rel_W = rel_X' = rel_T = 1` (Sub485) and `rel_B = 1`
(`relB482_of_span_483` below; `B`-elements have first coordinate `0`).
Hence, with `centredIn483`/`relBIn483` the two summands of
`inSum_decomp452` specialised at this `B` (§1 below):

* centred part `= 0` (`centred482_zero_483`);
* `rel_B` part `= 10 = inSum448` (`relB482_eq_ten_483`,
  `inSum482_eq` of Sub485);
* `discNorm442 = 115/121`, so unscaled deviation at the maximum is
  `εdev = |115/121 - 1/11| = 104/121` (`hDev482_483`), scaled
  deviation `εs,max = 104/11` (`scaledDev482_483`);
* `outSum448 = -6/11` (`outSum482_eq_483`), so `cor442_proved`'s
  `hOut` at `εdev/2` (RHS `52/11`) fails: `6/11 ≱ 52/11`
  (`not_hOut482_483`);
* the sharp uncentred `OutSpanDev452` bound at
  `α = δB = 11/23`, `ε = εdev` fails (`not_exists_eta_483`):
  any admissible `η` gives RHS `≤ 52/11 < 10 = ‖inSum452‖`.
  In scaled units this is `‖inSum448‖ ≤ εs/2` failing at both
  `εs = 9` (Sub485 `inSum482_not_le_half`) and `εs = 104/11`
  (`not_sharp_scaled_483`).  Paley therefore does **not** satisfy
  the tree sharp antecedent, and does not refute `row_gain452`/
  `cor442_proved`.

Numerics at the datum (§4 below):

* `cor442_proved`/`row_gain452` gain (with the *valid* densities
  `α = δB = 11/23`): `((εdev/2)²·α·δB) = 2704/64009 ≈ 0.0422
  ≤ 6/121 ≈ 0.0496`, the squared norm of every active `rel_W`.
  No contradiction with the max active value — consistent with
  `hOut` failing anyway.  The value `≈0.0835` in the prompt used
  `δB = 1`, which violates `δB ≤ |T|/|B| = 11/23`
  (`not_deltaB_one_483`); with `δB=1` the formal quantity is
  `min(·,1/16) = 1/16 > 6/121`, which is exactly why that density
  choice is inadmissible.
* `TauE460` (Sub462Final:187-211; unscaled `εdev`, no inSum
  hypothesis, conclusion `min(1/16, c460·εdev²·α_X'·(|G|/|B|)/γ_W)
  ≤ τE²` with `c460 = 1/1024`): at Paley the claimed quantity is
  `(1/1024)·(104/121)²·11 ≈ 0.00794 ≤ 6/121` (`tauE460_gain_483`),
  so Paley does not kill `TauE460` either (Sub475 kills it on
  `ZMod 4` for a different reason: deviation entirely in-span).
* The claim Paley **does** kill is the scaled α-independent form
  with no `α_B` factor: at `εs = 104/11`,
  `min(1/16, (1/1024)·εs²·(α_X'/α_W)) = min(1/16, ≈0.0873) = 1/16
  > 6/121` (`scaled_alphaIndependent_483`), although all produced
  trim conditions hold.  Converting `TauE460`'s unscaled claim to
  scaled units costs exactly a factor `α_B = |B|/|G| = 1/11`
  (`εdev²·(|G|/|B|) = εs²·α_B`); dropping it inflates the claim by
  `11×` and makes it false here.
* `exists_large_relCoeff_of_deviation442` (Sub446Cor:473-482, no
  inSum hypothesis, conclusion for some `χ ≠ 0`, not necessarily
  active): at Paley it forces
  `(104/121)²·121 ≤ 529·‖rel_W χ‖²`.  For `χ` in span,
  `‖rel_W χ‖² = 1` and `10816/121 ≤ 529` holds; for active `χ`,
  `‖rel_W χ‖² = 6/121` and it fails (`exists_large_483`).  The
  extraction is consistent — it lands in-span, where `rel_W = 1`.

## (3) The centred variant (counterfactual currency)

`ProdCondSharp483` (§5) is the Sub485 `ProdCond482` statement with
the prompt-simplified bound `‖inSum448‖ ≤ (εs/2)·(|G|/√(|T||X'|))`
**replaced** by the centred bound
`‖centredIn483 γ B W X' T‖ ≤ (εs/2)·(|G|/√(|T||X'|))`.
Since the Paley centred sum is `0`, the datum satisfies it, and
`not_prodCondSharp483` refutes the α-independent gain under this
centred-only hypothesis too.  But this is a statement about a
hypothesis that does not occur in the tree: the tree's
`OutSpanDev452` bounds the uncentred sum, equivalently (via
`inSum_decomp452`) the **sum** of the centred part and the
`rel_B` part, and Paley's `rel_B` part is `10`, not small.
`ProdCondTreeSharp483` (§5) records the actual sharp-scaled tree
form `‖inSum448‖ ≤ εs/2`; Paley fails its in-span hypothesis
(`not_sharp_scaled_483`), so this datum gives no refutation of
that form (Sub480Sharp refutes the scaled α-independent form
*with* `‖inSum448‖ ≤ εs/2` on a different datum violating the
carrier/row conditions instead).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub462Final
open Erdos787Analytic.Sub485Prodcond

namespace Erdos787Analytic.Sub489Paley

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The two summands of `inSum_decomp452` (tree: Sub453Coset) -/

/-- The **centred** in-span summand: the first summand of Sub453
`inSum_decomp452`, with `rel_W` replaced by `rel_W - rel_B`.  This is
*not* the `inSum452` of Sub454Final (see `tree_inSum452_eq_483`). -/
noncomputable def centredIn483 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (B W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      (relCoeff264 W χ - relCoeff264 B χ)

/-- The **`rel_B`** in-span summand: the second summand of Sub453
`inSum_decomp452` (part (d) of Sub458/Sub471 is a bound on this). -/
noncomputable def relBIn483 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (B W X' T : Finset G) : ℂ :=
  ∑ χ ∈ (spanChars268 γ).erase 0,
    (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
      relCoeff264 B χ

/-- **Decomposition** (`inSum_decomp452`, Sub453Coset:773-784,
reproved termwise): uncentred `inSum448` = centred + `rel_B` parts. -/
theorem inSum_decomp483 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (B W X' T : Finset G) :
    inSum448 γ W X' T =
      centredIn483 γ B W X' T + relBIn483 γ B W X' T := by
  unfold inSum448 centredIn483 relBIn483 term448
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => by ring

/-- The decomposition is exactly the tree theorem (statement check). -/
theorem inSum_decomp483_eq_tree {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (B W X' T : Finset G) :
    inSum448 γ W X' T =
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          (relCoeff264 W χ - relCoeff264 B χ)) +
      (∑ χ ∈ (spanChars268 γ).erase 0,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 B χ) :=
  inSum_decomp452

/-- **Tree currency identity:** Sub454 `inSum452` *is* the uncentred
Sub449 `inSum448` (Sub456 `inSum452_eq_inSum448455`).  Neither is the
centred sum `centredIn483`. -/
theorem tree_inSum452_eq_483 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) :
    inSum452 γ W X' T = inSum448 γ W X' T :=
  inSum452_eq_inSum448455 γ W X' T

/-! ## §2. Paley datum: `rel_B = 1` on span, centred part `0`, `rel_B` part `10` -/

theorem B482_nonempty_483 : B482.Nonempty := ⟨(0, 0), by simp [B482]⟩

theorem card_G482_483 : ((Fintype.card G482 : ℝ)) = 253 := by
  simp [G482, Fintype.card_prod, ZMod.card]

/-- **`rel_B = 1` on span:** span characters are pullbacks from the
first factor and `B = {0}×ZMod 23`, so they are `1` on `B`. -/
theorem relB482_of_span_483 {χ : AddChar G482 ℂ}
    (hχ : χ ∈ spanChars268 gamma482) :
    relCoeff264 B482 χ = 1 := by
  rw [span482_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 B482_nonempty_483, card_B482]
  simp only [B482, Finset.sum_product, Finset.sum_singleton, fstChar482_apply]
  simp [Finset.card_univ]

/-- **Centred in-span sum at Paley is `0`:** every centred term is
`conj(1·1)·(1-1) = 0` since `rel_W = rel_X' = rel_T = rel_B = 1` on
`spanΓ∖{0}`. -/
theorem centred482_zero_483 :
    centredIn483 gamma482 B482 W482 X482 T482 = 0 := by
  unfold centredIn483
  apply Finset.sum_eq_zero
  intro χ hχ
  have hspan : χ ∈ spanChars268 gamma482 := Finset.mem_of_mem_erase hχ
  rw [rel_W482_of_span hspan, rel_X482_of_span hspan,
    rel_T482_of_span hspan, relB482_of_span_483 hspan]
  simp

/-- **The `rel_B` part at Paley is `10`** (from the decomposition,
centred `= 0`, and Sub485 `inSum482_eq : inSum448 = 10`).  This is
the load-bearing summand: it is *not* small. -/
theorem relB482_eq_ten_483 :
    relBIn483 gamma482 B482 W482 X482 T482 = 10 := by
  have h := inSum_decomp483 gamma482 B482 W482 X482 T482
  rw [inSum482_eq, centred482_zero_483, zero_add] at h
  exact h.symm

/-- Uncentred tree sum at Paley: `‖inSum452‖ = ‖inSum448‖ = 10`. -/
theorem inSum452_norm482_483 :
    ‖inSum452 gamma482 W482 X482 T482‖ = 10 := by
  rw [tree_inSum452_eq_483, inSum482_eq]
  norm_num

/-! ## §3. Deviation, out-sum, and failure of the tree sharp antecedents -/

/-- `discNorm442 B482 W482 X482 T482 = 115/121` (from Sub485
`scaledDisc482 = 1265/121` and `scaledDisc455 = (253/23)·discNorm442`). -/
theorem discNorm482_eq_483 :
    discNorm442 B482 W482 X482 T482 = 115 / 121 := by
  have h := scaledDisc482
  unfold scaledDisc455 at h
  rw [card_B482, card_G482_483] at h
  norm_num at h ⊢
  linarith [h]

/-- **Unscaled deviation is tight at `εdev = 104/121`:**
`|discNorm442 - |B|/|G|| = |115/121 - 1/11|`. -/
theorem hDev482_483 :
    (104 / 121 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma482) (1 / 2))
          W482 X482 T482 -
        ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) /
          (Fintype.card G482 : ℝ)| := by
  rw [bohr482_half, discNorm482_eq_483, card_B482, card_G482_483]
  norm_num

/-- **Scaled deviation is tight at `εs = 104/11`.** -/
theorem scaledDev482_483 :
    (104 / 11 : ℝ) ≤
      |scaledDisc455 (bohrSet (Finset.univ.image gamma482) (1 / 2))
          W482 X482 T482 - 1| := by
  rw [bohr482_half, scaledDisc482]
  norm_num

/-- **Out-of-span sum at Paley is `-6/11`** (scaled deviation
`104/11` minus in-span `10`). -/
theorem outSum482_eq_483 :
    outSum448 gamma482 W482 X482 T482 = ((-6 / 11 : ℝ) : ℂ) := by
  have h := scaledDisc455_sub_one_eq455 (γ := gamma482)
    B482_nonempty_483 W482_nonempty X482_nonempty T482_nonempty
  rw [scaledDisc482, inSum482_eq] at h
  push_cast at h ⊢
  linear_combination -h

theorem outSum482_norm_483 :
    ‖outSum448 gamma482 W482 X482 T482‖ = 6 / 11 := by
  rw [outSum482_eq_483, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **`cor442_proved`'s `hOut` fails at Paley** at `ε' = εdev/2`:
required bound `(253/23)·(52/121) = 52/11`, actual `‖outSum‖ = 6/11`. -/
theorem not_hOut482_483 :
    ¬ ((Fintype.card G482 : ℝ) /
        ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ)) *
        ((104 / 121) / 2) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G482 ℂ => χ ∉ spanChars268 gamma482),
        (starRingEnd ℂ) (relCoeff264 T482 χ * relCoeff264 X482 χ) *
          relCoeff264 W482 χ‖ := by
  intro hle
  rw [← outSum448_eq_filter, outSum482_norm_483, bohr482_half, card_B482,
    card_G482_483] at hle
  norm_num at hle

/-- **Sharp tree bound fails at Paley (η-form, `OutSpanDev452`
conclusion shape):** with `α = δB = 11/23` and `ε = εdev = 104/121`
there is no `η ≤ (ε/2)√(αδB)` with
`‖inSum452‖ ≤ η·(|G|/√(|T||X'|))` — the RHS is at most `52/11 < 10`. -/
theorem not_exists_eta_482_483 :
    ¬ ∃ η : ℝ, 0 ≤ η ∧
      η ≤ ((104 / 121) / 2) * Real.sqrt ((11 / 23) * (11 / 23)) ∧
      ‖inSum452 gamma482 W482 X482 T482‖ ≤
        η * ((Fintype.card G482 : ℝ) /
          Real.sqrt ((T482.card : ℝ) * (X482.card : ℝ))) := by
  rintro ⟨η, _hη0, hηle, hb⟩
  have hsqrtA : Real.sqrt ((11 / 23 : ℝ) * (11 / 23)) = 11 / 23 :=
    Real.sqrt_mul_self (by norm_num)
  have hsqrtT : Real.sqrt ((11 : ℝ) * 11) = 11 :=
    Real.sqrt_mul_self (by norm_num)
  have hT : ((T482.card : ℝ)) = 11 := by rw [card_T482]; norm_num
  have hX : ((X482.card : ℝ)) = 11 := by rw [card_X482]; norm_num
  rw [hsqrtA] at hηle
  rw [inSum452_norm482_483, hT, hX, card_G482_483, hsqrtT] at hb
  have hle2 : η * (253 / 11) ≤ (((104 / 121) / 2) * (11 / 23)) * (253 / 11) :=
    mul_le_mul_of_nonneg_right hηle (by norm_num)
  have hle3 : η * (253 / 11) ≤ 52 / 11 := le_trans hle2 (by norm_num)
  linarith [hb, hle3]

/-- **Scaled sharp bound fails at the maximal scaled deviation:**
`‖inSum448‖ = 10 ≰ (104/11)/2 = 52/11`. -/
theorem not_sharp_scaled_483 :
    ¬ ‖inSum448 gamma482 W482 X482 T482‖ ≤ (104 / 11 : ℝ) / 2 := by
  rw [inSum482_eq]
  norm_num

/-- The centred bound (the counterfactual currency of §5) *does*
hold at Paley, trivially, since the centred sum is `0`. -/
theorem centred_bound482_483 :
    ‖centredIn483 gamma482 B482 W482 X482 T482‖ ≤
      ((104 / 121) / 2) * Real.sqrt ((11 / 23) * (11 / 23)) *
        ((Fintype.card G482 : ℝ) /
          Real.sqrt ((T482.card : ℝ) * (X482.card : ℝ))) := by
  rw [centred482_zero_483, norm_zero]
  positivity

/-! ## §4. Gain numerics: which claims Paley does / does not contradict -/

/-- `cor442_proved`/`row_gain452` gain at the **valid** densities
`α = δB = 11/23`: `((εdev/2)²·α·δB) = 2704/64009 ≈ 0.0422`. -/
theorem cor442_gain482_value :
    ((104 : ℝ) / 121 / 2) ^ 2 * (11 / 23) * (11 / 23) = 2704 / 64009 := by
  norm_num

/-- That gain is `≤ 6/121`, the squared norm of every active
`rel_W` at Paley — so the `αδB`-form gain is *consistent* with the
datum (quite apart from `hOut` failing, `not_hOut482_483`). -/
theorem cor442_gain482_le :
    min (((104 : ℝ) / 121 / 2) ^ 2 * (11 / 23) * (11 / 23)) (1 / 16 : ℝ) ≤
      (6 / 121 : ℝ) := by
  refine le_trans (min_le_left _ _) ?_
  norm_num

/-- The prompt's `δB = 1` variant: `1 ≤ |T|/|B| = 11/23` is **false**,
so `δB = 1` is not an admissible density in `row_gain452`/
`cor442_proved` at this datum. -/
theorem not_deltaB_one_483 : ¬ (1 : ℝ) ≤ 11 / 23 := by norm_num

/-- With the inadmissible `δB = 1` the formal gain would be
`min(·,1/16) = 1/16 > 6/121` — the source of the apparent
`0.0835 > 0.0496` contradiction.  It is excluded by
`not_deltaB_one_483`. -/
theorem deltaB_one_gain_483 :
    ¬ min (((104 : ℝ) / 121 / 2) ^ 2 * (11 / 23) * 1) (1 / 16 : ℝ) ≤
      (6 / 121 : ℝ) := by
  intro hle
  have hlt : (6 / 121 : ℝ) <
      min (((104 : ℝ) / 121 / 2) ^ 2 * (11 / 23) * 1) (1 / 16 : ℝ) :=
    lt_min (by norm_num) (by norm_num)
  exact (not_le.mpr hlt) hle

/-- `TauE460` (Sub462) claimed quantity at Paley, in cards:
`(1/1024)·εdev²·((11/23)·((253/23)/(11/23))) = (1/1024)·εdev²·11
≈ 0.00794 ≤ 6/121`.  Paley satisfies the `TauE460` conclusion
numerically; it is not a counterexample to `TauE460`. -/
theorem tauE460_gain_483 :
    min (1 / 16)
      ((1 / 1024) * (104 / 121) ^ 2 *
        (((11 / 23 : ℝ)) *
          (((253 / 23 : ℝ)) / ((11 / 23 : ℝ))))) ≤ 6 / 121 := by
  refine le_trans (min_le_right _ _) ?_
  norm_num

/-- The scaled α-independent claim Paley **does** kill: at
`εs = 104/11`, `min(1/16, (1/1024)·εs²·1) = 1/16 ≰ 6/121`. -/
theorem scaled_alphaIndependent_483 :
    min (1 / 16) ((1 / 1024) * (104 / 11) ^ 2 *
      (((11 / 23 : ℝ)) / ((11 / 23 : ℝ)))) = 1 / 16 ∧
    ¬ (1 / 16 : ℝ) ≤ 6 / 121 := by
  constructor
  · rw [min_eq_left (by norm_num : (1 / 16 : ℝ) ≤
      (1 / 1024) * (104 / 11) ^ 2 * (((11 / 23 : ℝ)) / ((11 / 23 : ℝ))))]
  · norm_num

/-- `exists_large_relCoeff_of_deviation442` numerics: the forced
inequality `(104/121)²·(11·11) ≤ 23²·‖rel_Wχ‖²` holds for span `χ`
(`‖rel_Wχ‖² = 1`) and fails for active `χ` (`‖rel_Wχ‖² = 6/121`);
the extraction must land in-span.  No contradiction. -/
theorem exists_large_483 :
    ((104 : ℝ) / 121) ^ 2 * (11 * 11 : ℝ) ≤ (23 : ℝ) ^ 2 * 1 ∧
    ¬ ((104 : ℝ) / 121) ^ 2 * (11 * 11 : ℝ) ≤
      (23 : ℝ) ^ 2 * (6 / 121) := by
  constructor <;> norm_num

/-! ## §5. The centred counterfactual claim (false) vs the tree sharp form -/

/-- **Centred counterfactual (`ProdCondSharp483`):** Sub485
`ProdCond482` verbatim except the in-span hypothesis is the
*centred* bound `‖centredIn483 γ B W X' T‖ ≤ (εs/2)·(|G|/√(|T||X'|))`
in place of the uncentred prompt bound.  This hypothesis does not
occur in the tree (tree: `OutSpanDev452` on uncentred `inSum452`);
it is the statement obtained if one mistakenly reads
`inSum_decomp452`'s first summand as the currency. -/
def ProdCondSharp483 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εs : ℝ} {k : ℕ},
    1 ≤ k → 0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ W →
    ((1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ)) * (W.card : ℝ) ≤
      (T.card : ℝ) →
    (∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then
        (((W.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))⁻¹) else 0) /
        ((X'.card : ℝ)) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) →
    0 < εs →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    1 + εs ≤ scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T →
    ‖centredIn483 γ (bohrSet (Finset.univ.image γ) ρ) W X' T‖ ≤
      (εs / 2) *
        (((Fintype.card G : ℝ)) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) →
    ∃ χ : AddChar G ℂ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        ‖relCoeff264 W χ‖ ^ 2

/-- **Tree sharp scaled form (`ProdCondTreeSharp483`):** the same
produced conditions with the actual tree-scaled in-span bound
`‖inSum448‖ ≤ εs/2` (the scaled consequence of `OutSpanDev452` at
maximal densities, cf. Sub480Sharp §1).  Paley fails this
hypothesis (`not_sharp_scaled_483`), so Paley is not a
counterexample to this statement. -/
def ProdCondTreeSharp483 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εs : ℝ} {k : ℕ},
    1 ≤ k → 0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ W →
    ((1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ)) * (W.card : ℝ) ≤
      (T.card : ℝ) →
    (∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then
        (((W.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))⁻¹) else 0) /
        ((X'.card : ℝ)) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) →
    0 < εs →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    1 + εs ≤ scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T →
    ‖inSum448 γ W X' T‖ ≤ εs / 2 →
    ∃ χ : AddChar G ℂ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        ‖relCoeff264 W χ‖ ^ 2

/-- **`ProdCondSharp483` (centred counterfactual) is false.**  At
the Paley datum every produced condition holds and the centred
bound holds (`0 ≤ RHS`), but every active `χ` has
`‖rel_Wχ‖² = 6/121 < 1/16 = min(1/16, (1/1024)·9²·1)`. -/
theorem not_prodCondSharp483 : ¬ ProdCondSharp483 (G := G482) := by
  intro hAlpha
  have hWsub : W482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [W482, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B482, hx.1]
  have hXsub : X482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [X482, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B482, hx.1]
  have hTW : T482 ⊆ W482 := Finset.Subset.refl _
  have hrow : ∀ x ∈ T482,
      (∑ y ∈ X482, if x + y ∈ W482 then
        (((W482.card : ℝ) /
          ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ))⁻¹)
        else 0) / ((X482.card : ℝ)) <
        1 - 1 / (9216 * ((1 : ℕ) : ℝ) ^ 2) := by
    intro x hx
    have h := row482_eq hx
    rw [bohr482_half, h]
    norm_num
  have hdev : (1 : ℝ) + 9 ≤
      scaledDisc455 (bohrSet (Finset.univ.image gamma482) (1 / 2))
        W482 X482 T482 := by
    rw [bohr482_half]
    exact dev482
  have hcent : ‖centredIn483 gamma482
        (bohrSet (Finset.univ.image gamma482) (1 / 2)) W482 X482 T482‖ ≤
      (9 : ℝ) / 2 *
        (((Fintype.card G482 : ℝ)) /
          Real.sqrt ((T482.card : ℝ) * (X482.card : ℝ))) := by
    rw [bohr482_half, centred482_zero_483, norm_zero]
    positivity
  obtain ⟨χ, hact, hbound⟩ :=
    hAlpha gamma482 (ρ := 1 / 2) (εs := 9) (k := 1) (by norm_num)
      (by norm_num) (by norm_num)
      regular482 (by rw [card_image_gamma482]; norm_num)
      W482_nonempty X482_nonempty T482_nonempty hWsub hXsub hTW
      (by rw [card_W482, card_T482]; norm_num) hrow
      (by norm_num) outspan482_nonempty hdev hcent
  have hrel2 : ‖relCoeff264 W482 χ‖ ^ 2 = 6 / 121 :=
    norm_rel_W482_sq_of_active hact
  rw [bohr482_half, card_B482, card_W482, card_X482] at hbound
  have hbound16 : (1 / 16 : ℝ) ≤ ‖relCoeff264 W482 χ‖ ^ 2 := by
    have hterm : (1 / 16 : ℝ) ≤ (1 / 1024) * (9 : ℝ) ^ 2 *
        ((((11 : ℕ) : ℝ) / ((23 : ℕ) : ℝ)) /
          (((11 : ℕ) : ℝ) / ((23 : ℕ) : ℝ))) := by norm_num
    rwa [min_eq_left hterm] at hbound
  rw [hrel2] at hbound16
  norm_num at hbound16

/-- Paley does **not** refute the tree sharp form: its in-span
hypothesis fails at `εs = 9` already (Sub485
`inSum482_not_le_half`, restated). -/
theorem paley_fails_treeSharp483 :
    ¬ ‖inSum448 gamma482 W482 X482 T482‖ ≤ (9 : ℝ) / 2 :=
  inSum482_not_le_half

end

#print axioms inSum_decomp483
#print axioms tree_inSum452_eq_483
#print axioms centred482_zero_483
#print axioms relB482_eq_ten_483
#print axioms discNorm482_eq_483
#print axioms hDev482_483
#print axioms outSum482_eq_483
#print axioms not_hOut482_483
#print axioms not_exists_eta_482_483
#print axioms not_sharp_scaled_483
#print axioms cor442_gain482_le
#print axioms tauE460_gain_483
#print axioms scaled_alphaIndependent_483
#print axioms not_prodCondSharp483
#print axioms paley_fails_treeSharp483

end Erdos787Analytic.Sub489Paley
