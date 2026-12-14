import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub463LayerCake
import Erdos787Analytic.Sub470Final

/-!
# Sub471 — `TauE460` (Sub462) is false as stated; conditional form via
Sub463 + ratio; dichotomy gain is not `α`-independent

Scratch only: `C:\Temp\opencode\sub471_tauE.lean`.
Namespace `Erdos787Analytic.Sub475TauE`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub471_tauE.lean` (retry once on olean errors).
No `lake build`, no edits under `proofs/`.

## (A) `TauE460` verbatim (Sub462Final.lean:187-211)

```lean
def TauE460 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < εdev →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2
```
with `c460 = 1/1024` (Sub462Final.lean:160).  §1 below copies this
definition word for word (`TauE460Q471`) and proves it is `Iff.rfl`
to `Sub462Final.TauE460`.

## (C) `TauE460` is FALSE as stated (§2, `not_tauE461`)

Counterexample (Lean-formalised on `ZMod 4`, the same ker-fibre
obstruction as the `(ZMod 2)^2` candidate audited in the report):
`γ = χ₂` (`zmodChar 4 (-1)`), `ρ = 1`, `B = Bohr({γ},1) = {0,2}`,
`W = X' = T = {0,2}`, `εdev = 1/2`.  Then `discNorm442 = 1`,
`|B|/|G| = 1/2`, deviation `1/2`; but every active `χ`
(`∃ y ∈ coordKer γ = {0,2}, χ y ≠ 1`, i.e. `χ 2 = -1`) has
`relCoeff264 W χ = (1 + conj(-1))/2 = 0`, contradicting `0 < τE ≤ ‖rel_W χ‖`.
Comparability does **not** save it: here `γ_W = α_{X'} = δB = 1`
(so `γ_W ≤ 2α_{X'}` and `δB·α_W^G = 1/2 ≥ 1/256` both hold).
The missing ingredient is out-of-span domination (`InSum460`
small), absent from `TauE460`'s hypotheses: the deviation is
entirely in-span.

## (B) Conditional form (§3, `tauE460_of_ratio471`)

`TauE460` conclusion **is** provable from Sub463
`tauE460_unscaled` modulo (i) the unscaled in-span bound
`‖inSum448‖ ≤ (|G|/|B|)(ε/2)` and (ii) the ratio
`4·c460 ≤ δB·α_W^G` (`δB = |T|/|B|`, `α_W^G = |W|/|G|`; `4·c460 = 1/256`).
The ratio is algebraically sharp for this route:
`Q_TauE = P_Sub463 · (4·c460)/(δB·α_W^G)` (`tauE_rhs471_eq`).
It fails once `α_B = |B|/|G| < 1/256` (`ratio471_false_of_smallV`),
in particular after ≥3 volume shrinks `V ≤ 10⁻³` in the ledger.

## Dichotomy / pushforward (§4–§5)

* `dichotomy471` = Sub470 `dichotomy464b` verbatim: out-of-span Row
  branch with gain `min(Δ²αXδB, 1/16)`, **or** coset branch modulo
  `InSpanCoset464`.  Gain is **not** `α`-independent: it carries
  `αX·δB` (floors `exp(-4000H)`, `deltac452 k` at produced scales).
* `not_inSpanCoset471`: `InSpanCoset464` is **false** at the §2 data
  (`γd = 1`, `gain0 = 1/32`): `dens127 ≤ 1 < 1·(1+1/32)`.
  The pushforward/`Φ`-fibre variance (§5, `exists_fibre_density_ge471`)
  gives a *global* fibre-density gain `√(1+χ²)`; converting to the
  `B`-relative Row gain costs exactly `α_B` (the fibre `B` itself
  can carry all the deviation, with zero within-`B` variance).
  The CS/mass step is sharp: singleton `T, X'` saturate
  `∑‖rel_T‖‖rel_X'‖ = |G|` (`mass_singleton471`), so no sampler
  refinement improves the `αX·δB` factor universally.
* Comparability invariant (§6): `Sub462.row_count460` assumes
  `γdseq ≤ 2·αseq` externally (∀n hypothesis, not a state field);
  `Sub461.exists_terminal_seq460` and `Sub457.exists_terminal_seq455`
  are abstract-`Inv` machines; the only concrete state,
  `Sub460Terminal.State458/Inv458`, carries only
  `a ≤ |W_j|/|B_j|`, `a ≤ |X'_j|/|B_j|` (`a_dens_W/X`) — no upper
  comparability (`not_comp_of_a471`).  Minimal added field:
  set-level `|W_j| ≤ 2|X'_j|` (equivalently `γ_W ≤ 2α_{X'}` at a
  common `B`), preserved by fixed-set Row steps
  (`comp_card471`, `row_preserve471`) but **not** by C2 centre/density
  gains alone (`c2_not_preserve471`).

## Ledger (§7)

TauE460-form gain (were it true, with comparability):
`nR ≤ Csteps460·k⁴·H` (Sub462 `row_count460`), volume
`U·W ≲ k⁸·polylog ≪ C·k¹³H⁹` — closes.
Dichotomy/Sub463 gain: `nR ≲ exp(4000H)·k⁷·H` (Sub470
`row_count464_exp`), cumulative literal-floor cost
`≳ exp(8000H)·k¹⁴H³ ≫ C·k¹³H⁹` for large `k`
(`budget_lt471`), cf. Sub461 `deficit460` — does not close.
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
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub475TauE

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. (A) `TauE460` verbatim + `Iff.rfl` to Sub462 -/

/-- **(A) `TauE460Q471`:** Sub462Final.lean:187-211 copied word for
word (`c460` is `Sub462Final.c460`, opened). -/
def TauE460Q471 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < εdev →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2

/-- The verbatim copy is definitionally Sub462 `TauE460`. -/
theorem tauE460Q471_iff : TauE460Q471 (G := G) ↔ TauE460 (G := G) :=
  Iff.rfl

/-! ## §2. (C) Counterexample on `ZMod 4`: `¬ TauE460` -/

/-- The character `χ₂` on `ZMod 4`: `1 ↦ -1`. -/
noncomputable def psi471 : AddChar (ZMod 4) ℂ :=
  AddChar.zmodChar 4 (show ((-1 : ℂ)) ^ 4 = 1 by norm_num)

theorem psi471_apply471 (a : ZMod 4) : psi471 a = (-1 : ℂ) ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem zmod4_cases471 (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have h : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  exact h a

theorem zmod4_val0 : (0 : ZMod 4).val = 0 := by decide
theorem zmod4_val1 : (1 : ZMod 4).val = 1 := by decide
theorem zmod4_val2 : (2 : ZMod 4).val = 2 := by decide
theorem zmod4_val3 : (3 : ZMod 4).val = 3 := by decide

theorem psi471_zero471 : psi471 0 = 1 := by
  rw [psi471_apply471, zmod4_val0]; norm_num

theorem psi471_one471 : psi471 1 = -1 := by
  rw [psi471_apply471, zmod4_val1]; norm_num

theorem psi471_two471 : psi471 2 = 1 := by
  rw [psi471_apply471, zmod4_val2]; norm_num

theorem psi471_eq_one_iff471 {a : ZMod 4} : psi471 a = 1 ↔ a = 0 ∨ a = 2 := by
  rcases zmod4_cases471 a with rfl | rfl | rfl | rfl
  · simp [psi471_zero471]
  · rw [psi471_one471]
    constructor
    · intro h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · simp [psi471_two471]
  · have h3 : psi471 3 = -1 := by
      rw [psi471_apply471, zmod4_val3]; norm_num
    rw [h3]
    constructor
    · intro h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)

/-- `psi471 a ∈ {1, -1}`. -/
theorem psi471_pm471 (a : ZMod 4) : psi471 a = 1 ∨ psi471 a = -1 := by
  rcases zmod4_cases471 a with rfl | rfl | rfl | rfl
  · exact Or.inl psi471_zero471
  · exact Or.inr psi471_one471
  · exact Or.inl psi471_two471
  · refine Or.inr ?_
    rw [psi471_apply471, zmod4_val3]; norm_num

/-- The family `γ : Fin 1 → AddChar (ZMod 4) ℂ`, constantly `psi471`. -/
noncomputable def gamma471 : Fin 1 → AddChar (ZMod 4) ℂ := fun _ => psi471

theorem gamma471_apply471 (i : Fin 1) (y : ZMod 4) :
    gamma471 i y = psi471 y :=
  rfl

theorem image_gamma471 : Finset.univ.image gamma471 = {psi471} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem card_image_gamma471 : ((Finset.univ.image gamma471).card : ℝ) = 1 := by
  rw [image_gamma471]; simp

/-- The counterexample finset `W = X' = T = {0, 2} = ker ψ471`. -/
def W471 : Finset (ZMod 4) := {0, 2}

theorem zero_ne_two471 : (0 : ZMod 4) ≠ 2 := by decide

theorem W471_nonempty : W471.Nonempty := ⟨0, by simp [W471]⟩

theorem W471_eq : W471 = {0, 2} := rfl

theorem card_W471 : (W471.card : ℝ) = 2 := by
  rw [W471, Finset.card_pair zero_ne_two471]; norm_num

/-- **Bohr set at radius `r ∈ [0,2)` is `{0,2}`** (`‖ψx - 1‖ ∈ {0,2}`). -/
theorem bohr471_eq {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    bohrSet (Finset.univ.image gamma471) r = {0, 2} := by
  ext x
  rw [mem_bohrSet, image_gamma471]
  simp only [Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have h := hx psi471 rfl
    rcases psi471_pm471 x with h1 | hm1
    · exact psi471_eq_one_iff471.mp h1
    · rw [hm1] at h
      norm_num at h
      linarith
  · rintro (rfl | rfl)
    · intro ψ hψ
      rw [hψ, psi471_zero471]
      norm_num [hr0]
    · intro ψ hψ
      rw [hψ, psi471_two471]
      norm_num [hr0]

theorem bohr471_one : bohrSet (Finset.univ.image gamma471) 1 = {0, 2} :=
  bohr471_eq (by norm_num) (by norm_num)

theorem bohr471_card_one :
    ((bohrSet (Finset.univ.image gamma471) 1).card : ℝ) = 2 := by
  rw [bohr471_one, Finset.card_pair zero_ne_two471]; norm_num

/-- **Regularity at `ρ = 1`**: dilate radii `(1±δ)·1 ∈ [0.99, 1.01] ⊂ [0,2)`
give the same Bohr set `{0,2}`. -/
theorem regular471 : IsRegularBohr (Finset.univ.image gamma471) 1 := by
  intro δ hδ0 hδle
  rw [card_image_gamma471] at hδle
  have hδ100 : δ ≤ 1 / 100 := by
    rw [show (100 : ℝ) * 1 = 100 by norm_num] at hδle
    exact hδle
  have e1 : ((1 - δ) * (1 : ℝ)) = 1 - δ := by ring
  have e2 : ((1 + δ) * (1 : ℝ)) = 1 + δ := by ring
  rw [e1, e2, bohr471_eq (r := 1 - δ) (by linarith) (by linarith),
    bohr471_eq (r := 1 + δ) (by linarith) (by linarith), bohr471_one,
    card_image_gamma471]
  simp only [Finset.card_pair zero_ne_two471]
  push_cast
  constructor <;> linarith

theorem coordKer471_eq : coordKer gamma471 = {0, 2} := by
  ext y
  rw [mem_coordKer]
  simp only [W471, Finset.mem_insert, Finset.mem_singleton] at *
  constructor
  · intro hy
    have h0 := hy 0
    rw [gamma471_apply471] at h0
    exact psi471_eq_one_iff471.mp h0
  · rintro (rfl | rfl)
    · intro i; rw [gamma471_apply471, psi471_zero471]
    · intro i; rw [gamma471_apply471, psi471_two471]

/-- **Discrepancy**: `discNorm442 B W W W = 1` (all 4 pairs land in `W`,
factor `(|W|/|B|)⁻¹ = 1`). -/
theorem disc471 : discNorm442 (bohrSet (Finset.univ.image gamma471) 1)
    W471 W471 W471 = 1 := by
  rw [bohr471_one, W471_eq]
  have hm00 : (0 : ZMod 4) + 0 ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  have hm02 : (0 : ZMod 4) + 2 ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  have hm20 : (2 : ZMod 4) + 0 ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  have hm22 : (2 : ZMod 4) + 2 ∈ ({0, 2} : Finset (ZMod 4)) := by decide
  unfold discNorm442
  simp only [Finset.sum_pair zero_ne_two471, hm00, hm02, hm20, hm22, ite_true,
    Finset.card_pair zero_ne_two471]
  norm_num

theorem dev471 : (1 / 2 : ℝ) ≤
    |discNorm442 (bohrSet (Finset.univ.image gamma471) 1) W471 W471 W471 -
      ((bohrSet (Finset.univ.image gamma471) 1).card : ℝ) /
        (Fintype.card (ZMod 4) : ℝ)| := by
  rw [disc471, bohr471_card_one, ZMod.card 4]
  norm_num

/-- Out-of-span witness: `χ_I = zmodChar 4 I`, `χ_I 2 = I² = -1 ≠ 1`. -/
noncomputable def chiI471 : AddChar (ZMod 4) ℂ :=
  AddChar.zmodChar 4 (show (Complex.I) ^ 4 = 1 by
    norm_num [pow_succ, Complex.I_mul_I])

theorem chiI471_two : chiI471 2 = -1 := by
  have h : chiI471 2 = (Complex.I) ^ (2 : ZMod 4).val :=
    AddChar.zmodChar_apply _ 2
  rw [h, zmod4_val2]
  norm_num [pow_two, Complex.I_mul_I]

theorem hsout471 : (Finset.univ.filter
    (fun χ : AddChar (ZMod 4) ℂ => χ ∉ spanChars268 gamma471)).Nonempty := by
  refine ⟨chiI471, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro hmem
  have h2mem : (2 : ZMod 4) ∈ coordKer gamma471 := by
    rw [coordKer471_eq]; simp
  have h1 := (mem_spanChars268.mp hmem) 2 h2mem
  rw [chiI471_two] at h1
  norm_num at h1

/-- **Active ⇒ `rel_W χ = 0`**: active forces `χ 2 ≠ 1`, and
`χ 2 ^ 2 = χ 0 = 1` forces `χ 2 = -1`; the two terms cancel. -/
theorem rel471_eq_zero_of_active {χ : AddChar (ZMod 4) ℂ}
    (hact : ∃ y ∈ coordKer gamma471, χ y ≠ 1) :
    relCoeff264 W471 χ = 0 := by
  obtain ⟨y, hy, hyχ⟩ := hact
  rw [coordKer471_eq] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  have hχ2ne : χ 2 ≠ 1 := by
    rcases hy with rfl | rfl
    · simp at hyχ
    · exact hyχ
  have hχ2sq : (χ 2) ^ 2 = 1 := by
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have h : χ 2 * χ 2 = χ ((2 : ZMod 4) + 2) := by
      rw [AddChar.map_add_eq_mul]
    rw [h22] at h
    simp only [AddChar.map_zero_eq_one] at h
    rw [sq, h]
  have hχ2 : χ 2 = -1 := by
    rcases (sq_eq_one_iff.mp hχ2sq) with h1 | h1
    · exact absurd h1 hχ2ne
    · exact h1
  rw [relCoeff264_apply442 W471_nonempty]
  have hχ0 : χ (0 : ZMod 4) = 1 := by simp
  rw [W471, Finset.sum_pair zero_ne_two471, hχ0, hχ2]
  simp [Finset.card_pair zero_ne_two471]

/-- **(C) `TauE460` is false** (instantiated at `ZMod 4`): the §2 data
satisfy every hypothesis of `TauE460` with `εdev = 1/2`, but every
active `χ` has `‖rel_W χ‖ = 0`, contradicting `0 < τE ≤ ‖rel_W χ‖`. -/
theorem not_tauE471 : ¬ @TauE460 (ZMod 4) _ _ _ := by
  intro hTau
  have hsub471 : W471 ⊆ bohrSet (Finset.univ.image gamma471) 1 := by
    rw [bohr471_one, W471_eq]
  obtain ⟨χ, τE, hact, hτpos, _hτ14, hτle, _hbound⟩ :=
    hTau gamma471 (ρ := 1) (εdev := 1 / 2) (by norm_num) (by norm_num)
      regular471 (by rw [card_image_gamma471]; norm_num)
      W471_nonempty W471_nonempty W471_nonempty
      hsub471 hsub471 hsub471
      (by norm_num) hsout471 dev471
  rw [rel471_eq_zero_of_active hact] at hτle
  simp at hτle
  linarith

/-- `rel_W psi471 = 1` (`ψ471 ∈ span`, used in §4). -/
theorem rel471_psi : relCoeff264 W471 psi471 = 1 := by
  rw [relCoeff264_apply442 W471_nonempty, W471,
    Finset.sum_pair zero_ne_two471, psi471_zero471, psi471_two471]
  simp only [Finset.card_pair zero_ne_two471]
  norm_num

theorem psi471_mem_span471 : psi471 ∈ spanChars268 gamma471 := by
  rw [mem_spanChars268]
  intro y hy
  rw [coordKer471_eq] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact psi471_zero471
  · exact psi471_two471

theorem psi471_ne_zero471 : psi471 ≠ (0 : AddChar (ZMod 4) ℂ) := by
  intro h
  have h1 := psi471_one471
  rw [h] at h1
  simp only [AddChar.zero_apply] at h1
  rw [Complex.ext_iff] at h1
  norm_num at h1

/-- `dens127 ≤ 1` for every finset (empty case: `x / 0 = 0` in `ℝ`). -/
theorem dens127_le_one471 {S C : Finset (ZMod 4)} (x : ZMod 4) :
    dens127 S C x ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [dens127]
  · exact dens127_le_one442 hne x

/-- **(C′) `InSpanCoset464` is false** at the §2 data with `γd = 1`,
`gain0 = 1/32`: `ψ471 ∈ span`, `‖rel_W ψ471‖ = 1 ≥ 1/4`, but every
coset piece has `dens127 ≤ 1 < 1 + 1/32`.  Hence Sub470
`dichotomy464b`'s in-span hypothesis cannot be supplied in general;
the coset gain as stated (no `α_B` scaling, `γd` free) is false. -/
theorem not_inSpanCoset471 :
    ¬ Erdos787Analytic.Sub470Dichotomy.InSpanCoset464 gamma471 (ρ := 1)
      W471 1 (1 / 32) := by
  intro hIn
  have hrel1 : ‖relCoeff264 W471 psi471‖ = 1 := by
    rw [rel471_psi]; norm_num
  have hcos := hIn psi471_mem_span471 psi471_ne_zero471
    (τin := 1 / 4) (by norm_num) (by norm_num)
    (by rw [hrel1]; norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hcos
  have hd := dens127_le_one471 (S := W471)
    (C := Erdos787Analytic.Sub470Dichotomy.cosetBohr464 gamma471 1 c) c
  norm_num at hc
  linarith

/-! ## §3. (B) `TauE460` conclusion from Sub463 modulo InSum + ratio -/

/-- **Ratio identity** (sharp algebra for the Sub463 route):
`Q_TauE = P_Sub463 · (4·c460)/(δB·α_W^G)` where
`P_Sub463 = ε²·αX·δB/4`, `αX = |X'|/|B|`, `δB = |T|/|B|`,
`α_W^G = |W|/|G|`. -/
theorem tauE_rhs471_eq {B W X' T : Finset G} {ε : ℝ}
    (hB : ((B.card : ℝ)) ≠ 0) (hW : ((W.card : ℝ)) ≠ 0)
    (hT : ((T.card : ℝ)) ≠ 0)
    (hG : ((Fintype.card G : ℝ)) ≠ 0) :
    c460 * ε ^ 2 *
        (((X'.card : ℝ) / (B.card : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) /
            ((W.card : ℝ) / (B.card : ℝ)))) =
      (ε ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ)) / 4) *
        (4 * c460 / (((T.card : ℝ) / (B.card : ℝ)) *
          ((W.card : ℝ) / (Fintype.card G : ℝ)))) := by
  field_simp [hB, hW, hT, hG]

/-- **(B) Conditional `TauE460` conclusion.**  From Sub463
`tauE460_unscaled` (unscaled deviation + in-span bound
`‖inSum448‖ ≤ (|G|/|B|)(ε/2)`) **plus** the ratio
`4·c460 ≤ δB·α_W^G`, the `TauE460` conclusion holds verbatim
(active `χ`, `0 < τE ≤ 1/4`, `τE ≤ ‖rel_W χ‖`,
`min(1/16, c460·ε²·α_{X'}(|G|/|B|)/γ_W) ≤ τE²`).
The two added hypotheses are exactly the remaining ones:
in-span domination (absent in `TauE460`, §2) and the ratio
(absent at produced scales, §3 `ratio471_false_of_smallV`). -/
theorem tauE460_of_ratio471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hε : 0 < εdev)
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εdev / 2))
    (hratio : 4 * c460 ≤ (((T.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        ((W.card : ℝ) / (Fintype.card G : ℝ)))) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              ((W.card : ℝ) /
                ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))))) ≤ τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hα : (0 : ℝ) < (X'.card : ℝ) / (B.card : ℝ) := div_pos hX'pos hBpos
  have hδ : (0 : ℝ) < (T.card : ℝ) / (B.card : ℝ) := div_pos hTpos hBpos
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    Sub463LayerCake.tauE460_unscaled hρ0 hW hX' hT hα hδ hε le_rfl le_rfl
      hsout hDev hIn
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have hδWpos : (0 : ℝ) < (((T.card : ℝ) / (B.card : ℝ)) *
      ((W.card : ℝ) / (Fintype.card G : ℝ))) :=
    mul_pos hδ (div_pos hWpos hGpos)
  have hfac : 4 * c460 / (((T.card : ℝ) / (B.card : ℝ)) *
      ((W.card : ℝ) / (Fintype.card G : ℝ))) ≤ 1 := by
    rw [div_le_one hδWpos]
    exact hratio
  have hQle : c460 * εdev ^ 2 *
        (((X'.card : ℝ) / (B.card : ℝ)) *
          (((Fintype.card G : ℝ) / (B.card : ℝ)) /
            ((W.card : ℝ) / (B.card : ℝ)))) ≤
      εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ)) / 4 := by
    rw [tauE_rhs471_eq hBpos.ne' hWpos.ne' hTpos.ne' hGpos.ne']
    have hSnn : (0 : ℝ) ≤ εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ)) / 4 := by positivity
    calc (εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
          ((T.card : ℝ) / (B.card : ℝ)) / 4) *
          (4 * c460 / (((T.card : ℝ) / (B.card : ℝ)) *
            ((W.card : ℝ) / (Fintype.card G : ℝ))))
        ≤ (εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
            ((T.card : ℝ) / (B.card : ℝ)) / 4) * 1 :=
          mul_le_mul_of_nonneg_left hfac hSnn
      _ = εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
            ((T.card : ℝ) / (B.card : ℝ)) / 4 := mul_one _
  have hminle : min (1 / 16 : ℝ)
        (c460 * εdev ^ 2 *
          (((X'.card : ℝ) / (B.card : ℝ)) *
            (((Fintype.card G : ℝ) / (B.card : ℝ)) /
              ((W.card : ℝ) / (B.card : ℝ))))) ≤
      min (εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
          ((T.card : ℝ) / (B.card : ℝ)) / 4) (1 / 16 : ℝ) := by
    rw [min_comm (εdev ^ 2 * ((X'.card : ℝ) / (B.card : ℝ)) *
        ((T.card : ℝ) / (B.card : ℝ)) / 4) (1 / 16 : ℝ)]
    exact min_le_min le_rfl hQle
  exact le_trans hminle hbound

/-- The ratio hypothesis **fails at small volume**: if
`δB ≤ 1`, `0 ≤ α_W^G ≤ V` and `V < 4·c460 = 1/256`, then
`4·c460 ≤ δB·α_W^G` is false.  (At produced scales `V = α_B`
shrinks by `/10` per Row step in the ledger, so `V < 1/256`
from step 3 on.) -/
theorem ratio471_false_of_smallV {δB αWG V : ℝ}
    (hδ0 : 0 ≤ δB) (hδ1 : δB ≤ 1) (hα0 : 0 ≤ αWG) (hαV : αWG ≤ V)
    (hV : V < 4 * c460) :
    ¬ (4 * c460 ≤ δB * αWG) := by
  have hle : δB * αWG ≤ V := by
    calc δB * αWG ≤ 1 * V :=
          mul_le_mul hδ1 hαV hα0 (by norm_num)
      _ = V := one_mul _
  intro hr
  linarith

theorem four_c460471 : 4 * c460 = 1 / 256 := by
  unfold c460; norm_num

/-! ## §4. Dichotomy-form Row step (Sub470 `dichotomy464b` verbatim) -/

/-- **Dichotomy-form Row step (`dichotomy471`):** Sub470
`dichotomy464b` verbatim (out-of-span Row successor with gain
`min(Δ²αXδB, 1/16)`, or in-span coset branch), modulo exactly
`InSpanCoset464`.  Gain carries `αX·δB` — **not** `α`-independent.
By `not_inSpanCoset471` the in-span hypothesis is false in
general, so this dichotomy cannot be closed at produced scales
without a strengthened coset hypothesis (e.g. `γd` tied to the
current `B`-relative density with an `α_B`-scaled gain). -/
theorem dichotomy471 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {αX δB Δ γd : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hΔpos : 0 < Δ)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDev : Δ ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (Fintype.card G : ℝ)|)
    (hInSpan : Erdos787Analytic.Sub470Dichotomy.InSpanCoset464 γ (ρ := ρ) W γd
      (min (Δ ^ 2 * αX * δB) (1 / 16) / 2)) :
    (∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (Δ ^ 2 * αX * δB) (1 / 16) ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      floor265 (Finset.univ.image γ) ρ τE W ≤ ρ' ∧
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τE W ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      (insert χ (Finset.univ.image γ)).card ≤
        (Finset.univ.image γ).card + 1 ∧
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + min (Δ ^ 2 * αX * δB) (1 / 16) / 2) ≤
        dens127 W (bohrSet (insert χ (Finset.univ.image γ)) ρ') x') ∨
    Erdos787Analytic.Sub470Dichotomy.CosetGain464b γ (ρ := ρ) W γd
      (min (Δ ^ 2 * αX * δB) (1 / 16) / 2) :=
  Erdos787Analytic.Sub470Dichotomy.dichotomy464b γ hρ0 hρ2 hreg hdpos
    hW hX' hT hWsub hX'sub hTsub hα hδ hΔpos hX'dens hδdens hsout hDev hInSpan

/-! ## §5. Φ-pushforward / sampler sharpness: no `α`-independent gain -/

/-- **Fibre-variance ⇒ max fibre density (abstract pushforward
Parseval consequence).**  Weighted densities `d i` with mean `γ`
and relative variance `≥ η²` have a fibre with
`γ²(1+η²) ≤ (d i)²`.  Applied on `Im Φ` (via Sub314
`spanSum_eq_chiSq_add_one268` + ChangEntropy `chiSq_add_one`:
`Σ_span‖rel_W‖² = |Im Φ|·Σ_v P_W(v)²`) this is the *global*
(`G`-relative) fibre gain; the `B`-relative Row gain divides by
`α_B` (see report §5), so no `α_B`-free gain follows. -/
theorem exists_fibre_density_ge471 {ι : Type*} [Fintype ι] [Nonempty ι]
    {w d : ι → ℝ} {γ η : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (hd : ∀ i, 0 ≤ d i)
    (hγpos : 0 < γ) (hγdef : γ = ∑ i, w i * d i)
    (hvar : η ^ 2 ≤ ∑ i, w i * (d i / γ - 1) ^ 2) :
    ∃ i, γ ^ 2 * (1 + η ^ 2) ≤ (d i) ^ 2 := by
  classical
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun i => (d i) ^ 2) Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  have h1 : ∑ i, w i * (d i / γ) = 1 := by
    have heq : ∀ i, w i * (d i / γ) = (w i * d i) / γ := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => heq i, ← Finset.sum_div, ← hγdef,
      div_self hγpos.ne']
  have hexp : ∀ i, w i * (d i / γ - 1) ^ 2 =
      w i * (d i / γ) ^ 2 - 2 * (w i * (d i / γ)) + w i := fun i => by ring
  have hvar_eq : ∑ i, w i * (d i / γ - 1) ^ 2 =
      (∑ i, w i * (d i / γ) ^ 2) - 2 * (∑ i, w i * (d i / γ)) +
        (∑ i, w i) := by
    rw [Finset.sum_congr rfl fun i _ => hexp i]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1, hwsum] at hvar_eq
  have hsqsum : ∑ i, w i * (d i) ^ 2 = γ ^ 2 * ∑ i, w i * (d i / γ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hγpos.ne']
  have hle : ∑ i, w i * (d i) ^ 2 ≤ (d i0) ^ 2 := by
    calc ∑ i, w i * (d i) ^ 2
        ≤ ∑ i, w i * (d i0) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hi0 i (Finset.mem_univ i)) (hw i)
      _ = (d i0) ^ 2 := by
          rw [← Finset.sum_mul, hwsum, one_mul]
  have hγ2nn : (0 : ℝ) ≤ γ ^ 2 := sq_nonneg γ
  have hge : γ ^ 2 * (1 + η ^ 2) ≤ γ ^ 2 * (∑ i, w i * (d i / γ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hγ2nn
    linarith [hvar, hvar_eq]
  rw [← hsqsum] at hge
  exact le_trans hge hle

/-- **Bohr saturation**: `Bohr(image γ, ρ)` is a union of
`coordMap γ`-fibres (membership depends only on `γ i x`). -/
theorem bohr_saturated471 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {x y : G} (h : coordMap γ x = coordMap γ y) :
    x ∈ bohrSet (Finset.univ.image γ) ρ ↔
      y ∈ bohrSet (Finset.univ.image γ) ρ := by
  rw [mem_bohrSet, mem_bohrSet]
  constructor
  · intro hx ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
    have hxy : γ i x = γ i y := congrFun h i
    rw [← hxy]
    exact hx (γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro hy ψ hψ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
    have hxy : γ i x = γ i y := congrFun h i
    rw [hxy]
    exact hy (γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- **Fibre Cauchy–Schwarz** (sampler support bound): for
`p ≥ 0` on a finset `s`, `(Σ_{i∈s} p_i)² ≤ |s|·Σ_{i∈s} p_i²`.
With `p = P_T` supported on the `B`-fibres (`Σ_all P_T = 1`,
`#B-fibres = α_B·|Im Φ|` by saturation) and `chiSq_add_one`
(ChangEntropy:1069) this gives `chiSq γ T + 1 ≥ 1/α_B` for every
`T ⊆ B` — the sampler mass on span cannot beat `1/α_B`. -/
theorem sum_sq_ge_card471 {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (p i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- **CS/mass step is sharp.**  For singletons `T = X' = {x}`,
`‖rel_T χ‖ = ‖rel_X' χ‖ = 1` for every `χ`, so the mass
`∑_χ ‖rel_T‖‖rel_X'‖ = |G|` saturates
`sum_norm_mul_norm_fourier_le`.  Hence the `αX·δB` factor in
Sub463/Sub470 (which is exactly `|T||X'|/|B|²`) cannot be
improved by any sampler refinement that does not itself bound
`αX·δB` below polynomially. -/
theorem norm_rel_singleton471 {x : G} (χ : AddChar G ℂ) :
    ‖relCoeff264 {x} χ‖ = 1 := by
  rw [relCoeff264_apply442 ⟨x, Finset.mem_singleton_self x⟩]
  simp [AddChar.norm_apply]

theorem mass_singleton471 {x : G} :
    (∑ χ : AddChar G ℂ, ‖relCoeff264 {x} χ‖ * ‖relCoeff264 {x} χ‖) =
      (Fintype.card G : ℝ) := by
  simp only [norm_rel_singleton471, mul_one]
  rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul, mul_one]

/-! ## §6. Comparability invariant: where it must live, preservation -/

/-- Abstract scalar step state for comparability (`a` = Sub460
`Inv458` common density; `αX, γW` = `B`-relative densities of
`X', W`; `δB` = `B`-relative density of `T`; `αWG` = `G`-relative
density of `W`; `V = α_B`). -/
structure CompState471 where
  a : ℝ
  αX : ℝ
  γW : ℝ
  δB : ℝ
  αWG : ℝ
  V : ℝ

/-- Minimal comparability invariant (to be **added** to `Inv458`):
common-density floors (already `a_dens_W/X` in `Inv458`) **plus**
upper comparability `γW ≤ 2αX` (needed for TauE460 ⇒ uniform gain,
Sub462 `row_steps460`) **plus** ratio `4·c460 ≤ δB·αWG` (needed for
Sub463 ⇒ TauE460, §3), **plus** (separately, §3) in-span domination. -/
def CompInv471 (s : CompState471) : Prop :=
  s.a ≤ s.αX ∧ s.a ≤ s.γW ∧ s.γW ≤ 2 * s.αX ∧ 4 * c460 ≤ s.δB * s.αWG

/-- `a_dens_W/X` alone (`a ≤ αX`, `a ≤ γW`) does **not** imply
upper comparability: the invariant field of `Inv458` is missing. -/
theorem not_comp_of_a471 :
    ∃ s : CompState471, s.a ≤ s.αX ∧ s.a ≤ s.γW ∧ ¬ s.γW ≤ 2 * s.αX :=
  ⟨⟨1 / 100, 1 / 100, 1, 1, 1, 1⟩, by norm_num, by norm_num, by norm_num⟩

/-- **Fixed-set Row preservation (concrete).**  If `|W| ≤ 2|X'|`
(set-level, `B`-independent), then `B`-relative densities are
comparable at *every* `B` — in particular along Row steps that
keep `W, X'` fixed and shrink `B`.  The minimal field is thus
`|W_j| ≤ 2|X'_j|`. -/
theorem comp_card471 {W X' B : Finset G}
    (hB : (0 : ℝ) < (B.card : ℝ)) (h : (W.card : ℝ) ≤ 2 * (X'.card : ℝ)) :
    (W.card : ℝ) / (B.card : ℝ) ≤ 2 * ((X'.card : ℝ) / (B.card : ℝ)) := by
  rw [div_le_iff₀ hB]
  have heq : 2 * ((X'.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) =
      2 * (X'.card : ℝ) := by field_simp [hB.ne']
  rw [heq]
  exact h

/-- **Abstract Row preservation**: same-factor scaling of the two
`B`-relative densities (fixed sets, shrinking `B`) plus monotone
ratio product preserves `CompInv471`. -/
theorem row_preserve471 {s t : CompState471} {φ : ℝ}
    (hφ : 0 ≤ φ) (hαX : t.αX = s.αX * φ) (hγW : t.γW = s.γW * φ)
    (hprod : s.δB * s.αWG ≤ t.δB * t.αWG)
    (haα : t.a ≤ t.αX) (haγ : t.a ≤ t.γW)
    (hs : CompInv471 s) : CompInv471 t := by
  obtain ⟨_, _, hcomp, hratio⟩ := hs
  refine ⟨haα, haγ, ?_, le_trans hratio hprod⟩
  rw [hαX, hγW]
  have := mul_le_mul_of_nonneg_right hcomp hφ
  linarith [this]

/-- Abstract C2 step (centre/density gain on `W` only, cf.
`Inv458` `C2Gain458`: `a, V` unchanged, `∏γ` gains). -/
def C2Gain471 (s t : CompState471) (δ : ℝ) : Prop :=
  s.γW * (1 + δ) ≤ t.γW ∧ t.αX = s.αX ∧ t.a = s.a

/-- **C2 gains alone do not preserve comparability**: `γW` can
gain past `2αX` while `αX, a` staunch.  A genuine C2 step must
therefore also supply a post-step bound `t.γW ≤ 2·t.αX`
(equivalently the centred density at the new centre is capped by
twice the `X'`-density there) — absent from `Inv458`/`StepSpec458`. -/
theorem c2_not_preserve471 :
    ∃ s t : CompState471, ∃ δ : ℝ,
      CompInv471 s ∧ C2Gain471 s t δ ∧ 0 < δ ∧ ¬ CompInv471 t := by
  refine ⟨⟨1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 3, 1, 1, 1⟩, 2, ?_, ?_, by norm_num, ?_⟩
  · unfold CompInv471
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [four_c460471]
  · unfold C2Gain471
    refine ⟨by norm_num, rfl, rfl⟩
  · unfold CompInv471
    norm_num

/-! ## §7. Ledger scale: `exp(8000H)·k¹⁴H³` eventually beats any
`C·k¹³H⁹` -/

theorem exp8000H442_eq471 {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (8000 * H442 k) = Real.exp 8000 * (2 * (k : ℝ)) ^ 8000 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  unfold H442
  have heq : (8000 : ℝ) * (Real.log (2 * (k : ℝ)) + 1) =
      8000 + (8000 : ℕ) * Real.log (2 * (k : ℝ)) := by push_cast; ring
  rw [heq, Real.exp_add, Real.exp_nat_mul, Real.exp_log h2k]

/-- **Ledger fatality (scale form).**  For every `C ≥ 0` there is
`k0` such that for all `k ≥ k0`, `2 ≤ k`:
`C·k¹³·H⁹ < exp(8000H)·k¹⁴·H³` (`H = H442 k = log(2k)+1`).
The RHS is the literal-floor cumulative cost scale of the
dichotomy/Sub463 gain (`steps ≲ exp(4000H)k⁷H`, per-step
`log τ⁻¹ ≲ 4000H`; cf. Sub470 `row_count464_exp`, Sub461
`deficit460`); the LHS is the `Terminal460` volume budget scale
`C·k¹³H⁹`.  Hence that gain cannot justify the terminal floor. -/
theorem budget_lt471 (C : ℝ) (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0, 2 ≤ k →
      C * (k : ℝ) ^ 13 * (H442 k) ^ 9 <
        Real.exp (8000 * H442 k) * (k : ℝ) ^ 14 * (H442 k) ^ 3 := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨max 2 n, fun k hk hk2 => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkn : n ≤ k := le_trans (le_max_right 2 n) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hClek : C ≤ (k : ℝ) := by
    have h1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    linarith [hn]
  have hHpos : (0 : ℝ) < H442 k := H442_pos k
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHle : H442 k ≤ 2 * (k : ℝ) := by
    unfold H442
    have hlog := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 2 * (k : ℝ) by positivity)
    linarith [hlog]
  have hexp_eq := exp8000H442_eq471 hk1
  have hexp1 : (1 : ℝ) ≤ Real.exp 8000 := by
    have h := Real.add_one_le_exp (8000 : ℝ)
    linarith [h]
  have hpow1 : (1 : ℝ) ≤ (k : ℝ) ^ 14 := one_le_pow₀ hk1R
  have hpowH : (1 : ℝ) ≤ (H442 k) ^ 3 := one_le_pow₀ hH1
  have hRHSge : (2 * (k : ℝ)) ^ 8000 ≤
      Real.exp (8000 * H442 k) * (k : ℝ) ^ 14 * (H442 k) ^ 3 := by
    rw [hexp_eq]
    have hnn0 : (0 : ℝ) ≤ Real.exp 8000 * (2 * (k : ℝ)) ^ 8000 :=
      mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (by linarith [hkpos]) 8000)
    calc (2 * (k : ℝ)) ^ 8000
        ≤ Real.exp 8000 * (2 * (k : ℝ)) ^ 8000 :=
          le_mul_of_one_le_left
            (pow_nonneg (by linarith [hkpos]) 8000) hexp1
      _ ≤ (Real.exp 8000 * (2 * (k : ℝ)) ^ 8000) * (k : ℝ) ^ 14 :=
          le_mul_of_one_le_right hnn0 hpow1
      _ ≤ (Real.exp 8000 * (2 * (k : ℝ)) ^ 8000) * (k : ℝ) ^ 14 *
            (H442 k) ^ 3 :=
          le_mul_of_one_le_right
            (mul_nonneg hnn0 (pow_nonneg hkpos.le 14)) hpowH
  have hLHSle : C * (k : ℝ) ^ 13 * (H442 k) ^ 9 ≤
      C * (512 * (k : ℝ) ^ 22) := by
    have hH9 : (H442 k) ^ 9 ≤ (2 * (k : ℝ)) ^ 9 :=
      pow_le_pow_left₀ hHpos.le hHle 9
    have hnn : (0 : ℝ) ≤ C * (k : ℝ) ^ 13 :=
      mul_nonneg hC (pow_nonneg hkpos.le 13)
    calc C * (k : ℝ) ^ 13 * (H442 k) ^ 9
        ≤ C * (k : ℝ) ^ 13 * (2 * (k : ℝ)) ^ 9 :=
          mul_le_mul_of_nonneg_left hH9 hnn
      _ = C * (512 * (k : ℝ) ^ 22) := by ring
  have hmidlt : C * (512 * (k : ℝ) ^ 22) < (2 * (k : ℝ)) ^ 8000 := by
    have heq8000 : (2 * (k : ℝ)) ^ 8000 = 2 ^ 8000 * (k : ℝ) ^ 8000 := by
      rw [mul_pow]
    have hpow22 : (k : ℝ) ^ 22 ≤ (k : ℝ) ^ 8000 :=
      pow_le_pow_right₀ hk1R (by norm_num)
    have hCle_pow : C ≤ (k : ℝ) ^ 7978 := by
      calc C ≤ (k : ℝ) := hClek
        _ ≤ (k : ℝ) ^ 7978 := by
          have h := pow_le_pow_right₀ hk1R (show 1 ≤ 7978 by norm_num)
          simpa using h
    have h512lt : (512 : ℝ) < 2 ^ 8000 := by
      calc (512 : ℝ) = 2 ^ 9 := by norm_num
        _ < 2 ^ 8000 := by
            apply pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < (k : ℝ) ^ 8000 := pow_pos hkpos 8000
    calc C * (512 * (k : ℝ) ^ 22)
        ≤ (k : ℝ) ^ 7978 * (512 * (k : ℝ) ^ 22) := by
          apply mul_le_mul_of_nonneg_right hCle_pow
          positivity
      _ = 512 * (k : ℝ) ^ 8000 := by
          have hpowadd : (k : ℝ) ^ 7978 * (k : ℝ) ^ 22 = (k : ℝ) ^ 8000 := by
            rw [← pow_add]
          calc (k : ℝ) ^ 7978 * (512 * (k : ℝ) ^ 22)
              = 512 * ((k : ℝ) ^ 7978 * (k : ℝ) ^ 22) :=
                (mul_left_comm _ _ _).symm
            _ = 512 * (k : ℝ) ^ 8000 := by rw [hpowadd]
      _ < 2 ^ 8000 * (k : ℝ) ^ 8000 :=
          mul_lt_mul_of_pos_right h512lt hpos
      _ = (2 * (k : ℝ)) ^ 8000 := by rw [heq8000]
  exact lt_of_le_of_lt hLHSle (lt_of_lt_of_le hmidlt hRHSge)

end

#print axioms tauE460Q471_iff
#print axioms not_tauE471
#print axioms not_inSpanCoset471
#print axioms tauE460_of_ratio471
#print axioms ratio471_false_of_smallV
#print axioms dichotomy471
#print axioms exists_fibre_density_ge471
#print axioms mass_singleton471
#print axioms comp_card471
#print axioms row_preserve471
#print axioms c2_not_preserve471
#print axioms budget_lt471
#print axioms bohr_saturated471
#print axioms sum_sq_ge_card471
#print axioms tauE_rhs471_eq
#print axioms not_comp_of_a471
#print axioms exp8000H442_eq471

end Erdos787Analytic.Sub475TauE
