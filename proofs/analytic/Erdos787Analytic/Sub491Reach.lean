import Erdos787Analytic.Sub485Prodcond
import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub461Iter
import Erdos787Analytic.Sub462Final
import Erdos787Analytic.Sub466Dichotomy
import Erdos787Analytic.Sub473Coset

/-!
# Sub483 — Paley datum reachability in the Sub462/Sub461 iterator (Row step)

Scratch only: `C:\Temp\opencode\sub483_reach.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub491Reach`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub483_reach.lean` (retry once). No `sorry`.

## Question

Can the Paley datum of Sub485 (`G = ZMod 11 × ZMod 23`,
`Γ = {χ₁₁}` pullback, `ρ = 1/2`, `B = {0} × ZMod 23`,
`W = X' = T = {0} × Q`, `Q` Paley `(23,11,5)`) arise in the
Sub462/Sub461 iterator at a Row step (`State458`/`Inv458` of Sub460,
`row_successor455` of Sub457, `row_gain452` of Sub454)?

## Verdict (proved below; details + citations in the `.md`)

* The tree `inSum452`/`inSum448` is **uncentred**
  (`term448 W X' T χ = conj(rel_T χ · rel_{X'} χ) · rel_W χ`,
  Sub449:104-117; `inSum452 = inSum448`, Sub456:136-140). At Paley
  every span term is `1`, so `inSum = 10` (`inSum482_general` below,
  general for any nonempty `W,X',T ⊆ B₄₈₂`), while the centred
  fluctuation is `0` (`centredEnergy482_eq_zero`).
* Hence **P-A `OutSpanDev452` is false** (`not_outSpanDev452_482`):
  at `εdev = 104/121`, `α = δB = 11/23` the required `η` would
  satisfy both `η ≤ (52/121)·(11/23)` and `10 ≤ η·(253/11)`, i.e.
  `10 ≤ 572/121`, impossible. Likewise **P-A′ `OutSpanDev458` is
  false** (`not_outSpanDev458_482`, level `s = 2` of part (d):
  the `rel_B`-part sum is `10 ≰ (1/4)·(253/11)`).
* The **diagonal** double (the tree's `2z`, Sub447 `W442`) fixes
  the Paley datum: `2Q = Q` (`QR23_double482`, `W482_double482` by
  `decide`), so `W = X' = T = {0}×Q` *is* in initial form
  `W_j = W442 S B_j`, `X'_j = S ∩ B_j` at `Γ = {χ₁₁}`, any
  `ρ ∈ (0, 101/200]` (`Bohr(Γ,ρ) = B₄₈₂` there, Sub485
  `bohr482_eq`), `S = {0}×Q`. The sumset variant
  `W₊ = {0}×(Q+Q) = {0}×(ZMod 23 ∖ {0})` is different:
  `discNorm = 23/22`, rows `23/22 > 1` (not a trim carrier),
  `‖rel_{W₊} χ‖² = 1/484` for active `χ`.
* At the sumset variant **bare gain / `TauE460` / `RowGain460` are
  false** (`not_active_gain_Wsum482`, `not_tauE460_482`,
  `not_rowGain460_482`): the claimed
  `min((εdev/2)²αδB,1/16) = 441/8464` (resp. the `TauE460` term
  `441/90112`) exceeds `max_active ‖rel_{W₊}χ‖² = 1/484`, although
  every per-datum hypothesis of `row_gain452`/`TauE460`/
  `RowGain460` holds there.
* At the original Paley datum the **coset branch is false at the
  intended `γd = |W|/|B|`** (`not_cosetGain464_482`,
  `not_inSumLargeImpliesCoset482`), so `dichotomy464`'s extraction
  hypothesis fails at Paley: `inSum = 10 > epss/2 = 52/11` blocks
  the out-of-span branch and no coset gain exists.
* At `q = 23` the bare `row_gain452` conclusion at maximal
  `α = δB = 11/23` is *not* contradicted
  (`paley_rowLHS_le482`: `2704/64009 ≤ 6/121`); the Paley family
  `q → ∞` (python table in the report) kills it for `q ≥ 47`
  (`TauE460` form for `q ≥ 127`). Paley `q = 23` is therefore a
  datum-level obstruction to the *hypothesis packages*
  (`OutSpanDev452/458`, coset extraction), in initial/trim form,
  but (report §7) **not reachable by the proved steps from the
  proved initial state** (`Γplus = ∅`, `σ ≡ 1`): every per-pair
  step requires `0 < |Γ|` (`hdpos`), `floor265 ∅ ρ τ X = 0`
  (`floor265_empty483`) forces `ρ' = 0` at `Γ = ∅`, and there is
  no coset `ρ ↦ ρ/2` mode in `StepSpec458`. It reaches
  `Γ = {χ₁₁}`, `ρ = 1/2` only through the unproved
  `Init452`/`StepSpec458` hypotheses (both globally false /
  unproved packages), never as a `Config` counterexample
  (`N = 253` is far below `oneThirteenthThreshold`).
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
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub485Prodcond
open Erdos787Analytic.Sub473Coset

namespace Erdos787Analytic.Sub491Reach

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-! ## §0. Subset/card facts at the Paley datum -/

theorem W482_subset_B482 : W482 ⊆ B482 := by
  intro x hx
  obtain ⟨p, q⟩ := x
  simp only [W482, Finset.mem_product, Finset.mem_singleton] at hx
  simp [B482, hx.1]

theorem X482_subset_B482 : X482 ⊆ B482 := by
  intro x hx
  obtain ⟨p, q⟩ := x
  simp only [X482, Finset.mem_product, Finset.mem_singleton] at hx
  simp [B482, hx.1]

theorem T482_subset_B482 : T482 ⊆ B482 := W482_subset_B482

theorem B482_nonempty483 : B482.Nonempty := ⟨(0, 0), by simp [B482]⟩

theorem card_G482_real : ((Fintype.card G482 : ℝ)) = 253 := by
  simp [G482, Fintype.card_prod, ZMod.card]

/-- Membership in `B482` is `fst = 0` (used for the coset piece). -/
theorem mem_B482_iff {z : G482} : z ∈ B482 ↔ z.1 = 0 := by
  obtain ⟨p, q⟩ := z
  constructor
  · intro h
    simp only [B482, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true] at h
    exact h
  · intro h
    simp only [B482, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true]
    exact h

theorem mem_coordKer482_iff {z : G482} : z ∈ coordKer gamma482 ↔ z.1 = 0 := by
  rw [coordKer482_eq]
  exact mem_B482_iff

/-! ## §1. Span relative coefficients are `1` on subsets of `B482`;
the uncentred `inSum` is `10` for every such datum -/

/-- For `χ ∈ span Γ` (pullback from the first factor) and any
nonempty `V ⊆ B482 = {0} × ZMod 23`, `relCoeff264 V χ = 1`:
`χ` is trivial on the fibre `B482`.  This is the uncentred
mechanism: `rel_W χ = rel_B χ = 1` on all of `span Γ ∖ {0}`. -/
theorem rel_eq_one_of_subset_B482 {V : Finset G482} (hVne : V.Nonempty)
    (hVsub : V ⊆ B482) {χ : AddChar G482 ℂ} (hχ : χ ∈ spanChars268 gamma482) :
    relCoeff264 V χ = 1 := by
  rw [span482_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 hVne]
  have hterm : ∀ v ∈ V, (starRingEnd ℂ) (fstChar482 χ1 v) = 1 := by
    intro v hv
    obtain ⟨p, q⟩ := v
    have hvB := hVsub hv
    simp only [B482, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hvB
    simp [fstChar482_apply, hvB]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((V.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hVne).ne'
  exact inv_mul_cancel₀ hcard

/-- **`inSum448 = 10` for every nonempty `W, X', T ⊆ B482`**:
every span term is `1` and `|span Γ ∖ {0}| = 10`.  Includes the
Sub485 datum `W = X' = T = {0} × Q` and the sumset variant below. -/
theorem inSum482_general {W X' T : Finset G482} (hW : W.Nonempty)
    (hX' : X'.Nonempty) (hT : T.Nonempty) (hWsub : W ⊆ B482)
    (hXsub : X' ⊆ B482) (hTsub : T ⊆ B482) :
    inSum448 gamma482 W X' T = 10 := by
  have hterm : ∀ χ ∈ spanChars268 gamma482, term448 W X' T χ = 1 := by
    intro χ hχ
    unfold term448
    rw [rel_eq_one_of_subset_B482 hT hTsub hχ,
      rel_eq_one_of_subset_B482 hX' hXsub hχ,
      rel_eq_one_of_subset_B482 hW hWsub hχ]
    simp
  have h0mem : (0 : AddChar G482 ℂ) ∈ spanChars268 gamma482 := by
    rw [mem_spanChars268]
    intro y _
    simp
  have hcard : ((spanChars268 gamma482).erase 0).card = 10 := by
    rw [Finset.card_erase_of_mem h0mem, card_span482]
  unfold inSum448
  rw [Finset.sum_congr rfl (fun χ hχ => hterm χ (Finset.mem_of_mem_erase hχ))]
  rw [Finset.sum_const, hcard]
  simp

/-- The `rel_B`-part sum of SamplerDefectCD458 (d) is also `10`. -/
theorem sumB482_general {X' T : Finset G482} (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hXsub : X' ⊆ B482) (hTsub : T ⊆ B482) :
    (∑ χ ∈ (spanChars268 gamma482).erase 0,
      (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
        relCoeff264 B482 χ) = 10 := by
  have hterm : ∀ χ ∈ spanChars268 gamma482,
      (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
        relCoeff264 B482 χ = 1 := by
    intro χ hχ
    rw [rel_eq_one_of_subset_B482 hT hTsub hχ,
      rel_eq_one_of_subset_B482 hX' hXsub hχ,
      rel_eq_one_of_subset_B482 B482_nonempty483 (Finset.Subset.refl _) hχ]
    simp
  have h0mem : (0 : AddChar G482 ℂ) ∈ spanChars268 gamma482 := by
    rw [mem_spanChars268]
    intro y _
    simp
  have hcard : ((spanChars268 gamma482).erase 0).card = 10 := by
    rw [Finset.card_erase_of_mem h0mem, card_span482]
  rw [Finset.sum_congr rfl (fun χ hχ => hterm χ (Finset.mem_of_mem_erase hχ))]
  rw [Finset.sum_const, hcard]
  simp

/-- Centred in-span energy at Paley is `0` (`rel_W = rel_B = 1` on
`span Γ`): the large uncentred `inSum` carries no coset fluctuation. -/
theorem centredEnergy482_eq_zero :
    centredEnergy471 gamma482 W482 B482 = 0 := by
  unfold centredEnergy471
  apply Finset.sum_eq_zero
  intro χ hχ
  have hspan : χ ∈ spanChars268 gamma482 := (Finset.mem_erase.mp hχ).2
  rw [rel_eq_one_of_subset_B482 W482_nonempty W482_subset_B482 hspan,
    rel_eq_one_of_subset_B482 B482_nonempty483 (Finset.Subset.refl _) hspan]
  simp

/-! ## §2. Diagonal doubles fix `Q`; the sumset variant `Q + Q` -/

/-- **Diagonal doubling fixes the Paley set:** `2` is a quadratic
residue mod `23`, so `{q + q | q ∈ Q} = Q`.  Hence at
`S = {0} × Q`, `Γ = {χ₁₁}`, the initial endpoint
`W442 S B = {0} × Q` equals `X' = S ∩ B`. -/
theorem QR23_double482 :
    QR23_482.image (fun q : ZMod 23 => q + q) = QR23_482 := by decide

theorem W482_double482 :
    W482.image (fun z : G482 => z + z) = W482 := by decide

/-- The `Inv458.Wdouble` field at `S = W482`: every `w ∈ W482` is a
diagonal double `z + z` of an element of `S`. -/
theorem W482_Wdouble482 : ∀ w ∈ W482, ∃ z ∈ W482, w = z + z := by decide

/-- **Sumset variant:** `Q + Q = ZMod 23 ∖ {0}` (Paley sumset). -/
theorem QR23_sumset482 :
    (QR23_482 ×ˢ QR23_482).image (fun p : ZMod 23 × ZMod 23 => p.1 + p.2) =
      Finset.univ.erase 0 := by decide

/-- The sumset-variant second-factor set. -/
def Qsum23 : Finset (ZMod 23) := Finset.univ.erase 0

/-- Sumset-variant endpoint `W₊ = {0} × (ZMod 23 ∖ {0})`. -/
def Wsum482 : Finset G482 := {0} ×ˢ Qsum23

theorem Qsum23_nonempty : Qsum23.Nonempty := ⟨1, by decide⟩

theorem card_Qsum23 : Qsum23.card = 22 := by decide

theorem card_Wsum482 : Wsum482.card = 22 := by
  simp [Wsum482, card_Qsum23]

theorem Wsum482_nonempty : Wsum482.Nonempty := ⟨(0, 1), by decide⟩

theorem Wsum482_subset_B482 : Wsum482 ⊆ B482 := by
  intro x hx
  obtain ⟨p, q⟩ := x
  simp only [Wsum482, Finset.mem_product, Finset.mem_singleton] at hx
  simp [B482, hx.1]

/-! ## §3. Discrepancies: original Paley vs sumset variant -/

/-- Unscaled discrepancy at the Sub485 datum: from
`scaledDisc482 = 1265/121` and `scaledDisc455 = (253/23)·discNorm`. -/
theorem discNorm482_eq :
    discNorm442 B482 W482 X482 T482 = 115 / 121 := by
  have h := scaledDisc482
  unfold scaledDisc455 at h
  rw [card_B482, card_G482_real] at h
  push_cast at h
  linarith [h]

theorem pairCountWsum482 :
    ((T482 ×ˢ X482).filter (fun p => p.1 + p.2 ∈ Wsum482)).card = 121 := by
  decide

/-- Sumset-variant discrepancy: every pair `(x,y) ∈ Q × Q` has
`x + y ≠ 0 ∈ Q + Q`, so `discNorm = (22/23)⁻¹ = 23/22`. -/
theorem discNormWsum482_eq :
    discNorm442 B482 Wsum482 X482 T482 = 23 / 22 := by
  have hsum : (∑ x ∈ T482, ∑ y ∈ X482,
        if x + y ∈ Wsum482 then
          ((Wsum482.card : ℝ) / (B482.card : ℝ))⁻¹ else 0) =
      121 * (((22 : ℝ) / 23)⁻¹) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const,
      pairCountWsum482, card_Wsum482, card_B482]
    simp [nsmul_eq_mul]
  unfold discNorm442
  rw [hsum, card_T482, card_X482]
  norm_num

/-- Sumset-variant pointwise rows are `23/22 > 1`: **not** a trim
bad carrier (trim rows are `< 1 - 1/d`). -/
theorem rowWsum482_eq {x : G482} (hx : x ∈ T482) :
    (∑ y ∈ X482, if x + y ∈ Wsum482 then
      (((Wsum482.card : ℝ) / (B482.card : ℝ))⁻¹) else 0) /
      ((X482.card : ℝ)) = 23 / 22 := by
  have hfiltercard : ((X482.filter (fun y => x + y ∈ Wsum482)).card = 11) := by
    have hall : ∀ z ∈ T482,
        ((X482.filter (fun y => z + y ∈ Wsum482)).card = 11) := by decide
    exact hall x hx
  have hsum : (∑ y ∈ X482, if x + y ∈ Wsum482 then
        (((Wsum482.card : ℝ) / (B482.card : ℝ))⁻¹) else 0) =
      11 * (((22 : ℝ) / 23)⁻¹) := by
    rw [← Finset.sum_filter, Finset.sum_const, hfiltercard,
      card_Wsum482, card_B482]
    simp [nsmul_eq_mul]
  rw [hsum, card_X482]
  norm_num

/-! ## §4. Active coefficients at the sumset variant: `1/484` -/

/-- For `η ≠ 0` on `ZMod 23`, `rel` at `ZMod 23 ∖ {0}` is `-1/22`:
`∑_{r≠0} conj(η r) = -1`. -/
theorem relQsum23_norm_sq {η : AddChar (ZMod 23) ℂ} (hη : η ≠ 0) :
    ‖relCoeff264 Qsum23 η‖ ^ 2 = 1 / 484 := by
  classical
  have hrel : relCoeff264 Qsum23 η =
      ((Qsum23.card : ℂ))⁻¹ * ∑ r ∈ Qsum23, (starRingEnd ℂ) (η r) :=
    relCoeff264_apply442 Qsum23_nonempty η
  have hsumη : (∑ d : ZMod 23, η d) = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.mpr hη
  have hall : (∑ r : ZMod 23, (starRingEnd ℂ) (η r)) = 0 := by
    have h := congrArg (starRingEnd ℂ) hsumη
    simpa [map_sum] using h
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun r => (starRingEnd ℂ) (η r)) (Finset.mem_univ 0)
  rw [hall] at hsplit
  simp only [AddChar.map_zero_eq_one, map_one] at hsplit
  have herase : (∑ r ∈ Qsum23, (starRingEnd ℂ) (η r)) = -1 := by
    rw [Qsum23]
    linear_combination hsplit
  rw [hrel, herase, card_Qsum23, norm_mul]
  norm_num

theorem rel_Wsum482_eq_relQsum {χ : AddChar G482 ℂ} :
    relCoeff264 Wsum482 χ =
      relCoeff264 Qsum23
        (χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 11) (ZMod 23))) := by
  rw [relCoeff264_apply442 Wsum482_nonempty,
    relCoeff264_apply442 Qsum23_nonempty, card_Wsum482, card_Qsum23]
  congr 1

/-- Every active `χ` (nontrivial on `coordKer Γ = B482`) has
`‖rel_{W₊} χ‖² = 1/484` at the sumset variant. -/
theorem norm_rel_Wsum482_sq_of_active {χ : AddChar G482 ℂ}
    (hact : ∃ y ∈ coordKer gamma482, χ y ≠ 1) :
    ‖relCoeff264 Wsum482 χ‖ ^ 2 = 1 / 484 := by
  obtain ⟨⟨p, q⟩, hy, hχne⟩ := hact
  rw [mem_coordKer482] at hy
  subst hy
  set η : AddChar (ZMod 23) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 11) (ZMod 23)) with hηdef
  have hηapply : ∀ r : ZMod 23, η r = χ (0, r) := fun r => rfl
  have hη : η ≠ 0 := by
    intro hη0
    apply hχne
    rw [← hηapply q, hη0]
    simp
  rw [rel_Wsum482_eq_relQsum]
  exact relQsum23_norm_sq hη

/-! ## §5. P-A is false at Paley: `¬OutSpanDev452`, `¬OutSpanDev458` -/

/-- **Sub454 P-A `OutSpanDev452` is false** (over `G482`), refuted
at the Sub485 datum with maximal `εdev = 104/121`,
`α = δB = 11/23`: `‖inSum‖ = 10` forces `η ≥ 110/253`, but
`η ≤ (εdev/2)·√(αδB) = (52/121)·(11/23)`. -/
theorem not_outSpanDev452_482 :
    ¬ Erdos787Analytic.Sub454Final.OutSpanDev452 (G := G482) := by
  intro hOut
  have hdensX : (11 / 23 : ℝ) ≤ (X482.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) := by
    rw [bohr482_half, card_B482, card_X482]
    norm_num
  have hdensT : (11 / 23 : ℝ) ≤ (T482.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) := by
    rw [bohr482_half, card_B482, card_T482]
    norm_num
  have hdev : (104 / 121 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma482) (1 / 2))
        W482 X482 T482 -
        ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) /
          (Fintype.card G482 : ℝ)| := by
    rw [bohr482_half, discNorm482_eq, card_B482, card_G482_real,
      abs_of_pos (by norm_num)]
    norm_num
  obtain ⟨η, -, hηle, hηbound⟩ := hOut gamma482 (ρ := 1 / 2)
    (ε := 104 / 121) (α := 11 / 23) (δB := 11 / 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    W482_nonempty X482_nonempty T482_nonempty hdensX hdensT hdev
  rw [Erdos787Analytic.Sub456OutSpan.inSum452_eq_inSum448455,
    inSum482_eq] at hηbound
  rw [card_G482_real, card_T482, card_X482] at hηbound
  push_cast at hηbound
  rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 11)] at hηbound
  have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
  rw [h10] at hηbound
  rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 11 / 23)] at hηle
  have hle2 : (10 : ℝ) ≤ ((104 / 121) / 2) * (11 / 23) * (253 / 11) :=
    le_trans hηbound (mul_le_mul_of_nonneg_right hηle (by norm_num))
  norm_num at hle2

/-- **Sub460 P-A′ `OutSpanDev458` is false** (over `G482`): part (d)
at level `s = 2` reads `10 ≤ (1/4)·(253/11)`.  Part (c) holds at
Paley (`rel_W = rel_B = 1` on `span Γ`), part (d) is the failure. -/
theorem not_outSpanDev458_482 :
    ¬ Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := G482) := by
  intro hCD
  have hspec := hCD gamma482 (ρ := 1 / 2) W482 X482 T482 2
  obtain ⟨-, hd⟩ := hspec
  rw [bohr482_half] at hd
  rw [sumB482_general X482_nonempty T482_nonempty X482_subset_B482
    T482_subset_B482] at hd
  rw [card_G482_real, card_T482, card_X482] at hd
  push_cast at hd
  rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 11)] at hd
  have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
  rw [h10] at hd
  norm_num at hd

/-! ## §6. Bare gain and τE forms are false at the sumset variant -/

/-- The `row_gain452` gain claim at the sumset variant with
`εdev = 21/22`, `α = δB = 11/23`: `min((εdev/2)²αδB, 1/16) =
441/8464 > 1/22²`. -/
theorem sumset_rowgain_LHS_gt482 :
    (1 / 484 : ℝ) < min (((21 / 22 : ℝ) / 2) ^ 2 * (11 / 23) * (11 / 23))
      (1 / 16) := by
  rw [min_eq_left (by norm_num)]
  norm_num

/-- **Bare αδB gain lemma false at `W₊`**: no active `χ, τE`
satisfy the `row_gain452` τE conclusion at `εdev = 21/22`,
`α = δB = 11/23`, although every per-datum hypothesis of
`row_gain452` (regular, subsets, densities, `hsout`, `hDev`)
holds at `(Γ₄₈₂, 1/2, W₊, X482, T482)` (report §4). -/
theorem not_active_gain_Wsum482 :
    ¬ ∃ χ : AddChar G482 ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer gamma482, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 Wsum482 χ‖ ∧
      min (((21 / 22 : ℝ) / 2) ^ 2 * (11 / 23) * (11 / 23)) (1 / 16) ≤
        τE ^ 2 := by
  rintro ⟨χ, τE, hact, hτpos, -, hτle, hτbound⟩
  have hrel2 : ‖relCoeff264 Wsum482 χ‖ ^ 2 = 1 / 484 :=
    norm_rel_Wsum482_sq_of_active hact
  have hle2 : τE ^ 2 ≤ 1 / 484 := by
    rw [← hrel2]
    exact pow_le_pow_left₀ hτpos.le hτle 2
  have hcontra := le_trans hτbound hle2
  have hgt := sumset_rowgain_LHS_gt482
  linarith [hcontra, hgt]

/-- **Sub462 `TauE460` is false** (over `G482`), refuted at the
sumset variant: the `c460·εdev²·α_{X'}·(|G|/|B|)/γ_W` term is
`441/90112 > 1/484 ≥ τE²`. -/
theorem not_tauE460_482 :
    ¬ Erdos787Analytic.Sub462Final.TauE460 (G := G482) := by
  intro hTau
  have hWsub : Wsum482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact Wsum482_subset_B482
  have hXsub : X482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact X482_subset_B482
  have hTsub : T482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact T482_subset_B482
  have hdev : (21 / 22 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma482) (1 / 2))
        Wsum482 X482 T482 -
        ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) /
          (Fintype.card G482 : ℝ)| := by
    rw [bohr482_half, discNormWsum482_eq, card_B482, card_G482_real,
      abs_of_pos (by norm_num)]
    norm_num
  obtain ⟨χ, τE, hact, hτpos, -, hτle, hτbound⟩ := hTau gamma482
    (ρ := 1 / 2) (εdev := 21 / 22) (by norm_num) (by norm_num) regular482
    (by rw [card_image_gamma482]; norm_num)
    Wsum482_nonempty X482_nonempty T482_nonempty hWsub hXsub hTsub
    (by norm_num) outspan482_nonempty hdev
  have hrel2 : ‖relCoeff264 Wsum482 χ‖ ^ 2 = 1 / 484 :=
    norm_rel_Wsum482_sq_of_active hact
  have hle2 : τE ^ 2 ≤ 1 / 484 := by
    rw [← hrel2]
    exact pow_le_pow_left₀ hτpos.le hτle 2
  rw [bohr482_half, card_B482, card_Wsum482, card_X482, card_G482_real] at hτbound
  unfold Erdos787Analytic.Sub462Final.c460 at hτbound
  rw [min_eq_right (by norm_num)] at hτbound
  have hcontra := le_trans hτbound hle2
  push_cast at hcontra
  norm_num at hcontra

/-- **Sub461 `RowGain460` is false** (over `G482`), refuted at the
same sumset datum (`γd = 22/23`): the layer-cake term is
`(1/1024)·(21/22)²·(11/23)²·11/(22/23) > 1/484`. -/
theorem not_rowGain460_482 :
    ¬ Erdos787Analytic.Sub461Iter.RowGain460 (G := G482) := by
  intro hRG
  have hWsub : Wsum482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact Wsum482_subset_B482
  have hXsub : X482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact X482_subset_B482
  have hTsub : T482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    exact T482_subset_B482
  have hdensW : (11 / 23 : ℝ) ≤ (Wsum482.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) := by
    rw [bohr482_half, card_B482, card_Wsum482]
    norm_num
  have hdensX : (11 / 23 : ℝ) ≤ (X482.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) := by
    rw [bohr482_half, card_B482, card_X482]
    norm_num
  have hdensT : (11 / 23 : ℝ) ≤ (T482.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) := by
    rw [bohr482_half, card_B482, card_T482]
    norm_num
  have hdev : (21 / 22 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma482) (1 / 2))
        Wsum482 X482 T482 -
        ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ) /
          (Fintype.card G482 : ℝ)| := by
    rw [bohr482_half, discNormWsum482_eq, card_B482, card_G482_real,
      abs_of_pos (by norm_num)]
    norm_num
  obtain ⟨χ, τE, -, -, hact, hτpos, -, hτle, hτbound, -⟩ := hRG gamma482
    (ρ := 1 / 2) (εdev := 21 / 22) (α := 11 / 23) (δB := 11 / 23)
    (γd := 22 / 23) (by norm_num) (by norm_num) regular482
    (by rw [card_image_gamma482]; norm_num)
    Wsum482_nonempty X482_nonempty T482_nonempty hWsub hXsub hTsub
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hdensW hdensX hdensT outspan482_nonempty hdev
  have hrel2 : ‖relCoeff264 Wsum482 χ‖ ^ 2 = 1 / 484 :=
    norm_rel_Wsum482_sq_of_active hact
  have hle2 : τE ^ 2 ≤ 1 / 484 := by
    rw [← hrel2]
    exact pow_le_pow_left₀ hτpos.le hτle 2
  rw [bohr482_half, card_B482] at hτbound
  unfold Erdos787Analytic.Sub461Iter.c460 at hτbound
  rw [min_eq_right (by norm_num)] at hτbound
  have hcontra := le_trans hτbound hle2
  push_cast at hcontra
  norm_num at hcontra

/-! ## §7. No coset gain at Paley (intended `γd = |W|/|B|`) -/

/-- Every coset-Bohr piece density at Paley is `≤ 11/23 = γ_W`:
nonempty pieces are exactly `B482` (through a centre in `B482`),
where `W482` has density `11/23`; empty pieces give `0`. -/
theorem dens_cosetBohr482_le (c : G482) :
    dens127 W482 (Erdos787Analytic.Sub466Dichotomy.cosetBohr464
      gamma482 (1 / 2) c) c ≤ 11 / 23 := by
  have hfstsub : ∀ u v : G482, (u - v).1 = u.1 - v.1 := fun u v => rfl
  have hfstadd : ∀ u v : G482, (u + v).1 = u.1 + v.1 := fun u v => rfl
  have hPeq : Erdos787Analytic.Sub466Dichotomy.cosetBohr464
        gamma482 (1 / 2) c =
      (Finset.univ.filter (fun x => x - c ∈ coordKer gamma482)) ∩ B482 := by
    unfold Erdos787Analytic.Sub466Dichotomy.cosetBohr464
    rw [bohr482_eq (by norm_num) (by norm_num)]
  unfold dens127 d127
  by_cases hPcard : (Erdos787Analytic.Sub466Dichotomy.cosetBohr464
      gamma482 (1 / 2) c).card = 0
  · rw [hPcard]
    simp
    norm_num
  · have hPne : (Erdos787Analytic.Sub466Dichotomy.cosetBohr464
        gamma482 (1 / 2) c).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hPcard)
    obtain ⟨x, hxP⟩ := hPne
    rw [hPeq] at hxP
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxP
    have hx1 : x.1 = 0 := mem_B482_iff.mp hxP.2
    have hsub1 : x.1 - c.1 = 0 := by
      have h := mem_coordKer482_iff.mp hxP.1
      rwa [hfstsub x c] at h
    have hc1 : c.1 = 0 := by
      rw [hx1] at hsub1
      simpa using hsub1
    have hPB : Erdos787Analytic.Sub466Dichotomy.cosetBohr464
        gamma482 (1 / 2) c = B482 := by
      rw [hPeq]
      ext y
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [mem_coordKer482_iff, mem_B482_iff, hfstsub y c, hc1]
      simp
    have himage : (Erdos787Analytic.Sub466Dichotomy.cosetBohr464
          gamma482 (1 / 2) c).image (fun b => c + b) = B482 := by
      rw [hPB]
      ext z
      constructor
      · intro hz
        obtain ⟨b, hbB, hbz⟩ := Finset.mem_image.mp hz
        have hb1 : b.1 = 0 := mem_B482_iff.mp hbB
        have hzf := congrArg Prod.fst hbz
        rw [hfstadd c b, hc1, hb1] at hzf
        have hz1 : z.1 = 0 := by
          rw [← hzf]
          simp
        exact mem_B482_iff.mpr hz1
      · intro hzB
        have hz1 : z.1 = 0 := mem_B482_iff.mp hzB
        refine Finset.mem_image.mpr ⟨z - c, ?_, by abel⟩
        rw [mem_B482_iff, hfstsub z c, hz1, hc1]
        simp
    rw [himage, hPB, Finset.inter_eq_left.mpr W482_subset_B482,
      card_W482, card_B482]
    norm_num

/-- **No `CosetGain464` at Paley** at the intended background
density `γd = |W482|/|B482| = 11/23` (any `gain > 0`). -/
theorem not_cosetGain464_482 :
    ¬ Erdos787Analytic.Sub466Dichotomy.CosetGain464 gamma482 (1 / 2)
      W482 (11 / 23) := by
  rintro ⟨c, gain, hgain, hd⟩
  have hle := dens_cosetBohr482_le c
  have hexp : (11 / 23 : ℝ) * (1 + gain) = 11 / 23 + (11 / 23) * gain := by
    ring
  rw [hexp] at hd
  have hpos : (0 : ℝ) < (11 / 23) * gain :=
    mul_pos (by norm_num) hgain
  linarith [hd, hle, hpos]

/-- **Dichotomy464 extraction is false at Paley** (intended
parameters `epss = 104/11`, `γd = 11/23`): the inSum-large premise
`epss/2 < ‖inSum‖` holds (`52/11 < 10`) but the coset conclusion
fails. -/
theorem not_inSumLargeImpliesCoset482 :
    ¬ Erdos787Analytic.Sub466Dichotomy.InSumLargeImpliesCoset464 gamma482
      (ρ := 1 / 2) (epss := 104 / 11) (γd := 11 / 23) W482 X482 T482 := by
  intro hExtract
  have hlarge : (104 / 11 : ℝ) / 2 <
      ‖inSum448 gamma482 W482 X482 T482‖ := by
    rw [inSum482_eq]
    norm_num
  exact not_cosetGain464_482 (hExtract hlarge)

/-! ## §8. Numbers at `q = 23`: no contradiction of the bare gain
at maximal `α = δB` (correct `δB ≤ |T|/|B|` scaling) -/

/-- At the original Paley datum with `εdev = 104/121`,
`α = δB = 11/23`: `min((εdev/2)²αδB, 1/16) = 2704/64009 ≤ 6/121 =
max_active ‖rel_W χ‖²`.  (With `δB = 1` one would get the cap
`1/16 > 6/121` — that is the `Cor438` `δc ≤ |T|/|C|`, `C = X'_i`
scaling, not `row_gain452`'s `δB ≤ |T|/|B|`.) -/
theorem paley_rowLHS_le482 :
    min (((104 / 121 : ℝ) / 2) ^ 2 * (11 / 23) * (11 / 23)) (1 / 16) ≤
      6 / 121 :=
  le_trans (min_le_left _ _) (by norm_num)

/-- `TauE460`-form bound at the original Paley datum:
`min(1/16, (1/1024)·(104/121)²·11) = 169/21296 ≤ 6/121`. -/
theorem paley_tauE_LHS_le482 :
    min (1 / 16) ((1 / 1024) * (104 / 121 : ℝ) ^ 2 * 11) ≤ 6 / 121 := by
  rw [min_eq_right (by norm_num)]
  norm_num

/-! ## §9. `Γ = ∅` floor obstruction (first-insert impossibility) -/

/-- `floor265` at the empty spectrum is `0` (division by `0^2`):
no positive radius lies in `[floor265 ∅, 2·floor265 ∅]`, matching
Sub472 (O4).  Hence no Row insert step can create the first
character from `Γ = ∅` (independently, `row_gain452` requires
`0 < |Γ|`). -/
theorem floor265_empty483 {ρ τ : ℝ} {X : Finset G482} :
    floor265 (∅ : Finset (AddChar G482 ℂ)) ρ τ X = 0 := by
  simp [floor265]

theorem no_pos_rho_floor_empty483 {ρ τ ρ' : ℝ} {X : Finset G482}
    (hge : floor265 (∅ : Finset (AddChar G482 ℂ)) ρ τ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (∅ : Finset (AddChar G482 ℂ)) ρ τ X) :
    ρ' = 0 := by
  rw [floor265_empty483] at hge hle
  linarith

/-! ## §10. Transported sets in `ZMod 253` (CRT): `decide` checks -/

/-- Residue values of `Q` in `ℕ`. -/
def Q23nat : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- Paley set in `ZMod 253` under CRT
(`a mod 11 = 0`, `a mod 23 ∈ Q`); the transport of `{0} × Q`. -/
def S253 : Finset (ZMod 253) :=
  Finset.univ.filter (fun a => a.val % 11 = 0 ∧ a.val % 23 ∈ Q23nat)

theorem S253_card483 : S253.card = 11 := by decide

/-- Diagonal doubles in `ZMod 253` fix `S253` (transport of `2Q = Q`). -/
theorem S253_double483 :
    S253.image (fun a : ZMod 253 => a + a) = S253 := by decide

/-- Sumset in `ZMod 253`: `S253 + S253` is the nonzero fibre
`{a mod 11 = 0, a mod 23 ≠ 0}` (transport of `Q + Q`). -/
theorem S253_sumset483 :
    (S253 ×ˢ S253).image (fun p : ZMod 253 × ZMod 253 => p.1 + p.2) =
      Finset.univ.filter (fun a : ZMod 253 =>
        a.val % 11 = 0 ∧ a.val % 23 ≠ 0) := by decide

end

#print axioms inSum482_general
#print axioms discNorm482_eq
#print axioms discNormWsum482_eq
#print axioms norm_rel_Wsum482_sq_of_active
#print axioms not_outSpanDev452_482
#print axioms not_outSpanDev458_482
#print axioms not_active_gain_Wsum482
#print axioms not_tauE460_482
#print axioms not_rowGain460_482
#print axioms not_cosetGain464_482
#print axioms not_inSumLargeImpliesCoset482
#print axioms centredEnergy482_eq_zero
#print axioms floor265_empty483
#print axioms S253_double483
#print axioms S253_sumset483

end Erdos787Analytic.Sub491Reach
