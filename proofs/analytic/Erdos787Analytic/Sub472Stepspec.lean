import Erdos787Analytic.Sub460Terminal
import Erdos787Analytic.Sub467Terminal
import Erdos787Analytic.Sub469Terminal
import Erdos787Analytic.Sub461Iter
import Erdos787Analytic.Sub444Assembly

/-!
# Sub471 — StepSpec458/464 coherence: verbatim audit, obstructions, shadow coherence

Scratch only: `C:\Temp\opencode\sub471_stepspec.lean`.
Namespace `Erdos787Analytic.Sub472Stepspec`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub471_stepspec.lean`. No `lake build`,
no edits under `proofs/`.

Contents.
* §0 Signature checks: `StepSpec464` (Sub467 and Sub469) is definitionally
  `StepSpec458`; `terminal455_production458` (Sub460), `terminal464`
  (Sub467, Sub469), `iter460_construction` (Sub461) signatures copied.
* §1 A concrete `Inv458` state (`k=1, N=3, Γv=∅, γ=1, X'={0}, a=1/3`):
  `Inv458` implies neither `0<|Γv j|` nor `γ j ≤ 2·α_X'j` where
  `α_X'j = |X'j|/|Bohr(Γv j,ρv j)|`.
* §2 Obstructions to naive assembly of the per-pair successors
  (`row_successor458`, `c2_gain458`/`g2k_gain458`, `sampler438c_of_setup458`,
  grid forms in Sub460; wrappers in Sub467 §4):
  (O1) Row γ-freeze vs `gamma_def` at a centre-`0` coordinate, keeping `W`;
  (O2) keeping `X'` (resp. `W`) violates `XsubB` (resp. `WsubB`) at the new
  sampler/Row Bohr set;
  (O3) trimming `X'` into the new Bohr set can violate `mcards`+`vol_floor`;
  (O4) at `Γ=∅` the floor265 interval forces `ρ'=0`, against `Inv458.rho_pos`;
  (O5) `Sampler438c448` is `∀x₀∈X, ∃Γ'ρ'c`, not `∃Γ'ρ'c,∀x₀` (finite example);
  (O6) `X'`-endpoint Row gain does not give a `γ`-gain (Sub444 numeric).
* §3 Positive coherence for a scalar shadow: given *common* successor data
  satisfying the per-coordinate conditions for every `j` simultaneously
  (common `m',a',V'`), the assembled shadow state preserves the shadow
  invariant and the mode gain.  This names exactly the compatibility data
  that the per-pair `∃` statements do not supply.

No `sorry`.
-/

namespace Erdos787Analytic.Sub472Stepspec

noncomputable section

open Erdos787Analytic.Sub460Terminal
open Erdos787Analytic.Sub448Recentre
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub447Scales

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Verbatim signature checks -/

/-- `StepSpec464` (Sub467Terminal:496-497) is `StepSpec458` (Sub460Terminal:931-934). -/
theorem stepSpec464_467_iff458 {k N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (α : ℝ) :
    Erdos787Analytic.Sub467Terminal.StepSpec464 (k := k) (N := N) S α ↔
      @Erdos787Analytic.Sub460Terminal.StepSpec458 k N _ S α :=
  Iff.rfl

/-- `StepSpec464` (Sub469Terminal:690-699) is `StepSpec458` verbatim. -/
theorem stepSpec464_469_iff458 {k N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (α : ℝ) :
    Erdos787Analytic.Sub469Terminal.StepSpec464 (k := k) (N := N) S α ↔
      @Erdos787Analytic.Sub460Terminal.StepSpec458 k N _ S α :=
  Iff.rfl

/-- `terminal455_production458` (Sub460Terminal:1605-1611) signature check:
`Terminal455` modulo `OutSpanDev458` (∀N), `Init452`, `VolStep458` (∀N),
`StepSpec458` (∀{k N} S α). -/
theorem terminal455_production458_check
    (hCD : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub460Terminal.OutSpanDev458 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hVol : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub460Terminal.VolStep458 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      Erdos787Analytic.Sub460Terminal.StepSpec458 (k := k) (N := N) S α) :
    Erdos787Analytic.Sub457Iter.Terminal455 :=
  Erdos787Analytic.Sub460Terminal.terminal455_production458 hCD hInit hVol hStep

/-- `terminal464` (Sub467Terminal:636-651) signature check: modulo
`OutSpanDev464` (∀N), `Init452`, `CardRatio464` (∀N), `StepSpec464`. -/
theorem terminal464_467_check
    (hCD : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub467Terminal.OutSpanDev464 (G := ZMod N))
    (hInit : Erdos787Analytic.Sub454Final.Init452)
    (hCard : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub467Terminal.CardRatio464 (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      Erdos787Analytic.Sub467Terminal.StepSpec464 (k := k) (N := N) S α) :
    Erdos787Analytic.Sub457Iter.Terminal455 :=
  Erdos787Analytic.Sub467Terminal.terminal464 hCD hInit hCard hStep

/-- `terminal464` (Sub469Terminal:936-955, main form) signature check:
modulo `OutSpanDev464` (469 form, (b)(c)(d) ∀s), `CardRatio464pointwise`
(∀N), `StepSpec464`; `Init452` discharged in-file there. -/
theorem terminal464_469_check
    (hSamp : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub469Terminal.OutSpanDev464 (G := ZMod N))
    (hCard : ∀ (N : ℕ) [NeZero N],
      Erdos787Analytic.Sub469Terminal.CardRatio464pointwise (G := ZMod N))
    (hStep : ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      Erdos787Analytic.Sub469Terminal.StepSpec464 (k := k) (N := N) S α) :
    Erdos787Analytic.Sub457Iter.Terminal455 :=
  Erdos787Analytic.Sub469Terminal.terminal464 hSamp hCard hStep

/-- `iter460_construction` (Sub461Iter:1053-1058) signature check: the five
verbatim hypotheses `OutSpanDev460`, `SamplerTransfer460`, `RowGain460`,
`VolStep460`, `Terminal460`. -/
theorem iter460_check {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (_hOutSpan : Erdos787Analytic.Sub461Iter.OutSpanDev460 (G := G))
    (_hSampler : Erdos787Analytic.Sub461Iter.SamplerTransfer460 (G := G))
    (_hRowGain : Erdos787Analytic.Sub461Iter.RowGain460 (G := G))
    (_hVolStep : Erdos787Analytic.Sub461Iter.VolStep460 (G := G))
    (hTerm : Erdos787Analytic.Sub461Iter.Terminal460) :
    Erdos787Analytic.Sub454Final.Iter452 :=
  Erdos787Analytic.Sub461Iter.iter460_construction _hOutSpan _hSampler
    _hRowGain _hVolStep hTerm

/-! ## §1. A concrete `Inv458` state: empty Γ and no γ-comparability -/

/-- The example state: `k=1, N=3, S=univ, X'={0}, W=univ, γ≡1, m=1,
Γv≡∅, ρv≡1, c≡0, a=1/3, V=1`. -/
def state471 : State458 1 3 where
  X' := fun _ => {0}
  W := fun _ => Finset.univ
  γ := fun _ => 1
  m := 1
  Γv := fun _ => ∅
  ρv := fun _ => 1
  cj := fun _ => 0
  a := 1 / 3
  V := 1

theorem isRegularBohr_empty471 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ρ : ℝ} :
    IsRegularBohr (∅ : Finset (AddChar G ℂ)) ρ := by
  intro δ hδ0 hδle
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hδle
  linarith

theorem inv471 : Inv458 (Finset.univ : Finset (ZMod 3)) 0 state471 := by
  have hbohr : bohrSet (∅ : Finset (AddChar (ZMod 3) ℂ)) (1 : ℝ) = Finset.univ :=
    Erdos787Analytic.Sub469Terminal.bohrSet_empty464
  have hγdef : ∀ j : Fin 1,
      (1 : ℝ) = gamma448 (Finset.univ : Finset (ZMod 3)) ∅ 1 0 := by
    intro j
    rw [gamma448_zero448]
    unfold Erdos787Analytic.Sub439C2Audit.density438
    rw [hbohr]
    simp
  refine ⟨by norm_num [state471], ?_, fun j => one_pos, fun j => le_rfl, ?_,
    fun i => Finset.subset_univ _, ?_, by simp [state471], ?_,
    fun j => one_pos, fun j => one_le_two, fun j => isRegularBohr_empty471,
    ?_, ?_, by norm_num [state471], by norm_num [state471],
    by norm_num [state471], le_rfl, ?_, ?_⟩
  · intro i
    simp [state471]
  · intro j
    have hnn : (0 : ℝ) ≤ C442g * H442 1 :=
      mul_nonneg (by exact Erdos787Analytic.Sub460Terminal.C442g_nonneg458)
        (Erdos787Analytic.Sub447Scales.H442_pos 1).le
    show Real.exp (-(C442g * H442 1)) ≤ (1 : ℝ)
    calc Real.exp (-(C442g * H442 1)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (neg_nonpos.mpr hnn)
      _ = 1 := Real.exp_zero
  · intro j w _hw
    have h2 : ∀ w : ZMod 3, ∃ z : ZMod 3, w = z + z := by decide
    obtain ⟨z, hz⟩ := h2 w
    exact ⟨z, Finset.mem_univ z, hz⟩
  · intro j
    exact hγdef j
  · intro j
    show ({0} : Finset (ZMod 3)) ⊆ bohrSet ∅ 1
    rw [hbohr]
    exact Finset.subset_univ _
  · intro j
    show Finset.univ ⊆ bohrSet (∅ : Finset (AddChar (ZMod 3) ℂ)) 1
    rw [hbohr]
  · intro j
    show (1 / 3 : ℝ) ≤ ((Finset.univ.card : ℝ)) /
      ((bohrSet (∅ : Finset (AddChar (ZMod 3) ℂ)) 1).card : ℝ)
    rw [hbohr]
    simp only [Finset.card_univ, ZMod.card]
    norm_num
  · intro j
    show (1 / 3 : ℝ) ≤ (({0} : Finset (ZMod 3)).card : ℝ) /
      ((bohrSet (∅ : Finset (AddChar (ZMod 3) ℂ)) 1).card : ℝ)
    rw [hbohr]
    simp only [Finset.card_singleton, Finset.card_univ, ZMod.card]
    norm_num

/-- `Inv458` does **not** imply `0 < |Γv j|`: the example has `Γv j = ∅`.
Every per-pair input (`row_successor458`’s `hdpos`, `SamplerSetup458`,
`c2_grid_gain458`’s `hdpos`) nevertheless requires it. -/
theorem inv471_emptyGamma :
    ∃ s : State458 1 3, Inv458 (Finset.univ : Finset (ZMod 3)) 0 s ∧
      ∀ j, (s.Γv j).card = 0 :=
  ⟨state471, inv471, fun j => rfl⟩

/-- `Inv458` does **not** imply the comparability `γ j ≤ 2·α_X'j`
(`α_X'j = |X'j|/|Bohr(Γv j,ρv j)|`): here `γ=1`, `α_X'=1/3`. -/
theorem inv471_not_gamma_le_two_alphaX :
    ∃ s : State458 1 3, Inv458 (Finset.univ : Finset (ZMod 3)) 0 s ∧
      ¬ s.γ 0 ≤ 2 * (((s.X' 0).card : ℝ) /
        ((bohrSet (s.Γv 0) (s.ρv 0)).card : ℝ)) := by
  refine ⟨state471, inv471, ?_⟩
  have hbohr : bohrSet (∅ : Finset (AddChar (ZMod 3) ℂ)) (1 : ℝ) =
      Finset.univ := Erdos787Analytic.Sub469Terminal.bohrSet_empty464
  simp only [state471]
  rw [hbohr]
  simp
  norm_num

/-! ## §2. Obstructions to naive assembly -/

/-- **(O1) Row γ-freeze vs `gamma_def`, keeping `W` (centre-`0` case).**
If a successor `t` adopts the Row output `(insert χ Γ, ρ', x')` at coordinate
`j`, keeps `W j`, and the old centre is `c_j=0`, then `t.γ j` is exactly the
Row dens127 gain value `≥ γ_j·(1+δ)`, contradicting `RowGain458`’s
`t.γ = s.γ` for `δ>0`.  Hence the Row assembly must change `W j` (trim) —
the per-pair `row_successor458` conclusion, which is a `dens127` gain for
the *old* `W`, supplies no such `W'`. -/
theorem row_keepW_gammaGain_obstruction {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s t : State458 k N}
    (hs : Inv458 S α s) (ht : Inv458 S α t) (hRow : RowGain458 s t)
    {j : Fin k} {χ : AddChar (ZMod N) ℂ} {ρ' δ : ℝ} {x' : ZMod N}
    (hcj : s.cj j = 0) (hW : t.W j = s.W j)
    (hΓ : t.Γv j = insert χ (s.Γv j)) (hρ : t.ρv j = ρ') (hc : t.cj j = x')
    (hδ : 0 < δ)
    (hgain : ((s.W j).card : ℝ) /
        ((bohrSet (s.Γv j) (s.ρv j)).card : ℝ) * (1 + δ) ≤
      dens127 (s.W j) (bohrSet (insert χ (s.Γv j)) ρ') x') : False := by
  have hγeq : t.γ j = s.γ j := congrFun hRow.2.2 j
  have htγ : t.γ j =
      dens127 (s.W j) (bohrSet (insert χ (s.Γv j)) ρ') x' := by
    have h := ht.gamma_def j
    rw [hW, hΓ, hρ, hc] at h
    exact h
  have hsγ : s.γ j = ((s.W j).card : ℝ) /
      ((bohrSet (s.Γv j) (s.ρv j)).card : ℝ) := by
    have h := hs.gamma_def j
    rw [hcj, gamma448_zero448] at h
    rw [h]
    unfold Erdos787Analytic.Sub439C2Audit.density438
    rw [Finset.inter_eq_left.mpr (hs.WsubB j)]
  have hpos : 0 < s.γ j := hs.gamma_pos j
  have h1 : s.γ j * (1 + δ) ≤ s.γ j := by
    calc s.γ j * (1 + δ)
        = (((s.W j).card : ℝ) /
            ((bohrSet (s.Γv j) (s.ρv j)).card : ℝ)) * (1 + δ) := by rw [hsγ]
      _ ≤ dens127 (s.W j) (bohrSet (insert χ (s.Γv j)) ρ') x' := hgain
      _ = t.γ j := htγ.symm
      _ = s.γ j := hγeq
  have hcontra : s.γ j * δ ≤ 0 := by
    have heq : s.γ j * δ = s.γ j * (1 + δ) - s.γ j := by ring
    rw [heq]
    linarith [h1]
  exact absurd hcontra (not_le.mpr (mul_pos hpos hδ))

/-- **(O2a) Keeping `X'` violates `XsubB` at the new Bohr set.** -/
theorem keepX'_obstruction {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s t : State458 k N}
    (ht : Inv458 S α t) {j : Fin k} (hX : t.X' j = s.X' j)
    {x : ZMod N} (hx : x ∈ s.X' j)
    (hxB : x ∉ bohrSet (t.Γv j) (t.ρv j)) : False := by
  have h := ht.XsubB j
  rw [hX] at h
  exact hxB (h hx)

/-- **(O2b) Keeping `W` violates `WsubB` at the new Bohr set.** -/
theorem keepW_obstruction {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s t : State458 k N}
    (ht : Inv458 S α t) {j : Fin k} (hW : t.W j = s.W j)
    {w : ZMod N} (hw : w ∈ s.W j)
    (hwB : w ∉ bohrSet (t.Γv j) (t.ρv j)) : False := by
  have h := ht.WsubB j
  rw [hW] at h
  exact hwB (h hw)

/-- **(O3) Trimming into the new Bohr set below the volume floor.**
If `t.X' j ⊆ s.X' j ∩ B'_j` (any trim-style successor) and
`|s.X' j ∩ B'_j| < Nα·exp(-Cinit452·H²)` (the `Inv458.vol_floor` bound),
no `Inv458` successor exists with that trim: `mcards`+`vol_floor` force
`floor ≤ m ≤ |t.X' j| ≤ |s.X' j ∩ B'_j| < floor`. -/
theorem trim_below_volfloor_obstruction {k N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {α : ℝ} {s t : State458 k N}
    (ht : Inv458 S α t) {j : Fin k}
    (hsub : t.X' j ⊆ s.X' j ∩ bohrSet (t.Γv j) (t.ρv j))
    (hcard : ((s.X' j ∩ bohrSet (t.Γv j) (t.ρv j)).card : ℝ) <
      (N : ℝ) * α *
        Real.exp (-(Erdos787Analytic.Sub454Final.Cinit452 * (H442 k) ^ 2))) :
    False := by
  have h1 : ((t.X' j).card : ℝ) ≤
      ((s.X' j ∩ bohrSet (t.Γv j) (t.ρv j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (t.m : ℝ) ≤ ((t.X' j).card : ℝ) := by
    exact_mod_cast ht.mcards j
  have h3 := ht.vol_floor
  linarith

/-- **(O4) Empty-Γ floor step forces `ρ'=0`** (`floor265 ∅ ρ τ X = 0`,
Sub469Terminal `floor265_empty464`): against `Inv458.rho_pos`
(`0 < t.ρv j`) for any successor adopting the floor-interval radius. -/
theorem emptyGamma_floor_obstruction {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {ρ τ ρ' : ℝ} {X : Finset G}
    (hge : floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (∅ : Finset (AddChar G ℂ)) ρ τ X) :
    ρ' = 0 ∧ ¬ (0 : ℝ) < ρ' := by
  have hf0 := Erdos787Analytic.Sub469Terminal.floor265_empty464
    (ρ := ρ) (τ := τ) (X := X)
  rw [hf0] at hge hle
  have hρ'0 : ρ' = 0 := le_antisymm (by linarith) hge
  exact ⟨hρ'0, by rw [hρ'0]; norm_num⟩

/-- **(O5) `∀∃` does not uniformise to `∃∀` (finite example).**
`Sampler438c448` (Sub448Recentre:337-343) has shape
`∀ x₀ ∈ X, ∃ Γ' ρ' c, …`; a `State458` has a single `(Γv j, ρv j, cj)`
per coordinate.  Abstractly: -/
theorem forall_exists_not_exists_forall471 :
    (∀ x₀ : Fin 2, ∃ c : Fin 2, x₀ = c) ∧
      ¬ ∃ c : Fin 2, ∀ x₀ : Fin 2, x₀ = c := by
  refine ⟨fun x₀ => ⟨x₀, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h01 : (0 : Fin 2) = (1 : Fin 2) := (hc 0).trans (hc 1).symm
  exact (by decide : ¬ ((0 : Fin 2) = (1 : Fin 2))) h01

/-- **(O6) `X'`-endpoint Row gain ≠ γ-gain** (Sub444Assembly
`xprime_gain_not_gamma_gain442`, :296-301, verbatim re-export):
`α(1+δ)≤α'` with `α≤γ≤2α` does not imply `γ(1+δ)≤γ'`. -/
theorem xprime_endpoint_obstruction471 :
    ∃ α γ α' γ' δ : ℝ,
      0 < α ∧ α ≤ γ ∧ γ ≤ 2 * α ∧ γ / 4 ≤ γ ∧ α * (1 + δ) ≤ α' ∧
      γ' ≤ 1 ∧ ¬γ * (1 + δ) ≤ γ' :=
  Erdos787Analytic.Sub444Assembly.xprime_gain_not_gamma_gain442

/-! ## §3. Scalar-shadow coherence (positive form) -/

/-- Scalar shadow of `State458`: densities/cards without Bohr geometry.
`F` is the volume-floor bound, `glow` the per-coordinate γ lower bound. -/
structure Shadow471 (k : ℕ) where
  γ : Fin k → ℝ
  a : ℝ
  V : ℝ
  m : ℕ
  Xc : Fin k → ℕ
  Wc : Fin k → ℕ
  Bc : Fin k → ℕ

/-- Shadow invariant: the numeric fields of `Inv458` (`mcards`, γ bounds,
`vol_floor`, `a_pos/a_le_one/V_pos/V_le_one`, `a_dens_W/X`). -/
structure InvShadow471 {k : ℕ} (F : ℝ) (glow : Fin k → ℝ)
    (s : Shadow471 k) : Prop where
  mpos : 0 < s.m
  mcards : ∀ j, s.m ≤ s.Xc j
  Bpos : ∀ j, 0 < s.Bc j
  gamma_pos : ∀ j, 0 < s.γ j
  gamma_le_one : ∀ j, s.γ j ≤ 1
  gamma_low : ∀ j, glow j ≤ s.γ j
  vol_floor : F ≤ (s.m : ℝ)
  a_pos : 0 < s.a
  a_le_one : s.a ≤ 1
  V_pos : 0 < s.V
  V_le_one : s.V ≤ 1
  a_dens_W : ∀ j, s.a ≤ ((s.Wc j : ℝ)) / ((s.Bc j : ℝ))
  a_dens_X : ∀ j, s.a ≤ ((s.Xc j : ℝ)) / ((s.Bc j : ℝ))

/-- Shadow Row gain (abstract `δ`, instantiating
`min((eps452 k)^2·deltac452 k·(a/V²),1/16)/2` in `RowGain458`). -/
def RowGainShadow471 {k : ℕ} (δ : ℝ) (s t : Shadow471 k) : Prop :=
  s.a * (1 + δ) ≤ t.a ∧ t.V ≤ s.V / 10 ∧ t.γ = s.γ

/-- Shadow C2 gain. -/
def C2GainShadow471 {k : ℕ} (δ : ℝ) (s t : Shadow471 k) : Prop :=
  t.a = s.a ∧ t.V = s.V ∧
  (∏ j, s.γ j) * (1 + δ) ≤ ∏ j, t.γ j

/-- Shadow G2k gain. -/
def G2kGainShadow471 {k : ℕ} (δ : ℝ) (s t : Shadow471 k) : Prop :=
  t.a = s.a ∧ t.V = s.V ∧
  (∏ j, s.γ j) * (1 + δ) ≤ ∏ j, t.γ j

/-- **Shadow coherence theorem.**  Given successor data satisfying the
per-coordinate conditions at *every* `j` simultaneously for common scalars
`m', a', V'` (the compatibility package the per-pair `∃` theorems do not
supply: they give data per pair/row, with `W,X'` unchanged and no `m',a',V'`
in scope), the assembled shadow state preserves `InvShadow471` and
realises the mode gain. -/
theorem shadow_coherence471 {k : ℕ} {F : ℝ} {glow : Fin k → ℝ}
    {s : Shadow471 k} (hs : InvShadow471 F glow s)
    {γ' : Fin k → ℝ} {Wc' Xc' Bc' : Fin k → ℕ} {m' : ℕ} {a' V' : ℝ}
    {δR δC δG : ℝ}
    (hBpos : ∀ j, 0 < Bc' j) (hmpos : 0 < m') (hF : F ≤ (m' : ℝ))
    (hmc : ∀ j, m' ≤ Xc' j)
    (hγpos : ∀ j, 0 < γ' j) (hγle : ∀ j, γ' j ≤ 1)
    (hγlow : ∀ j, glow j ≤ γ' j)
    (ha'pos : 0 < a') (ha'le : a' ≤ 1) (hV'pos : 0 < V') (hV'le : V' ≤ 1)
    (haW : ∀ j, a' ≤ ((Wc' j : ℝ)) / ((Bc' j : ℝ)))
    (haX : ∀ j, a' ≤ ((Xc' j : ℝ)) / ((Bc' j : ℝ)))
    (hmode :
      (s.a * (1 + δR) ≤ a' ∧ V' ≤ s.V / 10 ∧ γ' = s.γ) ∨
      (a' = s.a ∧ V' = s.V ∧ (∏ j, s.γ j) * (1 + δC) ≤ ∏ j, γ' j) ∨
      (a' = s.a ∧ V' = s.V ∧ (∏ j, s.γ j) * (1 + δG) ≤ ∏ j, γ' j)) :
    ∃ t : Shadow471 k, InvShadow471 F glow t ∧
      (RowGainShadow471 δR s t ∨ C2GainShadow471 δC s t ∨
        G2kGainShadow471 δG s t) := by
  refine ⟨Shadow471.mk γ' a' V' m' Xc' Wc' Bc',
    ⟨hmpos, hmc, hBpos, hγpos, hγle, hγlow, hF, ha'pos,
    ha'le, hV'pos, hV'le, haW, haX⟩, ?_⟩
  rcases hmode with hR | hC | hG
  · exact Or.inl hR
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr hG)

end

#print axioms stepSpec464_467_iff458
#print axioms stepSpec464_469_iff458
#print axioms terminal455_production458_check
#print axioms terminal464_467_check
#print axioms terminal464_469_check
#print axioms iter460_check
#print axioms inv471
#print axioms inv471_emptyGamma
#print axioms inv471_not_gamma_le_two_alphaX
#print axioms row_keepW_gammaGain_obstruction
#print axioms keepX'_obstruction
#print axioms keepW_obstruction
#print axioms trim_below_volfloor_obstruction
#print axioms emptyGamma_floor_obstruction
#print axioms forall_exists_not_exists_forall471
#print axioms xprime_endpoint_obstruction471
#print axioms shadow_coherence471

end Erdos787Analytic.Sub472Stepspec
