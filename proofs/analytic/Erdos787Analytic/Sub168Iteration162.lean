import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub160AlignedIteration
import Erdos787Analytic.Sub162FuelBound
import Erdos787Analytic.Sub161HstepDischarge

/-!
# Sub168: `iteration162` — `iteration161` with `hN161` discharged

Scratch file only: `C:\Temp\opencode\sub168_iteration162.lean`.
Imports are the built in-tree modules `TuranConflict`, `MidpointCount`
(containing spliced sub161: `Sub161HstepDischarge.iteration161` /
`hstep161_discharge` / `Inv161` / `Loss161` / `E161` / `budget161`),
`Sub160AlignedIteration`, and `Sub162FuelBound`
(`fuel_bound162` / `corollary162` / `four_div_le_two_pow_of162` /
`termination_threshold162`).

## What is proved here

1. **`align_bridge168`**: `Inv161 Γ0 Γ B` (sub159-form alignment at some
   `dev ≤ devBound161 Γ0 Γ ≤ 1/8`, i.e. in particular `dev ≤ 1/21` regime)
   with `B` nonempty implies `Inv160 Γ0 Γ B` (sub160 centre form at
   deviation `1/4`).  Centre `z₀ ∈ B`; for `η ∈ Γ ⊆ signedSpan108 Γ`
   the sub159 phase `φ_η` gives
   `‖ηy − ηz₀‖ ≤ ‖ηy − φ_η‖ + ‖φ_η − ηz₀‖ ≤ 2·dev ≤ 1/4`.

   *Discrepancy with the task text (verified in-tree):* the actual
   in-tree `Sub160AlignedIteration.Inv160` (lines 1021–1023 of that
   module) is
   `DissociatedSet Γ ∧ Γ₀ ⊆ Γ ∧ AlignInv159 (1/4) Γ B` — it has **no
   cardinality cap** `|Γ| ≤ capR`.  So the feared cap obstruction does
   not arise in-tree and the bridge is proved unconditionally
   (given `B.Nonempty`).  `Inv161` supplies the first two components
   verbatim and `2·(1/8) = 1/4` is exactly the centre deviation of
   `Inv160`.

2. **`corollary162'`** (also alias `corollary162prime`): the `hN161`-shaped
   single-state disjunction for `Inv161` states (no cap/`Inv160` needed):
   for `Γ.card = Γ₀.card + s`, `Inv161 Γ₀ Γ B`, `T ⊆ B`, `T ⊆ T₀`,
   `T.Nonempty`, `T₀.Nonempty`, `α₀ = |T₀|/p ≤ 1/2`,
   `4 ≤ α₀·|signedSpan108 Γ| ∨ (s:ℝ) ≤ 1000(ℓ160 T₀ + 1)²`.
   Proof: `DissociatedSet Γ` (from `Inv161`) gives
   `2^|Γ| ≤ |M|` (`Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated`);
   if `|Γ| ≥ 2ℓ + 2` then `4/α₀ ≤ 2^|Γ| ≤ |M|`
   (`Sub162FuelBound.four_div_le_two_pow_of162`, `α₀ = 2exp(−ℓ)`,
   `ℓ = ℓ160 T₀ ≥ 1`), i.e. the threshold disjunct; else
   `s ≤ |Γ| < 2ℓ + 2 ≤ 1000(ℓ+1)²`.

3. **`terminal_at_fuel162`**: at fuel exhaustion
   (`(s:ℝ) ≥ 1000(ℓ+1)² − 1`, so `|Γ| ≥ 2ℓ + 2`), the threshold
   `4 ≤ α₀|M|` holds (`threshold_of_card_ge162`), uniform-fixed is
   vacuous (`Sub162FuelBound.termination_threshold162`: `‖μ̂‖ ≤ 1 ≤ α₀|M|/4`),
   giving the corrected Alt1 inequality, converted by sub161's
   `eight_le_of_corrected161` + `alt1_stop161` (if `64α₀ ≤ 75α`) or
   `second_stop161` (otherwise, the Alt1b diagonal case) into the
   terminal first/second forms at `E161 ℓ`.

4. **`iteration162`**: `iteration161` with the `hN161` hypothesis
   **deleted**.  Proof modifications relative to the verbatim
   `iteration161` proof in `MidpointCount` (all other lines unchanged):
   * the `hN161` hypothesis of the statement is removed;
   * the auxiliary `hs1F_of` (the sole `hN161` application, bounding an
     insert successor `s + 1 ≤ F`) is removed;
   * a `by_cases hslt : s < F` is inserted immediately before the
     `hstep161_discharge` case split in the fuel induction (that block
     is reindented by two spaces for the extra bullet).  In the
     `s < F` branch every Sector/Spec/Half successor satisfies
     `s + 1 ≤ F` by `omega` (the three `hs1F` lines are replaced by
     `have hs1F : s + 1 ≤ F := by omega`);
   * in the fuel-exhaustion branch `s = F`, `terminal_at_fuel162`
     terminates directly (threshold ⇒ corrected Alt1 ⇒ terminal
     forms), so no recursion beyond fuel is ever needed;
   * the statement conclusion uses `E162 (ℓ160 T0)` where
     `E162 ℓ := E161 ℓ` (definitionally equal; internal proof keeps
     `E161`).
   Hypotheses are exactly those of `iteration161` minus `hN161`:
   `Odd p`, `DissociatedSet Γ₀`, `T₀.Nonempty`, `α₀ ≤ 1/2`,
   `|Γ₀| ≤ 8·ℓ160 T₀`, `0 ≤ dev0 ≤ 1/42`,
   sub159 `AlignInv159 dev0 Γ₀ Binit`, `Tinit ⊆ Binit ∩ T₀` nonempty,
   `βinit ≥ α₀`, and the initial floor
   `|T₀|exp(−1000(ℓ160 T₀+1)²) ≤ |Tinit|`.

5. **`budget162`**: `E162 (log(2/α₀)) ≤ 363k` under exactly the
   `budget161` hypotheses, proved by `budget161` verbatim
   (`E162 = E161` by definition).

**No `sorry`/`admit`/`axiom`/`native_decide`.**
-/

namespace Erdos787Analytic.Sub168Iteration162

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub146SectorSpec
open Erdos787Analytic.Sub160AlignedIteration
open Erdos787Analytic.Sub161HstepDischarge

/-! ## Part 1: singleton membership and the alignment bridge -/

/-- **Singleton membership in `signedSpan108`.**  For `η ∈ Γ`,
`η ∈ signedSpan108 Γ`: in the in-tree characterisation
(`mem_signedSpan108`: `SignedSum Γ ψ`, i.e. `ψ = Σ_{P} γ − Σ_{N} γ`
with `P, N ⊆ Γ` disjoint) take `P = {η}`, `N = ∅`.  This is the in-tree
`Sub143TracedTrichotomy.subset_signedSpan108143`, restated as a
membership lemma. -/
theorem mem_signedSpan108_singleton168 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {η : AddChar (ZMod p) ℂ}
    (hη : η ∈ Γ) :
    η ∈ signedSpan108 Γ :=
  Erdos787Analytic.Sub143TracedTrichotomy.subset_signedSpan108143 Γ hη

/-- Alias without the `168` suffix: `η ∈ Γ → η ∈ signedSpan108 Γ`. -/
theorem mem_signedSpan108_singleton {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {η : AddChar (ZMod p) ℂ}
    (hη : η ∈ Γ) :
    η ∈ signedSpan108 Γ :=
  mem_signedSpan108_singleton168 hη

/-- **`align_bridge168`: `Inv161 ⇒ Inv160` (centre form).**
From `Inv161 Γ0 Γ B` (dissociated `Γ`, `Γ₀ ⊆ Γ`, sub159 alignment
`AlignInv159 dev Γ B` for some `0 ≤ dev ≤ devBound161 Γ0 Γ`) and
`B.Nonempty`, conclude the in-tree `Sub160AlignedIteration.Inv160`:
the same dissociativity/subset components plus centre alignment
`∃ z, ∀ y ∈ B, ∀ η ∈ Γ, ‖η y − η z‖ ≤ 1/4`.

Proof: pick `z₀ ∈ B`.  For `η ∈ Γ`, `η ∈ signedSpan108 Γ`
(`mem_signedSpan108_singleton168`), so sub159 alignment gives a unit
phase `φ_η` with `‖η y − φ_η‖ ≤ dev` for all `y ∈ B`.  Hence
`‖η y − η z₀‖ ≤ ‖η y − φ_η‖ + ‖η z₀ − φ_η‖ ≤ 2·dev ≤ 2·(1/8) = 1/4`,
using `dev ≤ devBound161 Γ0 Γ ≤ 1/8` (`devBound161_le_eighth` via
`inv161_dev`).  (In the `dev ≤ 1/21` reading, `2/21 ≤ 1/4` as well;
the in-tree budget bound `1/8` already suffices.)  Note the in-tree
`Inv160` carries no `|Γ|` cap, so no cap argument is needed. -/
theorem align_bridge168 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)}
    (hInv : Inv161 Γ0 Γ B) (hBne : B.Nonempty) :
    Erdos787Analytic.Sub160AlignedIteration.Inv160 Γ0 Γ B := by
  obtain ⟨z0, hz0⟩ := hBne
  obtain ⟨hdis, hsub, dev, _hdev0nn, hdev8, _hdevbound, hAlign⟩ :=
    inv161_dev hInv
  show DissociatedSet Γ ∧ Γ0 ⊆ Γ ∧
    ∃ z : ZMod p, ∀ y ∈ B, ∀ η ∈ Γ, ‖η y - η z‖ ≤ 1 / 4
  refine ⟨hdis, hsub, z0, ?_⟩
  intro y hy η hη
  obtain ⟨φ, _hφ1, hφ⟩ := hAlign η (mem_signedSpan108_singleton168 hη)
  have hdecomp : η y - η z0 = (η y - φ) + (φ - η z0) := by ring
  calc ‖η y - η z0‖ = ‖(η y - φ) + (φ - η z0)‖ := by rw [hdecomp]
    _ ≤ ‖η y - φ‖ + ‖φ - η z0‖ := norm_add_le _ _
    _ ≤ dev + dev :=
        add_le_add (hφ y hy) (by rw [norm_sub_rev]; exact hφ z0 hz0)
    _ ≤ 1 / 4 := by linarith [hdev8]

/-! ## Part 2: threshold from cardinality, and `corollary162'` -/

/-- **Threshold from cardinality (`threshold_of_card_ge162`).**
If `Γ` is dissociated, `α₀ = 2exp(−ℓ)` with `ℓ ≥ 0`, and
`2ℓ + 2 ≤ |Γ|`, then `4 ≤ α₀·|signedSpan108 Γ|`.
Proof: `2^|Γ| ≤ |M|` (dissociated growth,
`two_pow_card_le_card_signedSpan108_of_dissociated`) and
`4/α₀ ≤ 2^|Γ|` for `|Γ| ≥ 2ℓ + 2`
(`Sub162FuelBound.four_div_le_two_pow_of162`). -/
theorem threshold_of_card_ge162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {α0 ℓ : ℝ}
    (hdis : DissociatedSet Γ) (hα0pos : 0 < α0) (hℓnn : 0 ≤ ℓ)
    (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hcardge : 2 * ℓ + 2 ≤ (Γ.card : ℝ)) :
    4 ≤ α0 * ((signedSpan108 Γ).card : ℝ) := by
  have h2powR : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h :=
      Erdos787Analytic.Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated
        hdis
    exact_mod_cast h
  have hpow :=
    Erdos787Analytic.Sub162FuelBound.four_div_le_two_pow_of162 hα0pos hℓnn
      hα0eq hcardge
  have hle : 4 / α0 ≤ ((signedSpan108 Γ).card : ℝ) := le_trans hpow h2powR
  have hmul := mul_le_mul_of_nonneg_left hle hα0pos.le
  have eα : α0 * (4 / α0) = 4 := by
    rw [mul_comm, div_mul_cancel₀ _ hα0pos.ne']
  rwa [eα] at hmul

/-- **`corollary162'` (`Inv161` form of `corollary162`).**
For every `Γ B T s` with `Γ.card = Γ₀.card + s`, `Inv161 Γ0 Γ B`,
`T ⊆ B`, `T ⊆ T₀`, `T.Nonempty` (and `T₀.Nonempty`,
`α₀ = |T₀|/p ≤ 1/2`):
`4 ≤ α₀·|signedSpan108 Γ| ∨ (s:ℝ) ≤ 1000(ℓ160 T₀ + 1)²`.
This is the statement `hN161` asserted unconditionally; here it is a
theorem with the threshold disjunct made explicit.  Proof via
`threshold_of_card_ge162`: if sub-threshold then `|Γ| < 2ℓ + 2`
(contrapositive), hence `s ≤ |Γ| ≤ 1000(ℓ+1)²`.  Only
`DissociatedSet Γ` from `Inv161` is used. -/
theorem corollary162' {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Inv161 Γ0 Γ B)
    (_hTB : T ⊆ B) (_hTT0 : T ⊆ T0) (_hTne : T.Nonempty) :
    4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (ℓ160 T0 + 1) ^ 2 := by
  have hdis : DissociatedSet Γ := (inv161_dev hInv).1
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  set α0 : ℝ := (T0.card : ℝ) / (p : ℝ) with hα0def
  have hα0pos : (0 : ℝ) < α0 := div_pos hT0posR hpposR
  have hℓdef : ℓ160 T0 = Real.log (2 / α0) := rfl
  have hα0eq : α0 = 2 * Real.exp (-(ℓ160 T0)) := by
    have hexpℓ : Real.exp (ℓ160 T0) = 2 / α0 := by
      rw [hℓdef]
      exact Real.exp_log (div_pos (by norm_num) hα0pos)
    have hhalf : α0 / 2 = Real.exp (-(ℓ160 T0)) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hℓ1 : (1 : ℝ) ≤ ℓ160 T0 := by
    rw [hℓdef]
    exact Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hα0pos hα0le
  by_cases hthresh : 4 ≤ α0 * ((signedSpan108 Γ).card : ℝ)
  · exact Or.inl hthresh
  · refine Or.inr ?_
    push_neg at hthresh
    have hcardlt : (Γ.card : ℝ) < 2 * (ℓ160 T0) + 2 := by
      by_contra hgt
      push_neg at hgt
      have hth := threshold_of_card_ge162 hdis hα0pos (by linarith [hℓ1])
        hα0eq hgt
      linarith [hth, hthresh]
    have hsΓ : (s : ℝ) ≤ (Γ.card : ℝ) := by
      have h1 : s ≤ Γ.card := by omega
      exact_mod_cast h1
    exact le_trans hsΓ (le_trans hcardlt.le
      (Erdos787Analytic.Sub162FuelBound.two_mul_add_two_le_1000_mul_sq162 hℓ1))

/-- Alias: **`corollary162prime`** = `corollary162'`. -/
theorem corollary162prime {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Inv161 Γ0 Γ B)
    (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty) :
    4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (ℓ160 T0 + 1) ^ 2 :=
  corollary162' Γ B T s hT0ne hα0le hcard hInv hTB hTT0 hTne

/-! ## Part 3: terminal conversion at fuel exhaustion -/

/-- **`terminal_at_fuel162`.**  At an `Inv161` state with
`|Γ| = |Γ₀| + s` and `(s:ℝ) ≥ 1000(ℓ+1)² − 1` (fuel exhaustion;
in `iteration162` this is `s = F = ⌊1000(ℓ+1)²⌋₊`), where
`α₀ = |T₀|/p = 2exp(−ℓ)`, `ℓ ≥ 1`, `T ⊆ B`, `T ⊆ T₀`, `T.Nonempty`,
and the loss floor `(T0.card)·exp(−D) ≤ (T.card)` with
`D ≤ Loss161 ℓ` holds, the terminal conclusion at `E161 ℓ` holds:
`|T₀|²exp(−E161 ℓ)/8 ≤ P40 T₀ ∨ |T₀|exp(−E161 ℓ) ≤ P40 T₀`.

Proof: `|Γ| ≥ s ≥ 1000(ℓ+1)² − 1 ≥ 2ℓ + 2`, so
`4 ≤ α₀|M|` (`threshold_of_card_ge162`); uniform-fixed is then
vacuous and `Sub162FuelBound.termination_threshold162` gives the
corrected Alt1 inequality `|M||T|²(107α/256 − α₀/4) ≤ P40 T`.
If `64α₀ ≤ 75α` this converts (`eight_le_of_corrected161`) and
stops (`alt1_stop161`, first form); otherwise `second_stop161`
gives the second form directly from the floor (the Alt1b diagonal
case in `iteration161`'s split). -/
theorem terminal_at_fuel162 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {B T T0 : Finset (ZMod p)}
    {ℓ D : ℝ} {s : ℕ}
    (hInv : Inv161 Γ0 Γ B) (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty)
    (hα0eq : ((T0.card : ℝ) / (p : ℝ)) = 2 * Real.exp (-ℓ))
    (hℓ1 : 1 ≤ ℓ) (hΓcard : Γ.card = Γ0.card + s)
    (hsge : 1000 * (ℓ + 1) ^ 2 - 1 ≤ (s : ℝ))
    (hTfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (T.card : ℝ))
    (hDle : D ≤ Loss161 ℓ) :
    ((T0.card : ℝ) ^ 2 * Real.exp (-(E161 ℓ)) / 8 ≤ ((P40 T0 : ℕ) : ℝ))
      ∨ ((T0.card : ℝ) * Real.exp (-(E161 ℓ)) ≤ ((P40 T0 : ℕ) : ℝ)) := by
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hα0pos : (0 : ℝ) < ((T0.card : ℝ) / (p : ℝ)) := by
    rw [hα0eq]; positivity
  obtain ⟨hdis, _hsub, dev, hdev0nn, hdev8, _hdevbound, hAlign⟩ :=
    inv161_dev hInv
  have hcardge : 2 * ℓ + 2 ≤ (Γ.card : ℝ) := by
    have hsΓ : (s : ℝ) ≤ (Γ.card : ℝ) := by
      have h1 : s ≤ Γ.card := by omega
      exact_mod_cast h1
    have hX : 2 * ℓ + 2 ≤ 1000 * (ℓ + 1) ^ 2 - 1 := by
      nlinarith [sq_nonneg ℓ, hℓ1, sq_nonneg (ℓ - 1)]
    linarith [hsge, hsΓ, hX]
  have hthresh := threshold_of_card_ge162 hdis hα0pos hℓnn hα0eq hcardge
  have haltcorr :=
    Erdos787Analytic.Sub162FuelBound.termination_threshold162 hAlign hdev0nn
      hdev8 hTB hTne hα0pos.le hthresh
  have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h0mem : (signedSpan108 Γ).card ≠ 0 :=
      (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
  by_cases h64 : 64 * ((T0.card : ℝ) / (p : ℝ))
      ≤ 75 * ((T.card : ℝ) / (p : ℝ))
  · refine Or.inl ?_
    have h8 : (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8
        ≤ ((P40 T : ℕ) : ℝ) :=
      eight_le_of_corrected161 hM1 h64 haltcorr
    have hE : 3 * D + ℓ ≤ E161 ℓ := by
      unfold E161
      have hLnn := Loss161_nonneg ℓ
      linarith [hDle, hLnn, hℓnn]
    exact alt1_stop161 hTT0 hα0eq hTfloor hE h8
  · refine Or.inr ?_
    apply second_stop161 hTT0 hTfloor
    unfold E161
    have hLnn := Loss161_nonneg ℓ
    linarith [hDle, hLnn, hℓnn]

/-! ## Part 4: the aligned iteration (`iteration162`) -/

/-- Terminal exponent for `iteration162`: `E162 ℓ := E161 ℓ`
(`= 4·Loss161 ℓ + ℓ + 5` with `Loss161 ℓ = 2100000(ℓ+1)⁴`). -/
noncomputable def E162 (ℓ : ℝ) : ℝ := E161 ℓ

theorem E162_eq_E161 (ℓ : ℝ) : E162 ℓ = E161 ℓ := rfl

set_option maxHeartbeats 1600000 in
/-- **Aligned iteration (`iteration162`).**  `iteration161` with the
`hN161` hypothesis discharged: fuel induction on `m = F − s`,
`F = ⌊1000(ℓ+1)²⌋₊`; in the non-exhausted branch `s < F` the successor
fuel bound `s + 1 ≤ F` is `omega`; at fuel exhaustion `s = F` the
threshold `4 ≤ α₀·|M|` (from `|Γ| ≥ 2ℓ + 2`, `2^|Γ| ≤ |M|`,
`4/α₀ ≤ 2^|Γ|`) forces the corrected Alt1 case
(`terminal_at_fuel162`), converted to the terminal forms exactly as
in sub161 (Alt1a + `64α₀ ≤ 75α` → first form; Alt1b / `α < 64α₀/75`
→ second form).  Step supplied by the proved `hstep161_discharge`;
deviation budget and sharp β-floor invariants verbatim from
`iteration161`.  Conclusion:
`|T₀|²exp(−E162 ℓ)/8 ≤ P40 T₀ ∨ |T₀|exp(−E162 ℓ) ≤ P40 T₀` with
`ℓ = ℓ160 T0 = log(2/α₀)`, `E162 = E161`.
Proof modifications vs `iteration161` are listed in the file header
(hypothesis `hN161` and auxiliary `hs1F_of` removed; `s < F` case
split inserted before the step case split, that block reindented by
two spaces; three `hs1F` lines replaced by `omega`; `s = F` branch by
`terminal_at_fuel162`; conclusion exponent renamed `E161 → E162`). -/
theorem iteration162 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * ℓ160 T0)
    {dev0 : ℝ} (hdev00 : 0 ≤ dev0) (hdev0le : dev0 ≤ 1 / 42)
    (hAlignInit : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      dev0 Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ)) :
    ((T0.card : ℝ) ^ 2 * Real.exp (-(E162 (ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(E162 (ℓ160 T0))) ≤ ((P40 T0 : ℕ) : ℝ)) := by
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  set α0 : ℝ := (T0.card : ℝ) / (p : ℝ) with hα0def
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓeq : ℓ160 T0 = ℓ := rfl
  set F : ℕ := ⌊1000 * (ℓ + 1) ^ 2⌋₊ with hFdef
  set βinit : ℝ := (Tinit.card : ℝ) / (Binit.card : ℝ) with hβinitdef
  have hΓ0le' : (Γ0.card : ℝ) ≤ 8 * ℓ := hΓ0le
  have hInitFloor' : (T0.card : ℝ) * Real.exp (-(1000 * (ℓ + 1) ^ 2))
      ≤ (Tinit.card : ℝ) := hInitFloor
  have hα0pos : (0 : ℝ) < α0 := div_pos hT0posR hpposR
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hα0pos hα0le
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hα0eq : α0 = 2 * Real.exp (-ℓ) := by
    have hexpℓ : Real.exp ℓ = 2 / α0 := by
      rw [hℓdef]; exact Real.exp_log (div_pos (by norm_num) hα0pos)
    have hhalf : α0 / 2 = Real.exp (-ℓ) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hFle : (F : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
    Nat.floor_le (by positivity)
  have hβinit' : α0 ≤ βinit := hβinit
  have hcard_insert : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (ψ : AddChar (ZMod p) ℂ),
      ψ ∉ signedSpan108 Γ → (insert ψ Γ).card = Γ.card + 1 := by
    intro Γ ψ hψ
    have hψΓ : ψ ∉ Γ :=
      fun h => hψ (Sub143TracedTrichotomy.subset_signedSpan108143 Γ h)
    exact Finset.card_insert_of_notMem hψΓ
  -- `hN161`/`hs1F_of` removed in `iteration162`: successor fuel
  -- `s + 1 ≤ F` is proved by `omega` from `s < F` in the
  -- non-exhausted branch of the fuel induction below; at `s = F`
  -- the threshold branch (`terminal_at_fuel162`) terminates instead.
  -- Fuel induction on `m = F − s`.
  have fuel : ∀ m : ℕ, ∀ (Γ : Finset (AddChar (ZMod p) ℂ))
      (B T : Finset (ZMod p)) (s e : ℕ) (D : ℝ),
      Γ.card + m = Γ0.card + F →
      Γ.card = Γ0.card + s →
      s ≤ F → e ≤ 2 * s →
      Inv161 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      βinit * (1 / 2 : ℝ) ^ e ≤ (T.card : ℝ) / (B.card : ℝ) →
      (T0.card : ℝ) * Real.exp (-D) ≤ (T.card : ℝ) →
      D ≤ 1000 * (ℓ + 1) ^ 2 + (s : ℝ) * (40 + 3 * ℓ) + 2 * (s : ℝ) * ((s : ℝ) - 1) →
      ((T0.card : ℝ) ^ 2 * Real.exp (-(E161 ℓ)) / 8 ≤ ((P40 T0 : ℕ) : ℝ))
      ∨ ((T0.card : ℝ) * Real.exp (-(E161 ℓ)) ≤ ((P40 T0 : ℕ) : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Γ B T s e D hfuel hΓeq hsF he hInv hTB hTT0 hTne hβinv hTfloor hDform
      obtain ⟨hΓdis, hΓ0sub, dev, hdev0nn, hdev8, hdevbound, hAlign⟩ :=
        inv161_dev hInv
      have hBne : B.Nonempty := hTne.mono hTB
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hBne
      have hTpos : (0 : ℝ) < (T.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hTne
      have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ) :=
        div_nonneg hTpos.le hBpos.le
      have hβpos : (0 : ℝ) < (T.card : ℝ) / (B.card : ℝ) := div_pos hTpos hBpos
      have hsR : (s : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
        le_trans (by exact_mod_cast hsF) hFle
      have hDle : D ≤ Loss161 ℓ :=
        D_le_Loss161_of hℓ1 (Nat.cast_nonneg s) hsR hDform
      have hrpos : (0 : ℝ) < radius160 Γ0 Γ / 2 := by
        have h := radius160_pos Γ0 Γ; linarith
      have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
        have h0mem : (signedSpan108 Γ).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
      -- Sharp β exponential floor: `exp(−(ℓ+2s)) ≤ β`.
      have hβexp : Real.exp (-(ℓ + 2 * (s : ℝ))) ≤ (T.card : ℝ) / (B.card : ℝ) := by
        have hexple : Real.exp (-(2 * (s : ℝ))) ≤ (1 / 2 : ℝ) ^ e := by
          have h1 : Real.exp (-(2 * (s : ℝ))) ≤ (1 / 4 : ℝ) ^ s :=
            exp_neg_two_mul_cast_le_quarter_pow160 s
          have h2 : (1 / 4 : ℝ) ^ s = (1 / 2 : ℝ) ^ (2 * s) := by
            rw [pow_mul]; norm_num
          have h3 : (1 / 2 : ℝ) ^ (2 * s) ≤ (1 / 2 : ℝ) ^ e := by
            have heq : 2 * s = e + (2 * s - e) := by omega
            have hle1 : (1 / 2 : ℝ) ^ (2 * s - e) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            calc (1 / 2 : ℝ) ^ (2 * s) = (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ (2 * s - e) := by
                  conv_lhs => rw [heq, pow_add]
              _ ≤ (1 / 2 : ℝ) ^ e * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (pow_nonneg (by norm_num) _)
              _ = (1 / 2 : ℝ) ^ e := mul_one _
          rw [h2] at h1
          exact le_trans h1 h3
        have hβinitge : Real.exp (-ℓ) ≤ βinit := by
          have h1 : Real.exp (-ℓ) ≤ α0 := by
            rw [hα0eq]; linarith [(Real.exp_pos (-ℓ)).le]
          exact le_trans h1 hβinit'
        calc Real.exp (-(ℓ + 2 * (s : ℝ)))
            = Real.exp (-ℓ) * Real.exp (-(2 * (s : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ βinit * (1 / 2 : ℝ) ^ e :=
              mul_le_mul hβinitge hexple (Real.exp_pos _).le
                (le_trans hα0pos.le hβinit')
          _ ≤ (T.card : ℝ) / (B.card : ℝ) := hβinv
      have hfactor : Real.exp (-(Y161 ℓ (s : ℝ)))
          ≤ ((T.card : ℝ) / (B.card : ℝ)) * α0 * (radius160 Γ0 Γ / 2) / 2048 := by
        have hαexp : Real.exp (-ℓ) ≤ α0 := by
          rw [hα0eq]; linarith [(Real.exp_pos (-ℓ)).le]
        have hseq : Γ.card - Γ0.card = s := by omega
        have hraw := exp_neg_Y161_le_beta_alpha0_radius161 (Γ0 := Γ0) (Γ := Γ)
          (ℓ := ℓ) (s := (s : ℝ)) (sn := s) hℓ1 hΓ0le' hseq rfl hβexp hαexp
          hβnn hα0pos.le
        have heq : ((T.card : ℝ) / (B.card : ℝ)) * α0 * radius160 Γ0 Γ / 4096
            = ((T.card : ℝ) / (B.card : ℝ)) * α0 * (radius160 Γ0 Γ / 2) / 2048 := by
          ring
        rwa [heq] at hraw
      have hTfloor_succ : ∀ T' : Finset (ZMod p),
          (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ))) ≤ (T'.card : ℝ) →
          (T0.card : ℝ) * Real.exp (-(D + Y161 ℓ (s : ℝ))) ≤ (T'.card : ℝ) := by
        intro T' hstep'
        have e : Real.exp (-(D + Y161 ℓ (s : ℝ)))
            = Real.exp (-D) * Real.exp (-(Y161 ℓ (s : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (T0.card : ℝ) * Real.exp (-(D + Y161 ℓ (s : ℝ)))
            = ((T0.card : ℝ) * Real.exp (-D)) * Real.exp (-(Y161 ℓ (s : ℝ))) := by
              rw [e]; ring
          _ ≤ (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ))) :=
              mul_le_mul_of_nonneg_right hTfloor (Real.exp_pos _).le
          _ ≤ (T'.card : ℝ) := hstep'
      have hDsucc : D + Y161 ℓ (s : ℝ)
          ≤ 1000 * (ℓ + 1) ^ 2 + ((s + 1 : ℕ) : ℝ) * (40 + 3 * ℓ)
            + 2 * ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) := by
        have heq : ((s + 1 : ℕ) : ℝ) * (40 + 3 * ℓ)
              + 2 * ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1)
            = ((s : ℝ) * (40 + 3 * ℓ) + 2 * (s : ℝ) * ((s : ℝ) - 1))
              + Y161 ℓ (s : ℝ) := by
          unfold Y161; push_cast; ring
        linarith [hDform, heq]
      by_cases hdense : (1 / 2 : ℝ) < (T.card : ℝ) / (B.card : ℝ)
      · refine Or.inr ?_
        apply second_stop161 hTT0 hTfloor
        unfold E161
        have hLnn := Loss161_nonneg ℓ
        linarith [hDle, hLnn, hℓnn]
      · have hβle : ((T.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 := not_lt.mp hdense
        by_cases hslt : s < F
        · -- Non-exhausted (`s < F`): successor fuel `s + 1 ≤ F` is
          -- immediate by `omega` (the `hs1F` lines in Sector/Spec/Half
          -- below); no `hN161` is used.
          obtain hstepout := hstep161_discharge hpodd Γ0 Γ B T T0 dev hΓdis
            hΓ0sub hdev0nn hdevbound hAlign hTB hTT0 hTne hβle hα0le
          rcases hstepout with halt1a | halt1b | hSec | hSpec | hHalf
          · -- Alt1a: corrected form; split on `64α0 ≤ 75α`.
            by_cases h64 : 64 * α0 ≤ 75 * ((T.card : ℝ) / (p : ℝ))
            · refine Or.inl ?_
              have h8 : (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8
                  ≤ ((P40 T : ℕ) : ℝ) :=
                eight_le_of_corrected161 hM1 h64 halt1a
              have hE : 3 * D + ℓ ≤ E161 ℓ := by
                unfold E161
                have hLnn := Loss161_nonneg ℓ
                linarith [hDle, hLnn, hℓnn]
              exact alt1_stop161 hTT0 hα0eq hTfloor hE h8
            · refine Or.inr ?_
              apply second_stop161 hTT0 hTfloor
              unfold E161
              have hLnn := Loss161_nonneg ℓ
              linarith [hDle, hLnn, hℓnn]
          · -- Alt1b: diagonal second form.
            obtain ⟨_hαsmall, _hTdiag⟩ := halt1b
            refine Or.inr ?_
            apply second_stop161 hTT0 hTfloor
            unfold E161
            have hLnn := Loss161_nonneg ℓ
            linarith [hDle, hLnn, hℓnn]
          · -- Sector step.
            obtain ⟨ψ, T', B', _z, hψ, _htrig, _hBsmall, _hB'eq, _hT'eq, hT'T,
              _hB'B, hT'B', hβinc, _hβincq0, _hshrinkm, hshrinkα0r, _hPle,
              hInv', _hdis'⟩ := hSec
            have hβmono : ((T.card : ℝ) / (B.card : ℝ))
                ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
              refine le_trans ?_ hβinc
              calc ((T.card : ℝ) / (B.card : ℝ))
                  = ((T.card : ℝ) / (B.card : ℝ)) * 1 := (mul_one _).symm
                _ ≤ ((T.card : ℝ) / (B.card : ℝ))
                    * (1 + ‖fourierCoeff (densityOfSubset T) ψ‖ / 16) :=
                    mul_le_mul_of_nonneg_left
                      (by linarith [norm_nonneg (fourierCoeff (densityOfSubset T) ψ)])
                      hβnn
            have hB'posR : (0 : ℝ) < (B'.card : ℝ) := by
              have hpos : (0 : ℝ) < ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ)
                  * α0 * (radius160 Γ0 Γ / 2) / 1024 :=
                div_pos (mul_pos (mul_pos (mul_pos hβpos hBpos) hα0pos) hrpos)
                  (by norm_num)
              exact lt_of_lt_of_le hpos hshrinkα0r
            have hT'ne : T'.Nonempty := by
              have hβ'pos : (0 : ℝ) < (T'.card : ℝ) / (B'.card : ℝ) :=
                lt_of_lt_of_le hβpos hβmono
              have hT'pos : (0 : ℝ) < (T'.card : ℝ) :=
                card_pos_of_ratio_pos161 hβ'pos hB'posR
              exact Finset.card_pos.mp (by exact_mod_cast hT'pos)
            have hshrinkα : (T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024
                ≤ (B'.card : ℝ) := by
              have hTeq : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ)
                  = (T.card : ℝ) := div_mul_cancel₀ _ hBpos.ne'
              have e : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * α0
                    * (radius160 Γ0 Γ / 2) / 1024
                  = (T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024 := by
                rw [hTeq]
              rwa [e] at hshrinkα0r
            have hstepT : (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                ≤ (T'.card : ℝ) := by
              calc (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                  ≤ (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ)) * α0
                      * (radius160 Γ0 Γ / 2) / 2048) :=
                    mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
                _ ≤ (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ)) * α0
                      * (radius160 Γ0 Γ / 2) / 1024) := by
                    have hnn : (0 : ℝ) ≤ ((T.card : ℝ) / (B.card : ℝ)) * α0
                        * (radius160 Γ0 Γ / 2) :=
                      mul_nonneg (mul_nonneg hβnn hα0pos.le) hrpos.le
                    have hle : ((T.card : ℝ) / (B.card : ℝ)) * α0
                          * (radius160 Γ0 Γ / 2) / 2048
                        ≤ ((T.card : ℝ) / (B.card : ℝ)) * α0
                          * (radius160 Γ0 Γ / 2) / 1024 := by linarith [hnn]
                    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
                _ = ((T.card : ℝ) / (B.card : ℝ))
                      * ((T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024) := by ring
                _ ≤ ((T.card : ℝ) / (B.card : ℝ)) * (B'.card : ℝ) :=
                    mul_le_mul_of_nonneg_left hshrinkα hβnn
                _ ≤ ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) :=
                    mul_le_mul_of_nonneg_right hβmono (Nat.cast_nonneg _)
                _ = (T'.card : ℝ) := div_mul_cancel₀ _ hB'posR.ne'
            have hTfloor' := hTfloor_succ T' hstepT
            have hβinv' : βinit * (1 / 2 : ℝ) ^ e
                ≤ (T'.card : ℝ) / (B'.card : ℝ) := le_trans hβinv hβmono
            have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
              rw [hcard_insert Γ ψ hψ, hΓeq]; omega
            have hs1F : s + 1 ≤ F := by omega
            exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) e
              (D + Y161 ℓ (s : ℝ))
              (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
              hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
          · -- Spec step.
            obtain ⟨ψ, T', B', _z, hψ, htrig, _hq16, _hspecOr, _hmem, _hB'eq,
              _hT'eq, hT'T, _hB'B, hT'B', _hratioΛ, hratiohalf, hshrinkm, _hPle,
              hInv', _hdis'⟩ := hSpec
            have hmpos : (0 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ‖ := by
              have hnn : (0 : ℝ) ≤ α0 * ((signedSpan108 Γ).card : ℝ) / 4 :=
                div_nonneg (mul_nonneg hα0pos.le (Nat.cast_nonneg _)) (by norm_num)
              linarith [htrig, hnn]
            have hB'posR : (0 : ℝ) < (B'.card : ℝ) := by
              have hpos : (0 : ℝ) < (T.card : ℝ)
                  * ‖fourierCoeff (densityOfSubset T) ψ‖ * (radius160 Γ0 Γ / 2) / 256 :=
                div_pos (mul_pos (mul_pos hTpos hmpos) hrpos) (by norm_num)
              exact lt_of_lt_of_le hpos hshrinkm
            have hT'ne : T'.Nonempty := by
              have hβ'pos : (0 : ℝ) < (T'.card : ℝ) / (B'.card : ℝ) :=
                lt_of_lt_of_le (by linarith [hβpos] :
                  (0 : ℝ) < ((T.card : ℝ) / (B.card : ℝ)) / 2) hratiohalf
              have hT'pos : (0 : ℝ) < (T'.card : ℝ) :=
                card_pos_of_ratio_pos161 hβ'pos hB'posR
              exact Finset.card_pos.mp (by exact_mod_cast hT'pos)
            have hmge : α0 / 4 ≤ ‖fourierCoeff (densityOfSubset T) ψ‖ := by
              have h1 : α0 * 1 ≤ α0 * ((signedSpan108 Γ).card : ℝ) :=
                mul_le_mul_of_nonneg_left hM1 hα0pos.le
              linarith [h1, htrig]
            have hshrinkα : (T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024
                ≤ (B'.card : ℝ) := by
              have hmul : ((T.card : ℝ) * (α0 / 4)) * (radius160 Γ0 Γ / 2)
                  ≤ ((T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) ψ‖)
                    * (radius160 Γ0 Γ / 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmge hTpos.le) hrpos.le
              calc (T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024
                  = ((T.card : ℝ) * (α0 / 4)) * (radius160 Γ0 Γ / 2) / 256 := by ring
                _ ≤ ((T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) ψ‖)
                      * (radius160 Γ0 Γ / 2) / 256 := by linarith [hmul]
                _ = (T.card : ℝ) * ‖fourierCoeff (densityOfSubset T) ψ‖
                      * (radius160 Γ0 Γ / 2) / 256 := by ring
                _ ≤ (B'.card : ℝ) := hshrinkm
            have hstepT : (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                ≤ (T'.card : ℝ) := by
              calc (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                  ≤ (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ)) * α0
                      * (radius160 Γ0 Γ / 2) / 2048) :=
                    mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
                _ = (((T.card : ℝ) / (B.card : ℝ)) / 2)
                      * ((T.card : ℝ) * α0 * (radius160 Γ0 Γ / 2) / 1024) := by ring
                _ ≤ ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) :=
                    mul_le_mul hratiohalf hshrinkα
                      (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                        hα0pos.le) hrpos.le) (by norm_num))
                      (by linarith [hβnn])
                _ = (T'.card : ℝ) := div_mul_cancel₀ _ hB'posR.ne'
            have hTfloor' := hTfloor_succ T' hstepT
            have hβinv' : βinit * (1 / 2 : ℝ) ^ (e + 1)
                ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
              calc βinit * (1 / 2 : ℝ) ^ (e + 1)
                  = (βinit * (1 / 2 : ℝ) ^ e) / 2 := by
                    rw [pow_succ]; ring
                _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 2 := by linarith [hβinv]
                _ ≤ (T'.card : ℝ) / (B'.card : ℝ) := hratiohalf
            have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
              rw [hcard_insert Γ ψ hψ, hΓeq]; omega
            have hs1F : s + 1 ≤ F := by omega
            exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) (e + 1)
              (D + Y161 ℓ (s : ℝ))
              (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
              hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
          · -- Half step.
            obtain ⟨ψ, B', T', _z, _w, hψ, _h2ψ, _hmgt, _hMα4, _hq04, _hw1,
              _hB'subB, hT'T, hT'B', _hB'trace, _hT'trace, _hside, hratio4,
              _hratio_imp, hshrink, _hPle, hInv', _hdis'⟩ := hHalf
            have hB'posR : (0 : ℝ) < (B'.card : ℝ) := by
              have hpos : (0 : ℝ) < (T.card : ℝ) * (radius160 Γ0 Γ / 2) / 1024 :=
                div_pos (mul_pos hTpos hrpos) (by norm_num)
              exact lt_of_lt_of_le hpos hshrink
            have hT'ne : T'.Nonempty := by
              have hβ'pos : (0 : ℝ) < (T'.card : ℝ) / (B'.card : ℝ) :=
                lt_of_lt_of_le (by linarith [hβpos] :
                  (0 : ℝ) < ((T.card : ℝ) / (B.card : ℝ)) / 4) hratio4
              have hT'pos : (0 : ℝ) < (T'.card : ℝ) :=
                card_pos_of_ratio_pos161 hβ'pos hB'posR
              exact Finset.card_pos.mp (by exact_mod_cast hT'pos)
            have hstepT : (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                ≤ (T'.card : ℝ) := by
              have hfacHalf : ((T.card : ℝ) / (B.card : ℝ)) * α0
                    * (radius160 Γ0 Γ / 2) / 2048
                  ≤ ((T.card : ℝ) / (B.card : ℝ)) * (radius160 Γ0 Γ / 2) / 4096 := by
                have hnn : (0 : ℝ) ≤ ((T.card : ℝ) / (B.card : ℝ))
                    * (radius160 Γ0 Γ / 2) := mul_nonneg hβnn hrpos.le
                have hle : ((T.card : ℝ) / (B.card : ℝ)) * α0
                      * (radius160 Γ0 Γ / 2) / 2048
                    ≤ (((T.card : ℝ) / (B.card : ℝ)) * (radius160 Γ0 Γ / 2))
                      * (1 / 4096) := by
                  have h1 : α0 / 2048 ≤ 1 / 4096 := by linarith [hα0le]
                  have h2 := mul_le_mul_of_nonneg_left h1 hnn
                  have e1 : ((T.card : ℝ) / (B.card : ℝ)) * α0
                        * (radius160 Γ0 Γ / 2) / 2048
                      = (((T.card : ℝ) / (B.card : ℝ)) * (radius160 Γ0 Γ / 2))
                        * (α0 / 2048) := by ring
                  rw [e1]; exact h2
                have e2 : (((T.card : ℝ) / (B.card : ℝ)) * (radius160 Γ0 Γ / 2))
                      * (1 / 4096)
                    = ((T.card : ℝ) / (B.card : ℝ)) * (radius160 Γ0 Γ / 2) / 4096 := by
                  ring
                rwa [e2] at hle
              calc (T.card : ℝ) * Real.exp (-(Y161 ℓ (s : ℝ)))
                  ≤ (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ)) * α0
                      * (radius160 Γ0 Γ / 2) / 2048) :=
                    mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
                _ ≤ (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ))
                      * (radius160 Γ0 Γ / 2) / 4096) :=
                    mul_le_mul_of_nonneg_left hfacHalf (Nat.cast_nonneg _)
                _ = (((T.card : ℝ) / (B.card : ℝ)) / 4)
                      * ((T.card : ℝ) * (radius160 Γ0 Γ / 2) / 1024) := by ring
                _ ≤ ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) :=
                    mul_le_mul hratio4 hshrink
                      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hrpos.le)
                        (by norm_num))
                      (by linarith [hβnn])
                _ = (T'.card : ℝ) := div_mul_cancel₀ _ hB'posR.ne'
            have hTfloor' := hTfloor_succ T' hstepT
            have hβinv' : βinit * (1 / 2 : ℝ) ^ (e + 2)
                ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
              calc βinit * (1 / 2 : ℝ) ^ (e + 2)
                  = (βinit * (1 / 2 : ℝ) ^ e) / 4 := by
                    rw [pow_add]; ring
                _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 4 := by linarith [hβinv]
                _ ≤ (T'.card : ℝ) / (B'.card : ℝ) := hratio4
            have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
              rw [hcard_insert Γ ψ hψ, hΓeq]; omega
            have hs1F : s + 1 ≤ F := by omega
            exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) (e + 2)
              (D + Y161 ℓ (s : ℝ))
              (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
              hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
        · -- Fuel exhaustion (`s = F`): cardinality at least `2ℓ + 2` forces
          -- the threshold `4 ≤ α₀·|M|`, hence the corrected Alt1 case and (via
          -- `terminal_at_fuel162`) the terminal bound; no recursion
          -- beyond fuel is needed.
          have hsEq : s = F := by omega
          have hsge : 1000 * (ℓ + 1) ^ 2 - 1 ≤ (s : ℝ) := by
            have hlt := Nat.lt_floor_add_one (1000 * (ℓ + 1) ^ 2)
            rw [← hFdef] at hlt
            have hsR : (s : ℝ) = (F : ℝ) := by rw [hsEq]
            linarith [hlt, hsR.le, hsR.ge]
          exact terminal_at_fuel162 hInv hTB hTT0 hTne
            (by rw [← hα0def]; exact hα0eq) hℓ1 hΓeq hsge hTfloor hDle
  have hInvInit : Inv161 Γ0 Γ0 Binit :=
    ⟨hΓ0dis, Finset.Subset.refl Γ0, dev0, hdev00,
      by rw [devBound161_self]; exact hdev0le, hAlignInit⟩
  have hfin := fuel F Γ0 Binit Tinit 0 0 (1000 * (ℓ + 1) ^ 2)
    (by omega) (by simp) (Nat.zero_le F) (by simp) hInvInit hTinitB
    hTinitT0 hTinitne (by simp [hβinitdef]) hInitFloor' (by simp)
  rw [hℓeq]
  exact hfin

/-! ## Part 5: budget (`budget162`) -/

/-- **Budget (`budget162`):** `E162 (log(2/α₀)) ≤ 363k` under exactly
the sub117 inputs of `budget161` (`hk88`, `hk2`, `hMdbl1`, `hlogMdbl`,
`α₀ ≥ 1/(34Mdbl⁴)`, `0 < α₀ ≤ 1/2`).  Since `E162 = E161` by
definition, this is `budget161` verbatim. -/
theorem budget162 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    E162 (Real.log (2 / α0)) ≤ 363 * k :=
  budget161 hk88 hk2 hMdbl1 hlogMdbl hαpos hα hα0le

end Erdos787Analytic.Sub168Iteration162
