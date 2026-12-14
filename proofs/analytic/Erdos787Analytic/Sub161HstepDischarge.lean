import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub160AlignedIteration

/-!
# Sub161: discharging `Hstep160`'s Alt1 mismatch via sub159

Scratch file only: `C:\Temp\opencode\sub161_hstep_discharge.lean`.

## What is integrated in-tree (checked by grep in `MidpointCount.lean`)

* `Sub159AlignedTrichotomy.sector_trichotomy159` (line 28465),
  `alt1_aligned159` (27274), `alt1_aligned159_eight` (27377),
  `sector159` (27505), `spec_trace159` (27749), `half_aligned159` (28090),
  `trace_align159`, `p40_ge_alpha159_of_card_sq_le`, `sum_rep40_cube_ge159`.
* `Sub149SectorIteration.budget149_ineq` (line 23115) and
  `Sub139GramBound.log_two_div_alpha_le_1050_139` (line 12887).
* `Sub40Midpoint.card_le_P40` (line 59): `S.card ≤ P40 S` (diagonal bound).

## The `Hstep160` mismatch, and the replacement made here

`Sub160AlignedIteration.Hstep160`'s Alt1 case is the `/8` form
`|T|²α|M|/8 ≤ P40 T` under the *current*-α uniformity.  Sub159 proves instead,
under the *fixed*-threshold uniformity `‖μ̂_T(ψ+ψ)‖ ≤ α₀|M|/4` and
`AlignInv159 dev` (sub159 form, `dev ≤ 1/8`) with `dev ≤ 1/8`, the corrected
form `|M||T|²(107α/256 − α₀/4) ≤ P40 T` (`alt1_aligned159`).  The `/8` form
follows from the corrected form iff `107α/256 − α₀/4 ≥ α/8`, i.e. iff
`75α/256 ≥ α₀/4`, i.e. iff `64α₀ ≤ 75α` (`alt1_aligned159_eight`).  When
`α ≤ 64α₀/75` we instead use the diagonal second form `|T| ≤ P40 T`
(`card_le_P40`, always true).  This is `Alt1a`/`Alt1b` in `Hstep161` below.

Two further mismatches flagged and corrected here:

* **Deviation budget.**  `sector_trichotomy159` needs `dev ≤ 1/8` at the
  state where it is applied (not `1/4`), and returns
  `AlignInv159 (dev+r)` at the successor.  With initial deviation
  `dev₀ ≤ 1/42` (Bohr radius `ρ₀ = 1/(42(|Γ₀|+1))`, `|Γ₀|` signed-sum terms:
  `‖ηb−1‖ ≤ |Γ₀|ρ₀ < 1/42` on `bohrSet Γ₀ ρ₀`) and step radii
  `rᵢ = radius160 Γ₀ Γᵢ/2 = ρ₀/2^{sᵢ+1}` (`sᵢ = |Γᵢ|−|Γ₀|`), the budget
  `devᵢ ≤ 1/42 + ρ₀(1 − 2^{-sᵢ}) ≤ 1/42 + ρ₀ ≤ 1/21 < 1/8` is maintained
  with no cap on `|Γ|`, since `Σᵢ rᵢ ≤ ρ₀`.  This budget is built into
  `Inv161` (existential `dev` with the `s`-dependent bound); in particular
  `Inv161` implies the sub159 alignment at some `dev ≤ 1/8` (hence also
  `≤ 1/4`), which is what the trichotomy consumes.  Note the two
  `AlignInv159`s in-tree are *different* predicates: sub159's
  (`∀ η ∈ signedSpan108 Γ, ∃ φ, ‖φ‖ = 1 ∧ ∀ y ∈ B, ‖ηy − φ‖ ≤ dev`) is the
  one used here, always written fully qualified; sub160's centre form
  (`∃ z, ∀ y ∈ B, ∀ η ∈ Γ, ‖ηy − ηz‖ ≤ dev`) is not used.
* **Shrinks.**  Sub159's sector/spec shrinks carry the extra radius factor:
  `|T|·m·r/256 ≤ |B''|` (sector also derived `β|B|α₀r/1024 ≤ |B''|`), and
  half gives `|T|r/1024 ≤ |B''|` with `β/4 ≤ β''` (not `|T|/2 ≤ |T''|`).
  With `rᵢ = ρ₀/2^{sᵢ+1}` the per-step log-loss is
  `log(1/βᵢ) + log(1/α₀) + log(1/rᵢ) + O(1)`.  Using the sharp β-floor
  `exp(−(ℓ+2s)) ≤ β` (spec `β/2`, half `β/4`: `β ≥ β_init·2^{−e}`,
  `e = #spec + 2·#half ≤ 2s`), the per-step loss
  `Y161 ℓ s = 40 + 3ℓ + 4s` satisfies
  `exp(−Y161 ℓ s) ≤ β·α₀·rᵢ/2048` at every state (proved below), and
  `Σ_{j<N} Y161 ℓ j = N(40+3ℓ) + 2N(N−1)`
  `≤ 2100000·(ℓ+1)⁴` for `N ≤ 1000(ℓ+1)²`, `ℓ ≥ 1` (the exact-sum form,
  not the crude `N·max Y`): `Loss161 ℓ := 2100000(ℓ+1)⁴`,
  `E161 ℓ := 4·Loss161 ℓ + ℓ + 5`, and `E161 ℓ ≤ 134400006·ℓ⁴`
  (`(ℓ+1)⁴ ≤ 16ℓ⁴`), so `budget149_ineq` (`C ≤ 1.4e9`) gives
  `budget161 : E161 (log(2/α₀)) ≤ 363k` under exactly the sub117 inputs.

## Deliverables

1. **`Hstep161`** (def, the sub159 trichotomy package restated at radius
   `r = radius160 Γ₀ Γ / 2` with `Inv161` maintenance) and
   **`hstep161_discharge : Hstep161`**, proved by direct application of
   `sector_trichotomy159` plus the `64α₀ ≤ 75α` case split (Alt1a corrected
   form / Alt1b diagonal).  No named step hypothesis remains.
2. **`iteration161`**: the sub160 fuel induction with `Inv161`, `hN161`
   (sub160's `hN160` with `Inv160` replaced by `Inv161`; still the isolated
   Sanders step-bound gap), `Y161/Loss161/E161`, sharp β-floor, and the
   Alt1a→first-form / Alt1b→second-form terminal conversion.  Conclusion:
   `|T₀|²exp(−E161)/8 ≤ P40 T₀ ∨ |T₀|exp(−E161) ≤ P40 T₀`.
3. **`budget161`**: `E161 (log(2/α₀)) ≤ 363k` under the sub117 inputs.

No incomplete-proof tokens are used.  The single remaining gap is
`hN161` (Sanders' step bound for the aligned process), isolated as a named
hypothesis exactly as `hN160` was in sub160.
-/

namespace Erdos787Analytic.Sub161HstepDischarge

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub146SectorSpec
open Erdos787Analytic.Sub160AlignedIteration

/-! ## Part 0: deviation budget, `Inv161`, successor maintenance -/

/-- Deviation budget at step count `s = |Γ| − |Γ₀|`:
`1/42 + ρ₀(1 − (1/2)^s)`.  At `s = 0` this is `1/42`; it increases by
exactly the step radius `radius160 Γ₀ Γ / 2 = ρ₀/2^{s+1}` per insert, and
is `≤ 1/42 + ρ₀ ≤ 1/21 < 1/8` always. -/
noncomputable def devBound161 {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : ℝ :=
  1 / 42 + rho0160 Γ0 * (1 - (1 / 2 : ℝ) ^ (Γ.card - Γ0.card))

/-- **Iteration invariant `Inv161`**: `Γ` dissociated, `Γ₀ ⊆ Γ`, and sub159
alignment `AlignInv159 dev Γ B` for some `dev` within the budget
`devBound161 Γ0 Γ` (in particular `dev ≤ 1/8`, so
`sector_trichotomy159` applies; no cap on `|Γ|`). -/
def Inv161 {p : ℕ} [Fact p.Prime] (Γ0 Γ : Finset (AddChar (ZMod p) ℂ))
    (B : Finset (ZMod p)) : Prop :=
  DissociatedSet Γ ∧ Γ0 ⊆ Γ ∧
    ∃ dev : ℝ, 0 ≤ dev ∧ dev ≤ devBound161 Γ0 Γ ∧
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B

/-- The deviation budget is always `≤ 1/8` (indeed `≤ 1/21`), since
`ρ₀ ≤ 1/42` and `0 ≤ 1 − (1/2)^s ≤ 1`. -/
theorem devBound161_le_eighth {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : devBound161 Γ0 Γ ≤ 1 / 8 := by
  unfold devBound161
  have hρnn : (0 : ℝ) ≤ rho0160 Γ0 := rho0160_nonneg Γ0
  have hρ42 : rho0160 Γ0 ≤ 1 / 42 := rho0160_le_one_div_42 Γ0
  have hpow1 : (1 / 2 : ℝ) ^ (Γ.card - Γ0.card) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Γ.card - Γ0.card) :=
    pow_nonneg (by norm_num) _
  have hmul : rho0160 Γ0 * (1 - (1 / 2 : ℝ) ^ (Γ.card - Γ0.card)) ≤ rho0160 Γ0 := by
    calc rho0160 Γ0 * (1 - (1 / 2 : ℝ) ^ (Γ.card - Γ0.card))
        ≤ rho0160 Γ0 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hpow0]) hρnn
      _ = rho0160 Γ0 := mul_one _
  linarith [hmul, hρ42]

/-- At step count `0` the budget is `1/42`. -/
theorem devBound161_self {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : devBound161 Γ0 Γ0 = 1 / 42 := by
  unfold devBound161
  simp

/-- **Budget successor:** inserting one character increases the budget by
exactly the step radius `radius160 Γ0 Γ / 2`. -/
theorem devBound161_insert {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ ∉ Γ) (hsub : Γ0 ⊆ Γ) :
    devBound161 Γ0 (insert ψ Γ) = devBound161 Γ0 Γ + radius160 Γ0 Γ / 2 := by
  have hcardΓ0 : Γ0.card ≤ Γ.card := Finset.card_le_card hsub
  have hdiff : (insert ψ Γ).card - Γ0.card = (Γ.card - Γ0.card) + 1 := by
    rw [Finset.card_insert_of_notMem hψ]; omega
  unfold devBound161 radius160
  rw [hdiff, pow_succ]
  have hpow2 : ((2 : ℝ) ^ (Γ.card - Γ0.card)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hpowinv : ((1 / 2 : ℝ)) ^ (Γ.card - Γ0.card)
      = ((2 : ℝ) ^ (Γ.card - Γ0.card))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hpowinv]
  field_simp
  ring

/-- **`Inv161` successor maintenance.**  From alignment at deviation `dev`
within budget, dissociativity of the insert, and sub159 alignment at
`dev + radius160 Γ0 Γ / 2` on `B'` (the trichotomy's
`AlignInv159 (dev+r)` clause at `r = radius160 Γ0 Γ / 2`), the successor
state satisfies `Inv161`. -/
theorem inv161_insert {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {B' : Finset (ZMod p)}
    {ψ : AddChar (ZMod p) ℂ} {dev : ℝ}
    (hsub : Γ0 ⊆ Γ) (hdev0 : 0 ≤ dev) (hdevbound : dev ≤ devBound161 Γ0 Γ)
    (hdis : DissociatedSet (insert ψ Γ)) (hψΓ : ψ ∉ Γ)
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159
      (dev + radius160 Γ0 Γ / 2) (insert ψ Γ) B') :
    Inv161 Γ0 (insert ψ Γ) B' := by
  refine ⟨hdis, hsub.trans (Finset.subset_insert ψ Γ), dev + radius160 Γ0 Γ / 2, ?_,
    ?_, hAlign⟩
  · have hrnn : (0 : ℝ) ≤ radius160 Γ0 Γ / 2 := by
      have h := radius160_nonneg Γ0 Γ; linarith
    linarith [hdev0, hrnn]
  · rw [devBound161_insert hψΓ hsub]
    have hrnn : (0 : ℝ) ≤ radius160 Γ0 Γ / 2 := by
      have h := radius160_nonneg Γ0 Γ; linarith
    linarith [hdevbound, hrnn]

/-- Extracting the deviation from `Inv161`: some `dev ∈ [0, 1/8]` within
budget, with sub159 alignment. -/
theorem inv161_dev {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)}
    (hInv : Inv161 Γ0 Γ B) :
    DissociatedSet Γ ∧ Γ0 ⊆ Γ ∧ ∃ dev : ℝ, 0 ≤ dev ∧ dev ≤ 1 / 8 ∧
      dev ≤ devBound161 Γ0 Γ ∧
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B := by
  obtain ⟨hdis, hsub, dev, hdev0, hdevbound, hAlign⟩ := hInv
  exact ⟨hdis, hsub, dev, hdev0,
    le_trans hdevbound (devBound161_le_eighth Γ0 Γ), hdevbound, hAlign⟩

/-! ## Part 1: `Hstep161` and its discharge from `sector_trichotomy159` -/

/-- **Named step statement `Hstep161`** (the sub159
`sector_trichotomy159` package, restated at step radius
`r = radius160 Γ0 Γ / 2`, with `Inv161` maintenance replacing the raw
`AlignInv159 (dev+r)` clause): at every budget-aligned state
(dissociated `Γ`, `Γ0 ⊆ Γ`, `dev` within `devBound161`, sub159 alignment,
`T ⊆ B`, `T ⊆ T0`, `T` nonempty, `β ≤ 1/2`, `α0 = |T0|/p ≤ 1/2`), one of:

* **Alt1a** (corrected form, from `alt1_aligned159`):
  `|M||T|²(107α/256 − α0/4) ≤ P40 T`;
* **Alt1b** (diagonal, from `card_le_P40`):
  `α ≤ 64α0/75 ∧ |T| ≤ P40 T`;
* **Sector / Spec / Half**: sub159's `sector159`/`spec_trace159`/
  `half_aligned159` data verbatim at radius `r`, plus `Inv161` at
  `insert ψ Γ` and dissociativity of the insert.

This replaces `Hstep160`'s Alt1 `/8` form (which needs `64α0 ≤ 75α`, see
`alt1_aligned159_eight`) and its radius-`1/2` shrinks (which sub159 does
not supply; the shrinks here carry the factor `r`). -/
def Hstep161 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], Odd p →
    ∀ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (Γ : Finset (AddChar (ZMod p) ℂ))
      (B T T0 : Finset (ZMod p)) (dev : ℝ),
    DissociatedSet Γ → Γ0 ⊆ Γ →
    0 ≤ dev → dev ≤ devBound161 Γ0 Γ →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B →
    T ⊆ B → T ⊆ T0 → T.Nonempty →
    ((T.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    (((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4) ≤
      ((P40 T : ℕ) : ℝ))
    ∨ (((T.card : ℝ) / (p : ℝ)) ≤ 64 * ((T0.card : ℝ) / (p : ℝ)) / 75 ∧
        (T.card : ℝ) ≤ ((P40 T : ℕ) : ℝ))
    ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ0 ∉ signedSpan108 Γ ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
          ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        ‖fourierCoeff (densityOfSubset B) ψ0‖ ≤
          ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4 ∧
        B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} (radius160 Γ0 Γ / 2)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (radius160 Γ0 Γ / 2)) ∧
        T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 16)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) *
            (1 + (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)) / 64)
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (T.card : ℝ) *
            ‖fourierCoeff (densityOfSubset T) ψ0‖ * (radius160 Γ0 Γ / 2) / 256
          ≤ (B''.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * ((T0.card : ℝ) / (p : ℝ))
            * (radius160 Γ0 Γ / 2) / 1024
          ≤ (B''.card : ℝ) ∧
        ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv161 Γ0 (insert ψ0 Γ) B'' ∧
        DissociatedSet (insert ψ0 Γ))
    ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
        ψ0 ∉ signedSpan108 Γ ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
          ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
        (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)) / 16 <
          ‖fourierCoeff (densityOfSubset B) ψ0‖ ∧
        ((1 / 8 : ℝ) < ‖fourierCoeff (densityOfSubset B) ψ0‖ ∨
          ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) < 2) ∧
        ψ0 ∈ spec146 B
          (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 16) ∧
        B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0} (radius160 Γ0 Γ / 2)) ∧
        T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0} (radius160 Γ0 Γ / 2)) ∧
        T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
        ((T.card : ℝ) / (B.card : ℝ)) *
            ((1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4) /
              (1 + ‖fourierCoeff (densityOfSubset B) ψ0‖))
          ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
        (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
        (T.card : ℝ) *
            ‖fourierCoeff (densityOfSubset T) ψ0‖ * (radius160 Γ0 Γ / 2) / 256
          ≤ (B''.card : ℝ) ∧
        ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv161 Γ0 (insert ψ0 Γ) B'' ∧
        DissociatedSet (insert ψ0 Γ))
    ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
        ψ ∉ signedSpan108 Γ ∧ ψ + ψ ∈ signedSpan108 Γ ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
          ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ∧
        ((signedSpan108 Γ).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) < 4 ∧
        ‖w‖ = 1 ∧
        B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
        (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))) ∧
        (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))) ∧
        (((∀ y ∈ B'', ‖ψ y - w‖ ≤ dev) ∧
            (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
          ((∀ y ∈ B'', ‖ψ y + w‖ ≤ dev) ∧
            (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
        (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
        (((T.card : ℝ) / (B.card : ℝ)) *
            ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
          ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
        ((T.card : ℝ) * (radius160 Γ0 Γ / 2) / 1024 ≤ (B''.card : ℝ)) ∧
        ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv161 Γ0 (insert ψ Γ) B'' ∧
        DissociatedSet (insert ψ Γ))

/-- **`hstep161_discharge`: `Hstep161` is proved.**  Direct application of
in-tree `sector_trichotomy159` at `dev`, `r = radius160 Γ0 Γ / 2`,
`α0 = |T0|/p`, plus: Alt1 split on `64α0 ≤ 75α` into Alt1a (corrected form
verbatim) / Alt1b (`α ≤ 64α0/75` and diagonal `|T| ≤ P40 T` from
`card_le_P40`); successor `Inv161` from the trichotomy's
`AlignInv159 (dev+r)` + dissociativity via `inv161_insert`. -/
theorem hstep161_discharge : Hstep161 := by
  intro p _inst _hpodd Γ0 Γ B T T0 dev hΓdis hΓ0sub hdev0 hdevbound hAlign
    hsub hTT0 hTne hβle hα0le
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0ne : T0.Nonempty := hTne.mono hTT0
  have hα0pos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := by
    have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hT0ne
    exact div_pos hT0posR hpposR
  have hαle : (T.card : ℝ) / (p : ℝ) ≤ (T0.card : ℝ) / (p : ℝ) :=
    (div_le_div_iff_of_pos_right hpposR).mpr
      (by exact_mod_cast Finset.card_le_card hTT0)
  have hdev8 : dev ≤ 1 / 8 := le_trans hdevbound (devBound161_le_eighth Γ0 Γ)
  have hrpos : (0 : ℝ) < radius160 Γ0 Γ / 2 := by
    have h := radius160_pos Γ0 Γ; linarith
  have hr2 : radius160 Γ0 Γ / 2 ≤ 1 / 2 := by
    have h1 : radius160 Γ0 Γ ≤ rho0160 Γ0 := radius160_le_rho0 Γ0 Γ
    have h2 : rho0160 Γ0 ≤ 1 / 42 := rho0160_le_one_div_42 Γ0
    linarith [h1, h2]
  have hψΓ_of : ∀ {ψ0 : AddChar (ZMod p) ℂ}, ψ0 ∉ signedSpan108 Γ → ψ0 ∉ Γ :=
    fun hψ0 hψ0Γ => hψ0
      (Erdos787Analytic.Sub143TracedTrichotomy.subset_signedSpan108143 Γ hψ0Γ)
  obtain htri := Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159
    (Γ := Γ) (dev := dev) (r := radius160 Γ0 Γ / 2)
    (α0 := (T0.card : ℝ) / (p : ℝ)) (T := T) (B := B)
    hΓdis hAlign hdev0 hdev8 hsub hTne hrpos hr2 hα0pos hα0le hαle hβle
  rcases htri with halt1 | hSec | hSpec | hHalf
  · by_cases h64 : 64 * ((T0.card : ℝ) / (p : ℝ))
        ≤ 75 * ((T.card : ℝ) / (p : ℝ))
    · exact Or.inl halt1
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · have hlt : 75 * ((T.card : ℝ) / (p : ℝ))
            < 64 * ((T0.card : ℝ) / (p : ℝ)) := not_le.mp h64
        linarith [hlt]
      · exact_mod_cast card_le_P40 T
  · obtain ⟨ψ0, T'', B'', z, hψ0, htrig, hBsmall, hB''eq, hT''eq, hT''sub,
      hB''sub, hT''B'', hβinc, hβincq0, hshrinkm, hshrinkα0r, hPle, hAlign',
      hdis'⟩ := hSec
    have hInv' : Inv161 Γ0 (insert ψ0 Γ) B'' :=
      inv161_insert hΓ0sub hdev0 hdevbound hdis' (hψΓ_of hψ0) hAlign'
    exact Or.inr (Or.inr (Or.inl ⟨ψ0, T'', B'', z, hψ0, htrig, hBsmall, hB''eq,
      hT''eq, hT''sub, hB''sub, hT''B'', hβinc, hβincq0, hshrinkm, hshrinkα0r,
      hPle, hInv', hdis'⟩))
  · obtain ⟨ψ0, T'', B'', z, hψ0, htrig, hq16, hspecOr, hmem, hB''eq, hT''eq,
      hT''sub, hB''sub, hT''B'', hratioΛ, hratiohalf, hshrink, hPle, hAlign',
      hdis'⟩ := hSpec
    have hInv' : Inv161 Γ0 (insert ψ0 Γ) B'' :=
      inv161_insert hΓ0sub hdev0 hdevbound hdis' (hψΓ_of hψ0) hAlign'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ0, T'', B'', z, hψ0, htrig, hq16,
      hspecOr, hmem, hB''eq, hT''eq, hT''sub, hB''sub, hT''B'', hratioΛ,
      hratiohalf, hshrink, hPle, hInv', hdis'⟩)))
  · obtain ⟨ψ, B'', T'', z, w, hψ, h2ψ, hmgt, hMα4, hq04, hw1, hB''sub,
      hT''sub, hT''B'', hB''trace, hT''trace, hside, hratio4, hratio_imp,
      hshrink, hPle, hAlign', hdis'⟩ := hHalf
    have hInv' : Inv161 Γ0 (insert ψ Γ) B'' :=
      inv161_insert hΓ0sub hdev0 hdevbound hdis' (hψΓ_of hψ) hAlign'
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, B'', T'', z, w, hψ, h2ψ, hmgt,
      hMα4, hq04, hw1, hB''sub, hT''sub, hT''B'', hB''trace, hT''trace, hside,
      hratio4, hratio_imp, hshrink, hPle, hInv', hdis'⟩)))

/-! ## Part 2a: loss functions, exact-sum bound, per-step factors, stops -/

/-- Per-step log-loss `Y161 ℓ s = 40 + 3ℓ + 4s` (clamping
`log(1/β) + log(1/α₀) + log(1/rₛ) + log 2048` with the sharp β-floor
`log(1/β) ≤ ℓ + 2s`, `log(1/rₛ) ≤ ℓ + s + O(1)`). -/
noncomputable def Y161 (ℓ i : ℝ) : ℝ := 40 + 3 * ℓ + 4 * i

/-- Total loss `Loss161 ℓ = 2100000·(ℓ+1)⁴` (exact-sum bound below). -/
noncomputable def Loss161 (ℓ : ℝ) : ℝ := 2100000 * (ℓ + 1) ^ 4

/-- Terminal exponent `E161 = 4·Loss161 + ℓ + 5`. -/
noncomputable def E161 (ℓ : ℝ) : ℝ := 4 * Loss161 ℓ + ℓ + 5

/-- Nat fuel bound `⌊1000(ℓ+1)²⌋₊` (the `hN161` bound, Nat form). -/
noncomputable def fuelNat161 (ℓ : ℝ) : ℕ := ⌊1000 * (ℓ + 1) ^ 2⌋₊

theorem Y161_nonneg {ℓ i : ℝ} (hℓ : 0 ≤ ℓ) (hi : 0 ≤ i) : 0 ≤ Y161 ℓ i := by
  unfold Y161; linarith

theorem Loss161_nonneg (ℓ : ℝ) : 0 ≤ Loss161 ℓ := by
  unfold Loss161; positivity

/-- **Exact-sum loss bound (`D_le_Loss161_of`).**  Accumulated loss in exact
sum form `D ≤ 1000(ℓ+1)² + s(40+3ℓ) + 2s(s−1)` (i.e.
`1000(ℓ+1)² + Σ_{j<s} Y161 ℓ j`) with `s ≤ 1000(ℓ+1)²`, `ℓ ≥ 1`, implies
`D ≤ Loss161 ℓ = 2100000(ℓ+1)⁴`: the three pieces are
`≤ 1000(ℓ+1)⁴`, `≤ 43000(ℓ+1)⁴`, `≤ 2000000(ℓ+1)⁴`. -/
theorem D_le_Loss161_of {ℓ s D : ℝ}
    (hℓ : 1 ≤ ℓ) (hsnn : 0 ≤ s) (hs : s ≤ 1000 * (ℓ + 1) ^ 2)
    (hD : D ≤ 1000 * (ℓ + 1) ^ 2 + s * (40 + 3 * ℓ) + 2 * s * (s - 1)) :
    D ≤ Loss161 ℓ := by
  have hXnn : (0 : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 := by positivity
  have hAnn : (0 : ℝ) ≤ 40 + 3 * ℓ := by linarith
  have hA : 40 + 3 * ℓ ≤ 43 * (ℓ + 1) ^ 2 := by nlinarith [sq_nonneg ℓ, hℓ]
  have hsA : s * (40 + 3 * ℓ)
      ≤ (1000 * (ℓ + 1) ^ 2) * (43 * (ℓ + 1) ^ 2) :=
    mul_le_mul hs hA hAnn hXnn
  have hs1 : s * (s - 1) ≤ s * s :=
    mul_le_mul_of_nonneg_left (by linarith) hsnn
  have hss : s * s ≤ (1000 * (ℓ + 1) ^ 2) * (1000 * (ℓ + 1) ^ 2) :=
    mul_le_mul hs hs hsnn hXnn
  have hs2 : 2 * s * (s - 1) ≤ 2000000 * (ℓ + 1) ^ 4 := by
    have h1 : 2 * s * (s - 1) ≤ 2 * (s * s) := by linarith [hs1]
    have h2 : 2 * (s * s) ≤ 2 * ((1000 * (ℓ + 1) ^ 2) * (1000 * (ℓ + 1) ^ 2)) := by
      linarith [hss]
    have heq : 2 * ((1000 * (ℓ + 1) ^ 2) * (1000 * (ℓ + 1) ^ 2))
        = 2000000 * (ℓ + 1) ^ 4 := by ring
    linarith [h1, h2, heq.le]
  have hinit : 1000 * (ℓ + 1) ^ 2 ≤ 1000 * (ℓ + 1) ^ 4 := by
    have hpow : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 4 := by
      have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ ℓ + 1 by linarith)
        (show 2 ≤ 4 by norm_num)
      simpa using h
    linarith [hpow]
  unfold Loss161
  nlinarith [hsA, hs2, hinit, hD]

/-- Radius factor: `exp(−(40+ℓ+2s)) ≤ radius160 Γ₀ Γ / 4096` where
`s = |Γ| − |Γ₀|`, given `|Γ₀| ≤ 8ℓ`, `ℓ ≥ 1`.  (Via
`exp(40+ℓ+2s) ≥ 1548288·exp ℓ·exp s ≥ 172032(|Γ₀|+1)·2^s`:
`exp 40 ≥ 2^40`, `|Γ₀|+1 ≤ 9exp ℓ`, `2^s ≤ exp s`.) -/
theorem exp_neg_add_le_radius161 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {ℓ : ℝ} {s : ℕ}
    (hℓ : 1 ≤ ℓ) (hΓ0 : (Γ0.card : ℝ) ≤ 8 * ℓ)
    (hs : Γ.card - Γ0.card = s) :
    Real.exp (-(40 + ℓ + 2 * (s : ℝ))) ≤ radius160 Γ0 Γ / 4096 := by
  have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hknn : (0 : ℝ) ≤ (Γ0.card : ℝ) := Nat.cast_nonneg _
  have hexpℓ : ℓ ≤ Real.exp ℓ := by
    have h := Real.add_one_le_exp ℓ; linarith
  have hk9 : (Γ0.card : ℝ) + 1 ≤ 9 * Real.exp ℓ := by
    have h1 : (Γ0.card : ℝ) + 1 ≤ 9 * ℓ := by linarith [hΓ0, hℓ]
    have h2 : 9 * ℓ ≤ 9 * Real.exp ℓ :=
      mul_le_mul_of_nonneg_left hexpℓ (by norm_num)
    linarith [h1, h2]
  have hexp40 : (172032 * 9 : ℝ) ≤ Real.exp 40 := by
    have h := exp_nat_ge_two_pow160 40
    norm_num at h
    refine le_trans (by norm_num : (172032 * 9 : ℝ) ≤ 1099511627776) h
  have h2s : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := exp_nat_ge_two_pow160 s
  have hexpsle : Real.exp (s : ℝ) ≤ Real.exp (2 * (s : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [hsnn])
  have hkey : 172032 * ((Γ0.card : ℝ) + 1) * (2 : ℝ) ^ s
      ≤ Real.exp (40 + ℓ + 2 * (s : ℝ)) := by
    calc 172032 * ((Γ0.card : ℝ) + 1) * (2 : ℝ) ^ s
        ≤ (172032 * (9 * Real.exp ℓ)) * Real.exp (s : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk9 (by norm_num)) h2s
            (pow_nonneg (by norm_num) _) (by positivity)
      _ = (172032 * 9) * Real.exp ℓ * Real.exp (s : ℝ) := by ring
      _ ≤ Real.exp 40 * Real.exp ℓ * Real.exp (2 * (s : ℝ)) := by
          have h1 : (172032 * 9 : ℝ) * Real.exp ℓ
              ≤ Real.exp 40 * Real.exp ℓ :=
            mul_le_mul_of_nonneg_right hexp40 (Real.exp_pos _).le
          exact mul_le_mul h1 hexpsle (Real.exp_pos _).le (by positivity)
      _ = Real.exp (40 + ℓ + 2 * (s : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hpos : (0 : ℝ) < 172032 * ((Γ0.card : ℝ) + 1) * (2 : ℝ) ^ s := by
    have h1 : (0 : ℝ) < (Γ0.card : ℝ) + 1 := by linarith [hknn]
    positivity
  have heqrad : radius160 Γ0 Γ / 4096
      = (172032 * ((Γ0.card : ℝ) + 1) * (2 : ℝ) ^ s)⁻¹ := by
    unfold radius160 rho0160
    rw [hs]
    have h1 : ((2 : ℝ) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (42 : ℝ) * ((Γ0.card : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [heqrad, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hkey

/-- **Unified per-step factor (`exp_neg_Y161_le_beta_alpha0_radius161`):**
`exp(−Y161 ℓ s) ≤ β·α₀·radius160 Γ₀ Γ / 4096
= β·α₀·rₛ/2048` (with `rₛ = radius160 Γ₀ Γ / 2`), from the sharp β-floor
`exp(−(ℓ+2s)) ≤ β` and `exp(−ℓ) ≤ α₀`.  Covers sector (`β·α₀·r/1024`
shrink), spec (`(β/2)·(|T|α₀r/1024)`) and half (`(β/4)·(|T|r/1024)`,
using `α₀ ≤ 1/2`) in `iteration161`. -/
theorem exp_neg_Y161_le_beta_alpha0_radius161 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {ℓ s β α0 : ℝ} {sn : ℕ}
    (hℓ : 1 ≤ ℓ) (hΓ0 : (Γ0.card : ℝ) ≤ 8 * ℓ)
    (hs : Γ.card - Γ0.card = sn) (hseq : s = (sn : ℝ))
    (hβ : Real.exp (-(ℓ + 2 * s)) ≤ β) (hα0exp : Real.exp (-ℓ) ≤ α0)
    (hβnn : 0 ≤ β) (hα0nn : 0 ≤ α0) :
    Real.exp (-(Y161 ℓ s)) ≤ β * α0 * radius160 Γ0 Γ / 4096 := by
  have hrad : Real.exp (-(40 + ℓ + 2 * s)) ≤ radius160 Γ0 Γ / 4096 := by
    rw [hseq]
    exact exp_neg_add_le_radius161 hℓ hΓ0 hs
  have e : Real.exp (-(Y161 ℓ s))
      = Real.exp (-(ℓ + 2 * s)) * Real.exp (-ℓ) * Real.exp (-(40 + ℓ + 2 * s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Y161; ring
  have h1 : Real.exp (-(ℓ + 2 * s)) * Real.exp (-ℓ) * Real.exp (-(40 + ℓ + 2 * s))
      ≤ β * α0 * (radius160 Γ0 Γ / 4096) :=
    mul_le_mul (mul_le_mul hβ hα0exp (Real.exp_pos _).le hβnn) hrad
      (Real.exp_pos _).le (mul_nonneg hβnn hα0nn)
  rw [e]
  have heq : β * α0 * (radius160 Γ0 Γ / 4096) = β * α0 * radius160 Γ0 Γ / 4096 := by
    ring
  rwa [heq] at h1

/-- **Dense/second stop (`second_stop161`).** -/
theorem second_stop161 {p : ℕ} [Fact p.Prime]
    {T0 Ti : Finset (ZMod p)} {D E : ℝ}
    (hTsub : Ti ⊆ T0)
    (hTfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Ti.card : ℝ))
    (hDE : D ≤ E) :
    (T0.card : ℝ) * Real.exp (-E) ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hP40mono : ((P40 Ti : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTsub
  calc (T0.card : ℝ) * Real.exp (-E)
      ≤ (T0.card : ℝ) * Real.exp (-D) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hDE]))
          (Nat.cast_nonneg _)
    _ ≤ (Ti.card : ℝ) := hTfloor
    _ ≤ ((P40 Ti : ℕ) : ℝ) := by exact_mod_cast card_le_P40 Ti
    _ ≤ ((P40 T0 : ℕ) : ℝ) := hP40mono

/-- **Alt1 stop, first form (`alt1_stop161`):** from
`|T₀|exp(−D) ≤ |Tᵢ|`, `α₀ = 2exp(−ℓ)`, `3D + ℓ ≤ E`, and
`|Tᵢ|²αᵢ/8 ≤ P40 Tᵢ`: `|T₀|²exp(−E)/8 ≤ P40 T₀`. -/
theorem alt1_stop161 {p : ℕ} [Fact p.Prime]
    {T0 Ti : Finset (ZMod p)} {ℓ D E : ℝ}
    (hTsub : Ti ⊆ T0)
    (hα0eq : ((T0.card : ℝ) / (p : ℝ)) = 2 * Real.exp (-ℓ))
    (hTfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Ti.card : ℝ))
    (hE : 3 * D + ℓ ≤ E)
    (halt1 : (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ)) / 8
      ≤ ((P40 Ti : ℕ) : ℝ)) :
    (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8 ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hαge : ((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D) ≤ (Ti.card : ℝ) / (p : ℝ) := by
    have h1 : ((T0.card : ℝ) * Real.exp (-D)) / (p : ℝ) ≤ (Ti.card : ℝ) / (p : ℝ) :=
      (div_le_div_iff_of_pos_right hpposR).mpr hTfloor
    have e : ((T0.card : ℝ) * Real.exp (-D)) / (p : ℝ)
        = ((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D) := by ring
    rwa [e] at h1
  have hT2 : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) ≤ (Ti.card : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hTfloor 2
    have e : ((T0.card : ℝ) * Real.exp (-D)) ^ 2
        = (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) := by
      have e2 : (Real.exp (-D)) ^ 2 = Real.exp (-(2 * D)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, e2]
    rwa [e] at h1
  have hprod : ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))
      ≤ (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ)) :=
    mul_le_mul hT2 hαge (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpposR.le)
      (Real.exp_pos _).le) (sq_nonneg _)
  have htarget : (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8
      ≤ (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))) / 8 := by
    rw [hα0eq]
    have eexp : Real.exp (-(2 * D)) * Real.exp (-ℓ) * Real.exp (-D)
        = Real.exp (-(3 * D + ℓ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-E) ≤ Real.exp (-(3 * D + ℓ)) :=
      Real.exp_le_exp.mpr (by linarith [hE])
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((T0.card : ℝ)))
    have e2 : (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
          * ((2 * Real.exp (-ℓ)) * Real.exp (-D))) / 8
        = ((T0.card : ℝ) ^ 2 * Real.exp (-(3 * D + ℓ))) / 4 := by
      have e3 : ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
            * ((2 * Real.exp (-ℓ)) * Real.exp (-D))
          = (T0.card : ℝ) ^ 2 * (Real.exp (-(2 * D)) * Real.exp (-ℓ) * Real.exp (-D)) * 2 := by
        ring
      rw [e3, eexp]; ring
    rw [e2]
    have hBnn : (0 : ℝ) ≤ (T0.card : ℝ) ^ 2 * Real.exp (-(3 * D + ℓ)) := by positivity
    linarith [hmul, hBnn]
  have hP40mono : ((P40 Ti : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTsub
  calc (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8
      ≤ (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))) / 8 := htarget
    _ ≤ ((Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))) / 8 := by linarith [hprod]
    _ ≤ ((P40 Ti : ℕ) : ℝ) := halt1
    _ ≤ ((P40 T0 : ℕ) : ℝ) := hP40mono

/-- **Alt1a conversion (`eight_le_of_corrected161`):** under
`64α₀ ≤ 75α` the corrected form `|M||T|²(107α/256 − α₀/4) ≤ P40 T`
implies `|T|²α/8 ≤ P40 T` (bracket `≥ α/8`, `|M| ≥ 1`).  This is the
`alt1_aligned159_eight` conversion, at the level of the corrected
inequality itself. -/
theorem eight_le_of_corrected161 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T T0 : Finset (ZMod p)}
    (hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ))
    (h64 : 64 * ((T0.card : ℝ) / (p : ℝ)) ≤ 75 * ((T.card : ℝ) / (p : ℝ)))
    (hcorr : ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 T : ℕ) : ℝ)) :
    (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8 ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hαnn : (0 : ℝ) ≤ (T.card : ℝ) / (p : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpposR.le
  have hbracket : (T.card : ℝ) / (p : ℝ) / 8
      ≤ 107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4 := by
    linarith [h64]
  have hfacnn : (0 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 : ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2
        * ((T.card : ℝ) / (p : ℝ) / 8)
      ≤ ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2
        * (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4) :=
    mul_le_mul_of_nonneg_left hbracket hfacnn
  have hbase : (0 : ℝ) ≤ (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hαnn) (by norm_num)
  have h2 : (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8
      ≤ ((signedSpan108 Γ).card : ℝ)
        * ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8) := by
    calc (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8
        = 1 * ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8) := (one_mul _).symm
      _ ≤ ((signedSpan108 Γ).card : ℝ)
          * ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8) :=
          mul_le_mul_of_nonneg_right hM1 hbase
  have e : ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2
        * ((T.card : ℝ) / (p : ℝ) / 8)
      = ((signedSpan108 Γ).card : ℝ)
        * ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) / 8) := by ring
  rw [e] at h1
  linarith [hcorr, h1, h2]

/-- Positive ratio with positive denominator has positive numerator
(used for successor `T'` nonemptiness from the β-ratio bounds). -/
theorem card_pos_of_ratio_pos161 {p : ℕ} {T B : Finset (ZMod p)}
    (h : (0 : ℝ) < (T.card : ℝ) / (B.card : ℝ)) (hB : (0 : ℝ) < (B.card : ℝ)) :
    (0 : ℝ) < (T.card : ℝ) := by
  have hmul := mul_pos h hB
  rwa [div_mul_cancel₀ _ hB.ne'] at hmul

/-! ## Part 2b: the aligned iteration (`iteration161`) -/

set_option maxHeartbeats 1600000 in
/-- **Aligned iteration (`iteration161`).**  Fuel induction on
`m = fuelNat161 ℓ − s` (every step inserts; at fuel exhaustion Alt1 is
forced by `hN161` applied to a hypothetical insert successor), with the
step supplied by the *proved* `hstep161_discharge` (no named step
hypothesis).  Deviation budget: `dev ≤ devBound161 Γ0 Γ ≤ 1/8` is carried
by `Inv161` and increases by `radius160 Γ0 Γ / 2` per insert (no cap on
`|Γ|`; `Σᵢ radius160/2 ≤ ρ₀`).  β-floor invariant (sharp):
`βinit·(1/2)^e ≤ β`, `e = #spec + 2·#half ≤ 2s`, giving
`exp(−(ℓ+2s)) ≤ β`.  Terminal conversions: Alt1a + `64α₀ ≤ 75α` →
first form (`eight_le_of_corrected161` + `alt1_stop161`); Alt1b (and
Alt1a with `α < 64α₀/75`) → second form (`second_stop161`, diagonal
`card_le_P40` inside).  Conditional on `hN161` (sub160's `hN160` with
`Inv160` replaced by `Inv161` — the isolated Sanders step-bound gap).
Conclusion: `|T₀|²exp(−E161 ℓ)/8 ≤ P40 T₀ ∨ |T₀|exp(−E161 ℓ) ≤ P40 T₀`
with `ℓ = ℓ160 T0 = log(2/α₀)`. -/
theorem iteration161 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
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
      ≤ (Tinit.card : ℝ))
    (hN161 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Inv161 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (ℓ160 T0 + 1) ^ 2) :
    ((T0.card : ℝ) ^ 2 * Real.exp (-(E161 (ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(E161 (ℓ160 T0))) ≤ ((P40 T0 : ℕ) : ℝ)) := by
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
  -- Successor step count bound from `hN161` (any insert successor).
  have hs1F_of : ∀ (Γ' : Finset (AddChar (ZMod p) ℂ)) (B' T' : Finset (ZMod p))
      (s : ℕ), Γ'.card = Γ0.card + (s + 1) → Inv161 Γ0 Γ' B' → T' ⊆ B' →
      T' ⊆ T0 → T'.Nonempty → s + 1 ≤ F := by
    intro Γ' B' T' s hcard hInv hTB hTT0 hTne
    have hs1R : ((s + 1 : ℕ) : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
      hN161 Γ' B' T' (s + 1) hcard hInv hTB hTT0 hTne
    exact (Nat.le_floor_iff (by positivity)).mpr hs1R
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
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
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
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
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
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
          exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) (e + 2)
            (D + Y161 ℓ (s : ℝ))
            (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
            hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
  have hInvInit : Inv161 Γ0 Γ0 Binit :=
    ⟨hΓ0dis, Finset.Subset.refl Γ0, dev0, hdev00,
      by rw [devBound161_self]; exact hdev0le, hAlignInit⟩
  have hfin := fuel F Γ0 Binit Tinit 0 0 (1000 * (ℓ + 1) ^ 2)
    (by omega) (by simp) (Nat.zero_le F) (by simp) hInvInit hTinitB
    hTinitT0 hTinitne (by simp [hβinitdef]) hInitFloor' (by simp)
  rwa [hℓeq]

/-! ## Part 3: budget (`budget161`, no `hlogp`) -/

/-- **Budget (`budget161`):** `E161 (log(2/α₀)) ≤ 363k` under exactly the
sub117 inputs (`hk88`, `hk2`, `hMdbl1`, `hlogMdbl`, `α₀ ≥ 1/(34Mdbl⁴)`,
`0 < α₀ ≤ 1/2`).  **No `hlogp` hypothesis.**  Proof: `ℓ ≥ 1`,
`(ℓ+1)⁴ ≤ 16ℓ⁴`, `ℓ + 5 ≤ 6ℓ⁴`, so `E161 ℓ ≤ 134400006·ℓ⁴`, and
sub149's in-tree `budget149_ineq` (`C ≤ 1.4e9`) gives `≤ 363k`. -/
theorem budget161 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    E161 (Real.log (2 / α0)) ≤ 363 * k := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := by
    have h := one_le_pow₀ hℓ1 (n := 4)
    exact h
  have hℓle : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : E161 ℓ ≤ 134400006 * ℓ ^ 4 := by
    unfold E161 Loss161
    nlinarith [hpow4, hℓ4ge1, hℓle]
  refine le_trans hEle ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

end Erdos787Analytic.Sub161HstepDischarge
