import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub183HmcardHunif
import Erdos787Analytic.Sub162FuelBound

/-!
# Sub186: init-pair β-midpoint bound directly from Alt1 (bypassing Sub110 route)

Scratch file only: `C:\Temp\opencode\sub186_alt1_init.lean`.

## Verbatim identifications (task step 1)

* `sector_trichotomy159` (MidpointCount.lean 28465-28546, namespace
  `Sub159AlignedTrichotomy`): with `M = signedSpan108 Γ`,
  **α = |T|/p ambient** (the factor `107 * (|T|/p) / 256`), **α0 is a free
  fixed parameter** constrained only by `0 < α0 ≤ 1/2` and `|T|/p ≤ α0`
  (`hαle`); `β = |T|/|B|` occurs only in the sector/spec/half disjuncts and
  in the hypothesis `_hβle : β ≤ 1/2`.  Alt1 is
  `|M|·|T|²·(107α/256 − α0/4) ≤ P40 T` (exact form; the `/8` form needs
  `64α0 ≤ 75α`, `alt1_aligned159_eight`).  In Sub161's usage
  `α0 := |T0|/p`; in Sub162's threshold usage `α0` is arbitrary.
  `alt1_aligned159` (27274) itself needs only `0 ≤ α0`, sub159 alignment
  `dev ≤ 1/8`, `T ⊆ B` nonempty, and the fixed-threshold uniformity
  `∀ψ∉M, ‖μ̂_T(ψ+ψ)‖ ≤ α0|M|/4`; no β hypothesis, no dissociativity,
  no `hMcard`.
* `init160` (Sub160AlignedIteration.lean 1481-1503): `Γ₀` dissociated,
  `Γ₀ ⊆ Spec_{1/2}(T₀)`, span property at threshold `1/2` for `μ̂_{T₀}`,
  `|Γ₀| ≤ 8ℓ₁₆₀T₀`, centre-form `AlignInv159 (1/8) Γ₀ B_init`
  (`Sub160AlignedIteration.AlignInv159`, a *different* predicate from the
  sub159 phase form), `β_init ≥ α₀ := |T₀|/p`, `α_init ≤ α₀`, init floor
  `|T₀|exp(−1000(ℓ+1)²) ≤ |T_init|`,
  `T_init := T₀ ∩ B_init` nonempty, `B_init` = translate of
  `bohrSet Γ₀ (rho0160 Γ₀)`, `rho0160 Γ = 1/(42(|Γ|+1))`.
* `hp1_prime169` (Sub169Hp1Midpoint.lean 206-430) consumes `Mid167Hyp`
  at **exactly one instance** (line 261):
  `hMid167 Γ0 B_init T_init hAlign8 hTinitB hTinitne`, i.e.
  `(|T_init|²·β_init)/(8·10^{2|Γ₀|}) ≤ P40 T_init`, then `P40_mono`,
  `β_init ≥ α₀`, init floor, `|Γ₀| ≤ 8ℓ`, and the budget term
  `2|Γ₀|·log 10 ≤ 48ℓ` (via `budget161_strong169`).

## Findings (task steps 2–4)

* Alt1 at the init pair with the *optimal* parameter choice
  `α0 := α_init := |T_init|/p` (allowed: `|T_init|/p ≤ α_init` is equality)
  has bracket `43α_init/256`.  Converting `α_init = β_init·|B_init|/p`,
  using `|M| ≥ 2^{|Γ₀|}` (dissociated, Sub110) and
  `|B_init|/p ≥ (ρ₀/10)^{|Γ₀|}` (`pow_card_mul_le_card_bohrSet`), gives
  (`weak_of_alt1_186`)
  `(|T_init|²β_init)/Dalt186(|Γ₀|) ≤ P40 T_init` with
  `Dalt186(d) = (256/43)·(210(d+1))^d`.
  For `d ≥ 1`, `Dalt186(d) > 8·10^{2d}` (`Dalt186_gt_target186`): Alt1's
  coefficient does **not** dominate the `10^{2d}` target; the exact bound
  Alt1 gives is the `Dalt186` one.  (For `d = 0`, `Dalt186 = 256/43 < 8`,
  so Alt1 does imply the target then.)  The `(210(d+1))^d` is
  `(2·420(d+1))^{-?}`-form: `2^d·(ρ₀/10)^d = (ρ₀/5)^d = (210(d+1))^{-d}`.
  With the Sub161 choice `α0 := α₀_orig = |T₀|/p` instead, the bracket
  `107α_init/256 − α₀_orig/4` can be negative (init floor only gives
  `α_init ≥ α₀_orig·exp(−1000(ℓ+1)²)`), so that parametrization yields no
  positive β bound from Alt1 at all.
* Threshold case is unconditional: if `4 ≤ α_init·|M|` then Alt1 holds
  directly (`alt1_of_threshold186`, uniformity vacuous since `‖μ̂‖ ≤ 1`),
  hence the weak bound at the actual `init160` pair
  (`init160_threshold_weak186`).  This bypasses Sub110's `hMcard8` /
  `hUnifT` route (dead at `ρ₀` per Sub183); it uses only
  `2^{|Γ₀|} ≤ |M|` for the coefficient conversion.
* Other disjuncts: at the init pair with `α0 := α_init`, `dev = 1/42`,
  `r = 1/4`, the trichotomy (`init160_trichotomy186`) gives
  Alt1 ∨ sector-trigger ∨ spec-trigger ∨ half-trigger, **under the extra
  hypothesis `β_init ≤ 1/2`** (the trichotomy's `_hβle`; not supplied by
  `init160`, and false e.g. when `T₀ = B_init`).  Every non-Alt1 trigger
  implies `α_init|M| < 4` (since `‖μ̂‖ ≤ 1`), so threshold `≥4` excludes
  them all.  In the subthreshold regime they **can** occur: maximality of
  `Γ₀` gives uniformity only for the *un-traced* `T₀`
  (`init160_untr_uniform186`, Sub183 `hUnif_of_maximal_untr183`), while
  half characters `ψ∉M, ψ+ψ∈M` (which exist for singleton `Γ₀`, Sub183)
  make uniformity for the traced `T_init` fail whenever
  `|M|α_init < 82/21` (`init160_half_obstruction186`).  So Alt1-uniformity
  at init cannot be proved in general; the correct unconditional shape is
  threshold-Alt1 ⇒ weak bound, plus the stripped trichotomy disjunction.
* Sub190-shaped weak interface at true precision: `InitMid167Weak186`
  (Sub192's def verbatim: components (1)–(11)+(5′) in Sub190 order,
  denominator `Dalt186(|Γ₀|)`) is **not** proved unconditionally here.
  Proved instead: `initMid167Weak186_of_alt1` (same components plus
  the explicit Alt1-disjunct hypothesis `Alt1At186 Γ₀ T_init`), and
  `initMid167Weak186_of_threshold` (unconditional under threshold
  `4 ≤ α_init·|M₀|`, via component (5′)).  Below threshold the half
  case is traced explicitly (`init160_half_trigger186`): a half
  character with `|M|α_init < 82/21` falsifies `hUnifFixed` at the
  traced set, and `sector_trichotomy159`'s proof puts `χ=ψ+ψ∈M` in
  the half disjunct (sector/spec require `χ∉M`, so sector does not
  absorb it); component (3) gives uniformity only for un-traced `T₀`
  (`init160_untr_uniform186`).
* Downstream absorption of `Dalt186` in the `363k` budget and the
  `hp1_prime169`/`final_conditional169` transport under
  `InitMid167Weak186` are Sub192's job (`sub192_weakdenom.lean`,
  verified: `log_Dalt186_le192`, `budget161_strong_weak192`,
  coefficient `134408082 ≤ 1.4e9`); not duplicated here.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma

namespace Erdos787Analytic.Sub186Alt1Init

/-- The exact denominator Alt1-at-init gives: `(256/43)·(210(d+1))^d`. -/
noncomputable def Dalt186 (d : ℕ) : ℝ :=
  (256 / 43) * (210 * ((d : ℝ) + 1)) ^ d

theorem Dalt186_pos186 (d : ℕ) : (0 : ℝ) < Dalt186 d := by
  unfold Dalt186
  positivity

/-- At `d = 0`, Alt1's denominator `256/43 < 8`: Alt1 implies the
`10^{2d}` target then. -/
theorem Dalt186_zero186 : Dalt186 0 < 8 * (10 : ℝ) ^ (2 * 0) := by
  unfold Dalt186
  norm_num

/-- For `d ≥ 1`, Alt1's denominator strictly exceeds the target
`8·10^{2d}`: the Alt1 coefficient does **not** dominate the target. -/
theorem Dalt186_gt_target186 {d : ℕ} (hd : 1 ≤ d) :
    8 * (10 : ℝ) ^ (2 * d) < Dalt186 d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hbase : (420 : ℝ) ≤ 210 * (((e + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow : (420 : ℝ) ^ (e + 1) ≤ (210 * (((e + 1 : ℕ) : ℝ) + 1)) ^ (e + 1) :=
    pow_le_pow_left₀ (by norm_num) hbase _
  have h420 : (100 : ℝ) ^ e ≤ (420 : ℝ) ^ e :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos100 : (0 : ℝ) < (100 : ℝ) ^ e := by positivity
  have hlt800 : (800 : ℝ) * (100 : ℝ) ^ e < (256 / 43) * (420 : ℝ) ^ (e + 1) := by
    have step1 : (256 / 43) * (420 : ℝ) ^ (e + 1)
        = ((256 / 43) * 420) * (420 : ℝ) ^ e := by
      rw [pow_succ']; ring
    rw [step1]
    have step3 : ((256 / 43) * 420) * (100 : ℝ) ^ e
        ≤ ((256 / 43) * 420) * (420 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left h420 (by norm_num)
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (show (800 : ℝ) < (256 / 43) * 420 by norm_num) hpos100)
      step3
  have heq : (8 : ℝ) * (10 : ℝ) ^ (2 * (e + 1)) = 800 * (100 : ℝ) ^ e := by
    have e1 : (10 : ℝ) ^ (2 * (e + 1)) = (100 : ℝ) ^ (e + 1) := by
      have h100 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      rw [h100, ← pow_mul]
    rw [e1, pow_succ']
    ring
  rw [heq]
  unfold Dalt186
  exact lt_of_lt_of_le hlt800
    (mul_le_mul_of_nonneg_left hpow (by norm_num))

/-! ## Part 1: Alt1 ⇒ weak β bound (coefficient conversion) -/

/-- **Alt1 ⇒ weak β bound (`weak_of_alt1_186`).**  For dissociated `Γ`,
`T ⊆ B` nonempty, the Bohr lower bound `hBge` at `rho0160 Γ`, and the
Alt1 inequality with parameter `α0 := α_T = |T|/p` (bracket `43α_T/256`),
the β bound with denominator `Dalt186(|Γ|)` holds:
`(|T|²·β)/Dalt186(|Γ|) ≤ P40 T`, `β = |T|/|B|`. -/
theorem weak_of_alt1_186 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (hdis : DissociatedSet Γ) (hTne : T.Nonempty) (hsub : T ⊆ B)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ))
    (hAlt1 : ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 T : ℕ) : ℝ)) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt186 Γ.card
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card)
        * (p : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hBge
  have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ) :=
    div_nonneg htposR.le hBposR.le
  have hMge : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h := Erdos787Analytic.Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated hdis
    exact_mod_cast h
  have hBp : ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
      ≤ (B.card : ℝ) / (p : ℝ) :=
    (le_div_iff₀ hpposR).mpr hBge
  have hρ5 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
      = (210 * ((Γ.card : ℝ) + 1))⁻¹ := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    have hk : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
    field_simp
    ring
  have hprodge : ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹
      ≤ ((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)) := by
    have hmul := mul_le_mul hMge hBp
      (pow_nonneg (div_nonneg hρpos.le (by norm_num)) _)
      (Nat.cast_nonneg _)
    have heq : (2 : ℝ) ^ Γ.card *
        ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
        = ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ := by
      have e1 : (2 : ℝ) ^ Γ.card *
          ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
          = ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5) ^ Γ.card := by
        have e2 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
            = 2 * ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) := by ring
        rw [e2, mul_pow]
      rw [e1, hρ5, inv_pow]
    rwa [heq] at hmul
  have hDpos : (0 : ℝ) < Dalt186 Γ.card := Dalt186_pos186 _
  have hXpos : (0 : ℝ) < (210 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by positivity
  have hfirst : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt186 Γ.card
      = ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ := by
    unfold Dalt186
    field_simp
  have hsecond : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹
      ≤ ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ))) :=
    mul_le_mul_of_nonneg_left hprodge
      (mul_nonneg (mul_nonneg (pow_nonneg htposR.le 2) hβnn) (by norm_num))
  have heqAlt : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))
      = ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4) := by
    have hBne : (B.card : ℝ) ≠ 0 := hBposR.ne'
    have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
    field_simp
    ring
  exact le_trans (by rw [hfirst]; exact hsecond) (le_trans heqAlt.le hAlt1)

/-- **Threshold Alt1 (`alt1_of_threshold186`).**  If
`4 ≤ α_T·|M|` (`α_T = |T|/p`), uniformity at parameter `α_T` is vacuous
(`‖μ̂_T‖ ≤ 1`), so `alt1_aligned159` gives Alt1 with bracket `43α_T/256`.
No β hypothesis, no dissociativity needed. -/
theorem alt1_of_threshold186 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hthresh : 4 ≤ ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)) :
    ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 T : ℕ) : ℝ) := by
  refine Erdos787Analytic.Sub159AlignedTrichotomy.alt1_aligned159
    hAlign hdev0 hdev8 hsub hTne ?_ ?_
  · exact div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (Fact.out : p.Prime).pos.le)
  · intro ψ _hψ
    have h1 := norm_fourierCoeff_densityOfSubset_le_one hTne (ψ + ψ)
    linarith [h1, hthresh]

/-- **Any trigger forces subthreshold (`trigger186`).**  A sector/spec/half
trigger `α₀|M|/4 < ‖μ̂_T χ‖` (with `‖μ̂_T χ‖ ≤ 1`) gives `α₀|M| < 4`. -/
theorem trigger186 {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)} (hTne : T.Nonempty)
    {a : ℝ} {χ : AddChar (ZMod p) ℂ}
    (htrig : a / 4 < ‖Erdos787Analytic.fourierCoeff
      (Erdos787Analytic.densityOfSubset T) χ‖) :
    a < 4 := by
  have h1 := norm_fourierCoeff_densityOfSubset_le_one hTne χ
  linarith [htrig, h1]

/-- **Bohr lower bound for the init translate.** -/
theorem bohr_init_card_ge186 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) :
    (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).image
          (fun b => z0 + b)).card : ℝ) := by
  have hcard : ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).image
        (fun b => z0 + b)).card
      = (bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    exact add_left_cancel_iff.mp hab
  have h := pow_card_mul_le_card_bohrSet (Γ := Γ)
    (ρ := Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)
    (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Γ)
    (le_trans (Erdos787Analytic.Sub160AlignedIteration.rho0160_le_one_div_42 Γ)
      (by norm_num))
  rw [ZMod.card p] at h
  rw [hcard]
  exact h

/-! ## Part 2: translation norm and the init package -/

/-- **Translation invariance of `‖μ̂‖`** under `y ↦ y − z0`. -/
theorem norm_muHat_image_sub186 {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} (hT : T.Nonempty) (z0 : ZMod p)
    (χ : AddChar (ZMod p) ℂ) :
    ‖Erdos787Analytic.fourierCoeff
        (Erdos787Analytic.densityOfSubset (T.image (fun y => y - z0))) χ‖
      = ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T) χ‖ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hinj : ∀ x ∈ T, ∀ y ∈ T, (fun y => y - z0) x = (fun y => y - z0) y → x = y := by
    intro a _ b _ hab
    have h2 := congrArg (· + z0) hab
    simp only [] at h2
    simpa using h2
  have hcard : (T.image (fun y => y - z0)).card = T.card :=
    Finset.card_image_of_injOn hinj
  have hTne' : (T.image (fun y => y - z0)).Nonempty := hT.image _
  rw [Erdos787Analytic.fourierCoeff_densityOfSubset_apply hTne',
    Erdos787Analytic.fourierCoeff_densityOfSubset_apply hT, hcard,
    Finset.sum_image hinj]
  have hterm : ∀ x : ZMod p, (starRingEnd ℂ) (χ (x - z0))
      = (starRingEnd ℂ) (χ x) * (starRingEnd ℂ) (χ (-z0)) := by
    intro x
    have e : x - z0 = x + (-z0) := by abel
    rw [e, AddChar.map_add_eq_mul, map_mul]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul]
  simp [norm_mul, Complex.norm_conj, AddChar.norm_apply]

/-- **Init package (`InitPkg186`)**: `init160`'s conclusions (Sub160
centre-form alignment), packaged verbatim. -/
def InitPkg186 {p : ℕ} [Fact p.Prime] (T0 : Finset (ZMod p))
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) : Prop :=
  DissociatedSet Γ0 ∧
  (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
    ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T0) γ‖) ∧
  (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
    ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T0) χ‖ →
      χ ∈ signedSpan108 Γ0) ∧
  (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 ∧
  Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
    ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) ∧
  ((T0.card : ℝ) / (p : ℝ))
    ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ)
      / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ) ∧
  (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) ∧
  (T0.card : ℝ)
    * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
    ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ) ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b))
    ⊆ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b) ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) ⊆ T0 ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).Nonempty

theorem init160_pkg186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p), InitPkg186 T0 Γ0 z0 := by
  obtain ⟨Γ0, z0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    Erdos787Analytic.Sub160AlignedIteration.init160 hpodd hT0ne hα0le
  exact ⟨Γ0, z0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **Init weak bound in the threshold case (`init160_threshold_weak186`).**
At the actual `init160` pair, if `4 ≤ α_init·|M₀|` then the weak β bound
with denominator `Dalt186(|Γ₀|)` holds. -/
theorem init160_threshold_weak186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg186 T0 Γ0 z0 ∧
      Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 42) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ∧
      (4 ≤ (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) / (p : ℝ))
          * ((signedSpan108 Γ0).card : ℝ) →
        (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) ^ 2
          * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
            / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
          / Dalt186 Γ0.card
        ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)) : ℕ) : ℝ)) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg186 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, _hαle, _hfloor,
    hsubB, _hsubT, hne⟩ := hpkg
  have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
    (p := p) (Γ0 := Γ0) (z0 := z0)
  refine ⟨Γ0, z0, hpkg_keep, hAlign42, fun hthresh => ?_⟩
  have hAlt1 := alt1_of_threshold186 hAlign42 (by norm_num) (by norm_num) hsubB hne hthresh
  exact weak_of_alt1_186 hdis hne hsubB (bohr_init_card_ge186 Γ0 z0) hAlt1

/-- Ambient density `α_T = |T|/p` (abbreviation for Alt1-at-init statements). -/
noncomputable def Alpha186 {p : ℕ} (T : Finset (ZMod p)) : ℝ :=
  (T.card : ℝ) / (p : ℝ)

/-- **Alt1 at `(Γ, T)` with parameter `α0 := α_T = |T|/p`** (bracket
`43α_T/256`), verbatim from `sector_trichotomy159`/`alt1_aligned159`:
`|M|·|T|²·(107α_T/256 − α_T/4) ≤ P40 T`. -/
def Alt1At186 {p : ℕ} [Fact p.Prime] (Γ : Finset (AddChar (ZMod p) ℂ))
    (T : Finset (ZMod p)) : Prop :=
  ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
      (107 * (Alpha186 T) / 256 - (Alpha186 T) / 4)
    ≤ ((P40 T : ℕ) : ℝ)

set_option maxHeartbeats 1600000 in
/-- **Stripped trichotomy at init (`init160_trichotomy186`).**  Under
`β_init ≤ 1/2` (extra hypothesis, not supplied by `init160`), at the init
pair with `α0 := α_init`, `dev = 1/42`, `r = 1/4`: Alt1
(`Alt1At186`), or a sector/spec trigger, or a half trigger.  Threshold
`4 ≤ α_init|M|` forces Alt1 unconditionally (second conjunct).  Every
non-Alt1 trigger gives `α_init|M| < 4` (`trigger186`, `‖μ̂‖ ≤ 1`), and
component (3) (span property for the *un-traced* `T₀`) does not exclude
the traced triggers (`init160_untr_uniform186`,
`init160_half_obstruction186`). -/
theorem init160_trichotomy186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg186 T0 Γ0 z0 ∧
      ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)) ≤ 1 / 2 →
        Alt1At186 Γ0 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))
        ∨ (∃ ψ0 : AddChar (ZMod p) ℂ, ψ0 ∉ signedSpan108 Γ0 ∧
            Alpha186 (T0 ∩ (bohrSet Γ0
                (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))
              * ((signedSpan108 Γ0).card : ℝ) / 4
            < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
                (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b))) ψ0‖)
        ∨ (∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 ∧
            ψ + ψ ∈ signedSpan108 Γ0 ∧
            Alpha186 (T0 ∩ (bohrSet Γ0
                (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))
              * ((signedSpan108 Γ0).card : ℝ) / 4
            < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
                (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b))) (ψ + ψ)‖ ∧
            ((signedSpan108 Γ0).card : ℝ)
              * Alpha186 (T0 ∩ (bohrSet Γ0
                  (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)) < 4)) ∧
      (4 ≤ Alpha186 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))
          * ((signedSpan108 Γ0).card : ℝ) →
        Alt1At186 Γ0 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg186 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, hαle, _hfloor,
    hsubB, _hsubT, hne⟩ := hpkg
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < ((T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hαpos : (0 : ℝ) < Alpha186 (T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) := div_pos htposR hpposR
  have hαle12 : Alpha186 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) ≤ 1 / 2 := le_trans hαle hα0le
  have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
    (p := p) (Γ0 := Γ0) (z0 := z0)
  refine ⟨Γ0, z0, hpkg_keep, fun hβle => ?_, fun hthresh =>
    alt1_of_threshold186 hAlign42 (by norm_num) (by norm_num) hsubB hne hthresh⟩
  obtain halt1 | hSec | hSpec | hHalf :=
    Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159
      (Γ := Γ0) (dev := 1 / 42) (r := 1 / 4)
      (α0 := Alpha186 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)))
      hdis hAlign42 (by norm_num) (by norm_num) hsubB hne
      (by norm_num) (by norm_num) hαpos hαle12 le_rfl hβle
  · exact Or.inl halt1
  · obtain ⟨ψ0, _T'', _B'', _z, hψ0, htrig, _⟩ := hSec
    exact Or.inr (Or.inl ⟨ψ0, hψ0, htrig⟩)
  · obtain ⟨ψ0, _T'', _B'', _z, hψ0, htrig, _⟩ := hSpec
    exact Or.inr (Or.inl ⟨ψ0, hψ0, htrig⟩)
  · obtain ⟨ψ, _B'', _T'', _z, _w, hψ, h2ψ, htrig, hMα4, _⟩ := hHalf
    exact Or.inr (Or.inr ⟨ψ, hψ, h2ψ, htrig, hMα4⟩)

/-- **Un-traced uniformity from maximality (`init160_untr_uniform186`).**
For the un-traced `T₀`, `2 ≤ |M|α₀` and `ψ+ψ∉M` give the Sub126-form
uniformity (Sub183).  This does **not** transfer to `T_init`. -/
theorem init160_untr_uniform186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg186 T0 Γ0 z0 ∧
      ((2 : ℝ) ≤ ((signedSpan108 Γ0).card : ℝ) * (((T0.card : ℝ) / (p : ℝ))) →
        ∀ ψ ∉ signedSpan108 Γ0, ψ + ψ ∉ signedSpan108 Γ0 →
          ‖Erdos787Analytic.fourierCoeff (ind40 T0) (ψ + ψ)‖ ≤
            ((signedSpan108 Γ0).card : ℝ) * ((((T0.card : ℝ) / (p : ℝ))) ^ 2) / 4) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg186 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨_hdis, _hspec, hspan, _hcardle, _halign160, _hβ, _hαle, _hfloor,
    _hsubB, _hsubT, _hne⟩ := hpkg
  exact ⟨Γ0, z0, hpkg_keep, fun h2q =>
    Erdos787Analytic.Sub183HMcardHunif.hUnif_of_maximal_untr183 hT0ne hspan h2q⟩

/-- **Half-character obstruction at init (`init160_half_obstruction186`).**
If a half character `ψ∉M`, `ψ+ψ∈M` exists for the produced `Γ₀` and
`|M|α_init < 82/21`, uniformity for the traced `T_init` fails at `ψ`
(both `ĉ` and `μ̂` forms), so the Alt1-uniformity route is blocked in
the subthreshold regime. -/
theorem init160_half_obstruction186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg186 T0 Γ0 z0 ∧
      ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 →
        ψ + ψ ∈ signedSpan108 Γ0 →
        ((signedSpan108 Γ0).card : ℝ)
          * ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) / (p : ℝ))) < 82 / 21 →
        (((signedSpan108 Γ0).card : ℝ)
            * ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ^ 2) / 4
          < ‖Erdos787Analytic.fourierCoeff (ind40
              (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))) (ψ + ψ)‖) ∧
        ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) / (p : ℝ))
            * ((signedSpan108 Γ0).card : ℝ) / 4
          < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
              (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))) (ψ + ψ)‖) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg186 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, _hαle, _hfloor,
    hsubB, _hsubT, hne⟩ := hpkg
  refine ⟨Γ0, z0, hpkg_keep, ?_⟩
  intro ψ hψM h2ψM hq
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  set B0 : Finset (ZMod p) :=
    bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0) with hB0def
  set Tinit : Finset (ZMod p) := T0 ∩ B0.image (fun b => z0 + b) with hTinitdef
  set T' : Finset (ZMod p) := Tinit.image (fun y => y - z0) with hT'def
  have hT'card : T'.card = Tinit.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    have h2 := congrArg (· + z0) hab
    simpa using h2
  have hT'sub : T' ⊆ B0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxB : x ∈ B0.image (fun b => z0 + b) := (Finset.mem_inter.mp hx).2
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hxB
    have e : x - z0 = b := by
      rw [← hbeq, add_sub_cancel_left]
    show x - z0 ∈ B0
    rw [e]
    exact hb
  have hT'ne : T'.Nonempty := hne.image _
  have hq' : ((signedSpan108 Γ0).card : ℝ) * (((T'.card : ℝ) / (p : ℝ))) < 82 / 21 := by
    rw [hT'card]; exact hq
  have hlt' := Erdos787Analytic.Sub183HMcardHunif.lt_norm_fourierCoeff_of_half183
    (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Γ0)
    (Erdos787Analytic.Sub183HMcardHunif.card_mul_rho0160_le183 Γ0)
    hT'sub hT'ne hψM h2ψM hq'
  rw [hT'card] at hlt'
  have hμeq : ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T') (ψ + ψ)‖
      = ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset Tinit) (ψ + ψ)‖ := by
    rw [hT'def]
    exact norm_muHat_image_sub186 hne z0 (ψ + ψ)
  have hnormeq : ‖Erdos787Analytic.fourierCoeff (ind40 Tinit) (ψ + ψ)‖
      = ‖Erdos787Analytic.fourierCoeff (ind40 T') (ψ + ψ)‖ := by
    rw [Erdos787Analytic.Sub183HMcardHunif.norm_fourierCoeff_ind40_eq183 hne,
      Erdos787Analytic.Sub183HMcardHunif.norm_fourierCoeff_ind40_eq183 hT'ne,
      hT'card, hμeq]
  have hαpos : (0 : ℝ) < (Tinit.card : ℝ) / (p : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hne) hpposR
  refine ⟨?_, ?_⟩
  · rw [hnormeq]; exact hlt'
  · have h2 := hlt'
    rw [Erdos787Analytic.Sub183HMcardHunif.norm_fourierCoeff_ind40_eq183 hT'ne,
      hT'card, hμeq] at h2
    have heq : ((Tinit.card : ℝ) / (p : ℝ))
        * ((((Tinit.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ)) / 4)
        = ((signedSpan108 Γ0).card : ℝ) * (((Tinit.card : ℝ) / (p : ℝ)) ^ 2) / 4 := by ring
    have hmul : ((Tinit.card : ℝ) / (p : ℝ))
        * ((((Tinit.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ)) / 4)
        < ((Tinit.card : ℝ) / (p : ℝ))
          * ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset Tinit) (ψ + ψ)‖ := by
      rw [heq]; exact h2
    exact lt_of_mul_lt_mul_left hmul hαpos.le

/-! ## Part 3: Sub192-shaped `InitMid167Weak186` at true Alt1 precision -/

/-- **Exact β conversion of Alt1 (`alt1_beta_exact186`).**  Alt1 at
`(Γ, T)` with `α0 := α_T` is *exactly*, with no weakening,
`(|T|²β)·(43/256)·(|M|·(|B|/p)) ≤ P40 T` (`α_T = β·(|B|/p)`).  The
`Dalt186` denominator in `weak_of_alt1_186` comes only from then
weakening `|M| ≥ 2^{|Γ|}` and `|B|/p ≥ (ρ₀/10)^{|Γ|}`. -/
theorem alt1_beta_exact186 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (hTne : T.Nonempty) (hsub : T ⊆ B)
    (hAlt1 : Alt1At186 Γ T) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hTne.mono hsub)
  have heq : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))
      = ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4) := by
    have hBne : (B.card : ℝ) ≠ 0 := hBposR.ne'
    have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
    field_simp
    ring
  rw [heq]
  exact hAlt1

/-- **`InitMid167Weak186`**: Sub192's definition verbatim (Sub190's
`InitMid167` components (1) dissociated, (2) spec₁⧸₂, (3)
span/maximality, (4) `|Γ₀| ≤ 8ℓ160 T0`, (5) centre-form alignment at
`1/8`, (5′) phase-form alignment at `1/8`, (6) `β_init ≥ α0`,
(7) `α_init ≤ α0`, (8) init floor, (9)–(11) subsets/nonempty, at
`B_init`, `T_init` as in Sub190) but concluding
`(|T_init|²·β_init)/Dalt186(|Γ₀|) ≤ P40 T_init`.  NOT proved
unconditionally here: see `initMid167Weak186_of_alt1` (conditional on
the Alt1 disjunct) and `initMid167Weak186_of_threshold`
(unconditional only under `4 ≤ α_init·|M₀|`). -/
def InitMid167Weak186 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt186 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)

set_option maxHeartbeats 1600000 in
/-- **`initMid167Weak186_of_alt1`**: `InitMid167Weak186`'s conclusion
under the additional explicit hypothesis `Alt1At186 Γ0 T_init` (the
`sector_trichotomy159` Alt1 disjunct at `α0 := α_init`).  This is the
exact conditional form: components (1)–(11)+(5′) alone do not exclude
the sector/spec/half disjuncts (see `init160_trichotomy186`), so Alt1
is flagged, not asserted.  Proof uses (1) (for `2^{|Γ0|} ≤ |M₀|`), (9),
(11), and the Bohr lower bound for `B_init`. -/
theorem initMid167Weak186_of_alt1 :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    Alt1At186 Γ0 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt186 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ) := by
  intro p _inst Γ0 z0 T0 _hpodd _hT0ne _hα0le hdis _hspec _hspan _hcardle
    _hcentre _hphase _hβ _hαinit _hfloor hsubB _hsubT0 hne hAlt1
  unfold Alt1At186 Alpha186 at hAlt1
  exact weak_of_alt1_186 hdis hne hsubB (bohr_init_card_ge186 Γ0 z0) hAlt1

set_option maxHeartbeats 1600000 in
/-- **`initMid167Weak186_of_threshold`**: under threshold
`4 ≤ α_init·|M₀|` in addition to components (1)–(11)+(5′), Alt1 holds
at init via component (5′) (phase alignment at `1/8`, uniformity
vacuous), hence `InitMid167Weak186`'s conclusion holds.  This is the
only unconditional regime visible from Alt1; below threshold the
half/sector/spec disjuncts can occur (see
`init160_half_trigger186`). -/
theorem initMid167Weak186_of_threshold :
    ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    4 ≤ Alpha186 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))
        * ((signedSpan108 Γ0).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt186 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ) := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hα0le hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hthresh
  have hAlt1 := alt1_of_threshold186 hphase (by norm_num) (le_refl _)
    hsubB hne hthresh
  have hAlt1' : Alt1At186 Γ0 (T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) := hAlt1
  exact initMid167Weak186_of_alt1 Γ0 z0 T0 hpodd hT0ne hα0le hdis hspec hspan
    hcardle hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne hAlt1'

/-- **Half-case trace (`init160_half_trigger186`).**  Trace of
`sector_trichotomy159`'s proof at the init pair: the first split is
`hUnifFixed : ∀ψ∉M, ‖μ̂_T(ψ+ψ)‖ ≤ α0|M|/4` (Alt1 via
`alt1_aligned159` if it holds).  If it fails at `ψ` with
`χ := ψ+ψ ∈ M` (half character), the proof goes to the **half**
disjunct (`χ∈M` branch, explicit `|M|α<4`, `α0|M|<4`, successor
inserting `ψ`) — the sector/spec branches require `χ∉M`
(`ψ0 := χ ∉ M`), so sector does **not** absorb the half case.
Formally here: at the actual `init160` pair, whenever a half
character exists with `|M|α_init < 82/21`, `hUnifFixed` at
`α0 := α_init` fails at that `ψ` (Sub183 traced obstruction,
`init160_half_obstruction186`), the trigger
`α_init|M|/4 < ‖μ̂_{T_init}(ψ+ψ)‖` holds, and `α_init|M| < 4`.
Component (3) gives the analogous uniformity only for the
un-traced `T₀` at `ψ+ψ∉M` (`init160_untr_uniform186`); it does not
transfer to `T_init` at half characters. -/
theorem init160_half_trigger186 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg186 T0 Γ0 z0 ∧
      ∀ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 →
        ψ + ψ ∈ signedSpan108 Γ0 →
        ((signedSpan108 Γ0).card : ℝ)
          * ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) / (p : ℝ))) < 82 / 21 →
        ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) / (p : ℝ))
            * ((signedSpan108 Γ0).card : ℝ) / 4
          < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
              (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))) (ψ + ψ)‖) ∧
        Alpha186 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))
          * ((signedSpan108 Γ0).card : ℝ) < 4 ∧
        ¬ (∀ ψ' ∉ signedSpan108 Γ0,
          ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
            (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b))) (ψ' + ψ')‖ ≤
            Alpha186 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b))
            * ((signedSpan108 Γ0).card : ℝ) / 4) := by
  obtain ⟨Γ0, z0, hpkg, hhalf⟩ :=
    init160_half_obstruction186 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨_hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, _hαle, _hfloor,
    _hsubB, _hsubT, hne⟩ := hpkg
  refine ⟨Γ0, z0, hpkg_keep, fun ψ hψM h2ψM hq => ?_⟩
  obtain ⟨_hcht, htrig⟩ := hhalf ψ hψM h2ψM hq
  refine ⟨htrig, trigger186 hne htrig, fun hunif => ?_⟩
  exact absurd (hunif ψ hψM) (not_le.mpr htrig)

end Erdos787Analytic.Sub186Alt1Init

#print axioms Erdos787Analytic.Sub186Alt1Init.weak_of_alt1_186
#print axioms Erdos787Analytic.Sub186Alt1Init.Dalt186_gt_target186
#print axioms Erdos787Analytic.Sub186Alt1Init.init160_threshold_weak186
#print axioms Erdos787Analytic.Sub186Alt1Init.init160_trichotomy186
#print axioms Erdos787Analytic.Sub186Alt1Init.init160_half_obstruction186
#print axioms Erdos787Analytic.Sub186Alt1Init.alt1_beta_exact186
#print axioms Erdos787Analytic.Sub186Alt1Init.initMid167Weak186_of_alt1
#print axioms Erdos787Analytic.Sub186Alt1Init.initMid167Weak186_of_threshold
#print axioms Erdos787Analytic.Sub186Alt1Init.init160_half_trigger186
#print axioms Erdos787Analytic.Sub186Alt1Init.init160_untr_uniform186
