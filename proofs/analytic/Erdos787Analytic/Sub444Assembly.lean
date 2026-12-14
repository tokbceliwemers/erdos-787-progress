import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.Sub441GraphInd

/-!
# Sub442 — density-iteration assembly modulo `Cor438` + `Sampler438`

Scratch only: `C:\Temp\opencode\sub442_assembly.lean`.
Namespace `Erdos787Analytic.Sub444Assembly`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic` with
`lake env lean C:\Temp\opencode\sub442_assembly.lean`. No `lake build`.

## Headline findings (proved below, not just asserted)

1. **Verbatim `Gain438` (Sub440Config) cannot be proved for any legitimate
   nonempty failure predicate, modulo any hypotheses.**  Its quantifier
   shape is `∀ γ γ', (0<γ) → (γ'≤1) → (γ≤γ') → (RowFail γ → ∃j, γ_j(1+δ)≤γ'_j)`.
   Taking the adversary successor `γ' := γ` (legal whenever `γ≤1`) forces
   `γ_j (1+δ) ≤ γ_j`, impossible for `γ_j>0`, `δ>0`.  Hence `Gain438` with
   `c>0` forces every failure predicate to be false on `(0,1]^k`
   (`gain438_failures_false442`).  The missing ingredient is not
   `Cor438`/`Sampler438` but a *successor specification*: `γ'` must be tied
   to the gain step (canonical successor, or domination of it;
   `gain438_of_successor442`).  Sub440's `ledger438` then applies to the
   *specified* successor sequence.

2. **Row mode (modulo `Cor438`, Sub438Trim verbatim).**  `trim438_spec438`
   (reverse trimming, frozen targets) gives either kept mass
   `≥ (1-1/(10000d))|X_i|` for all `i` (Row pointwise on trimmed parts) or a
   bad carrier with double average `≤ 1-1/d`, `d = 9216k²`
   (`trim_dichotomy442`).  The carrier case feeds `Cor438`/`gain438` and
   yields an endpoint `E ∈ {W_j, X'_j}` with density gain factor
   `(1 + εδc/2)`, `ε=1/d`, `δc=1/(92160000 k³)`, i.e.
   `εδc/2 = 1/(2·9216·92160000·k⁵)` (`row_endpoint_gain442`,
   `row_factor442`).  Two quantitative obstructions to verbatim `Gain438`:
   (a) this factor is `< 1/(9216k²)` and `≪ c/(9216k²)` for any fixed `c>0`
   and large `k` (`row_factor_lt442`); (b) if `E = X'_j` the gain is on the
   *source* density `α_j`, not on `γ_j` — `xprime_gain_not_gamma_gain442`
   gives explicit values satisfying `α≤γ≤2α`, `γ/4≤γ`, `α(1+δ)≤α'`,
   `γ'≤1` but `¬γ(1+δ)≤γ'`.  So the Row gain is an endpoint dichotomy,
   not a `γ`-gain.

3. **C2 mode (modulo `Sampler438`, Sub439 verbatim).**  `c2_gain442` wraps
   Sub439 `c2_gain438`: moment excess at `s=(9216k²)(p+1)` gives a regular
   sub-Bohr `B'_j ⊆ B_j` with `γ_j`-gain `(1 + (log2/32)/(9216k²))` on the
   first endpoint `W_j` — exactly `Gain438`'s C2 factor with
   `c = log 2 / 32`.

4. **G2k mode (modulo the same `Sampler438`).**  `sampler_gain_generic442`
   is the `s`-generic sampler gain (extracted from Sub439's proof);
   `g2k_gain442` specializes `s=kp` to gain `(1+(log2/32)/k)`, matching
   `Gain438`'s G2k factor with the same `c = log 2 / 32`.

5. **Invariant `γ_j ≥ α_j/4` is false from in-tree regularity.**
   `IsRegularBohr` (BohrSets.lean:98) is infinitesimal `(1±δ)`-regularity,
   and the in-tree half bound is `|B(Γ,ρ)| ≤ 10^{|Γ|} |B(Γ,ρ/2)|`
   (`card_bohrSet_le_mul_card_bohrSet_half`, BohrCovering.lean:496), i.e.
   ratio `≥ 10^{-|Γ|}`, not `≥1/2`.  Hence
   `γ_j ≥ α_j · 10^{-|Γ_j|}` conditional on the half-density and doubling
   cardinality inputs (`gamma_ge_alpha_of_half442`, `half_ratio_bohr442`),
   and `log(1/γ_j) ≤ log(1/α_j) + |Γ_j| log 10`.  The `≥α/4` form would
   need a doubling-at-chosen-scale lemma that is not in tree.

6. **Ledger (corrected, conditional).**  `ledger442` tracks the combined
   potential `∏_j (γ_j α_j)`: if every step gains `(1+δ)` on one of
   `γ_j, α_j` *and all coordinates are monotone*, steps are
   `≤ (2/δ) log(1/Φ₀)` and total rank `≤ steps · R`.  Monotonicity of the
   non-gaining coordinate under `B_j ↦ B'_j` is exactly the unproved
   transfer (flagged in the report); with separated counters the Row
   steps (`δ_row ≈ k⁻⁵`, rank `+1`/step) and C2/G2k steps
   (`δ ≈ k⁻²`, rank `rankBd`/step) must be charged separately — see report.

Terminal case: `terminal442` records Sub441 `two_sided438` with its exact
Row/C2/G2k hypothesis forms (Row as `weightedExpect`, linked to the trim
`rowMean438` by `rowMean_univ442`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub334IiivFix
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub441GraphInd

namespace Erdos787Analytic.Sub444Assembly

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Verbatim `Gain438` is vacuous for nonempty failures -/

/-- **Obstruction.**  Verbatim `Sub440Config.Gain438` with `c > 0` forces
`RowFail` to be false at every `γ ∈ (0,1]^k`: the adversary successor
`γ' := γ` is legal and makes the required gain `γ_j(1+δ) ≤ γ_j`
impossible.  The same holds for `C2Fail`/`G2kFail`.  Hence no assembly
theorem can prove verbatim `Gain438` for legitimate (sometimes true)
failure predicates from `Cor438`/`Sampler438` or anything else; the
successor `γ'` must be specified by the step. -/
theorem gain438_failures_false442 {k : ℕ} {c : ℝ}
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hc : 0 < c) (hk : 0 < k)
    (hGain : Gain438 k c RowFail C2Fail G2kFail)
    {γ : Fin k → ℝ} (hpos : ∀ j, 0 < γ j) (hle1 : ∀ j, γ j ≤ 1) :
    ¬ RowFail γ ∧ ¬ C2Fail γ ∧ ¬ G2kFail γ := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hrow, hc2, hg2k⟩ := hGain γ γ hpos hle1 (fun j => le_rfl)
  have hδ1 : (0 : ℝ) < c / (9216 * (k : ℝ) ^ 2) :=
    div_pos hc (mul_pos (by norm_num) (pow_pos hkR 2))
  have hδ2 : (0 : ℝ) < c / (k : ℝ) := div_pos hc hkR
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · obtain ⟨j, hj⟩ := hrow hf
    have hgt := mul_lt_mul_of_pos_left
      (show (1 : ℝ) < 1 + c / (9216 * (k : ℝ) ^ 2) by linarith) (hpos j)
    rw [mul_one] at hgt
    linarith
  · obtain ⟨j, hj⟩ := hc2 hf
    have hgt := mul_lt_mul_of_pos_left
      (show (1 : ℝ) < 1 + c / (9216 * (k : ℝ) ^ 2) by linarith) (hpos j)
    rw [mul_one] at hgt
    linarith
  · obtain ⟨j, hj⟩ := hg2k hf
    have hgt := mul_lt_mul_of_pos_left
      (show (1 : ℝ) < 1 + c / (k : ℝ) by linarith) (hpos j)
    rw [mul_one] at hgt
    linarith

/-- **Repair.**  The Gain438 conclusion *does* follow once the successor
is specified to dominate the canonical gain successor `γ*`: if some
coordinate gains `(1+δ)` at `γ*` and `γ* ≤ γ'` coordinatewise, the same
coordinate gains at `γ'`.  This successor-domination hypothesis is the
exact extra ingredient verbatim `Gain438` lacks. -/
theorem gain438_of_successor442 {k : ℕ} {γ γstar γ' : Fin k → ℝ} {δ : ℝ}
    (hdom : ∀ j, γstar j ≤ γ' j)
    (hj : ∃ j, γ j * (1 + δ) ≤ γstar j) :
    ∃ j, γ j * (1 + δ) ≤ γ' j := by
  obtain ⟨j, hj⟩ := hj
  exact ⟨j, le_trans hj (hdom j)⟩

/-- Update form: replacing coordinate `j₀` by a gained value produces a
successor with a `(1+δ)`-gain at `j₀`. -/
theorem exists_gain_of_update442 {k : ℕ} {γ : Fin k → ℝ} {j₀ : Fin k}
    {v δ : ℝ} (hj : γ j₀ * (1 + δ) ≤ v) :
    ∃ j, γ j * (1 + δ) ≤ Function.update γ j₀ v j :=
  ⟨j₀, by rw [Function.update_self]; exact hj⟩

/-- Combined-coordinate gain: monotonicity of both coordinates plus a
`(1+δ)`-gain on one gives a `(1+δ)`-gain on the product coordinate
`γ_j α_j` (used by `ledger442`). -/
theorem combined_gain442 {γ γ' α α' : ℝ} {δ : ℝ}
    (hγ' : 0 ≤ γ') (hα : 0 ≤ α) (hmono : α ≤ α')
    (hj : γ * (1 + δ) ≤ γ') :
    (γ * α) * (1 + δ) ≤ γ' * α' :=
  calc (γ * α) * (1 + δ) = (γ * (1 + δ)) * α := by ring
    _ ≤ γ' * α := mul_le_mul_of_nonneg_right hj hα
    _ ≤ γ' * α' := mul_le_mul_of_nonneg_left hmono hγ'

theorem combined_gain442' {γ γ' α α' : ℝ} {δ : ℝ}
    (hα' : 0 ≤ α') (hγ : 0 ≤ γ) (hmono : γ ≤ γ')
    (hj : α * (1 + δ) ≤ α') :
    (γ * α) * (1 + δ) ≤ γ' * α' :=
  calc (γ * α) * (1 + δ) = (α * (1 + δ)) * γ := by ring
    _ ≤ α' * γ := mul_le_mul_of_nonneg_right hj hγ
    _ ≤ α' * γ' := mul_le_mul_of_nonneg_left hmono hα'
    _ = γ' * α' := by ring

/-! ## §1. Density bounds -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `dens127 T B x = |T ∩ (x+B)| / |B| ≤ 1` for nonempty `B`. -/
theorem dens127_le_one442 {T B : Finset G} (hB : B.Nonempty) (x : G) :
    dens127 T B x ≤ 1 := by
  unfold dens127 d127
  have hBpos : (0 : ℝ) < ((B.card : ℝ)) := by
    exact_mod_cast Finset.card_pos.mpr hB
  rw [div_le_one hBpos]
  exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right)
    Finset.card_image_le

/-- `density438 W B = |W ∩ B| / |B| ≤ 1` for nonempty `B` (Sub439 form). -/
theorem density438_le_one442 {W B : Finset G} (hB : B.Nonempty) :
    density438 W B ≤ 1 := by
  unfold density438
  have hBpos : (0 : ℝ) < ((B.card : ℝ)) := by
    exact_mod_cast Finset.card_pos.mpr hB
  rw [div_le_one hBpos]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-! ## §2. Row mode modulo `Cor438`: endpoint dichotomy -/

/-- **Row endpoint gain modulo `Cor438` (`row_endpoint_gain442`).**
Direct repackaging of Sub438Trim `gain438` (which is `Cor438` + the
in-tree Sub334 finish) in quantitative endpoint form: some endpoint
`E ∈ {W, X'}` gains the factor `(1 + εδc/2)` in density in a regular
sub-Bohr translate of rank `≤ |Γ|+1`.  If `E = W` this is a `γ_j`-gain;
if `E = X'` it is an `α_j`-gain (source density), *not* a `γ_j`-gain
(counterexample `xprime_gain_not_gamma_gain442` below). -/
theorem row_endpoint_gain442 {ε δc : ℝ} (hCor : Cor438 (G := G) ε δc)
    {r : ℕ} (γch : Fin r → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γch) ρ)
    (hdpos : 0 < ((Finset.univ.image γch).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γch) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γch) ρ) (hTsub : T ⊆ C)
    {α : ℝ} (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hε : 0 < ε) (hδcpos : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε) :
    ∃ E, ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (E = W ∨ E = X') ∧ (∃ y ∈ coordKer γch, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ ε * δc ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr (insert χ (Finset.univ.image γch)) ρ' ∧
      (insert χ (Finset.univ.image γch)).card ≤
        (Finset.univ.image γch).card + 1 ∧
      α ≤ (E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) ∧
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) *
          (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' ∧
      α * (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' := by
  obtain ⟨E, hEcases, χ, τE, ρ', x', hact, hτpos, hτ14, _hcoeff, hτb,
    hρpos, hρle, _hρge, _hρle2, hreg', hrank, hαE, hdense1, hdense2⟩ :=
    gain438 hCor γch hρ0 hρ2 hreg hdpos hW hX' hT hC hWsub hX'sub hTsub hα
      hWdens hX'dens hε hδcpos hTdens hDisc
  have hEfacnn : (0 : ℝ) ≤ (E.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfac : (1 : ℝ) + ε * δc / 2 ≤ 1 + τE ^ 2 / 2 := by linarith [hτb]
  have hEdense : ((E.card : ℝ) /
        ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) * (1 + ε * δc / 2) ≤
      dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' :=
    le_trans (mul_le_mul_of_nonneg_left hfac hEfacnn) hdense1
  exact ⟨E, χ, τE, ρ', x', hEcases, hact, hτpos, hτ14, hτb, hρpos, hρle,
    hreg', hrank, hαE, hEdense, hdense2⟩

/-- Row gain constant at the handoff parameters (`d = 9216k²`,
`η = 1/(10000d)`, carrier density `δc = η/k`): `εδc/2` in closed form
(Sub438Trim `eps_delta438`). -/
theorem row_factor442 {k : ℕ} (hk : 0 < k) :
    (1 / (9216 * (k : ℝ) ^ 2)) * (1 / (92160000 * (k : ℝ) ^ 3)) / 2 =
      1 / (2 * 9216 * 92160000 * (k : ℝ) ^ 5) :=
  eps_delta438 hk

/-- The Row factor is smaller than the `Gain438` Row/C2 factor `1/d`
itself (hence `≪ c/d` for large `k`, any fixed `c>0`): verbatim
`Gain438`'s Row factor does not follow from `Cor438` at these
parameters; the correct per-step Row `δ` is `k⁻⁵`-order. -/
theorem row_factor_lt442 {k : ℕ} (hk : 1 ≤ k) :
    (1 / (9216 * (k : ℝ) ^ 2)) * (1 / (92160000 * (k : ℝ) ^ 3)) / 2 <
      1 / (9216 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hεpos : (0 : ℝ) < 1 / (9216 * (k : ℝ) ^ 2) :=
    div_pos one_pos (mul_pos (by norm_num) (pow_pos hkR 2))
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1R
  have hden : (92160000 : ℝ) ≤ 92160000 * (k : ℝ) ^ 3 :=
    calc (92160000 : ℝ) = 92160000 * 1 := (mul_one _).symm
      _ ≤ 92160000 * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hk3 (by norm_num)
  have hδle : (1 : ℝ) / (92160000 * (k : ℝ) ^ 3) ≤ 1 / 92160000 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hδhalf : (1 : ℝ) / (92160000 * (k : ℝ) ^ 3) / 2 < 1 := by
    have hnum : (1 : ℝ) / 92160000 ≤ 1 := by norm_num
    have hpos2 : (0 : ℝ) ≤ (1 : ℝ) / (92160000 * (k : ℝ) ^ 3) / 2 + 1 / 2 := by
      positivity
    linarith [hδle, hnum]
  calc (1 / (9216 * (k : ℝ) ^ 2)) * (1 / (92160000 * (k : ℝ) ^ 3)) / 2
      = (1 / (9216 * (k : ℝ) ^ 2)) *
          ((1 : ℝ) / (92160000 * (k : ℝ) ^ 3) / 2) := by ring
    _ < (1 / (9216 * (k : ℝ) ^ 2)) * 1 :=
        mul_lt_mul_of_pos_left hδhalf hεpos
    _ = 1 / (9216 * (k : ℝ) ^ 2) := mul_one _

/-- **E = X' obstruction (numeric counterexample).**  The endpoint-gain
information `α(1+δ) ≤ α'` (plus ranges `α ≤ γ ≤ 2α`, `γ/4 ≤ γ`, `γ' ≤ 1`)
does not imply a `γ`-gain `γ(1+δ) ≤ γ'`: take
`α=1/10, γ=3/20, α'=11/100, γ'=3/20, δ=1/10`.  Hence the `X'` branch of
`row_endpoint_gain442` cannot be fed into a `γ`-only ledger (verbatim
`Gain438`); it must be charged to the source-density coordinate. -/
theorem xprime_gain_not_gamma_gain442 :
    ∃ α γ α' γ' δ : ℝ,
      0 < α ∧ α ≤ γ ∧ γ ≤ 2 * α ∧ γ / 4 ≤ γ ∧ α * (1 + δ) ≤ α' ∧
      γ' ≤ 1 ∧ ¬γ * (1 + δ) ≤ γ' :=
  ⟨1 / 10, 3 / 20, 11 / 100, 3 / 20, 1 / 10, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## §3. Sampler gains modulo `Sampler438`: generic, C2, G2k -/

/-- **`s`-generic sampler gain modulo `Sampler438`.**  Extracted from
Sub439 `c2_gain438`'s proof with `s = d(p+1)` replaced by abstract `s`
(hypothesis `p ≤ s`): high row (pigeonhole) + root gain
(`gain_root438`) + sampler transfer (`Sampler438`) give density gain
`(1 + (log 2)·p/(16s))` on the first endpoint `W`. -/
theorem sampler_gain_generic442 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p s : ℕ}
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p) (hs : 0 < s) (hps : (p : ℝ) ≤ (s : ℝ))
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ s))
    (hsamp : Sampler438 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (s : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      (1 + Real.log 2 * (p : ℝ) / (16 * (s : ℝ))) * γd ≤
        density438 W (bohrSet Γ' ρ') := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γd :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hs hE0 hrow
  set u : ℝ := Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) with hudef
  set E : ℝ := rowAvg438 W T x₀ / γd with hEdef
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hu1 : u ≤ 1 := by
    rw [hudef, div_le_one (by positivity : (0 : ℝ) < 8 * (s : ℝ))]
    calc Real.log 2 * (p : ℝ) ≤ 1 * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hlog2le (by linarith [hpR])
      _ = (p : ℝ) := one_mul _
      _ ≤ (s : ℝ) := hps
      _ ≤ 8 * (s : ℝ) := by nlinarith [hsR.le]
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hγE : γd * (1 + u) < rowAvg438 W T x₀ := by
    have h1 : γd * (1 + u) < γd * E := mul_lt_mul_of_pos_left hgain hγpos
    have h2 : γd * E = rowAvg438 W T x₀ := by
      rw [hEdef, mul_div_cancel₀ _ hγpos.ne']
    linarith [h1, h2.le]
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, htrans⟩ :=
    hsamp x₀ hx₀
  refine ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, ?_⟩
  have hδ4 : δs ≤ u / 4 := by
    have heq : Real.log 2 * (p : ℝ) / (32 * (s : ℝ)) = u / 4 := by
      rw [hudef]; field_simp [hsR.ne']; ring
    rwa [heq] at hδs
  have h1δ : (0 : ℝ) ≤ 1 - δs := by linarith [hδ4, hu1]
  have hstep : (1 - δs) * (γd * (1 + u)) ≤ density438 W (bohrSet Γ' ρ') :=
    le_trans (mul_le_mul_of_nonneg_left hγE.le h1δ) htrans
  have hhalf : (1 : ℝ) + u / 2 ≤ (1 - δs) * (1 + u) := by
    have hge : (1 - u / 4) * (1 + u) ≤ (1 - δs) * (1 + u) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [hu0])
      linarith [hδ4]
    refine le_trans ?_ hge
    have hprod : (0 : ℝ) ≤ u * (1 - u) / 4 :=
      div_nonneg (mul_nonneg hu0 (by linarith [hu1])) (by norm_num)
    nlinarith [hprod]
  have heq : Real.log 2 * (p : ℝ) / (16 * (s : ℝ)) = u / 2 := by
    rw [hudef]; field_simp [hsR.ne']; ring
  calc (1 + Real.log 2 * (p : ℝ) / (16 * (s : ℝ))) * γd
      = (1 + u / 2) * γd := by rw [heq]
    _ ≤ ((1 - δs) * (1 + u)) * γd :=
        mul_le_mul_of_nonneg_right hhalf hγpos.le
    _ = (1 - δs) * (γd * (1 + u)) := by ring
    _ ≤ density438 W (bohrSet Γ' ρ') := hstep

/-- **C2 gain modulo `Sampler438`** in verbatim `Gain438` factor form
with `c = log 2 / 32`: wraps Sub439 `c2_gain438` at `d = 9216k²`,
`s = d(p+1)`.  This is a genuine `γ_j`-gain (`W_j` first endpoint). -/
theorem c2_gain442 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 0 < k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hsamp : Sampler438 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        density438 W (bohrSet Γ' ρ') := by
  have hdpos : 1 ≤ 9216 * k ^ 2 := by
    have h : 0 < 9216 * k ^ 2 := by positivity
    omega
  obtain ⟨Γ', ρ', h1, h2, h3, h4, h5, h6, h7⟩ :=
    c2_gain438 (d := 9216 * k ^ 2) (s := (9216 * k ^ 2) * (p + 1))
      hX hT hγpos hγ1 hp16 hdpos rfl hmom hsamp hδs
  refine ⟨Γ', ρ', h1, h2, h3, h4, h5, h6, ?_⟩
  have hdcast : (((9216 * k ^ 2 : ℕ) : ℝ)) = 9216 * (k : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfac : (1 : ℝ) + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2) =
      1 + Real.log 2 / (32 * (((9216 * k ^ 2 : ℕ) : ℝ))) := by
    rw [hdcast, div_div]
  calc γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2))
      = (1 + Real.log 2 / (32 * (((9216 * k ^ 2 : ℕ) : ℝ)))) * γd := by
        rw [hfac]; ring
    _ ≤ density438 W (bohrSet Γ' ρ') := h7

/-- **G2k gain modulo `Sampler438`** in verbatim `Gain438` G2k factor
form with the same `c = log 2 / 32`: generic sampler gain at `s = kp`
gives `(1 + (log 2)/(16k))`, weakened to `(1 + (log 2 /32)/k)`. -/
theorem g2k_gain442 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γd δs rankBd : ℝ} {p k : ℕ}
    (hk : 1 ≤ k)
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hp16 : 16 ≤ p)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hsamp : Sampler438 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        density438 W (bohrSet Γ' ρ') := by
  have hspos : 0 < k * p := Nat.mul_pos (by omega) (by omega)
  have hps : (p : ℝ) ≤ ((k * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpnn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    calc (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
      _ ≤ (k : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hk1 hpnn
  obtain ⟨Γ', ρ', h1, h2, h3, h4, h5, h6, h7⟩ :=
    sampler_gain_generic442 hX hT hγpos hγ1 hp16 hspos hps hmom hsamp hδs
  refine ⟨Γ', ρ', h1, h2, h3, h4, h5, h6, ?_⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ)) =
      Real.log 2 / (16 * (k : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp [hkR.ne', hpR.ne']
  have hfac : (1 : ℝ) + (Real.log 2 / 32) / (k : ℝ) ≤
      1 + Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ)) := by
    rw [heq, div_div]
    have h16le : (16 : ℝ) * (k : ℝ) ≤ 32 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) hkR.le
    have hle : Real.log 2 / (32 * (k : ℝ)) ≤ Real.log 2 / (16 * (k : ℝ)) :=
      div_le_div_of_nonneg_left hlog2.le (mul_pos (by norm_num) hkR) h16le
    linarith
  calc γd * (1 + (Real.log 2 / 32) / (k : ℝ))
      = (1 + (Real.log 2 / 32) / (k : ℝ)) * γd := by ring
    _ ≤ (1 + Real.log 2 * (p : ℝ) / (16 * ((k * p : ℕ) : ℝ))) * γd :=
        mul_le_mul_of_nonneg_right hfac hγpos.le
    _ ≤ density438 W (bohrSet Γ' ρ') := h7

/-! ## §4. Assembly at one edge: `gain442` -/

/-- **Assembly (`gain442`).**  One step's worth of data
(`Γ = univ.image γch`, regular `ρ`, endpoints `W, X'`, carrier `T ⊆ C`,
densities `≥ α`, discrepancy `≤ 1-ε`, moments for C2/G2k) modulo exactly
`Cor438` (Row) and `Sampler438` (C2/G2k) produces, simultaneously:

* Row: an endpoint `E ∈ {W,X'}` with density gain `(1+εδc/2)` in a
  regular sub-Bohr translate of rank `≤ |Γ|+1` (`W`-branch: `γ`-gain;
  `X'`-branch: `α`-gain — see `xprime_gain_not_gamma_gain442`);
* C2: a regular sub-Bohr `B' ⊆ B` with `γd`-gain
  `(1 + (log2/32)/(9216k²))` (verbatim `Gain438` C2 factor, `c=log2/32`);
* G2k: a regular sub-Bohr `B' ⊆ B` with `γd`-gain
  `(1 + (log2/32)/k)` (verbatim `Gain438` G2k factor, same `c`).

This is the corrected per-step form of `Gain438`: successors are the
densities produced here (cf. `gain438_of_successor442`), and the Row
branch/factor are the endpoint dichotomy above, not a `γ`-gain at
`c/(9216k²)`. -/
theorem gain442 {r : ℕ} (γch : Fin r → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γch) ρ)
    (hdpos : 0 < ((Finset.univ.image γch).card : ℝ))
    {W X' T C : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γch) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γch) ρ) (hTsub : T ⊆ C)
    {α ε δc γd δs rankBd : ℝ}
    (hα : 0 < α)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γch) ρ).card : ℝ))
    (hε : 0 < ε) (hδcpos : 0 < δc) (hTdens : δc ≤ (T.card : ℝ) / (C.card : ℝ))
    (hDisc : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then
          (((W.card : ℝ) /
            ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) ≤ 1 - ε)
    (hCor : Cor438 (G := G) ε δc)
    {k p : ℕ} (hk : 0 < k) (hp16 : 16 ≤ p)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hsamp : Sampler438 (Finset.univ.image γch) ρ W T C δs rankBd)
    (hmomC2 : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 C (fun x => (rowAvg438 W T x / γd) ^ ((9216 * k ^ 2) * (p + 1))))
    (hδsC2 : δs ≤ Real.log 2 * (p : ℝ) /
      (32 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ)))
    (hmomG2k : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 C (fun x => (rowAvg438 W T x / γd) ^ (k * p)))
    (hδsG2k : δs ≤ Real.log 2 * (p : ℝ) / (32 * ((k * p : ℕ) : ℝ))) :
    (∃ E, ∃ (χ : AddChar G ℂ) (τE ρ' : ℝ) (x' : G),
      (E = W ∨ E = X') ∧ (∃ y ∈ coordKer γch, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ ε * δc ≤ τE ^ 2 ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr (insert χ (Finset.univ.image γch)) ρ' ∧
      (insert χ (Finset.univ.image γch)).card ≤
        (Finset.univ.image γch).card + 1 ∧
      α ≤ (E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ) ∧
      ((E.card : ℝ) / ((bohrSet (Finset.univ.image γch) ρ).card : ℝ)) *
          (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x' ∧
      α * (1 + ε * δc / 2) ≤
        dens127 E (bohrSet (insert χ (Finset.univ.image γch)) ρ') x') ∧
    (∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Finset.univ.image γch ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet (Finset.univ.image γch) ρ ∧
      ((Γ'.card : ℝ) ≤ ((Finset.univ.image γch).card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (9216 * (k : ℝ) ^ 2)) ≤
        density438 W (bohrSet Γ' ρ')) ∧
    (∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Finset.univ.image γch ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet (Finset.univ.image γch) ρ ∧
      ((Γ'.card : ℝ) ≤ ((Finset.univ.image γch).card : ℝ) + rankBd) ∧
      γd * (1 + (Real.log 2 / 32) / (k : ℝ)) ≤
        density438 W (bohrSet Γ' ρ')) := by
  refine ⟨?_, ?_, ?_⟩
  · exact row_endpoint_gain442 hCor γch hρ0 hρ2 hreg hdpos hW hX' hT hC
      hWsub hX'sub hTsub hα hWdens hX'dens hε hδcpos hTdens hDisc
  · exact c2_gain442 hk hC hT hγpos hγ1 hp16 hmomC2 hsamp hδsC2
  · exact g2k_gain442 (by omega) hC hT hγpos hγ1 hp16 hmomG2k hsamp hδsG2k

/-! ## §5. Reverse trimming dichotomy + Row-form link -/

section Trim442

variable {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- Trim Row mean against the full frozen target type equals the
Sub441 `two_sided438` Row expectation (when `Xp j = univ`). -/
theorem rowMean_univ442 {F : ∀ i j, X i → X j → ℝ} {i j : Fin k} {x : X i} :
    rowMean438 F (fun _ => Finset.univ) i j x =
      weightedExpect uniformWeight (F i j x) := by
  simp only [rowMean438, weightedExpect, uniformWeight]
  rw [Finset.card_univ, div_eq_mul_inv, mul_comm]
  simp only [one_div]
  rw [← Finset.mul_sum]

/-- **Reverse-trimming dichotomy at `d = 9216k²`** (Sub438Trim
`trim438_spec438`: frozen targets `Xp` given; no reverse induction is
needed for the counting once `Xp` is frozen, cf. Sub438Trim §1).
Either every trimmed part keeps mass `≥ (1-1/(10000d))|X_i|` with Row
pointwise on kept rows, or some `i` has a bad carrier `T i` against a
frozen `Xp j` with double average `≤ 1-1/d` (disc ≤ `1-1/d` in
`Cor438` form once `F_ij(x,y)=1_{W_j}(x+y)/γ_j`). -/
theorem trim_dichotomy442 (F : ∀ i j, X i → X j → ℝ)
    (Xp : ∀ j, Finset (X j)) (hXp : ∀ j, (Xp j).Nonempty)
    (hk : 0 < k) :
    (∃ X'' : ∀ i, Finset (X i), ∃ T : ∀ i, Finset (X i),
      (∀ i, X'' i ⊆ Finset.univ) ∧
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ rowMean438 F Xp i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) *
          ((Fintype.card (X i) : ℝ)) ≤ ((X'' i).card : ℝ)) ∨
    (∃ (X'' : ∀ i, Finset (X i)) (T : ∀ i, Finset (X i))
      (i j : Fin k), i < j ∧
      (1 / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ))) *
          ((Fintype.card (X i) : ℝ)) ≤ ((T i).card : ℝ) ∧
      (∑ x ∈ T i, ∑ y ∈ Xp j, F i j x y) /
          (((T i).card : ℝ) * ((Xp j).card : ℝ)) ≤
        1 - 1 / (9216 * (k : ℝ) ^ 2) ∧
      ∀ x ∈ T i, rowMean438 F Xp i j x < 1 - 1 / (9216 * (k : ℝ) ^ 2)) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hkR 2)
  obtain ⟨X'', T, hsub, hrow, hdich⟩ :=
    trim438_spec438 F Xp hXp hdpos hk
  by_cases hall : ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) *
      ((Fintype.card (X i) : ℝ)) ≤ ((X'' i).card : ℝ)
  · exact Or.inl ⟨X'', T, hsub, hrow, hall⟩
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    rcases hdich i with hleft | ⟨j, hij, hcard, havg, hrows⟩
    · exact absurd hleft (not_le.mpr hi)
    · exact Or.inr ⟨X'', T, i, j, hij, hcard, havg, hrows⟩

end Trim442

/-! ## §6. Terminal case: Sub441 `two_sided438` exact forms -/

/-- Row test in Sub441 `two_sided438` form. -/
def rowPass442 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} : Prop :=
  ∀ i j, i < j → ∀ x,
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ weightedExpect uniformWeight (Fij i j x)

/-- C2 test in Sub441 form (`s = (9216k²)(p+1)`, threshold `2^(p+1)`). -/
def c2Pass442 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {p : ℕ} : Prop :=
  ∀ i j, i < j →
    uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1)) (Fij i j) ≤
      (2 : ℝ) ^ (p + 1)

/-- G2k test in Sub441 form (`R=2k, s=kp`, threshold `2^(kp)`). -/
def g2kPass442 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {p : ℕ} : Prop :=
  ∀ i j, i < j →
    uniformGridRawMoment (2 * k) (k * p) (Fij i j) ≤ (2 : ℝ) ^ (k * p)

/-- **Terminal step.**  If all three tests pass at a step, Sub441
`two_sided438` gives `2^{-|I|} ≤ Z_I ≤ 2^{|I|}` for every induced set
`I` (in particular the count lower bound `Z_[k] ≥ 2^{-k}` feeding
Sub440 `config438_of_count` modulo the `Zval438`/`Z438` identification). -/
theorem terminal442 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (hrow : rowPass442 (Fij := Fij))
    (hC2 : c2Pass442 (Fij := Fij) (p := p))
    (hG2k : g2kPass442 (Fij := Fij) (p := p)) :
    ∀ I : Finset (Fin k),
      ((2 : ℝ) ^ I.card)⁻¹ ≤ Zval438 Fij I ∧
        Zval438 Fij I ≤ (2 : ℝ) ^ I.card :=
  two_sided438 hB hp2 heven hpL hFB hrow hC2 hG2k

/-- Terminal count at `I = univ`: `2^{-k} ≤ Z_[k]`. -/
theorem terminal_univ442 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (hrow : rowPass442 (Fij := Fij))
    (hC2 : c2Pass442 (Fij := Fij) (p := p))
    (hG2k : g2kPass442 (Fij := Fij) (p := p)) :
    ((2 : ℝ) ^ k)⁻¹ ≤ Zval438 Fij Finset.univ ∧
      Zval438 Fij Finset.univ ≤ (2 : ℝ) ^ k := by
  have h := terminal442 hB hp2 heven hpL hFB hrow hC2 hG2k Finset.univ
  simpa using h

/-! ## §7. Half-density invariant (correct in-tree form) -/

/-- Conditional `γ ≥ α·(half ratio)` invariant: if `W` is at least as
large as `A' ∩ Bhalf` (doubling injectivity input), `A'` has density
`≥ α` in `Bhalf`, and `|Bhalf|/|B| ≥ h`, then `|W|/|B| ≥ α·h`.
With `h = 10^{-|Γ|}` (`half_ratio_bohr442`) this is the in-tree form;
`h = 1/4` would need a doubling-at-chosen-scale input not in tree. -/
theorem gamma_ge_alpha_of_half442 {A' B Bhalf W : Finset G} {α h : ℝ}
    (hBpos : 0 < (B.card : ℝ)) (hα : 0 ≤ α)
    (hWcard : ((A' ∩ Bhalf).card : ℝ) ≤ (W.card : ℝ))
    (hdens : α * (Bhalf.card : ℝ) ≤ ((A' ∩ Bhalf).card : ℝ))
    (hhalf : h ≤ (Bhalf.card : ℝ) / (B.card : ℝ)) :
    α * h ≤ (W.card : ℝ) / (B.card : ℝ) := by
  calc α * h ≤ α * ((Bhalf.card : ℝ) / (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf hα
    _ = (α * (Bhalf.card : ℝ)) / (B.card : ℝ) := by rw [mul_div_assoc]
    _ ≤ ((A' ∩ Bhalf).card : ℝ) / (B.card : ℝ) :=
        (div_le_div_iff₀ hBpos hBpos).mpr
          (mul_le_mul_of_nonneg_right hdens hBpos.le)
    _ ≤ (W.card : ℝ) / (B.card : ℝ) :=
        (div_le_div_iff₀ hBpos hBpos).mpr
          (mul_le_mul_of_nonneg_right hWcard hBpos.le)

/-- In-tree half ratio: `|B(Γ,ρ/2)|/|B(Γ,ρ)| ≥ 10^{-|Γ|}`
(`card_bohrSet_le_mul_card_bohrSet_half`, BohrCovering).  In
particular the ratio is *not* `≥ 1/2` from in-tree regularity alone
once `|Γ| ≥ 1`. -/
theorem half_ratio_bohr442 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hBpos : 0 < ((bohrSet Γ ρ).card : ℝ)) :
    ((10 : ℝ) ^ Γ.card)⁻¹ ≤
      ((bohrSet Γ (ρ / 2)).card : ℝ) / ((bohrSet Γ ρ).card : ℝ) := by
  have h := card_bohrSet_le_mul_card_bohrSet_half (Γ := Γ) (ρ := ρ) hρ0 hρ2
  have hpow : (0 : ℝ) < (10 : ℝ) ^ Γ.card := pow_pos (by norm_num) _
  rw [le_div_iff₀ hBpos]
  calc ((10 : ℝ) ^ Γ.card)⁻¹ * ((bohrSet Γ ρ).card : ℝ)
      ≤ ((10 : ℝ) ^ Γ.card)⁻¹ *
          ((10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpow.le)
    _ = ((bohrSet Γ (ρ / 2)).card : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]

/-- Combined invariant: `γ_j = |W_j|/|B_j| ≥ α · 10^{-|Γ_j|}`, i.e.
`log(1/γ_j) ≤ log(1/α) + |Γ_j|·log 10`, conditional on (i) doubling
cardinality `|A'∩B_j/2| ≤ |W_j|` and (ii) half density `≥ α`. -/
theorem gamma_ge_alpha_pow442 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A' W : Finset G} {α : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hBpos : 0 < ((bohrSet Γ ρ).card : ℝ)) (hα : 0 ≤ α)
    (hWcard : ((A' ∩ bohrSet Γ (ρ / 2)).card : ℝ) ≤ (W.card : ℝ))
    (hdens : α * ((bohrSet Γ (ρ / 2)).card : ℝ) ≤
      ((A' ∩ bohrSet Γ (ρ / 2)).card : ℝ)) :
    α * ((10 : ℝ) ^ Γ.card)⁻¹ ≤
      (W.card : ℝ) / ((bohrSet Γ ρ).card : ℝ) :=
  gamma_ge_alpha_of_half442 hBpos hα hWcard hdens
    (half_ratio_bohr442 hρ0 hρ2 hBpos)

/-! ## §8. Corrected two-density ledger (conditional monotonicity) -/

/-- **Ledger442 (conditional).**  Combined potential
`Φ_n = ∏_j (γ_j^{(n)} α_j^{(n)})`: if every step gains `(1+δ)` on some
`γ_j` or `α_j`, both sequences are coordinatewise monotone and `≤1`,
`Φ₀ ≥ Φmin > 0`, then after `n` steps
`n ≤ (2/δ)·log(1/Φmin)` and total rank `≤ n·R` (rank/step `≤ R`).
This is Sub440 `ledger438` applied to `γ_jα_j` via
`prod_gain_single438`/`combined_gain442`.  The monotonicity hypothesis
is the unproved `B_j ↦ B'_j` transfer for the non-gaining coordinate
(see report §Ledger); the Row `E=X'` branch charges to `α_j` here. -/
theorem ledger442 {k : ℕ} {γseq αseq : ℕ → Fin k → ℝ} {rankseq : ℕ → ℕ}
    {δ Φmin : ℝ} {R : ℕ}
    (hδpos : 0 < δ) (hδle : δ ≤ 1) (hΦpos : 0 < Φmin)
    (hΦ0 : Φmin ≤ ∏ j, γseq 0 j * αseq 0 j)
    (hγpos : ∀ n j, 0 < γseq n j) (hαpos : ∀ n j, 0 < αseq n j)
    (hγle1 : ∀ n j, γseq n j ≤ 1) (hαle1 : ∀ n j, αseq n j ≤ 1)
    (hmonoγ : ∀ n j, γseq n j ≤ γseq (n + 1) j)
    (hmonoα : ∀ n j, αseq n j ≤ αseq (n + 1) j)
    (hgain : ∀ n, (∃ j, γseq n j * (1 + δ) ≤ γseq (n + 1) j) ∨
      (∃ j, αseq n j * (1 + δ) ≤ αseq (n + 1) j))
    (hrank : ∀ n, rankseq n ≤ R) :
    ∀ n : ℕ, (n : ℝ) ≤ (2 / δ) * Real.log Φmin⁻¹ ∧
      (∑ i ∈ Finset.range n, rankseq i) ≤ n * R := by
  have hcombPos : ∀ n j, 0 < γseq n j * αseq n j :=
    fun n j => mul_pos (hγpos n j) (hαpos n j)
  have hcombLe1 : ∀ n j, γseq n j * αseq n j ≤ 1 := by
    intro n j
    have h := mul_le_mul (hγle1 n j) (hαle1 n j) (hαpos n j).le
      (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hcombMono : ∀ n j, γseq n j * αseq n j ≤
      γseq (n + 1) j * αseq (n + 1) j :=
    fun n j => mul_le_mul (hmonoγ n j) (hmonoα n j) (hαpos n j).le
      (hγpos (n + 1) j).le
  have hcombGain : ∀ n, ∃ j, (γseq n j * αseq n j) * (1 + δ) ≤
      γseq (n + 1) j * αseq (n + 1) j := by
    intro n
    rcases hgain n with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, combined_gain442 (hγpos (n + 1) j).le (hαpos n j).le
        (hmonoα n j) hj⟩
    · exact ⟨j, combined_gain442' (hαpos (n + 1) j).le (hγpos n j).le
        (hmonoγ n j) hj⟩
  have hstep : ∀ n, (∏ j, γseq n j * αseq n j) * (1 + δ) ≤
      ∏ j, γseq (n + 1) j * αseq (n + 1) j :=
    fun n => prod_gain_single438 (γ := fun j => γseq n j * αseq n j)
      (γ' := fun j => γseq (n + 1) j * αseq (n + 1) j)
      (fun j => hcombPos n j) (fun j => hcombMono n j) (hcombGain n)
  have hled := ledger438 hδpos hδle hΦpos hΦ0 hcombPos hcombLe1 hstep hrank
  intro n
  exact ⟨(hled n).2.1, (hled n).2.2⟩

#print axioms gain438_failures_false442
#print axioms row_endpoint_gain442
#print axioms c2_gain442
#print axioms g2k_gain442
#print axioms gain442
#print axioms trim_dichotomy442
#print axioms terminal442
#print axioms gamma_ge_alpha_pow442
#print axioms ledger442

end

end Erdos787Analytic.Sub444Assembly
