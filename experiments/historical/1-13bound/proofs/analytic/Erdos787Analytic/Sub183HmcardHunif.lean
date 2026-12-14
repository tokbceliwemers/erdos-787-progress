import Erdos787Analytic.Sub160AlignedIteration
import Erdos787Analytic.Sub148DyadicChain
import Erdos787Analytic.Sub154FreshGamma

/-!
# Sub183: `hMcard8` at `rho0160` and `hUnifT` for actual `init160` data

Scratch file only: `C:\Temp\opencode\sub183_hmcard_hunif.lean`.
Built against existing in-tree oleans; no in-tree file edited.

Read verbatim:
* `init160` (Sub160AlignedIteration.lean 1481-1503): outputs `Γ₀` dissociated,
  `Γ₀ ⊆ Spec_{1/2}(T₀)`, span property
  `∀χ, 1/2 < ‖μ̂_{T₀}χ‖ → χ ∈ signedSpan108 Γ₀`, `|Γ₀| ≤ 8ℓ₁₆₀T₀`,
  centre-form `AlignInv159 (1/8) Γ₀ B_init` for
  `B_init = (bohrSet Γ₀ (rho0160 Γ₀)).image (fun b => z₀+b)`,
  `β_init ≥ α₀`, `α_init ≤ α₀`, init floor, and
  `T_init := T₀ ∩ B_init` nonempty, `T_init ⊆ B_init`, `T_init ⊆ T₀`.
  `rho0160 Γ = 1/(42(|Γ|+1))` (line 120-121).
* Sub179 replacements (`mid167_of_localized_uniform_translated179`):
  needs `hMcard8 : p ≤ 8^|Γ|·|M|·|bohrSet Γ ρ|` at `ρ=ρ₀` and
  `hUnifT : ∀ψ∉M, ‖ĉ_{T'}(ψ+ψ)‖ ≤ |M|α_{T'}²/4` for the translated-back
  trace `T' = T_init.image (·-z₀) ⊆ bohrSet Γ₀ ρ₀`.

## (A) `hMcard8` at `ρ₀`: transports only with a huge factor; false in general

* `p_le_mul_pow_mul_card_signedSpan_mul_card_bohrSet183`: the in-tree
  `(ρ/10)^d p ≤ |B|` + `2^d ≤ |M|` argument (MidpointCount 3419 at `ρ=1/2`,
  using the sharper 13-bin bound) gives at general `ρ`
  `p ≤ (5/ρ)^d |M||B|`. At `ρ₀` this is
  `p ≤ (210(d+1))^d |M||B| = 8^d · ((105/4)(d+1))^d · |M||B|`
  (`p_le_mul_pow_rho0160_factor8_183`). The extra factor
  `((105/4)(d+1))^d` is `>1` for every `d≥1`: the `ρ=1/2` proof needs
  `13/2 ≤ 8` per dimension (13 bins), at `ρ₀` the generic bound uses
  `~420(d+1)` bins per dimension against a budget of `16=8·2`.
* `not_hMcard8_singleton1009` (Part D): the bound itself is FALSE for
  general dissociated `Γ` at `ρ₀`: `p=1009`, `Γ={γ}` standard character,
  `|M|=3`, `ρ₀=1/84`, `|B|≤8`, so `8·|M|·|B|≤192<1009`. Hence no proof
  from dissociativity + in-tree Bohr lower bounds exists; any init160
  discharge must use extra init-specific input linking `p,|Γ₀|,|B|`
  (none is in `init160`'s conclusions beyond `|Γ₀|≤8ℓ₀`, which does not
  bound `p/|B|`).

## (B) `hUnifT` for the produced trace: false whenever a half character exists

* `hUnifT_of_four_le183`: if `4 ≤ |M|α_{T'}` then `hUnifT` holds for every
  `T'` (triangle bound, Sub126 case A).
* `lt_norm_fourierCoeff_of_half183`: if `ψ∉M`, `ψ+ψ∈M`, `T'⊆bohrSet Γ ρ`
  nonempty and `|Γ|ρ≤1/42`, and `|M|α_{T'} < 82/21`, then
  `|M|α_{T'}²/4 < ‖ĉ_{T'}(ψ+ψ)‖`: `hUnifT` FAILS at `ψ`. Reason:
  `ψ+ψ∈M` is within `1/42` of `1` on the Bohr set, so its coefficient on
  any trace inside is `≥41α'/42` (main term), while the `hUnifT` RHS is
  `α'·(|M|α'/4)`.
* `exists_half_notMem_singleton183`: half characters exist for every
  singleton `Γ={γ}`, `γ≠0`, `p>3` (`ψ=γ/2∉{0,±γ}`, `2ψ=γ∈M`); so
  "`ψ∉M ⇒ ψ+ψ∉M`" is false in general. Applied at `init160`
  (`init160_weak_and_half183`): whenever the produced `Γ₀` has a half
  character and `|M|α_{T'}<82/21`, `hUnifT` is false for the actual
  produced trace. (Realization of a singleton `Γ₀` by `init160`'s
  maximal choice for some `T₀` — semicircle candidate — is NOT
  formalized here; the conditional statement is the exact obstruction.)
* `hUnif_of_maximal_untr183`: the positive maximality fragment: for the
  *un-traced* `T₀`, if `2≤|M|α₀` and `ψ+ψ∉M`, then
  `‖ĉ_{T₀}(ψ+ψ)‖≤|M|α₀²/4` from the span property. The trace step is
  exactly where this breaks; `sector_trichotomy159`'s spec case /
  Sub154's `fresh_trichotomy154` are the in-tree mechanisms that handle
  the traced `ψ+ψ∉M` case, and the half case is separate. Correct
  replacement shape: restrict to `ψ+ψ∉M` (Sub126 `hU1`) + regime
  `|M|α≥4` + half-case trichotomy.

## Correction check: ternary `p=65537` family is excluded by `hUnif`, not `hMcard8`

For every prime `p > 3^10`, `Γ=∅`, `B=bohrSet ∅ ρ=univ`,
`T` = casts of ternary-digit numbers `<3^10` with digits in `{0,1}`
(`|T|=1024`): `hMcard8` holds with equality (`ternary_hMcard_holds183`),
but `hUnif` FAILS at `ψ=γ/2` (`ψ+ψ=γ` standard character):
`‖ĉ_T γ‖ = (1024/p)·∏_{j<10}cos(π3^j/p) ≥ (1024/p)/10 > (1024/p)²/4`
(`ternary_hUnif_fails183`). So Sub179's localized-uniform replacement
is not vacuous on this family once `hUnif` is imposed — but per (B) its
`hUnifT` is also unsatisfiable at genuine init traces with half
characters and `|M|α'<82/21`.

All proofs complete; `#print axioms` checks at end.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma

namespace Erdos787Analytic.Sub183HMcardHunif

open Sub148DyadicChain

/-! ## Part 0: small utilities -/

/-- `|Γ|·rho0160 Γ ≤ 1/42`. -/
theorem card_mul_rho0160_le183 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) :
    (Γ.card : ℝ) * Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ ≤ 1 / 42 := by
  have hpos : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
  have heq : (Γ.card : ℝ)
      * Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ
      = (Γ.card : ℝ) / (42 * ((Γ.card : ℝ) + 1)) := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    rw [mul_one_div]
  rw [heq, div_le_iff₀ hpos]
  have e : (1 / 42 : ℝ) * (42 * ((Γ.card : ℝ) + 1)) = (Γ.card : ℝ) + 1 := by ring
  rw [e]
  linarith

/-- `signedSpan108 ∅ = {0}` (as in Sub179, reproved locally). -/
theorem signedSpan108_empty183 {p : ℕ} [Fact p.Prime] :
    signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)) = {0} := by
  ext ψ
  simp only [mem_signedSpan108, Finset.mem_singleton]
  constructor
  · rintro ⟨P, hP, N, hN, _hdisj, hψ⟩
    have hPeq : P = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      have hxP := hP hx
      simp at hxP)
    have hNeq : N = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      have hxN := hN hx
      simp at hxN)
    rw [hPeq, hNeq] at hψ
    simpa using hψ
  · intro hψ
    rw [hψ]
    exact signedSum_zero ∅

/-- `0 ≤ b` from `b² ≤ a²`, `0 ≤ a`. -/
theorem le_of_sq_le_sq183 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ^ 2 ≤ a ^ 2) :
    b ≤ a := by
  by_contra hcon
  push Not at hcon
  have hlt : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcon ha (by norm_num : (2 : ℕ) ≠ 0)
  linarith [h, hlt]

/-! ## Part A: weakened `hMcard` at general `ρ`, specialized at `rho0160` -/

/-- **General-`ρ` form of the MidpointCount 3419 argument:**
`(ρ/10)^d·p ≤ |B|` and `2^d ≤ |M|` give `p ≤ (5/ρ)^d·|M|·|B|`. -/
theorem p_le_mul_pow_mul_card_signedSpan_mul_card_bohrSet183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    (p : ℝ) ≤ (5 / ρ) ^ Γ.card * ((signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ) := by
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hB : ((ρ / 10) ^ Γ.card) * (p : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
    have h := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := ρ) hρ0.le hρ2
    rwa [ZMod.card p] at h
  have hMR : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h := Erdos787Analytic.Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated hdis
    exact_mod_cast h
  have hBnn : (0 : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := Nat.cast_nonneg _
  have hMnn : (0 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := Nat.cast_nonneg _
  have hprod : ((ρ : ℝ) / 5) ^ Γ.card * (p : ℝ) ≤
      ((signedSpan108 Γ).card : ℝ) * ((bohrSet Γ ρ).card : ℝ) := by
    have heq : ((ρ : ℝ) / 5) ^ Γ.card * (p : ℝ) =
        (2 : ℝ) ^ Γ.card * (((ρ / 10) ^ Γ.card) * (p : ℝ)) := by
      have e : (ρ : ℝ) / 5 = 2 * (ρ / 10) := by ring
      rw [e, mul_pow]
      ring
    rw [heq]
    calc (2 : ℝ) ^ Γ.card * (((ρ / 10) ^ Γ.card) * (p : ℝ))
        ≤ (2 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) :=
          mul_le_mul_of_nonneg_left hB (pow_nonneg (by norm_num) _)
      _ ≤ ((signedSpan108 Γ).card : ℝ) * ((bohrSet Γ ρ).card : ℝ) :=
          mul_le_mul_of_nonneg_right hMR hBnn
  have hscale : (p : ℝ) ≤ (5 / ρ) ^ Γ.card *
      (((signedSpan108 Γ).card : ℝ) * ((bohrSet Γ ρ).card : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hprod
      (pow_nonneg (show (0 : ℝ) ≤ 5 / ρ by positivity) Γ.card)
    have heq : (5 / ρ) ^ Γ.card * (((ρ : ℝ) / 5) ^ Γ.card * (p : ℝ)) = (p : ℝ) := by
      have hρne : ρ ≠ 0 := hρ0.ne'
      rw [← mul_assoc, ← mul_pow,
        show (5 : ℝ) / ρ * (ρ / 5) = 1 by field_simp, one_pow, one_mul]
    rwa [heq] at h
  calc (p : ℝ) ≤ (5 / ρ) ^ Γ.card *
        (((signedSpan108 Γ).card : ℝ) * ((bohrSet Γ ρ).card : ℝ)) := hscale
    _ = (5 / ρ) ^ Γ.card * ((signedSpan108 Γ).card : ℝ) *
          ((bohrSet Γ ρ).card : ℝ) := by ring

/-- At `rho0160 Γ₀`: `p ≤ (210(|Γ₀|+1))^{|Γ₀|}·|M|·|B|`. -/
theorem p_le_mul_pow_rho0160_183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ) :
    (p : ℝ) ≤ (210 * ((Γ.card : ℝ) + 1)) ^ Γ.card *
      ((signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card : ℝ) := by
  have h := p_le_mul_pow_mul_card_signedSpan_mul_card_bohrSet183 hdis
    (Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ)
    (le_trans (Erdos787Analytic.Sub160AlignedIteration.rho0160_le_one_div_42 Γ)
      (by norm_num))
  have heq : (5 : ℝ) / Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ
      = 210 * ((Γ.card : ℝ) + 1) := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    have hk : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
    field_simp
    ring
  rwa [heq] at h

/-- Factored form, displaying the exact obstruction factor relative to `8^d`:
`p ≤ 8^d · ((105/4)(d+1))^d · |M|·|B|` at `rho0160`. -/
theorem p_le_mul_pow_rho0160_factor8_183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} (hdis : DissociatedSet Γ) :
    (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * (((105 : ℝ) / 4) * ((Γ.card : ℝ) + 1)) ^ Γ.card *
      ((signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card : ℝ) := by
  have h := p_le_mul_pow_rho0160_183 hdis
  have heq : (210 * ((Γ.card : ℝ) + 1)) ^ Γ.card =
      (8 : ℝ) ^ Γ.card * (((105 : ℝ) / 4) * ((Γ.card : ℝ) + 1)) ^ Γ.card := by
    rw [← mul_pow]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- **Exact arithmetic obstruction:** the factor lost at `rho0160`
relative to `8^d` is `((105/4)(d+1))^d`, which is `>1` for `d ≥ 1`
(versus `(13/2)^d ≤ 8^d` at `ρ=1/2`). -/
theorem one_lt_factor_rho0160_183 {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) < (((105 : ℝ) / 4) * ((d : ℝ) + 1)) ^ d := by
  have hbase : (1 : ℝ) ≤ ((105 : ℝ) / 4) * ((d : ℝ) + 1) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hpos : (0 : ℝ) < ((105 : ℝ) / 4) * ((d : ℝ) + 1) := by positivity
  calc (1 : ℝ) = 1 ^ d := (one_pow d).symm
    _ < (((105 : ℝ) / 4) * ((d : ℝ) + 1)) ^ d := by
        apply pow_lt_pow_left₀ _ (by norm_num) (by omega : d ≠ 0)
        nlinarith [hbase, hpos]

/-! ## Part B: `hUnifT` fragments -/

/-- **Regime `|M|α ≥ 4`:** `hUnifT` holds for every `T'` (triangle bound). -/
theorem hUnifT_of_four_le183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T' : Finset (ZMod p)}
    (h4 : (4 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) * (((T'.card : ℝ) / (p : ℝ)))) :
    ∀ ψ ∉ signedSpan108 Γ,
      ‖fourierCoeff (ind40 T') (ψ + ψ)‖ ≤
        ((signedSpan108 Γ).card : ℝ) * ((((T'.card : ℝ) / (p : ℝ))) ^ 2) / 4 := by
  intro ψ _hψ
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hαnn : (0 : ℝ) ≤ (T'.card : ℝ) / (p : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpposR.le
  have hle := Erdos787Analytic.Sub126ThirdAlternative.norm_fourierCoeff_ind40_le_alpha126
    T' (ψ + ψ)
  have h1le : (1 : ℝ) ≤ (((signedSpan108 Γ).card : ℝ) *
      ((T'.card : ℝ) / (p : ℝ))) / 4 := by linarith [h4]
  have hαU : (T'.card : ℝ) / (p : ℝ) ≤
      ((signedSpan108 Γ).card : ℝ) * ((((T'.card : ℝ) / (p : ℝ))) ^ 2) / 4 := by
    calc (T'.card : ℝ) / (p : ℝ)
        = ((T'.card : ℝ) / (p : ℝ)) * 1 := by ring
      _ ≤ ((T'.card : ℝ) / (p : ℝ)) *
          ((((signedSpan108 Γ).card : ℝ) * ((T'.card : ℝ) / (p : ℝ))) / 4) :=
          mul_le_mul_of_nonneg_left h1le hαnn
      _ = ((signedSpan108 Γ).card : ℝ) * ((((T'.card : ℝ) / (p : ℝ))) ^ 2) / 4 := by
          ring
  exact le_trans hle hαU

/-- **`ĉ` vs `μ̂` normalization:** `‖ĉ_T χ‖ = (|T|/p)·‖μ̂_T χ‖`. -/
theorem norm_fourierCoeff_ind40_eq183 {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} (hT : T.Nonempty) (χ : AddChar (ZMod p) ℂ) :
    ‖fourierCoeff (ind40 T) χ‖ =
      (((T.card : ℝ) / (p : ℝ))) *
        ‖fourierCoeff (densityOfSubset T) χ‖ := by
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hμ := fourierCoeff_densityOfSubset_apply hT χ
  have hsum : (∑ x : ZMod p, ind40 T x * (starRingEnd ℂ) (χ x)) =
      ∑ x ∈ T, (starRingEnd ℂ) (χ x) := by
    have hterm : ∀ x : ZMod p, ind40 T x * (starRingEnd ℂ) (χ x) =
        if x ∈ T then (starRingEnd ℂ) (χ x) else 0 := by
      intro x
      by_cases hx : x ∈ T <;> simp [ind40, hx]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
      Finset.univ_inter]
  have hĉ : fourierCoeff (ind40 T) χ =
      ((p : ℂ))⁻¹ * ∑ x ∈ T, (starRingEnd ℂ) (χ x) := by
    unfold fourierCoeff
    rw [ZMod.card p, hsum]
  rw [hĉ, hμ]
  rw [norm_mul, norm_mul]
  have hinvp : ‖((p : ℂ))⁻¹‖ = ((p : ℝ))⁻¹ := by simp
  have hinvt : ‖(((T.card : ℂ))⁻¹)‖ = ((T.card : ℝ))⁻¹ := by simp
  rw [hinvp, hinvt]
  have heq : ((p : ℝ))⁻¹ * ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖ =
      (((T.card : ℝ) / (p : ℝ))) * (((T.card : ℝ))⁻¹ *
        ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖) := by
    field_simp
  exact heq

/-- **Positive maximality fragment (un-traced `T₀` only):** if `2 ≤ |M|α₀`
and `ψ+ψ ∉ M`, the span property gives `‖ĉ_{T₀}(ψ+ψ)‖ ≤ |M|α₀²/4`. -/
theorem hUnif_of_maximal_untr183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (hTne : T0.Nonempty)
    (hmax : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ)
    (h2q : (2 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) * (((T0.card : ℝ) / (p : ℝ)))) :
    ∀ ψ ∉ signedSpan108 Γ, ψ + ψ ∉ signedSpan108 Γ →
      ‖fourierCoeff (ind40 T0) (ψ + ψ)‖ ≤
        ((signedSpan108 Γ).card : ℝ) * ((((T0.card : ℝ) / (p : ℝ))) ^ 2) / 4 := by
  intro ψ _hψ h2ψ
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T0.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hμle : ‖fourierCoeff (densityOfSubset T0) (ψ + ψ)‖ ≤ 1 / 2 := by
    by_contra hc
    push Not at hc
    exact h2ψ (hmax (ψ + ψ) hc)
  have hnorm := norm_fourierCoeff_ind40_eq183 hTne (ψ + ψ)
  rw [hnorm]
  have h1le : (1 : ℝ) / 2 ≤ (((signedSpan108 Γ).card : ℝ) *
      ((T0.card : ℝ) / (p : ℝ))) / 4 := by linarith [h2q]
  calc (((T0.card : ℝ) / (p : ℝ))) *
        ‖fourierCoeff (densityOfSubset T0) (ψ + ψ)‖
      ≤ (((T0.card : ℝ) / (p : ℝ))) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hμle hαpos.le
    _ ≤ (((T0.card : ℝ) / (p : ℝ))) *
        ((((signedSpan108 Γ).card : ℝ) * ((T0.card : ℝ) / (p : ℝ))) / 4) :=
        mul_le_mul_of_nonneg_left h1le hαpos.le
    _ = ((signedSpan108 Γ).card : ℝ) * ((((T0.card : ℝ) / (p : ℝ))) ^ 2) / 4 := by
        ring

/-- **Half-character obstruction (exact):** if `ψ∉M`, `ψ+ψ∈M`,
`T'⊆bohrSet Γ ρ` nonempty, `|Γ|ρ≤1/42`, and `|M|α_{T'}<82/21`, then
`‖ĉ_{T'}(ψ+ψ)‖ > |M|α_{T'}²/4`. -/
theorem lt_norm_fourierCoeff_of_half183 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T' : Finset (ZMod p)}
    (hρ0 : 0 ≤ ρ) (hdevbound : (Γ.card : ℝ) * ρ ≤ 1 / 42)
    (hTsub : T' ⊆ bohrSet Γ ρ) (hTne : T'.Nonempty)
    {ψ : AddChar (ZMod p) ℂ} (_hψM : ψ ∉ signedSpan108 Γ)
    (h2ψM : ψ + ψ ∈ signedSpan108 Γ)
    (hq : ((signedSpan108 Γ).card : ℝ) * (((T'.card : ℝ) / (p : ℝ))) < 82 / 21) :
    ((signedSpan108 Γ).card : ℝ) * ((((T'.card : ℝ) / (p : ℝ))) ^ 2) / 4 <
      ‖fourierCoeff (ind40 T') (ψ + ψ)‖ := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
  set α : ℝ := (T'.card : ℝ) / (p : ℝ) with hαdef
  have hαpos : 0 < α := div_pos htposR hpposR
  have hdev : ∀ x ∈ T', ‖(ψ + ψ) x - 1‖ ≤ 1 / 42 := by
    intro x hx
    have h1 := norm_sub_one_le_of_mem_signedSpan108 hρ0 h2ψM (hTsub hx)
    exact le_trans h1 hdevbound
  have happrox := norm_fourierCoeff_ind40_sub_alpha_le
    (show (0 : ℝ) ≤ 1 / 42 by norm_num) hdev (T := T') (ψ := ψ + ψ) (δ := 1 / 42)
  have hnormα : ‖(((α : ℝ)) : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hαpos.le]
  have hlower : (41 : ℝ) / 42 * α ≤ ‖fourierCoeff (ind40 T') (ψ + ψ)‖ := by
    have htri : ‖(((α : ℝ)) : ℂ)‖ ≤
        ‖fourierCoeff (ind40 T') (ψ + ψ)‖ +
          ‖fourierCoeff (ind40 T') (ψ + ψ) - (((α : ℝ)) : ℂ)‖ := by
      have hsub := norm_sub_le (fourierCoeff (ind40 T') (ψ + ψ))
        (fourierCoeff (ind40 T') (ψ + ψ) - (((α : ℝ)) : ℂ))
      have heq3 : fourierCoeff (ind40 T') (ψ + ψ) -
          (fourierCoeff (ind40 T') (ψ + ψ) - (((α : ℝ)) : ℂ)) =
          (((α : ℝ)) : ℂ) := by ring
      rw [heq3] at hsub
      exact hsub
    rw [hnormα] at htri
    have happrox' : ‖fourierCoeff (ind40 T') (ψ + ψ) - (((α : ℝ)) : ℂ)‖ ≤
        α * (1 / 42) := happrox
    linarith [htri, happrox']
  have hRHSlt : ((signedSpan108 Γ).card : ℝ) * (α ^ 2) / 4 < (41 : ℝ) / 42 * α := by
    have hmul := mul_lt_mul_of_pos_left hq (show (0 : ℝ) < α / 4 by linarith [hαpos])
    have heq1 : (α / 4) * (((signedSpan108 Γ).card : ℝ) * α) =
        ((signedSpan108 Γ).card : ℝ) * (α ^ 2) / 4 := by ring
    have heq2 : (α / 4) * (82 / 21 : ℝ) = (41 : ℝ) / 42 * α := by ring
    rw [heq1, heq2] at hmul
    exact hmul
  exact lt_of_lt_of_le hRHSlt hlower

/-- **Half characters for singletons:** for `γ≠0`, `p>3`, `ψ=γ/2`
satisfies `ψ∉signedSpan108{γ}` and `ψ+ψ=γ∈signedSpan108{γ}`.
Hence `ψ∉M ⇒ ψ+ψ∉M` is false in general. -/
theorem exists_half_notMem_singleton183 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) :
    ∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ)) ∧
      ψ + ψ = γ ∧ ψ + ψ ∈ signedSpan108 ({γ} : Finset (AddChar (ZMod p) ℂ)) := by
  have hpprime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  set ψ : AddChar (ZMod p) ℂ := ((p + 1) / 2) • γ with hψdef
  have h2ψ : ψ + ψ = γ := by
    have h1 : (2 : ℕ) * ((p + 1) / 2) = p + 1 := by
      have hodd : Odd p := hpprime.odd_of_ne_two hp2
      obtain ⟨k, hk⟩ := hodd
      omega
    have h1' : ((p + 1) / 2) * 2 = p + 1 := by
      rw [mul_comm]; exact h1
    have h2 : ψ + ψ = (p + 1) • γ := by
      rw [hψdef, ← two_nsmul, ← mul_nsmul, h1']
    rw [h2, add_nsmul, one_nsmul,
      Erdos787Analytic.Sub110HMCard.nsmul_prime_eq_zero γ, zero_add]
  refine ⟨ψ, ?_, h2ψ, ?_⟩
  · -- `ψ ∉ {0, γ, -γ}`
    rw [Erdos787Analytic.Sub110HMCard.signedSpan108_singleton_eq hγ hp2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro hψ0
      apply hγ
      rw [← h2ψ, hψ0]
      simp
    · intro hψγ
      apply hγ
      have h : γ + γ = γ + 0 := by
        have e1 : ψ + ψ = γ := h2ψ
        rw [hψγ] at e1
        rw [e1]
        simp
      exact add_left_cancel h
    · intro hψneg
      -- Then `3 • γ = 0`, impossible for `p > 3`, `γ ≠ 0`.
      have h3γ : (3 : ℕ) • γ = 0 := by
        have e1 : ψ + ψ = γ := h2ψ
        rw [hψneg] at e1
        have e2 : (-γ) + (-γ) = γ := e1
        have e3 : (-γ) + (-γ) = -(γ + γ) := by rw [neg_add_rev]
        rw [e3] at e2
        have e4 : γ + γ + γ = 0 := by
          have e5 : γ + γ = -γ := by
            have h := congrArg Neg.neg e2
            simpa using h
          calc γ + γ + γ = -γ + γ := by rw [e5]
            _ = 0 := neg_add_cancel γ
        calc (3 : ℕ) • γ = γ + γ + γ := by
              rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, two_nsmul, one_nsmul]
          _ = 0 := e4
      -- Evaluate at `1`: `(γ 1)^3 = 1`, `(γ 1)^p = 1`, `γ 1 ≠ 1`.
      have ha1 : γ (1 : ZMod p) ≠ 1 := by
        intro h1
        apply hγ
        ext x
        obtain ⟨n, hn⟩ : ∃ n : ℕ, n • (1 : ZMod p) = x := by
          refine ⟨x.val, ?_⟩
          rw [nsmul_eq_mul, mul_one]
          exact ZMod.natCast_zmod_val x
        have hpx : p • (1 : ZMod p) = 0 := by
          rw [nsmul_eq_mul]
          simp
        rw [← hn, AddChar.map_nsmul_eq_pow, h1, one_pow]
        simp
      have hap : (γ (1 : ZMod p)) ^ p = 1 := by
        have hpx : p • (1 : ZMod p) = 0 := by
          rw [nsmul_eq_mul]
          simp
        calc (γ (1 : ZMod p)) ^ p = γ (p • (1 : ZMod p)) := by
              rw [AddChar.map_nsmul_eq_pow]
          _ = γ 0 := by rw [hpx]
          _ = 1 := by simp
      have ha3 : (γ (1 : ZMod p)) ^ 3 = 1 := by
        have h := congrFun (congrArg DFunLike.coe h3γ) 1
        simp only [AddChar.nsmul_apply, AddChar.map_nsmul_eq_pow] at h
        rw [h]
        simp
      have hdvd_p : orderOf (γ (1 : ZMod p)) ∣ p :=
        orderOf_dvd_iff_pow_eq_one.mpr hap
      have hdvd_3 : orderOf (γ (1 : ZMod p)) ∣ 3 :=
        orderOf_dvd_iff_pow_eq_one.mpr ha3
      rcases (Nat.dvd_prime hpprime).mp hdvd_p with hord | hord
      · have : (γ (1 : ZMod p)) = 1 := by
          have hpow := pow_orderOf_eq_one (γ (1 : ZMod p))
          rw [hord] at hpow
          simpa using hpow
        exact ha1 this
      · rw [hord] at hdvd_3
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd_3
        omega
  · rw [h2ψ]
    exact mem_signedSpan108.mpr ⟨{γ}, Finset.Subset.refl _, ∅, Finset.empty_subset _,
      by simp, by simp⟩

/-! ## Capstone: actual `init160` outputs -/

/-- **Capstone for actual `init160` data:** the produced `Γ₀,z₀` satisfy
the weakened `hMcard` at `rho0160` with factor `(210(|Γ₀|+1))^{|Γ₀|}`
(instead of `8^{|Γ₀|}`), and whenever a half character `ψ∉M`, `ψ+ψ∈M`
exists for the produced `Γ₀` with `|M|α_{T'}<82/21`, `hUnifT` fails for
the actual produced trace `T' = T_init.image (·-z₀)`. -/
theorem init160_weak_and_half183 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      DissociatedSet Γ0 ∧
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) ∧
      (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 ∧
      Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ∧
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b))
        ⊆ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b) ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) ⊆ T0 ∧
      (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).Nonempty ∧
      (p : ℝ) ≤ (210 * ((Γ0.card : ℝ) + 1)) ^ Γ0.card *
        ((signedSpan108 Γ0).card : ℝ) *
        ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).card : ℝ) ∧
      ((∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 ∧ ψ + ψ ∈ signedSpan108 Γ0 ∧
          ((signedSpan108 Γ0).card : ℝ) *
            ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) / (p : ℝ))) < 82 / 21) →
        ∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 ∧
          ((signedSpan108 Γ0).card : ℝ) *
              ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ^ 2) / 4 <
            ‖fourierCoeff (ind40
              ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).image (fun y => y - z0))) (ψ + ψ)‖) := by
  obtain ⟨Γ0, z0, hdis, hspec, hspan, hcardle, halign, hβ, hαle, hfloor,
    hsubB, hsubT, hne⟩ :=
    Erdos787Analytic.Sub160AlignedIteration.init160 hpodd hT0ne hα0le
  refine ⟨Γ0, z0, hdis, hspec, hspan, hcardle, halign, hβ, hsubB, hsubT, hne, ?_, ?_⟩
  · exact p_le_mul_pow_rho0160_183 hdis
  · rintro ⟨ψ, hψM, h2ψM, hq⟩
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
    refine ⟨ψ, hψM, ?_⟩
    have hlt := lt_norm_fourierCoeff_of_half183
      (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Γ0)
      (card_mul_rho0160_le183 Γ0) hT'sub hT'ne hψM h2ψM ?_
    · rw [hT'card] at hlt
      exact hlt
    · rw [hT'card]; exact hq

/-! ## Part C: ternary-digit family — `hMcard8` holds, `hUnif` fails -/

/-- Ternary-digit numbers (digits 0/1) below `3^n`, in `ℕ`. -/
def tern183 : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => tern183 n ∪ (tern183 n).image (· + 3 ^ n)

theorem mem_tern183_lt183 : ∀ {n x : ℕ}, x ∈ tern183 n → x < 3 ^ n := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simp only [tern183, Finset.mem_singleton] at hx
      omega
  | succ n ih =>
      intro x hx
      have hx' : x ∈ tern183 n ∪ (tern183 n).image (· + 3 ^ n) := hx
      rcases Finset.mem_union.mp hx' with hx1 | hx2
      · have h1 := ih hx1
        have h2 : (3 : ℕ) ^ n < 3 ^ (n + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
        omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        have h1 := ih hy
        have hpos : 0 < 3 ^ n := pow_pos (by norm_num) _
        have e : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
        omega

theorem tern183_disjoint183 (n : ℕ) :
    Disjoint (tern183 n) ((tern183 n).image (· + 3 ^ n)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
  have h1 := mem_tern183_lt183 hx1
  have h2 := mem_tern183_lt183 hy
  omega

theorem tern183_card183 : ∀ n : ℕ, (tern183 n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [tern183]
  | succ n ih =>
      have hunion : tern183 (n + 1) =
          tern183 n ∪ (tern183 n).image (· + 3 ^ n) := rfl
      rw [hunion, Finset.card_union_of_disjoint (tern183_disjoint183 n),
        Finset.card_image_of_injOn (s := tern183 n)
          (f := (· + 3 ^ n : ℕ → ℕ)) (by
            intro a _ b _ hab
            exact Nat.add_right_cancel hab), ih, pow_succ]
      ring

/-- Fourier sum over the ternary set at a character (over `ℕ` representatives). -/
noncomputable def ternSum183 {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ tern183 n, (starRingEnd ℂ) (χ ((m : ℕ) : ZMod p))

theorem ternSum_succ183 {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ) (n : ℕ) :
    ternSum183 χ (n + 1) =
      (1 + (starRingEnd ℂ) (χ (((3 ^ n : ℕ)) : ZMod p))) * ternSum183 χ n := by
  have hinj : ∀ x ∈ tern183 n, ∀ y ∈ tern183 n, x + 3 ^ n = y + 3 ^ n → x = y := by
    intro a _ b _ hab
    exact Nat.add_right_cancel hab
  have h2 : (∑ m ∈ tern183 n, (starRingEnd ℂ) (χ (((m + 3 ^ n : ℕ)) : ZMod p))) =
      ((starRingEnd ℂ) (χ (((3 ^ n : ℕ)) : ZMod p))) *
        (∑ m ∈ tern183 n, (starRingEnd ℂ) (χ ((m : ℕ) : ZMod p))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcast : (((m + 3 ^ n : ℕ)) : ZMod p) =
        ((m : ℕ) : ZMod p) + (((3 ^ n : ℕ)) : ZMod p) := by
      rw [Nat.cast_add]
    rw [hcast, AddChar.map_add_eq_mul, map_mul]
    ring
  unfold ternSum183
  have hunion : tern183 (n + 1) =
      tern183 n ∪ (tern183 n).image (· + 3 ^ n) := rfl
  rw [hunion, Finset.sum_union (tern183_disjoint183 n), Finset.sum_image hinj]
  rw [show (∑ m ∈ tern183 n, (starRingEnd ℂ) (χ (((m + 3 ^ n : ℕ)) : ZMod p))) =
      ((starRingEnd ℂ) (χ (((3 ^ n : ℕ)) : ZMod p))) *
        (∑ m ∈ tern183 n, (starRingEnd ℂ) (χ ((m : ℕ) : ZMod p))) from h2]
  ring

/-- `‖exp(θi) - 1‖² = 2 - 2cos θ`. -/
theorem norm_exp_sub_one_sq183 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.exp_ofReal_mul_I]
  have hre : (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) - 1).re =
      Real.cos θ - 1 := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) - 1).im =
      Real.sin θ := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith [hsc]

/-- `‖1 + exp(θi)‖ = 2cos(θ/2)` when `cos(θ/2) ≥ 0`. -/
theorem norm_one_add_exp183 {θ : ℝ} (hcos : 0 ≤ Real.cos (θ / 2)) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * Real.cos (θ / 2) := by
  have hsq : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.cos (θ / 2)) ^ 2 := by
    rw [Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re =
        1 + Real.cos θ := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him : ((1 : ℂ) + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im =
        Real.sin θ := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      rwa [show (2 : ℝ) * (θ / 2) = θ by ring] at h
    linear_combination hsc + 2 * hcos2
  apply le_antisymm
  · exact le_of_sq_le_sq183 (mul_nonneg (by norm_num) hcos) (norm_nonneg _) hsq.le
  · exact le_of_sq_le_sq183 (norm_nonneg _) (mul_nonneg (by norm_num) hcos) hsq.ge

/-- `ζ^n = exp(2πin/p·i)` for the standard root `zeta148`. -/
theorem zeta148_pow_eq_exp183 {p : ℕ} [Fact p.Prime] [NeZero p] (n : ℕ) :
    (zeta148 (p := p)) ^ n =
      Complex.exp ((((2 * Real.pi * (n : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have hpne : ((p : ℝ)) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).pos.ne'
  unfold zeta148
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- `γ ≠ 0` for the standard character. -/
theorem gamma148_ne_zero183 {p : ℕ} [Fact p.Prime] [NeZero p] :
    gamma148 (p := p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  intro hg
  have h1 : gamma148 (p := p) (1 : ZMod p) = 1 := by
    rw [hg]
    simp
  rw [gamma148_apply, ZMod.val_one, pow_one] at h1
  exact (zeta148_prim (p := p)).ne_one (Fact.out : p.Prime).one_lt h1

/-- One ternary factor: `‖1 + conj(γ(m))‖ = 2cos(πm/p)` for `2m ≤ p`. -/
theorem norm_one_add_conj_gamma183 {p : ℕ} [Fact p.Prime] [NeZero p]
    {m : ℕ} (hm : m < p) (hm2 : 2 * m ≤ p) :
    ‖(1 : ℂ) + (starRingEnd ℂ) (gamma148 (p := p) ((m : ℕ) : ZMod p))‖ =
      2 * Real.cos (Real.pi * (m : ℝ) / (p : ℝ)) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγm : gamma148 (p := p) ((m : ℕ) : ZMod p) = (zeta148 (p := p)) ^ m := by
    rw [gamma148_apply, ZMod.val_natCast_of_lt hm]
  have hcosnn : 0 ≤ Real.cos (Real.pi * (m : ℝ) / (p : ℝ)) := by
    have hle : Real.pi * (m : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hpposR]
      have hmR : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm2
      have hπ := Real.pi_pos.le
      calc Real.pi * (m : ℝ) = Real.pi * ((2 * (m : ℝ)) / 2) := by ring
        _ ≤ Real.pi * ((p : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left _ hπ
            linarith [hmR]
        _ = Real.pi / 2 * (p : ℝ) := by ring
    have hnn : 0 ≤ Real.pi * (m : ℝ) / (p : ℝ) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hle, hnn, Real.pi_pos], hle⟩
  rw [hγm, zeta148_pow_eq_exp183]
  have hconj : (starRingEnd ℂ)
      (Complex.exp ((((2 * Real.pi * (m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(2 * Real.pi * (m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hconj]
  have hcos' : 0 ≤ Real.cos ((-(2 * Real.pi * (m : ℝ) / (p : ℝ))) / 2) := by
    rw [show (-(2 * Real.pi * (m : ℝ) / (p : ℝ))) / 2 =
        -(Real.pi * (m : ℝ) / (p : ℝ)) by ring, Real.cos_neg]
    exact hcosnn
  have h := norm_one_add_exp183 (θ := (-(2 * Real.pi * (m : ℝ) / (p : ℝ)))) hcos'
  rw [h, show (-(2 * Real.pi * (m : ℝ) / (p : ℝ))) / 2 =
      -(Real.pi * (m : ℝ) / (p : ℝ)) by ring, Real.cos_neg]

/-- Cosine lower bound (Jordan-free, via `1 - x²/2 ≤ cos x`), `j < 9`. -/
theorem cos_pi_pow_three_ge183 {p : ℕ} (hp : 3 ^ 10 < p) {j : ℕ} (hj : j < 9) :
    (9 : ℝ) / 10 ≤ Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)) := by
  have hpRpos : (0 : ℝ) < (p : ℝ) := by
    have : (0 : ℝ) < ((3 ^ 10 : ℕ) : ℝ) := by positivity
    have hplt : ((3 ^ 10 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp59049 : (59049 : ℝ) < (p : ℝ) := by
    have h1 : ((3 ^ 10 : ℕ) : ℝ) = 59049 := by norm_num
    have h2 : ((3 ^ 10 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  set x : ℝ := Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ) with hxdef
  have hxnn : 0 ≤ x := by positivity
  have h3j : ((3 ^ j : ℕ) : ℝ) ≤ 6561 := by
    have hle : 3 ^ j ≤ 3 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((3 ^ j : ℕ) : ℝ) ≤ ((3 ^ 8 : ℕ) : ℝ) := by exact_mod_cast hle
    norm_num at hcast ⊢
    exact hcast
  have hxle : x ≤ 35 / 100 := by
    rw [hxdef, div_le_iff₀ hpRpos]
    calc Real.pi * ((3 ^ j : ℕ) : ℝ) ≤ 3.15 * 6561 := by
          apply mul_le_mul Real.pi_lt_d2.le h3j (by positivity) (by norm_num)
      _ ≤ (35 / 100 : ℝ) * (p : ℝ) := by nlinarith [hp59049]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ (35 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hxle 2
  have heq : (35 / 100 : ℝ) ^ 2 = 49 / 400 := by norm_num
  rw [heq] at hx2
  linarith [hcos, hx2]

/-- Cosine lower bound at `j = 9`. -/
theorem cos_pi_pow_three_nine_ge183 {p : ℕ} (hp : 3 ^ 10 < p) :
    (2 : ℝ) / 5 ≤ Real.cos (Real.pi * ((3 ^ 9 : ℕ) : ℝ) / (p : ℝ)) := by
  have hpRpos : (0 : ℝ) < (p : ℝ) := by
    have hplt : ((3 ^ 10 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hnn : (0 : ℝ) ≤ ((3 ^ 10 : ℕ) : ℝ) := by positivity
    linarith
  have hp59049 : (59049 : ℝ) < (p : ℝ) := by
    have h1 : ((3 ^ 10 : ℕ) : ℝ) = 59049 := by norm_num
    have h2 : ((3 ^ 10 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  set x : ℝ := Real.pi * ((3 ^ 9 : ℕ) : ℝ) / (p : ℝ) with hxdef
  have hxnn : 0 ≤ x := by positivity
  have hxle : x ≤ 105 / 100 := by
    rw [hxdef, div_le_iff₀ hpRpos]
    have h39 : ((3 ^ 9 : ℕ) : ℝ) = 19683 := by norm_num
    calc Real.pi * ((3 ^ 9 : ℕ) : ℝ) ≤ (3.15 : ℝ) * 19683 := by
          rw [h39]
          apply mul_le_mul Real.pi_lt_d2.le (le_refl _) (by norm_num) (by norm_num)
      _ ≤ (105 / 100 : ℝ) * (p : ℝ) := by nlinarith [hp59049]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : x ^ 2 ≤ (105 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hxnn hxle 2
  have heq : (105 / 100 : ℝ) ^ 2 = 441 / 400 := by norm_num
  rw [heq] at hx2
  linarith [hcos, hx2]

/-- Product lower bound `∏_{j<10} cos(π3^j/p) ≥ 1/10`. -/
theorem prod_cos_tern183 {p : ℕ} (hp : 3 ^ 10 < p) :
    (1 : ℝ) / 10 ≤ ∏ j ∈ Finset.range 10,
      Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)) := by
  rw [Finset.prod_range_succ]
  have h9 := cos_pi_pow_three_nine_ge183 hp
  have hprod9 : ((9 : ℝ) / 10) ^ 9 ≤ ∏ j ∈ Finset.range 9,
      Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)) := by
    have h := Finset.prod_le_prod₀ (s := Finset.range 9)
      (f := fun _ => (9 : ℝ) / 10)
      (g := fun j => Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)))
      (fun j _ => by norm_num)
      (fun j hj => cos_pi_pow_three_ge183 hp (Finset.mem_range.mp hj))
    simp only [Finset.prod_const, Finset.card_range] at h
    exact h
  have hprod9nn : (0 : ℝ) ≤ ∏ j ∈ Finset.range 9,
      Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro j hj
    have h := cos_pi_pow_three_ge183 hp (Finset.mem_range.mp hj)
    linarith
  calc (1 : ℝ) / 10 ≤ ((9 : ℝ) / 10) ^ 9 * (2 / 5) := by norm_num
    _ ≤ (∏ j ∈ Finset.range 9, Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ))) *
          Real.cos (Real.pi * ((3 ^ 9 : ℕ) : ℝ) / (p : ℝ)) :=
        mul_le_mul hprod9 h9 (by norm_num) hprod9nn

/-- Norm of the ternary Fourier sum: `‖F₁₀‖ = ∏ 2cos(π3^j/p)`. -/
theorem norm_ternSum183 {p : ℕ} [Fact p.Prime] (hp : 3 ^ 10 < p) :
    ‖ternSum183 (gamma148 (p := p)) 10‖ =
      ∏ j ∈ Finset.range 10,
        (2 * Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ))) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have key : ∀ n : ℕ, 3 ^ n ≤ p →
      ‖ternSum183 (gamma148 (p := p)) n‖ =
        ∏ j ∈ Finset.range n,
          (2 * Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ))) := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [ternSum183, tern183]
    | succ n ih =>
        intro hle
        have hle_n : 3 ^ n ≤ p :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hle
        rw [ternSum_succ183, norm_mul, ih hle_n, Finset.prod_range_succ]
        have hlt : (3 ^ n : ℕ) < p := by
          have h1 : (3 : ℕ) ^ n < 3 ^ (n + 1) :=
            Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
          omega
        have h2le : 2 * 3 ^ n ≤ p := by
          have hpos : 0 < 3 ^ n := pow_pos (by norm_num) _
          have e : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
          omega
        rw [norm_one_add_conj_gamma183 hlt h2le]
        exact mul_comm _ _
  exact key 10 hp.le

theorem norm_ternSum_ge183 {p : ℕ} [Fact p.Prime] (hp : 3 ^ 10 < p) :
    (1024 : ℝ) / 10 ≤ ‖ternSum183 (gamma148 (p := p)) 10‖ := by
  rw [norm_ternSum183 hp]
  have hprod := prod_cos_tern183 hp
  have hfactor : (∏ j ∈ Finset.range 10,
        (2 * Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)))) =
      1024 * ∏ j ∈ Finset.range 10,
        Real.cos (Real.pi * ((3 ^ j : ℕ) : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    norm_num
  rw [hfactor]
  have h := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 1024 by norm_num)
  linarith [h]

theorem tern183_cast_injOn183 {p : ℕ} (hp : 3 ^ 10 < p) :
    Set.InjOn (fun m : ℕ => ((m : ℕ) : ZMod p)) ↑(tern183 10) := by
  intro a ha b hb hab
  have haLt : a < 3 ^ 10 := mem_tern183_lt183 (Finset.mem_coe.mp ha)
  have hbLt : b < 3 ^ 10 := mem_tern183_lt183 (Finset.mem_coe.mp hb)
  have ha_p : a < p := lt_trans haLt hp
  have hb_p : b < p := lt_trans hbLt hp
  have h := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha_p, ZMod.val_natCast_of_lt hb_p] at h

/-- The ternary set in `ZMod p`: casts of ternary-digit numbers `<3^10`. -/
noncomputable def tern183Z {p : ℕ} : Finset (ZMod p) :=
  (tern183 10).image (fun m : ℕ => ((m : ℕ) : ZMod p))

theorem tern183Z_card183 {p : ℕ} (hp : 3 ^ 10 < p) :
    (tern183Z (p := p)).card = 1024 := by
  unfold tern183Z
  rw [Finset.card_image_of_injOn (tern183_cast_injOn183 hp), tern183_card183]
  norm_num

theorem bohrSet_empty183 {p : ℕ} [Fact p.Prime] (ρ : ℝ) :
    bohrSet (∅ : Finset (AddChar (ZMod p) ℂ)) ρ = Finset.univ := by
  ext x
  simp [mem_bohrSet]

/-- For the ternary family (`Γ=∅`), `hMcard8` holds with equality. -/
theorem ternary_hMcard_holds183 {p : ℕ} [Fact p.Prime] (ρ : ℝ) :
    (p : ℝ) ≤ (8 : ℝ) ^ ((∅ : Finset (AddChar (ZMod p) ℂ)).card) *
      (((signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ))).card : ℝ)) *
      ((bohrSet (∅ : Finset (AddChar (ZMod p) ℂ)) ρ).card : ℝ) := by
  rw [signedSpan108_empty183, bohrSet_empty183]
  simp [ZMod.card p]

/-- **Ternary exclusion:** `hUnif` fails for the ternary set at
`ψ = γ/2` (`ψ+ψ=γ`): `‖ĉ_T γ‖ ≥ (1024/p)/10 > (1024/p)²/4`. -/
theorem ternary_not_hUnif183 {p : ℕ} [Fact p.Prime] (hp : 3 ^ 10 < p) :
    ¬ ∀ ψ ∉ signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)),
      ‖fourierCoeff (ind40 (tern183Z (p := p))) (ψ + ψ)‖ ≤
        (((signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ))).card : ℝ)) *
          ((((tern183Z (p := p)).card : ℝ) / (p : ℝ)) ^ 2) / 4 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hpprime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    norm_num at hp
    omega
  intro hUnif
  set ψ : AddChar (ZMod p) ℂ := dyad148 (p := p) 1 with hψdef
  have hψdouble : ψ + ψ = gamma148 (p := p) := by
    have h1 := dyad_add_self148 (p := p) hp2 0
    have h2 := dyad_zero148 (p := p) hpprime.one_lt
    rw [hψdef]
    simpa using h1.trans h2
  have hψne : ψ ≠ 0 := by
    intro h0
    apply gamma148_ne_zero183 (p := p)
    rw [← hψdouble, h0]
    simp
  have hψM : ψ ∉ signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)) := by
    rw [signedSpan108_empty183]
    simp [hψne]
  specialize hUnif ψ hψM
  rw [hψdouble, signedSpan108_empty183, tern183Z_card183 hp] at hUnif
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hUnif
  have hcoeff : ‖fourierCoeff (ind40 (tern183Z (p := p))) (gamma148 (p := p))‖ =
      ((p : ℝ))⁻¹ * ‖ternSum183 (gamma148 (p := p)) 10‖ := by
    have hsum_univ : (∑ x : ZMod p, ind40 (tern183Z (p := p)) x *
          (starRingEnd ℂ) (gamma148 (p := p) x)) =
        ∑ x ∈ tern183Z (p := p), (starRingEnd ℂ) (gamma148 (p := p) x) := by
      have hterm : ∀ x : ZMod p, ind40 (tern183Z (p := p)) x *
            (starRingEnd ℂ) (gamma148 (p := p) x) =
          if x ∈ tern183Z (p := p) then (starRingEnd ℂ) (gamma148 (p := p) x) else 0 := by
        intro x
        by_cases hx : x ∈ tern183Z (p := p) <;> simp [ind40, hx]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
        Finset.univ_inter]
    have hsumT : (∑ x ∈ tern183Z (p := p), (starRingEnd ℂ) (gamma148 (p := p) x)) =
        ternSum183 (gamma148 (p := p)) 10 := by
      unfold tern183Z ternSum183
      rw [Finset.sum_image (fun a ha b hb hab =>
        tern183_cast_injOn183 hp (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)]
    have hĉ : fourierCoeff (ind40 (tern183Z (p := p))) (gamma148 (p := p)) =
        ((p : ℂ))⁻¹ * ternSum183 (gamma148 (p := p)) 10 := by
      unfold fourierCoeff
      rw [ZMod.card p, hsum_univ, hsumT]
    rw [hĉ, norm_mul]
    simp
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpgt : (59049 : ℝ) < (p : ℝ) := by
    have h1 : ((3 ^ 10 : ℕ) : ℝ) = 59049 := by norm_num
    have h2 : ((3 ^ 10 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 3 ^ 10 < p)
    linarith
  have hge := norm_ternSum_ge183 (p := p) hp
  rw [hcoeff] at hUnif
  have hle2 : ((p : ℝ))⁻¹ * (1024 / 10) ≤
      ((p : ℝ))⁻¹ * ‖ternSum183 (gamma148 (p := p)) 10‖ :=
    mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hppos.le)
  have ha04 : (1024 : ℝ) / (p : ℝ) < 2 / 5 := by
    rw [div_lt_iff₀ hppos]
    nlinarith [hpgt]
  have hapos : (0 : ℝ) < (1024 : ℝ) / (p : ℝ) := by positivity
  have hlt : (((1024 : ℕ) : ℝ) / (p : ℝ)) ^ 2 / 4 <
      ((p : ℝ))⁻¹ * (1024 / 10) := by
    have e1 : (((1024 : ℕ) : ℝ) / (p : ℝ)) = (1024 : ℝ) / (p : ℝ) := by norm_num
    rw [e1]
    calc ((1024 : ℝ) / (p : ℝ)) ^ 2 / 4
        = ((1024 : ℝ) / (p : ℝ)) * ((1024 : ℝ) / (p : ℝ) / 4) := by ring
      _ < ((1024 : ℝ) / (p : ℝ)) * (1 / 10) := by
          apply mul_lt_mul_of_pos_left _ hapos
          linarith [ha04]
      _ = ((p : ℝ))⁻¹ * (1024 / 10) := by
          field_simp
  linarith [hUnif, hle2, hlt]

/-! ## Part D: `hMcard8` at `rho0160` is false for general dissociated `Γ`

Concrete singleton counterexample at `p = 1009`: `|B| ≤ 8`, `|M| = 3`,
`8·3·8 = 192 < 1009`. -/

/-- Dissociativity of singletons `{γ}`, `γ ≠ 0`. -/
theorem dissociatedSet_singleton183 {p : ℕ} [Fact p.Prime]
    {γ : AddChar (ZMod p) ℂ} (hγ : γ ≠ 0) :
    DissociatedSet ({γ} : Finset (AddChar (ZMod p) ℂ)) := by
  intro S hS T hT hsum
  have hSsub : S ⊆ ({γ} : Finset (AddChar (ZMod p) ℂ)) := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ ({γ} : Finset (AddChar (ZMod p) ℂ)) := Finset.mem_powerset.mp hT
  rcases Erdos787Analytic.Sub110HMCard.eq_empty_or_singleton_of_subset_singleton hSsub with rfl | rfl <;>
    rcases Erdos787Analytic.Sub110HMCard.eq_empty_or_singleton_of_subset_singleton hTsub with rfl | rfl <;>
    simp_all

/-- Lower bound `‖ζ^n - 1‖ ≥ 4·dist(n,0)/p` (Jordan, via cosine bound). -/
theorem norm_zeta148_pow_sub_one_ge183 {p : ℕ} [Fact p.Prime] [NeZero p]
    {n : ℕ} (hn : n < p) :
    (4 : ℝ) * ((min n (p - n) : ℕ) : ℝ) / (p : ℝ) ≤
      ‖(zeta148 (p := p)) ^ n - 1‖ := by
  have hpprime : p.Prime := Fact.out
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hsq : ‖(zeta148 (p := p)) ^ n - 1‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (n : ℝ) / (p : ℝ)) := by
    rw [zeta148_pow_eq_exp183]
    exact norm_exp_sub_one_sq183 _
  have key : ∀ k : ℕ, 2 * k ≤ p →
      ((4 : ℝ) * (k : ℝ) / (p : ℝ)) ^ 2 ≤
        2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / (p : ℝ)) := by
    intro k hk
    have hkR : (2 : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (p : ℝ) with hθdef
    have hθnn : 0 ≤ θ := by
      rw [hθdef]
      positivity
    have hθle : θ ≤ Real.pi := by
      rw [hθdef, div_le_iff₀ hppos]
      calc 2 * Real.pi * (k : ℝ) = Real.pi * (2 * (k : ℝ)) := by ring
        _ ≤ Real.pi * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hkR Real.pi_pos.le
    have hcos := Real.cos_le_one_sub_mul_cos_sq
      (x := θ)
      (by rw [abs_of_nonneg hθnn]; exact hθle)
    have h1 : ((4 : ℝ) * (k : ℝ) / (p : ℝ)) ^ 2 =
        (4 / Real.pi ^ 2) * θ ^ 2 := by
      rw [hθdef]
      field_simp
      ring
    rw [h1]
    have hmul : (2 : ℝ) * Real.cos θ ≤ 2 * (1 - 2 / Real.pi ^ 2 * θ ^ 2) :=
      mul_le_mul_of_nonneg_left hcos (by norm_num)
    have heq : (4 / Real.pi ^ 2) * θ ^ 2 = 2 - 2 * (1 - 2 / Real.pi ^ 2 * θ ^ 2) := by
      ring
    rw [heq]
    linarith [hmul]
  by_cases hcase : 2 * n ≤ p
  · have hmin : min n (p - n) = n := min_eq_left (by omega)
    rw [hmin]
    have hge := key n hcase
    rw [← hsq] at hge
    exact le_of_sq_le_sq183 (norm_nonneg _) (by positivity) hge
  · set m : ℕ := p - n with hmdef
    have hmin : min n (p - n) = m :=
      min_eq_right (by omega)
    rw [hmin]
    have hm2 : 2 * m ≤ p := by omega
    have hnm : (n : ℝ) + (m : ℝ) = (p : ℝ) := by
      have h : n + m = p := by omega
      exact_mod_cast h
    have hθ : 2 * Real.pi * (n : ℝ) / (p : ℝ) =
        2 * Real.pi - 2 * Real.pi * (m : ℝ) / (p : ℝ) := by
      have hpne : ((p : ℝ)) ≠ 0 := hppos.ne'
      rw [div_eq_iff hpne, sub_mul, div_mul_cancel₀ _ hpne]
      linear_combination 2 * Real.pi * hnm
    have hcosθ : Real.cos (2 * Real.pi * (n : ℝ) / (p : ℝ)) =
        Real.cos (2 * Real.pi * (m : ℝ) / (p : ℝ)) := by
      rw [hθ, Real.cos_two_pi_sub]
    have hge := key m hm2
    have hnn : (0 : ℝ) ≤ (4 : ℝ) * (m : ℝ) / (p : ℝ) := by positivity
    rw [← hcosθ, ← hsq] at hge
    exact le_of_sq_le_sq183 (norm_nonneg _) hnn hge

instance factPrime1009_183 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- **Singleton counterexample to `hMcard8` at `rho0160`:** `p=1009`,
`Γ={γ148}`, `ρ₀=1/84`, `|M|=3`, `|bohrSet Γ ρ₀| ≤ 8`, so
`8^1·|M|·|B| ≤ 192 < 1009`. Hence the `ρ=1/2` proof does not transport
and the statement is false for general dissociated `Γ` at `ρ₀`. -/
theorem not_hMcard8_singleton1009 :
    ¬ ((1009 : ℝ) ≤ (8 : ℝ) ^ (({gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ)).card) *
      (((signedSpan108 ({gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))).card : ℝ)) *
      ((bohrSet ({gamma148 (p := 1009)} :
        Finset (AddChar (ZMod 1009) ℂ))
        (Erdos787Analytic.Sub160AlignedIteration.rho0160
          ({gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ)))).card : ℝ)) ∧
    DissociatedSet ({gamma148 (p := 1009)} : Finset (AddChar (ZMod 1009) ℂ)) := by
  haveI : NeZero 1009 := ⟨by norm_num⟩
  set γ : AddChar (ZMod 1009) ℂ := gamma148 (p := 1009) with hγdef
  set B183 : Finset (ZMod 1009) :=
    bohrSet ({γ} : Finset (AddChar (ZMod 1009) ℂ))
      (Erdos787Analytic.Sub160AlignedIteration.rho0160
        ({γ} : Finset (AddChar (ZMod 1009) ℂ))) with hBdef
  have hγ : γ ≠ 0 := gamma148_ne_zero183
  have hcardΓ : (({γ} : Finset (AddChar (ZMod 1009) ℂ)).card) = 1 :=
    Finset.card_singleton γ
  have hMcard : (signedSpan108 ({γ} : Finset (AddChar (ZMod 1009) ℂ))).card = 3 :=
    Erdos787Analytic.Sub110HMCard.card_signedSpan108_singleton hγ (by norm_num)
  have hrho : Erdos787Analytic.Sub160AlignedIteration.rho0160
        ({γ} : Finset (AddChar (ZMod 1009) ℂ)) = 1 / 84 := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    rw [hcardΓ]
    norm_num
  have hsub : B183 ⊆ (Finset.range 4).image (fun n : ℕ => ((n : ℕ) : ZMod 1009)) ∪
      (Finset.range 4).image (fun k : ℕ => ((1009 - k : ℕ) : ZMod 1009)) := by
    intro x hx
    rw [hBdef, hrho] at hx
    have hdev : ‖γ x - 1‖ ≤ 1 / 84 :=
      mem_bohrSet.mp hx γ (Finset.mem_singleton_self γ)
    rw [hγdef, gamma148_apply] at hdev
    have hlt : x.val < 1009 := ZMod.val_lt x
    have hge := norm_zeta148_pow_sub_one_ge183 (p := 1009) hlt
    have hminR : ((min x.val (1009 - x.val) : ℕ) : ℝ) ≤ 1009 / 336 := by
      have h1 : (4 : ℝ) * ((min x.val (1009 - x.val) : ℕ) : ℝ) / 1009 ≤ 1 / 84 :=
        le_trans hge hdev
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1009)] at h1
      linarith [h1]
    have hminlt : min x.val (1009 - x.val) < 4 := by
      have h : ((min x.val (1009 - x.val) : ℕ) : ℝ) < 4 :=
        lt_of_le_of_lt hminR (by norm_num)
      exact_mod_cast h
    rcases min_choice x.val (1009 - x.val) with hmin | hmin
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨x.val, Finset.mem_range.mpr ?_, ?_⟩
      · rw [hmin] at hminlt
        exact hminlt
      · exact ZMod.natCast_zmod_val x
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨1009 - x.val, Finset.mem_range.mpr ?_, ?_⟩
      · rw [hmin] at hminlt
        exact hminlt
      · rw [show 1009 - (1009 - x.val) = x.val by omega]
        exact ZMod.natCast_zmod_val x
  have hcardnat : B183.card ≤ 8 := by
    calc B183.card ≤ ((Finset.range 4).image (fun n : ℕ => ((n : ℕ) : ZMod 1009)) ∪
          (Finset.range 4).image (fun k : ℕ =>
            ((1009 - k : ℕ) : ZMod 1009))).card :=
        Finset.card_le_card hsub
      _ ≤ ((Finset.range 4).image (fun n : ℕ => ((n : ℕ) : ZMod 1009))).card +
          ((Finset.range 4).image (fun k : ℕ =>
            ((1009 - k : ℕ) : ZMod 1009))).card :=
        Finset.card_union_le _ _
      _ ≤ 4 + 4 := by
          apply add_le_add
          · simpa using (Finset.card_image_le (s := Finset.range 4)
              (f := fun n : ℕ => ((n : ℕ) : ZMod 1009)))
          · simpa using (Finset.card_image_le (s := Finset.range 4)
              (f := fun k : ℕ => ((1009 - k : ℕ) : ZMod 1009)))
      _ = 8 := rfl
  refine ⟨?_, dissociatedSet_singleton183 hγ⟩
  intro hle
  rw [hcardΓ, hMcard] at hle
  have hB8 : (B183.card : ℝ) ≤ 8 := by exact_mod_cast hcardnat
  have h24 : (8 : ℝ) ^ (1 : ℕ) * ((3 : ℕ) : ℝ) * (B183.card : ℝ) ≤ 192 := by
    rw [pow_one]
    push_cast
    linarith [hB8]
  linarith [hle, h24]

end Erdos787Analytic.Sub183HMcardHunif

#print axioms Erdos787Analytic.Sub183HMcardHunif.p_le_mul_pow_rho0160_factor8_183
#print axioms Erdos787Analytic.Sub183HMcardHunif.one_lt_factor_rho0160_183
#print axioms Erdos787Analytic.Sub183HMcardHunif.hUnifT_of_four_le183
#print axioms Erdos787Analytic.Sub183HMcardHunif.hUnif_of_maximal_untr183
#print axioms Erdos787Analytic.Sub183HMcardHunif.lt_norm_fourierCoeff_of_half183
#print axioms Erdos787Analytic.Sub183HMcardHunif.exists_half_notMem_singleton183
#print axioms Erdos787Analytic.Sub183HMcardHunif.init160_weak_and_half183
#print axioms Erdos787Analytic.Sub183HMcardHunif.ternary_hMcard_holds183
#print axioms Erdos787Analytic.Sub183HMcardHunif.ternary_not_hUnif183
#print axioms Erdos787Analytic.Sub183HMcardHunif.not_hMcard8_singleton1009
