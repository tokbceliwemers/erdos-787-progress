import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub148DyadicChain
import Erdos787Analytic.Sub160AlignedIteration

/-!
# Sub162: the fuel bound `hN160` — derivation via `2^γ` growth + threshold termination

Scratch file only: `C:\Temp\opencode\sub162_fuel_bound.lean`.

## The question

`Sub160AlignedIteration.iteration160` takes the named hypothesis (lines
1194--1196 there)

`hN160 : ∀ Γ B T s, Γ.card = Γ₀.card + s → Inv160 Γ₀ Γ B → T ⊆ B →
  T ⊆ T₀ → T.Nonempty → (s : ℝ) ≤ 1000 * (ℓ160 T₀ + 1)^2`,

used at exactly one place: `hs1F_of` (lines 1234--1240 there), which bounds
any insert successor `s + 1 ≤ F = ⌊1000(ℓ+1)²⌋₊` before recursing.  At fuel
exhaustion this forces the Alt1 case of `Hstep160`.

## Why the Bernstein / β-growth attempts do not close (and do not need to)

Every step inserts (`γ(i+1) = γ i + 1` in all three cases of `StepRel160`,
and `invariants160` gives `γ n = γ 0 + n`), so `N = γ_N − γ₀ ≤ γ_N`.
Bernstein at `T_N` (`Γ_N ⊆ Spec_{1/2}(T_N)`) gives
`γ_N ≤ 8 log(2/α_N) ≤ 8(ℓ + Loss_N + …)` with per-step loss `O(ℓ + γᵢ)`,
i.e. `Loss_N = O(N(ℓ+N))`: the resulting inequality
`N ≤ 8ℓ + 8N·O(ℓ+N)` has coefficient `> 1` and bounds nothing.  The
β-growth attempt bounds only the *sector* count.  Both are circular.
Moreover `StepRel160` + Bernstein + β-floor alone really are insufficient
(`exists_seq162` / `exists_seq162_two_pow` below: spec-only abstract
sequences of arbitrary length `N > 1000(ℓ+1)²` satisfying all of them).

## The closing inputs (both already in-tree / in the trichotomy)

1. **Dissociated growth** (`Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated`):
   `2^{γᵢ} ≤ |Mᵢ|` at every dissociated state.  This is the `hMpow`
   hypothesis of `invariants160`/`bookkeeping160`.
2. **Threshold termination** (`sector_trichotomy159`, proof lines
   28562--28566 in `MidpointCount`): its first case split is on
   `uniform_fixed : ∀ ψ ∉ M, ‖μ̂_T(ψ+ψ)‖ ≤ α₀|M|/4`, which yields
   `alt1_aligned159`.  Once `α₀·|Mᵢ| ≥ 4`, uniform-fixed holds
   *vacuously*, since `‖μ̂_T(ψ+ψ)‖ ≤ 1 ≤ α₀|M|/4`
   (`norm_fourierCoeff_densityOfSubset_le_one`).  Equivalently every
   non-alt1 case of the trichotomy implies `α₀·|Mᵢ| < 4` (sector/spec
   triggers `α₀|M|/4 < ‖μ̂‖ ≤ 1`; half case has `α₀|M| < 4` as an explicit
   conjunct).  So a run that has not stopped at alt1 has
   `α₀·|Mᵢ| < 4` at every earlier state (`hstop` below).

Hence at every `i < N`: `2^{γ₀+i} ≤ |Mᵢ| < 4/α₀`, so `γ₀ + i < 2ℓ + 2`
(`threshold_arith162`, using `log 2 > 1/2`), and already
`N ≤ 2ℓ + 3 ≤ 1000(ℓ+1)²` for `ℓ ≥ 1`.  This is `fuel_bound162`.

## Precise integration statement / caveats

* `fuel_bound162` discharges the `hN160` *step-count* bound for abstract
  `StepRel160` sequences **given** `hMpow` (`2^γ ≤ M`) and `hstop`
  (`∀ i < N, α₀·Mᵢ < 4`).  `hstop` is exactly "the run stops at the
  alt1/threshold case", which `sector_trichotomy159` supplies: at a
  threshold state only its alt1 disjunct can hold
  (`trichotomy_alt1_of_threshold162`).
* Single-state form (`corollary162` = `hN160_cases162`, matching the
  `hN160` quantifiers at the `hs1F_of` use site): every `Inv160` state
  satisfies `4 ≤ α₀|M| ∨ (s:ℝ) ≤ 1000(ℓ+1)²`.  In `iteration160` the
  first disjunct at a successor is the stopping case, the second is
  `s + 1 ≤ F` for recursion.
* Caveat (not a fuel issue): `termination_threshold162` gives
  `alt1_aligned159` in its exact form
  `|M||T|²(107α/256 − α₀/4) ≤ P40 T`.  Converting this into
  `Hstep160`'s `/8` alt1 form (needed by `alt1_stop160`) requires
  `64α₀ ≤ 75α` at the stopping state (`alt1_aligned159_eight`, FLAG F2
  in-tree); and `sector_trichotomy159`'s `AlignInv159` (deviation on all
  of `signedSpan108 Γ`, `dev ≤ 1/8`) is a different definition from
  `Sub160AlignedIteration.AlignInv159` (centre form).  Reconciling
  `Hstep160` with the sub159 package is the sub161 integration task;
  the fuel bound itself is closed here.
* The `+1`-per-insert growth (`card_signedSpan108_insert_ge143`) alone
  would give only `N ≤ 4/α₀ = 2e^ℓ` (`inserts_to_threshold162`); it is
  the exponential `2^γ ≤ |M|` growth, not the `+1` growth, that bounds
  `N` by `O(ℓ)`.

**No `sorry`/`admit`/`axiom`/`native_decide`.**
-/

namespace Erdos787Analytic.Sub162FuelBound

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma

/-! ## Part 1: threshold termination (`termination_threshold162`) -/

/-- `‖μ̂_T ψ‖ ≤ 1` (wrapper for the in-tree
`norm_fourierCoeff_densityOfSubset_le_one`). -/
theorem norm_muHat_le_one162 {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} (hT : T.Nonempty) (ψ : AddChar (ZMod p) ℂ) :
    ‖fourierCoeff (densityOfSubset T) ψ‖ ≤ 1 :=
  norm_fourierCoeff_densityOfSubset_le_one hT ψ

/-- **Uniform-fixed at threshold.**  If `4 ≤ α₀·|M|` then
`∀ ψ ∉ M, ‖μ̂_T(ψ+ψ)‖ ≤ α₀|M|/4`, since `‖μ̂_T(ψ+ψ)‖ ≤ 1 ≤ α₀|M|/4`.
This is the `hUnifFixed` hypothesis of `alt1_aligned159` and the first
case split in the proof of `sector_trichotomy159`. -/
theorem uniform_fixed_of_threshold162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T : Finset (ZMod p)} {α0 : ℝ}
    (hTne : T.Nonempty)
    (hthresh : 4 ≤ α0 * ((signedSpan108 Γ).card : ℝ)) :
    ∀ ψ ∉ signedSpan108 Γ,
      ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ≤
        α0 * ((signedSpan108 Γ).card : ℝ) / 4 := by
  intro ψ _
  have h1 := norm_muHat_le_one162 hTne (ψ + ψ)
  linarith [h1, hthresh]

/-- **Threshold implies sub-threshold trigger bound.**  Any sector/spec
trigger `α₀|M|/4 < ‖μ̂_T ψ‖` forces `α₀|M| < 4` (as `‖μ̂‖ ≤ 1`).  This is
what gives `hstop` for every non-alt1 step of `sector_trichotomy159`
(the half case records `α₀|M| < 4` explicitly). -/
theorem alpha_mul_card_lt_four_of_trigger162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T : Finset (ZMod p)} {α0 : ℝ}
    {ψ : AddChar (ZMod p) ℂ} (hTne : T.Nonempty)
    (htrig : α0 * ((signedSpan108 Γ).card : ℝ) / 4 <
      ‖fourierCoeff (densityOfSubset T) ψ‖) :
    α0 * ((signedSpan108 Γ).card : ℝ) < 4 := by
  have h1 := norm_muHat_le_one162 hTne ψ
  linarith [htrig, h1]

/-- **`termination_threshold162`.**  At any state satisfying the
`alt1_aligned159` hypotheses (`AlignInv159 dev Γ B` in the sub159 form,
`0 ≤ dev ≤ 1/8`, `T ⊆ B` nonempty, `0 ≤ α₀`) with `4 ≤ α₀·|M|`, the
alt1 conclusion holds:
`|M|·|T|²·(107α/256 − α₀/4) ≤ P40 T`.  Proof: uniform-fixed is vacuous
at threshold, then `alt1_aligned159`. -/
theorem termination_threshold162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev α0 : ℝ} {T B : Finset (ZMod p)}
    (hAlign : Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty) (hα0nn : 0 ≤ α0)
    (hthresh : 4 ≤ α0 * ((signedSpan108 Γ).card : ℝ)) :
    ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
      ((P40 T : ℕ) : ℝ) :=
  Sub159AlignedTrichotomy.alt1_aligned159 hAlign hdev0 hdev8 hsub hTne hα0nn
    (uniform_fixed_of_threshold162 hTne hthresh)

/-- **`sector_trichotomy159` alt1 case fires at threshold.**  Under the
full trichotomy hypotheses plus `4 ≤ α₀·|M|`, the first disjunct of
`sector_trichotomy159` holds: the sector/spec/half cases are impossible
(their triggers contradict `‖μ̂‖ ≤ 1 ≤ α₀|M|/4`). -/
theorem trichotomy_alt1_of_threshold162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev r α0 : ℝ} {T B : Finset (ZMod p)}
    (hΓdis : DissociatedSet Γ)
    (hAlign : Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hα0pos : 0 < α0) (hα0le12 : α0 ≤ 1 / 2)
    (hαle : (T.card : ℝ) / (p : ℝ) ≤ α0)
    (hβle : (T.card : ℝ) / (B.card : ℝ) ≤ 1 / 2)
    (hthresh : 4 ≤ α0 * ((signedSpan108 Γ).card : ℝ)) :
    ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - α0 / 4) ≤
      ((P40 T : ℕ) : ℝ) := by
  obtain halt1 | hSec | hSpec | hHalf :=
    Sub159AlignedTrichotomy.sector_trichotomy159 hΓdis hAlign hdev0 hdev8
      hsub hTne hr0 hr2 hα0pos hα0le12 hαle hβle
  · exact halt1
  · obtain ⟨ψ0, _, _, _, _, htrig, _⟩ := hSec
    have hlt := alpha_mul_card_lt_four_of_trigger162 hTne htrig
    linarith [hlt, hthresh]
  · obtain ⟨ψ0, _, _, _, _, htrig, _⟩ := hSpec
    have hlt := alpha_mul_card_lt_four_of_trigger162 hTne htrig
    linarith [hlt, hthresh]
  · obtain ⟨ψ, _, _, _, _, _, _, htrig, _⟩ := hHalf
    have hlt := alpha_mul_card_lt_four_of_trigger162 hTne htrig
    linarith [hlt, hthresh]

/-! ## Part 2: insert growth (`inserts_to_threshold162`) -/

/-- **Insert growth, concrete form.**  For `χ ∉ M = signedSpan108 Γ`,
`|M| + 1 ≤ |signedSpan108 (insert χ Γ)|`: `M ⊆ M'` by the three-coset
form `signedSpan108_insert143`, and `χ = χ + 0 ∈ (χ + M) ⊆ M'` while
`χ ∉ M`, so `M ⊊ M'` and card strictly increases.  (Same proof as the
in-tree `card_signedSpan108_insert_ge143`.) -/
theorem inserts_growth162 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {χ : AddChar (ZMod p) ℂ}
    (hχ : χ ∉ signedSpan108 Γ) :
    (signedSpan108 Γ).card + 1 ≤ (signedSpan108 (insert χ Γ)).card := by
  classical
  have hsub : signedSpan108 Γ ⊆ signedSpan108 (insert χ Γ) := by
    intro θ hθ
    rw [Sub143TracedTrichotomy.signedSpan108_insert143 hχ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hθ)
  have hχmem : χ ∈ signedSpan108 (insert χ Γ) := by
    rw [Sub143TracedTrichotomy.signedSpan108_insert143 hχ]
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨0, zero_mem_signedSpan108 Γ, by simp⟩
  have hssub : signedSpan108 Γ ⊂ signedSpan108 (insert χ Γ) :=
    ⟨hsub, fun hle => hχ (hle hχmem)⟩
  have hlt := Finset.card_lt_card hssub
  omega

/-- Abstract `+1` growth iterates: `Mseq 0 + i ≤ Mseq i`. -/
theorem card_add_le_of_succ_growth162 (Mseq : ℕ → ℕ)
    (hGrow : ∀ i, Mseq i + 1 ≤ Mseq (i + 1)) :
    ∀ i, Mseq 0 + i ≤ Mseq i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hGrow i
    omega

/-- **`inserts_to_threshold162`.**  Under `+1` growth per insert, the
threshold `4 ≤ α₀·|Mseq N₀|` is reached by `N₀ = ⌈4/α₀⌉₊` inserts
(and `4/α₀ ≤ |Mseq N₀|` as reals).  Note this `+1` bound alone gives
only `N₀ ≈ 4/α₀ = 2e^ℓ`; the fuel bound below uses `2^γ ≤ |M|` instead. -/
theorem inserts_to_threshold162 {α0 : ℝ} (hα0 : 0 < α0)
    (Mseq : ℕ → ℕ) (hGrow : ∀ i, Mseq i + 1 ≤ Mseq (i + 1)) :
    ∃ N0 : ℕ, N0 ≤ ⌈4 / α0⌉₊ ∧ 4 / α0 ≤ (Mseq N0 : ℝ) ∧
      4 ≤ α0 * (Mseq N0 : ℝ) := by
  refine ⟨⌈4 / α0⌉₊, le_rfl, ?_, ?_⟩
  · have h1 := card_add_le_of_succ_growth162 Mseq hGrow ⌈4 / α0⌉₊
    have h2 : (4 / α0 : ℝ) ≤ (⌈4 / α0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((Mseq 0 + ⌈4 / α0⌉₊ : ℕ) : ℝ) ≤ (Mseq ⌈4 / α0⌉₊ : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    have h0 : (0 : ℝ) ≤ (Mseq 0 : ℝ) := Nat.cast_nonneg _
    linarith [h2, h3, h0]
  · have h1 := card_add_le_of_succ_growth162 Mseq hGrow ⌈4 / α0⌉₊
    have h2 : (4 / α0 : ℝ) ≤ (⌈4 / α0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((Mseq 0 + ⌈4 / α0⌉₊ : ℕ) : ℝ) ≤ (Mseq ⌈4 / α0⌉₊ : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    have h0 : (0 : ℝ) ≤ (Mseq 0 : ℝ) := Nat.cast_nonneg _
    have hle : 4 / α0 ≤ (Mseq ⌈4 / α0⌉₊ : ℝ) := by linarith [h2, h3, h0]
    have hmul := mul_le_mul_of_nonneg_left hle hα0.le
    have eα : α0 * (4 / α0) = 4 := by
      rw [mul_comm, div_mul_cancel₀ _ hα0.ne']
    rwa [eα] at hmul

/-! ## Part 3: threshold arithmetic and the fuel bound -/

/-- `2ℓ + 2 ≤ 1000(ℓ+1)²` for `ℓ ≥ 1`. -/
theorem two_mul_add_two_le_1000_mul_sq162 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    2 * ℓ + 2 ≤ 1000 * (ℓ + 1) ^ 2 := by
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  nlinarith [sq_nonneg ℓ, hℓ, hℓnn]

/-- **Threshold arithmetic.**  If `α₀ = 2exp(−ℓ)` and `2ℓ + 2 ≤ n`
(nat), then `4/α₀ ≤ 2^n`.  Via logs: `log(4/α₀) = ℓ + log 2` and
`n·log 2 ≥ (2ℓ+2)·log 2 ≥ ℓ + log 2` since `log 2 > 1/2`
(`Real.log_two_gt_d9`) and `ℓ ≥ 0`. -/
theorem four_div_le_two_pow_of162 {α0 ℓ : ℝ}
    (_hα0pos : 0 < α0) (hℓnn : 0 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    {n : ℕ} (hn : 2 * ℓ + 2 ≤ (n : ℝ)) :
    4 / α0 ≤ (2 : ℝ) ^ n := by
  have hlog2gt : (1 / 2 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4α : 4 / α0 = 2 * Real.exp ℓ := by
    rw [hα0eq, Real.exp_neg]
    have hne : Real.exp ℓ ≠ 0 := (Real.exp_pos ℓ).ne'
    field_simp
    ring
  have hlogkey : ℓ + Real.log 2 ≤ (n : ℝ) * Real.log 2 := by
    have h1 : (2 * ℓ + 2) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hn hlog2nn
    have hprod : (0 : ℝ) ≤ ℓ * (2 * Real.log 2 - 1) :=
      mul_nonneg hℓnn (by linarith [hlog2gt])
    have heq : (2 * ℓ + 2) * Real.log 2
        = (ℓ + Real.log 2) + (ℓ * (2 * Real.log 2 - 1) + Real.log 2) := by ring
    linarith [h1, heq.le, hprod, hlog2nn]
  have hexpkey : Real.exp (ℓ + Real.log 2) ≤ Real.exp ((n : ℝ) * Real.log 2) :=
    Real.exp_le_exp.mpr hlogkey
  have e1 : Real.exp (ℓ + Real.log 2) = 2 * Real.exp ℓ := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  have e2 : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [e1, e2] at hexpkey
  rw [h4α]
  exact hexpkey

/-- **Fuel bound, sequence form (`fuel_bound162_seq`).**  If
`γ i = γ₀ + i` (every step inserts), `2^{γ i} ≤ M i` (dissociated
growth), and `α₀·M i < 4` for all `i < N` (no alt1 stop yet), then
`(N:ℝ) ≤ 1000(ℓ+1)²`.  Proof by contradiction at `i = N − 1`:
`γ_{N−1} ≥ 2ℓ + 2` forces `α₀·M_{N−1} ≥ 4`. -/
theorem fuel_bound162_seq {α0 ℓ : ℝ} {γseq : ℕ → ℕ} {Mseq : ℕ → ℝ}
    {N γ0 : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hγeq : ∀ i, i ≤ N → γseq i = γ0 + i)
    (hMpow : ∀ i, (2 : ℝ) ^ (γseq i) ≤ Mseq i)
    (hstop : ∀ i, i < N → α0 * Mseq i < 4) :
    (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 := by
  by_contra hcon
  push_neg at hcon
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hpos : (0 : ℝ) < 1000 * (ℓ + 1) ^ 2 := by
    have h1 : (0 : ℝ) < ℓ + 1 := by linarith
    positivity
  have hNpos : 0 < N := by
    have h1 : (0 : ℝ) < (N : ℝ) := lt_trans hpos hcon
    exact_mod_cast h1
  have hN1 : 1 ≤ N := hNpos
  set i : ℕ := N - 1 with hidef
  have hi : i < N := by omega
  have hi_le : i ≤ N := by omega
  have hiN : (i : ℝ) = (N : ℝ) - 1 := by
    rw [hidef, Nat.cast_sub hN1, Nat.cast_one]
  have hγcast : ((γseq i : ℕ) : ℝ) = (γ0 : ℝ) + (N : ℝ) - 1 := by
    rw [hγeq i hi_le, Nat.cast_add, hiN]
    ring
  have hγge : 2 * ℓ + 2 ≤ ((γseq i : ℕ) : ℝ) := by
    rw [hγcast]
    have hγ0nn : (0 : ℝ) ≤ (γ0 : ℝ) := Nat.cast_nonneg _
    nlinarith [hcon, hγ0nn, sq_nonneg ℓ, hℓ, hℓnn]
  have hpow := four_div_le_two_pow_of162 hα0pos hℓnn hα0eq hγge
  have hleM := hMpow i
  have h4le : 4 ≤ α0 * Mseq i := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hpow hleM) hα0pos.le
    have eα : α0 * (4 / α0) = 4 := by
      rw [mul_comm, div_mul_cancel₀ _ hα0pos.ne']
    rwa [eα] at hmul
  have hlt := hstop i hi
  linarith [hlt, h4le]

/-- **`fuel_bound162`.**  The fuel bound for abstract `StepRel160`
sequences: under the `invariants160` hypotheses (`γ` increments by 1
per step in every case of `StepRel160`), plus dissociated growth
`hMpow : 2^{γ i} ≤ M i` and threshold termination
`hstop : ∀ i < N, α₀·M i < 4`, one gets `(N:ℝ) ≤ 1000(ℓ+1)²`.  This
discharges the `hN160` step-count hypothesis of `bookkeeping160`
(see `hN160_of_fuel_bound162`). -/
theorem fuel_bound162 {α0 ℓ : ℝ} {ρseq : ℕ → ℝ}
    {β α κ m M ssum tsum : ℕ → ℝ} {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstop : ∀ i, i < N → α0 * M i < 4)
    (hstep : ∀ i, i < N →
      Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 := by
  have hγeq : ∀ i, i ≤ N → γ i = γ 0 + i := by
    intro i hi
    exact (Sub160AlignedIteration.invariants160 hβ0 hg0 hsp0 hh0 hssum0 htsum0
      hMpow hstep i hi).1
  exact fuel_bound162_seq hα0pos hℓ hα0eq hγeq hMpow hstop

/-- Alias: the fuel-bound attack of deliverable (3), closing via
`fuel_bound162` (dissociated `2^γ` growth + threshold termination). -/
theorem fuel_bound_attempt162 {α0 ℓ : ℝ} {ρseq : ℕ → ℝ}
    {β α κ m M ssum tsum : ℕ → ℝ} {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstop : ∀ i, i < N → α0 * M i < 4)
    (hstep : ∀ i, i < N →
      Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
  fuel_bound162 hα0pos hℓ hα0eq hβ0 hg0 hsp0 hh0 hssum0 htsum0 hMpow hstop hstep

/-- The `hN160` hypothesis of `bookkeeping160`
(`∀ n ≤ N, (n:ℝ) ≤ 1000(ℓ+1)²`) follows from `fuel_bound162`. -/
theorem hN160_of_fuel_bound162 {α0 ℓ : ℝ} {ρseq : ℕ → ℝ}
    {β α κ m M ssum tsum : ℕ → ℝ} {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstop : ∀ i, i < N → α0 * M i < 4)
    (hstep : ∀ i, i < N →
      Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    ∀ n : ℕ, n ≤ N → (n : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 := by
  intro n hn
  have hN := fuel_bound162 hα0pos hℓ hα0eq hβ0 hg0 hsp0 hh0 hssum0 htsum0
    hMpow hstop hstep
  exact le_trans (by exact_mod_cast hn) hN

/-! ## Part 4: single-state corollary in `hN160` shape (`corollary162`) -/

/-- **Single-state step count.**  For dissociated `Γ` with
`Γ.card = Γ₀.card + s`: either the state is at/over threshold
(`4 ≤ α₀|M|`, the stopping case) or `(s:ℝ) ≤ 1000(ℓ+1)²`.
Proof: if sub-threshold, `2^{Γ.card} ≤ |M| < 4/α₀` forces
`Γ.card ≤ 2ℓ + 2` by `four_div_le_two_pow_of162`, and `s ≤ Γ.card`. -/
theorem step_count_cases162 {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {s : ℕ} {α0 ℓ : ℝ}
    (hdis : DissociatedSet Γ)
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hcard : Γ.card = Γ0.card + s) :
    4 ≤ α0 * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 := by
  by_cases hthresh : 4 ≤ α0 * ((signedSpan108 Γ).card : ℝ)
  · exact Or.inl hthresh
  · refine Or.inr ?_
    push_neg at hthresh
    have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
    have h2powR : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
      have h := Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated hdis
      exact_mod_cast h
    have hΓle : (Γ.card : ℝ) ≤ 2 * ℓ + 2 := by
      by_contra hgt
      push_neg at hgt
      have hpow := four_div_le_two_pow_of162 hα0pos hℓnn hα0eq hgt.le
      have hle : 4 / α0 ≤ ((signedSpan108 Γ).card : ℝ) := le_trans hpow h2powR
      have hmul := mul_le_mul_of_nonneg_left hle hα0pos.le
      have eα : α0 * (4 / α0) = 4 := by
        rw [mul_comm, div_mul_cancel₀ _ hα0pos.ne']
      rw [eα] at hmul
      linarith [hmul, hthresh]
    have hsΓ : (s : ℝ) ≤ (Γ.card : ℝ) := by
      have h1 : s ≤ Γ.card := by omega
      exact_mod_cast h1
    exact le_trans hsΓ (le_trans hΓle (two_mul_add_two_le_1000_mul_sq162 hℓ))

/-- **`corollary162` (`hN160_cases162`).**  In the exact quantifier shape
of `hN160` in `iteration160` (lines 1194--1196 of
`Sub160AlignedIteration`): every state `Γ B T s` with
`Γ.card = Γ₀.card + s`, `Inv160 Γ₀ Γ B`, `T ⊆ B`, `T ⊆ T₀`, `T.Nonempty`
satisfies `4 ≤ α₀|M| ∨ (s:ℝ) ≤ 1000(ℓ160 T₀ + 1)²`, where
`α₀ = |T₀|/p`.  At the `hs1F_of` use site in `iteration160`: the second
disjunct is `s + 1 ≤ F` (recurse); the first disjunct is a threshold
state, where the run stops at alt1 (`trichotomy_alt1_of_threshold162`,
given the sub159-form alignment hypotheses). -/
theorem hN160_cases162 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Sub160AlignedIteration.Inv160 Γ0 Γ B)
    (_hTB : T ⊆ B) (_hTT0 : T ⊆ T0) (_hTne : T.Nonempty) :
    4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 := by
  obtain ⟨hdis, -, -⟩ := hInv
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  set α0 : ℝ := (T0.card : ℝ) / (p : ℝ) with hα0def
  have hα0pos : (0 : ℝ) < α0 := div_pos hT0posR hpposR
  have hℓdef : Sub160AlignedIteration.ℓ160 T0 = Real.log (2 / α0) := rfl
  have hα0eq : α0 = 2 * Real.exp (-(Sub160AlignedIteration.ℓ160 T0)) := by
    have hexpℓ : Real.exp (Sub160AlignedIteration.ℓ160 T0) = 2 / α0 := by
      rw [hℓdef]
      exact Real.exp_log (div_pos (by norm_num) hα0pos)
    have hhalf : α0 / 2 = Real.exp (-(Sub160AlignedIteration.ℓ160 T0)) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hℓ1 : (1 : ℝ) ≤ Sub160AlignedIteration.ℓ160 T0 := by
    rw [hℓdef]
    exact Sub116RothMultIteration.one_le_log_two_div_of_le_half hα0pos hα0le
  exact step_count_cases162 hdis hα0pos hℓ1 hα0eq hcard

/-- Alias: **`corollary162`** — the `hN160`-shaped disjunction above. -/
theorem corollary162 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Sub160AlignedIteration.Inv160 Γ0 Γ B)
    (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty) :
    4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 :=
  hN160_cases162 Γ B T s hT0ne hα0le hcard hInv hTB hTT0 hTne

/-! ## Part 5: obstruction — `StepRel160` + Bernstein alone do not bound `N`

Spec-only abstract sequences: `β ≡ 1/4`, `κ i = (1/4)^i`,
`α i = (1/4)^(i+1) = β i · κ i`, `ρseq ≡ 1`, `γ i = sp i = i`,
`g ≡ h ≡ m ≡ ssum ≡ tsum ≡ 0`, and `M` arbitrary with `1 ≤ M i`
(the spec clause of `StepRel160` constrains `M` only through `1 ≤ M i`).
Bernstein `γ i ≤ 8 log(2/α i)` holds for all `i` since
`log(2/α i) = log 2 + (i+1) log 4 ≥ i+1`.  Hence length-`N` sequences
exist for every `N`: the fuel bound needs the extra inputs `hMpow`
(`M ≡ 1` violates `2^γ ≤ M`) and `hstop` (`M i = 2^i` satisfies `hMpow`
but crosses threshold and keeps going). -/

/-- **Abstract spec-only sequences (`obstruction_spec162`).**  For any
`Mseq` with `1 ≤ Mseq i`, there are `StepRel160` spec-only sequences of
every length `N` with `β ≡ 1/4`, `γ i = i`, `M = Mseq`, satisfying
Bernstein `γ i ≤ 8 log(2/α i)` and `α i = β i · κ i`. -/
theorem obstruction_spec162 {α0 : ℝ} (hα0nn : 0 ≤ α0)
    {Mseq : ℕ → ℝ} (hM1 : ∀ i, 1 ≤ Mseq i) (N : ℕ) :
    ∃ (β α κ m M ssum tsum : ℕ → ℝ) (γ g sp h : ℕ → ℕ) (ρseq : ℕ → ℝ),
      (∀ i, i < N → Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum
        tsum γ g sp h i) ∧
      (∀ i, β i = 1 / 4) ∧ (∀ i, γ i = i) ∧ (∀ i, M i = Mseq i) ∧
      (∀ i, α i = β i * κ i) ∧
      (∀ i, (γ i : ℝ) ≤ 8 * Real.log (2 / α i)) := by
  refine ⟨fun _ => 1 / 4, fun i => (1 / 4 : ℝ) ^ (i + 1), fun i => (1 / 4 : ℝ) ^ i,
    fun _ => 0, Mseq, fun _ => 0, fun _ => 0, fun i => i, fun _ => 0,
    fun i => i, fun _ => 0, fun _ => 1, ?_, fun i => rfl, fun i => rfl,
    fun i => rfl, ?_, ?_⟩
  · intro i _
    refine ⟨by norm_num, by positivity, by positivity, by norm_num, by norm_num,
      hM1 i, hα0nn, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
    · norm_num
    · show (1 / 4 : ℝ) ^ i * (1 / 4) ≤ (1 / 4 : ℝ) ^ (i + 1)
      rw [pow_succ]
    · show (1 / 4 : ℝ) ^ (i + 1) * (1 / 8) ≤ (1 / 4 : ℝ) ^ ((i + 1) + 1)
      have hX : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (i + 1) := by positivity
      have e2 : (1 / 4 : ℝ) ^ ((i + 1) + 1) = (1 / 4) * (1 / 4 : ℝ) ^ (i + 1) :=
        pow_succ' _ _
      rw [e2]
      linarith [hX]
    · show (1 / 4 : ℝ) ^ ((i + 1) + 1) ≤ (1 / 4 : ℝ) ^ (i + 1)
      have hX : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (i + 1) := by positivity
      rw [pow_succ']
      linarith [hX]
  · intro i
    dsimp only
    rw [pow_succ']
  · intro i
    dsimp only
    have hlog2gt : (1 / 2 : ℝ) < Real.log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog4ge1 : (1 : ℝ) ≤ Real.log 4 := by
      have e : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith [hlog2gt, e.le]
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have e2 : (2 : ℝ) / (1 / 4 : ℝ) ^ (i + 1) = 2 * (4 : ℝ) ^ (i + 1) := by
      rw [show ((1 / 4 : ℝ)) = (4 : ℝ)⁻¹ by norm_num, inv_pow, div_inv_eq_mul]
    rw [e2, Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      Real.log_pow]
    push_cast
    have hprod : (i : ℝ) + 1 ≤ ((i : ℝ) + 1) * Real.log 4 := by
      have h1 := mul_le_mul_of_nonneg_left hlog4ge1
        (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
      simpa using h1
    have hinn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith [hprod, hlog2nn, hinn]

/-- **`exists_seq162`.**  For every `ℓ ≥ 1` there are abstract sequences
of length `N > 1000(ℓ+1)²` satisfying `StepRel160` (spec-only), Bernstein
`γ i ≤ 8 log(2/α i)`, `α i = β i·κ i`, `β ≡ 1/4`, with `M ≡ 1`.  So
`StepRel160` + Bernstein + β-floor alone cannot bound `N`; the missing
inputs are exactly `hMpow` (`2^γ ≤ M`, violated by `M ≡ 1`) and `hstop`. -/
theorem exists_seq162 {α0 ℓ : ℝ} (hα0nn : 0 ≤ α0) (_hℓpos : 0 ≤ 1000 * (ℓ + 1) ^ 2) :
    ∃ (N : ℕ) (β α κ m M ssum tsum : ℕ → ℝ) (γ g sp h : ℕ → ℕ) (ρseq : ℕ → ℝ),
      1000 * (ℓ + 1) ^ 2 < (N : ℝ) ∧
      (∀ i, i < N → Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum
        tsum γ g sp h i) ∧
      (∀ i, β i = 1 / 4) ∧ (∀ i, γ i = i) ∧ (∀ i, M i = 1) ∧
      (∀ i, α i = β i * κ i) ∧
      (∀ i, (γ i : ℝ) ≤ 8 * Real.log (2 / α i)) := by
  obtain ⟨β, α, κ, m, M, ssum, tsum, γ, g, sp, h, ρseq, hstep, hβ, hγ, hM, hαβκ,
    hBern⟩ := obstruction_spec162 hα0nn (Mseq := fun _ => 1) (fun _ => le_rfl)
    (⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1)
  refine ⟨⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1, β, α, κ, m, M, ssum, tsum, γ, g, sp, h,
    ρseq, ?_, hstep, hβ, hγ, fun i => hM i, hαβκ, hBern⟩
  have hlt := Nat.lt_floor_add_one (1000 * (ℓ + 1) ^ 2)
  push_cast
  linarith [hlt]

/-- **`exists_seq162_two_pow`.**  Even with `hMpow` (`2^{γ i} ≤ M i`),
spec-only `StepRel160` + Bernstein sequences of length
`> 1000(ℓ+1)²` exist (here `M i = 2^i`): they violate `hstop`
(`4 ≤ α₀·M N` at the end, since `N ≥ 2ℓ + 2`).  So both `hMpow` and
`hstop` are essential; together they give `fuel_bound162`. -/
theorem exists_seq162_two_pow {α0 ℓ : ℝ}
    (hα0pos : 0 < α0) (hℓ : 1 ≤ ℓ) (hα0eq : α0 = 2 * Real.exp (-ℓ)) :
    ∃ (N : ℕ) (β α κ m M ssum tsum : ℕ → ℝ) (γ g sp h : ℕ → ℕ) (ρseq : ℕ → ℝ),
      1000 * (ℓ + 1) ^ 2 < (N : ℝ) ∧
      (∀ i, i < N → Sub160AlignedIteration.StepRel160 α0 ρseq β α κ m M ssum
        tsum γ g sp h i) ∧
      (∀ i, β i = 1 / 4) ∧ (∀ i, γ i = i) ∧
      (∀ i, (2 : ℝ) ^ (γ i) ≤ M i) ∧
      (∀ i, α i = β i * κ i) ∧
      (∀ i, (γ i : ℝ) ≤ 8 * Real.log (2 / α i)) ∧
      4 ≤ α0 * M N := by
  obtain ⟨β, α, κ, m, M, ssum, tsum, γ, g, sp, h, ρseq, hstep, hβ, hγ, hM, hαβκ,
    hBern⟩ := obstruction_spec162 hα0pos.le (Mseq := fun i => (2 : ℝ) ^ i)
    (fun i => one_le_pow₀ (by norm_num)) (⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1)
  refine ⟨⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1, β, α, κ, m, M, ssum, tsum, γ, g, sp, h,
    ρseq, ?_, hstep, hβ, hγ, ?_, hαβκ, hBern, ?_⟩
  · have hlt := Nat.lt_floor_add_one (1000 * (ℓ + 1) ^ 2)
    push_cast
    linarith [hlt]
  · intro i
    rw [hγ i, hM i]
  · have hlt := Nat.lt_floor_add_one (1000 * (ℓ + 1) ^ 2)
    have hNgt : 1000 * (ℓ + 1) ^ 2 < ((⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hlt]
    have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
    have hge : 2 * ℓ + 2 ≤ ((⌊1000 * (ℓ + 1) ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
      have h1 := two_mul_add_two_le_1000_mul_sq162 hℓ
      linarith [hNgt, h1]
    have hpow := four_div_le_two_pow_of162 hα0pos hℓnn hα0eq hge
    rw [hM]
    have hmul := mul_le_mul_of_nonneg_left hpow hα0pos.le
    have eα : α0 * (4 / α0) = 4 := by
      rw [mul_comm, div_mul_cancel₀ _ hα0pos.ne']
    rwa [eα] at hmul

end Erdos787Analytic.Sub162FuelBound
