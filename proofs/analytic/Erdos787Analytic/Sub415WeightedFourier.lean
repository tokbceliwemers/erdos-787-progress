import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub407WeightedSub
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub216L2Pair
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub370WeightedAt

/-!
# Sub413 (scratch): `WeightedAt` via a per-fibre Fourier bound — audit,
# the exact loss in the absolute route, and a corrected conditional proof

Scratch only: `C:\Temp\opencode\sub413_weightedfourier.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub413_weightedfourier.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict (read this first — it reverses the assignment's step (3))

Normalization (copied exactly from Sub215/FiniteFourier):
`fourierCoeff f ψ = (card G)⁻¹ ∑ x, f x * conj (ψ x)`, unnormalized
coefficients below are `N` times these.  Write `α = |S|/N`,
`E = E_y = extSet38 S r y`, `e_y = pairEnergy38 S r y`
(`(a+b)/2 ∈ S` in existential form: `∃ z ∈ S, a+b = z+z`;
`pairEnergy38` is definitionally that count, §1).

* **(§1, proved, reused not reproved)** Sub215 already proves the exact
  Fourier identity in this normalization:
  `pairRel215_fourier` (Sub215:175)
  `(pair_S(T):ℂ) = N² ∑_ψ Ŝ(ψ+ψ)·conj(T̂(ψ))²`, hence
  `pairRel215_eq_main_add_err` (:253) / `pairRel215_real` (:295)
  `e = α|T|² + Re(err215 S T)`, Parseval
  `sum_norm_sq_coeff_ind215` (:305) `∑_ψ|T̂(ψ)|² = |T|/N`, and
  `norm_err215_le` (:431).  `fourier_pair413`/`fourier_pairEnergy413`
  below are these theorems restated for `pairEnergy38`; no new Fourier
  identity is needed.  (The `(1/N)∑ Ê(χ)²conj(Ŝ(χ))` form in the
  assignment is the same identity after unnormalizing
  `Ê_un = N·Ê`, `Ŝ_un = N·Ŝ` and reindexing `χ = ψ+ψ`, which is a
  bijection for odd `N` — `addChar_add_self_injective215`, Sub215:322.)
  TuranConflict:28759 (`pairEnergy38_cast_eq_main_add_error`, `ind56`
  normalization = same `fourierCoeff`) is the same identity again.
* **(§2–§3, proved) The prompted max bound does NOT suffice.**
  In Mathlib normalization the prompt's
  `max_{χ≠0}|Ŝ(χ)| ≤ |S|/2` is *trivial* for `N ≥ 2`
  (`norm_fourierCoeff_ind215_le_half_card413`: `‖Ŝ‖ ≤ α ≤ |S|/2`).
  Read in the only nontrivial way — unnormalized
  `max|Ŝ_un| ≤ |S|/2`, i.e. normalized `‖Ŝ‖ ≤ α/2`, i.e. density
  `|μ̂| ≤ 1/2` — triangle inequality + Parseval give only
  `‖err‖ ≤ N·(α/2)·|E| = |S||E|/2`, hence
  `e_y ≥ α|E|² − |S||E|/2` (`pairEnergy413_ge_of_max_alpha_half`), and
  this guaranteed bound is `≤` half the main term, with the loss
  factor exactly `N/|E| ≥ 1` (`absBound413_le_half_main`).  The
  assignment's step (3) drops this factor: in unnormalized terms
  `Σ|Ê_un|² = N|E|` and error `≤ |E|·max|Ŝ_un| ≤ |S||E|/2`, while
  half-main is `|S||E|²/(2N)`.
  Moreover the implication is *false*, not just unproved by this
  route: brute force (`C:\Temp\opencode\sub413_search.py`, odd
  `N ≤ 13`, all `S`, `r ≤ 1`) found, at `N=13`, `r=1`,
  `S={0,1,2,6,7,8,10,11}`, `y=(4)`, `E_y={0,8,10,11}`:
  `max_{χ≠0}|μ̂_S(χ)| ≈ 0.2972 ≤ 1/2` but `e_y = 4 < 64/13 ≈ 4.92 =
  |E|²|S|/(2N)`.  So no hypothesis of the form
  `max_{χ≠0}|Ŝ| ≤ α/2` (+ Parseval, which is a theorem) implies the
  per-fibre half-main bound.  This is the same `≈1/α` absolute loss
  Sub215 §4 and Sub370 §2 document for the averaged signed main.
* **(§4, proved modulo one corrected hypothesis)** The bound that
  *does* close the absolute route is `Hfourier413` below: per fibre,
  `‖Ŝ(ψ+ψ)‖ ≤ α|E_y|/(2N)` for all `ψ ≠ 0` (normalized; unnormalized:
  `max|Ŝ_un| ≤ |S||E_y|/(2N)` — the prompt's `|S|/2` is missing the
  factor `|E_y|/N`).  Modulo exactly this, `e_y413`:
  `e_y ≥ |E_y|²|S|/(2N)` is proved from Sub215's identity + Parseval.
  `Hfourier413` is *stronger* than the prompt's `α/2` bound
  (`Hfourier413_implies_max_alpha_half413`, since `|E_y| ≤ N`) and is
  in general false for structured `S` (interval/subgroup fibres have
  `‖Ŝ(ψ)‖ ≈ α` at small nonzero `ψ`, while the RHS is
  `≤ α|E_y|/(2N) ≪ α`); it is not supplied by Chang/sampled bounds
  (§5 of the report): Chang (Sub215 `exists_chang215`) bounds `Ŝ`
  only *outside* `closure(D)`, and Sub317 sampling is a Bohr-shift
  invariance statement about convolutions, not a global max bound.
* **(§5–§6, proved)** Given the per-fibre bound on `good_r`
  (`|E_y| ≥ τ(r)` there), the ratio is
  `e_y/|E_y| ≥ τ(r)|S|/(2N)`, and at produced tuples
  `2N ≤ F·|S|` (`two_mul_N_le_F_mul_card413`, from Sub216
  `eight_le_alpha_mul_K216`: `αF ≥ 8`, which packages the density
  `α ≥ 1/(17(Dd kf)^4)` and the Sub209 budget; cf. the requested
  `(Dd)^200 ≤ F` chain in the report — `Dd_pow200_le_K287` alone
  gives only `(Dd)^4 ≤ F`, the factor `34` needs `Dd^196 ≥ 34`, in-tree
  Sub216's `αF ≥ 8` is the clean form).  Hence
  `weightedAt413_of_Hfourier413`: `Hfourier413` at produced tuples
  `⇒ WeightedAt kf` (any `kf`, no threshold beyond what
  `eight_le_alpha_mul_K216` consumes from `ThresholdData`).

The honest remaining input for `WeightedAt` therefore stays the
*signed* one: `SignedMainInput257(D219) ⇔ TripleTau218(D219)`
(Sub370 §1/§4, Sub218), equivalently Sub261's per-level input —
not a per-fibre absolute max bound.  `Hfourier413` above is a
sufficient, explicitly-stated, but almost certainly unattainable
strengthening; the file isolates exactly where the absolute route
loses `N/|E_y|`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub415WeightedFourier

set_option maxRecDepth 8192

/-! ## §1. Fourier identity (Sub215, restated for `pairEnergy38`) -/

/-- **Fourier pair identity** (`fourier_pair413`): exact restatement of
Sub215 `pairRel215_fourier` (Sub215:175) in the in-tree normalization
`fourierCoeff f ψ = (card G)⁻¹∑ f·conj ψ`:
`(pair_S(T):ℂ) = N²∑_ψ Ŝ(ψ+ψ)·conj(T̂(ψ))²`, odd `N` (doubling used
via `fourierCoeff_twoS38`). -/
theorem fourier_pair413 {N : ℕ} [NeZero N] (hNodd : Odd N) (S T : Finset (ZMod N)) :
    ((pairRel215 S T : ℕ) : ℂ)
      = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 S) (ψ + ψ)
            * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2 :=
  pairRel215_fourier hNodd S T

/-- Fourier identity for the actual `e_y = pairEnergy38 S r y`
(`E_y = extSet38 S r y`): same identity with `T = E_y`, via
`pairRel215_eq_pairEnergy38` (Sub215:83).  `pairEnergy38` is
definitionally `#{(a,b)∈E_y² : ∃z∈S, a+b=z+z}`, i.e. the
`(a+b)/2 ∈ S` count for odd `N`. -/
theorem fourier_pairEnergy413 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N) :
    ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℂ)
      = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 S) (ψ + ψ)
            * ((starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ)) ^ 2 := by
  rw [← pairRel215_eq_pairEnergy38]
  exact pairRel215_fourier hNodd S _

/-- Real main-term + signed-error form (Sub215 `pairRel215_real`, :295):
`e_y = α|E_y|² + Re(err215 S E_y)`, `α = |S|/N`. -/
theorem pairEnergy413_eq_main_add_re {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N) :
    ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      = ((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        + (err215 S (Sub38ExtensionEnergy.extSet38 S r y)).re := by
  have h := pairRel215_real hNodd S (Sub38ExtensionEnergy.extSet38 S r y)
  rwa [pairRel215_eq_pairEnergy38] at h

/-! ## §2. Parseval (Sub215) and the absolute error bound -/

/-- Nonzero-frequency Parseval bound for an indicator, from Sub215
`sum_norm_sq_coeff_ind215` (:305): `∑_{ψ≠0}|Ê_T(ψ)|² ≤ |T|/N`.
(Parseval is a theorem in-tree, not a hypothesis.) -/
theorem sum_norm_sq_ne_zero_le413 {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      ≤ (T.card : ℝ) / (N : ℝ) := by
  refine le_trans ?_ (le_of_eq (sum_norm_sq_coeff_ind215 T))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ψ _ _ => sq_nonneg _)

/-- **Absolute error bound from a uniform max bound** (any `M ≥ 0`):
if `‖Ŝ(ψ+ψ)‖ ≤ M` for all `ψ ≠ 0`, then by Sub215 `norm_err215_le`
(:431), triangle inequality, and Parseval,
`‖err215 S T‖ ≤ N·M·|T|`.  This is the exact place the factor
`N/|E|` below is lost: the bound is `N·M·|E|`, while half-main is
`α|E|²/2`, so closing needs `M ≤ α|E|/(2N)`, not `M ≤ α/2`. -/
theorem norm_err413_le_of_max {N : ℕ} [NeZero N] {S T : Finset (ZMod N)} {M : ℝ}
    (hMnn : 0 ≤ M)
    (hmax : ∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ M) :
    ‖err215 S T‖ ≤ (N : ℝ) * M * (T.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsum_le : (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      ≤ M * ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 T) ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun ψ hψ =>
      mul_le_mul_of_nonneg_right (hmax ψ (Finset.mem_filter.mp hψ).2) (sq_nonneg _))
  calc ‖err215 S T‖
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖
            * ‖fourierCoeff (ind215 T) ψ‖ ^ 2 :=
        norm_err215_le S T
    _ ≤ (N : ℝ) ^ 2 * (M * ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0),
          ‖fourierCoeff (ind215 T) ψ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (N : ℝ) ^ 2 * (M * ((T.card : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_norm_sq_ne_zero_le413 T) hMnn) (by positivity)
    _ = (N : ℝ) * M * (T.card : ℝ) := by field_simp

/-! ## §3. The prompted `max ≤ |S|/2` bound: triviality and insufficiency -/

/-- The literal prompt bound in Mathlib normalization is trivial:
`‖Ŝ(ψ)‖ ≤ |S|/2` follows from `‖Ŝ‖ ≤ α = |S|/N` (Sub217
`norm_fourierCoeff_ind215_le217`) and `N ≥ 2`.  It therefore cannot
be the hypothesis that yields a half-main bound. -/
theorem norm_fourierCoeff_ind215_le_half_card413 {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (S : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind215 S) ψ‖ ≤ (S.card : ℝ) / 2 := by
  refine le_trans (norm_fourierCoeff_ind215_le217 S ψ) ?_
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hN2R

/-- What the nontrivial reading `‖Ŝ‖ ≤ α/2` (density `|μ̂| ≤ 1/2`,
unnormalized `max|Ŝ_un| ≤ |S|/2`) actually gives via §2:
`e_y ≥ α|E_y|² − |S||E_y|/2`.  Note the second term: `|S||E_y|/2`,
not `|S||E_y|²/(2N)`. -/
theorem pairEnergy413_ge_of_max_alpha_half {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N)
    (hmax : ∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2) :
    ((S.card : ℝ) / (N : ℝ))
        * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
      - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * (S.card : ℝ) / 2
    ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set E : Finset (ZMod N) := Sub38ExtensionEnergy.extSet38 S r y with hEdef
  have hMnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) / 2 := by positivity
  have hnorm := norm_err413_le_of_max (S := S) (T := E)
    (M := ((S.card : ℝ) / (N : ℝ)) / 2) hMnn hmax
  have heqbound : (N : ℝ) * (((S.card : ℝ) / (N : ℝ)) / 2) * (E.card : ℝ)
      = (E.card : ℝ) * (S.card : ℝ) / 2 := by field_simp
  rw [heqbound] at hnorm
  have hre : -((E.card : ℝ) * (S.card : ℝ) / 2) ≤ (err215 S E).re := by
    have habs := Complex.abs_re_le_norm (err215 S E)
    have h2 := neg_abs_le (err215 S E).re
    linarith [hnorm, habs, h2]
  have hreal := pairEnergy413_eq_main_add_re hNodd S r y
  linarith [hreal, hre]

/-- **Arithmetic loss**: the bound guaranteed by `α/2` + Parseval is
at most half the main term (loss factor `N/|T|`): for every `T`,
`α|T|² − |T||S|/2 ≤ (α|T|²)/2`.  Hence the absolute route through
`max ≤ α/2` cannot yield `e_y ≥ α|E_y|²/2` when `|E_y| < N`
(and §3 of the report gives a concrete fibre where it is false). -/
theorem absBound413_le_half_main {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) :
    ((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2
      - (T.card : ℝ) * (S.card : ℝ) / 2
    ≤ (((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2) / 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have htN : (T.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ T
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hkey : ((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2
      ≤ (T.card : ℝ) * (S.card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    calc (S.card : ℝ) * (T.card : ℝ) ^ 2
        = ((S.card : ℝ) * (T.card : ℝ)) * (T.card : ℝ) := by ring
      _ ≤ ((S.card : ℝ) * (T.card : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left htN
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (T.card : ℝ) * (S.card : ℝ) * (N : ℝ) := by ring
  linarith [hkey]

/-! ## §4. Corrected hypothesis `Hfourier413` and the per-fibre bound `e_y413` -/

/-- **Corrected Fourier hypothesis** (`Hfourier413`, verbatim): for the
given fibre `E` (in applications `E = E_y`), every nonzero character
in doubled form satisfies, in Sub215/Mathlib normalization
`fourierCoeff (ind215 ·) ·`,
`‖Ŝ(ψ+ψ)‖ ≤ α·|E|/(2N)` where `α = |S|/N`.  Unnormalized:
`max_{χ≠0}|Ŝ_un(χ)| ≤ |S||E|/(2N)`.  This is the prompt's
`max ≤ |S|/2` with the factor `|E|/N` restored — exactly the factor
lost in §3.  Parseval is *not* part of the hypothesis: it is Sub215's
theorem `sum_norm_sq_coeff_ind215`. -/
def Hfourier413 {N : ℕ} [NeZero N] (S E : Finset (ZMod N)) : Prop :=
  ∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖
      ≤ (((S.card : ℝ) / (N : ℝ)) * (E.card : ℝ)) / (2 * (N : ℝ))

/-- `Hfourier413` implies the prompt's normalized bound `‖Ŝ(ψ+ψ)‖ ≤ α/2`
(since `|E| ≤ N`): the corrected hypothesis is strictly stronger. -/
theorem Hfourier413_implies_max_alpha_half413 {N : ℕ} [NeZero N]
    {S E : Finset (ZMod N)} (hH : Hfourier413 S E)
    (ψ : AddChar (ZMod N) ℂ) (hψ : ψ ≠ 0) :
    ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have htN : (E.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ E
    rw [ZMod.card N] at h
    exact_mod_cast h
  refine le_trans (hH ψ hψ) ?_
  have heq : (((S.card : ℝ) / (N : ℝ)) * (E.card : ℝ)) / (2 * (N : ℝ))
      ≤ (((S.card : ℝ) / (N : ℝ)) * (N : ℝ)) / (2 * (N : ℝ)) :=
    (div_le_div_iff_of_pos_right (by positivity)).mpr
      (mul_le_mul_of_nonneg_left htN (div_nonneg (Nat.cast_nonneg _) hNpos.le))
  refine le_trans heq (le_of_eq ?_)
  field_simp

/-- **`e_y413` (general fibre form)**: modulo exactly `Hfourier413 S T`,
`pairRel215 S T ≥ |T|²|S|/(2N)` (half the main term).  Proof:
Sub215 main+error identity, §2 absolute bound with
`M = α|T|/(2N)` gives `‖err‖ ≤ α|T|²/2`. -/
theorem e_y413_of_Hfourier413 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (hH : Hfourier413 S T) :
    ((T.card : ℝ) ^ 2 * (S.card : ℝ)) / (2 * (N : ℝ))
      ≤ ((pairRel215 S T : ℕ) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set M : ℝ := (((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ)) / (2 * (N : ℝ)) with hMdef
  have hMnn : (0 : ℝ) ≤ M := by
    rw [hMdef]
    positivity
  have hH' : ∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 0 →
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ≤ M := hH
  have hnorm := norm_err413_le_of_max (S := S) (T := T) (M := M) hMnn hH'
  have heqbound : (N : ℝ) * M * (T.card : ℝ)
      = (((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2) / 2 := by
    rw [hMdef]
    field_simp
  rw [heqbound] at hnorm
  have hre : -((((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2) / 2)
      ≤ (err215 S T).re := by
    have habs := Complex.abs_re_le_norm (err215 S T)
    have h2 := neg_abs_le (err215 S T).re
    linarith [hnorm, habs, h2]
  have heqmain : ((T.card : ℝ) ^ 2 * (S.card : ℝ)) / (2 * (N : ℝ))
      = (((S.card : ℝ) / (N : ℝ)) * (T.card : ℝ) ^ 2) / 2 := by field_simp
  have hreal := pairRel215_real hNodd S T
  rw [heqmain]
  linarith [hreal, hre]

/-- **`e_y413` (fibre form)**: modulo `Hfourier413 S (extSet38 S r y)`,
`e_y = pairEnergy38 S r y ≥ |E_y|²|S|/(2N)`. -/
theorem pairEnergy413_ge_half_main_of_Hfourier413 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N)
    (hH : Hfourier413 S (Sub38ExtensionEnergy.extSet38 S r y)) :
    (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 * (S.card : ℝ))
        / (2 * (N : ℝ))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  have h := e_y413_of_Hfourier413 hNodd S _ hH
  rwa [pairRel215_eq_pairEnergy38] at h

/-- Alias with the assignment's name. -/
theorem e_y413 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (y : Fin r → ZMod N)
    (hH : Hfourier413 S (Sub38ExtensionEnergy.extSet38 S r y)) :
    (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 * (S.card : ℝ))
        / (2 * (N : ℝ))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
  pairEnergy413_ge_half_main_of_Hfourier413 hNodd S r y hH

/-! ## §5. Produced-scale arithmetic: `2N ≤ F·|S|` -/

/-- **`2N ≤ F·|S|` at produced scale** (`F = 8·exp(363·kf)`), from
Sub216 `eight_le_alpha_mul_K216` (`αF ≥ 8`, which consumes the density
`(1/(17(Dd kf)^4))·N ≤ |S|` and the Sub209 budget): multiplying
`8 ≤ (|S|/N)·F` by `N` gives `8N ≤ F|S| ≥ 2N`.  Equivalently
`|S|/(2N) ≥ 1/F`, the last step needed in §6. -/
theorem two_mul_N_le_F_mul_card413 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hdens : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    2 * (N : ℝ) ≤ (8 * Real.exp (363 * (kf : ℝ))) * (S.card : ℝ) := by
  classical
  have h8 := eight_le_alpha_mul_K216 hk88 hk2 hdens
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmul := mul_le_mul_of_nonneg_right h8 hNpos.le
  have heq : ((S.card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) * (N : ℝ)
      = (8 * Real.exp (363 * (kf : ℝ))) * (S.card : ℝ) := by field_simp
  rw [heq] at hmul
  linarith [hmul]

/-! ## §6. `WeightedAt` modulo `Hfourier413` at produced tuples -/

/-- **Generic level bound**: if `2N ≤ F|S|`, `τ₁, F > 0`, and
`Hfourier413 S E_y` holds for every `y ∈ good_r` (`1 ≤ r`), then
`(2τ(r+1))·#good_r ≤ ∑_{good_r} e_y/|E_y|`.  Per fibre:
`e_y/|E_y| ≥ |E_y||S|/(2N) ≥ τ(r)|S|/(2N)` (using `|E_y| ≥ τ(r)` on
good prefixes), and `τ(r)|S|/(2N) ≥ τ(r)/F = 2τ(r+1)`
(`two_mul_tau44_succ407`, Sub407:107). -/
theorem weighted_level413_of_Hfourier413 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {τ₁ F : ℝ} (hτ₁pos : 0 < τ₁) (hFpos : 0 < F)
    (hFS : 2 * (N : ℝ) ≤ F * (S.card : ℝ)) {r : ℕ} (hr1 : 1 ≤ r)
    (hH : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
      Hfourier413 S (Sub38ExtensionEnergy.extSet38 S r y)) :
    (2 * Sub44Propagation.tau44 τ₁ F (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ F r :=
    Sub44Propagation.tau44_pos hτ₁pos hFpos r
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
      Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ))
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτleE : Sub44Propagation.tau44 τ₁ F r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr1 hy
    have hEposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτpos hτleE
    have hfib := pairEnergy413_ge_half_main_of_Hfourier413 hNodd S r y (hH y hy)
    have hdiv : ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            * (S.card : ℝ)) / (2 * (N : ℝ)))
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      (div_le_div_iff_of_pos_right hEposR).mpr hfib
    have heq1 : ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
            * (S.card : ℝ)) / (2 * (N : ℝ)))
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * (S.card : ℝ)
          / (2 * (N : ℝ)) := by
      field_simp [hEposR.ne', hNpos.ne']
    rw [heq1] at hdiv
    have hcoef : Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ))
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) * (S.card : ℝ)
          / (2 * (N : ℝ)) :=
      (div_le_div_iff_of_pos_right (by positivity)).mpr
        (mul_le_mul_of_nonneg_right hτleE hsnn)
    linarith [hdiv, hcoef]
  have hsum : Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    calc Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
        = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
            Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
          Finset.sum_le_sum hterm
  have hid : 2 * Sub44Propagation.tau44 τ₁ F (r + 1)
      = Sub44Propagation.tau44 τ₁ F r / F :=
    Erdos787Analytic.Sub407WeightedSub.two_mul_tau44_succ407 hFpos.ne' hr1
  have hcoef2 : Sub44Propagation.tau44 τ₁ F r / F
      ≤ Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ hFpos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    calc Sub44Propagation.tau44 τ₁ F r * (2 * (N : ℝ))
        ≤ Sub44Propagation.tau44 τ₁ F r * (F * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hFS hτpos.le
      _ = (Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ)) * F := by ring
  calc (2 * Sub44Propagation.tau44 τ₁ F (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ)
      = (Sub44Propagation.tau44 τ₁ F r / F)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ) := by
        rw [hid]
    _ ≤ (Sub44Propagation.tau44 τ₁ F r * (S.card : ℝ) / (2 * (N : ℝ)))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r).card : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef2 (Nat.cast_nonneg _)
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ F) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := hsum

/-- **`Hfourier413` at produced tuples** (the single remaining
hypothesis of this file): for every produced tuple
(`Sub209Hp1Prod.ProducedTuple209`, verbatim the antecedents of
`WeightedAt`), every `1 ≤ r < kf` and every good prefix `y`,
`Hfourier413 (X''.image f) (extSet38 … r y)`.  See §3–§4: this is
strictly stronger than the assignment's `max ≤ |S|/2` reading and
is not supplied by Chang (`exists_chang215` bounds only outside
`closure(D)`) or sampling (`LpSampling267`, Sub317) in-tree. -/
def Hfourier413AtProduced (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ r : ℕ, 1 ≤ r → r < kf →
      ∀ y ∈ goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r,
        Hfourier413 (X''.image f) (Sub38ExtensionEnergy.extSet38 (X''.image f) r y)

/-- **`WeightedAt kf` modulo exactly `Hfourier413AtProduced kf`**
(`weightedAt413_of_Hfourier413`): antecedents verbatim from
`Sub366Bridge.WeightedAt` (Sub366Bridge:122-157), packaged as a
produced tuple as in Sub370 §1; the level bound is §6
`weighted_level413_of_Hfourier413` with `2N ≤ F|S|` from §5
(Sub216 `eight_le_alpha_mul_K216` + Sub215 `density_of_produced215`
+ `hk88_of_threshold215`).  No threshold on `kf` beyond
`ThresholdData` is needed for this implication. -/
theorem weightedAt413_of_Hfourier413 {kf : ℕ}
    (hH : Hfourier413AtProduced kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hdens := density_of_produced215 hprod
  have hFS := two_mul_N_le_F_mul_card413 hk88 hk2 hdens
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNpos
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  exact weighted_level413_of_Hfourier413 hNodd (X''.image f)
    (Sub57FinalAssembly.tau1Canon_pos hSpos) (by positivity) hFS hr1
    (fun y hy => hH hprod r hr1 hrkf y hy)

end Erdos787Analytic.Sub415WeightedFourier

#print axioms Erdos787Analytic.Sub415WeightedFourier.fourier_pair413
#print axioms Erdos787Analytic.Sub415WeightedFourier.fourier_pairEnergy413
#print axioms Erdos787Analytic.Sub415WeightedFourier.pairEnergy413_eq_main_add_re
#print axioms Erdos787Analytic.Sub415WeightedFourier.sum_norm_sq_ne_zero_le413
#print axioms Erdos787Analytic.Sub415WeightedFourier.norm_err413_le_of_max
#print axioms Erdos787Analytic.Sub415WeightedFourier.norm_fourierCoeff_ind215_le_half_card413
#print axioms Erdos787Analytic.Sub415WeightedFourier.pairEnergy413_ge_of_max_alpha_half
#print axioms Erdos787Analytic.Sub415WeightedFourier.absBound413_le_half_main
#print axioms Erdos787Analytic.Sub415WeightedFourier.Hfourier413_implies_max_alpha_half413
#print axioms Erdos787Analytic.Sub415WeightedFourier.e_y413_of_Hfourier413
#print axioms Erdos787Analytic.Sub415WeightedFourier.e_y413
#print axioms Erdos787Analytic.Sub415WeightedFourier.two_mul_N_le_F_mul_card413
#print axioms Erdos787Analytic.Sub415WeightedFourier.weighted_level413_of_Hfourier413
#print axioms Erdos787Analytic.Sub415WeightedFourier.weightedAt413_of_Hfourier413
