import Erdos787Analytic.Sub320M1a
import Erdos787Analytic.Sub292Km85Dyadic
import Erdos787Analytic.Sub317Sampling

/-!
# Sub271: M1a residual tension -- h85 at `(X, Y, -F)` with `ε85 ≤ 1/512`,
# and the `Dpar ≥ 510` encoding

Scratch only: `C:\Temp\opencode\sub271_m1aresid.lean` (+ report
`C:\Temp\opencode\sub271_m1aresid.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub271_m1aresid.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub330M1aResid`.

## §0. The exact constants chain (correction to the `Dpar ≥ 62` suggestion)

`Stage3Input810` (Sub294Km810:395-405 = Sub288Km8 `lemma84_of_inputs262`
`hstage3`) at the assembly value `ε0 = 1/4` (Sub302KmAssembly:324) reads:
trigger `⟨X*Y, subInd262 A (ε0/4)⟩ ≤ (ε0/4)/8`, translate conclusion
`≤ (ε0/4)/4`. At `ε0 = 1/4`: `εs = ε0/4 = 1/16`, trigger `≤ 1/128`,
target `≤ 1/64` (`stage3_constants271`, `norm_num`).
`Sub320M1a.stage3_translate_of_h85` gives the translate bound
`δ0 + 4ε85` where `δ0` is the trigger bound. Hence the exact sufficient
(and, at maximal trigger, necessary) condition is
`4ε85 ≤ (ε0/4)/4 - (ε0/4)/8 = (ε0/4)/8`, i.e. `ε85 ≤ ε0/128`
(`eps85_threshold271`); at `ε0 = 1/4` this is `ε85 ≤ 1/512` -- exactly
Sub320's `stage3_translate_of_h85_16` hypothesis. The alternative
suggestion `ε85 ≤ 1/64` (which would give `Dpar ≥ 62` via the field
encoding below) is **false** at these constants:
`1/128 + 4·(1/64) = 9/128 > 2/128 = 1/64`
(`eps85_64_insufficient271`, by `norm_num`). So `1/512` stands; what
changes is *where* `1/512` is paid for (next paragraph).

## §1. Where `1/(Dpar+2) ≤ ε` comes from, and why `Dpar ≥ 510` is an artefact

The lower bound `1/(Dpar+2) ≤ ε` is **not** in
`Sub292Km85Dyadic.exists_km85_budget_fixed263` (whose hypotheses are
`ν ≤ ε√η` and `2·2^{-k} ≤ ε√η`, lines 473-476 there), nor in
`Sub298CrootSisask.exists_km85_of_ss51_output264`, nor in
`Sub317Sampling.ss51_unconditional268` (which needs only `0 < ε ≤ 1`).
It is the hypothesis of the *record field form*
`KmInputs265.hB1ss51` (Sub302KmAssembly:195; consumed as `hSS51` in
`Sub316B3.stage3_core268`:872), where it encodes the budget
`Dexp ≤ Css·(Dpar+2)^6` through `1/ε ≤ Dpar+2` (the `/(ε/2)^2` factor
in Sub317's `Dexp267`). Conjoining that encoding with the fixed target
`ε85 = 1/512` indeed forces `510 ≤ Dpar`:
`1/(Dpar+2) ≤ 1/512 ↔ 510 ≤ Dpar` (`one_div_512_iff271`; likewise
`1/(Dpar+2) ≤ 1/64 ↔ 62 ≤ Dpar`, `one_div_64_iff271` -- the origin of
the `62`).

Resolution used here: **bypass the field-∀ form at this one triple**
and invoke `ss51_unconditional268` directly at the *fixed absolute*
`ε85 = 1/512`. Then `1/ε85² = 1048576` is an absolute constant, absorbed
into a larger record constant `Css271 = 78643200·C0268 + 1` (with
`K63 ≥ 512·Css271 + 16` absorbing it into the rank budget via
`rank_allowance271`, the Sub318 `rank_allowance269` argument reproved
here), and the decay condition `2·2^{-k} ≤ ε85√η` at `ε85 = 1/512`
forces `k = Dpar + 10` instead of Sub316's `k = Dpar + 2` (which was
tuned to `ε = 1/2` in `exists_params268`); the extra `kk² ≤ 25(Dpar+2)²`
is likewise absorbed into `Css271`. No lower bound on `Dpar` (hence
none on `d0`) is needed: the package theorem below (`h85_package271`,
`m1a_closed271`) quantifies over **all** `Dpar : ℕ`. In particular the
small-`d0` case split (direct Fourier supersaturation at
`α ≥ 2^{-512}`, diagonal counts, etc.) is unnecessary: the dichotomy
is `510 ≤ Dpar` (field encoding available) vs `Dpar < 510` (direct
route, same conclusion), and both branches close
(`dichotomy_closed271`). This is strictly stronger than the
"assembly `d0 ≥ 510` is automatic" route, and it is uniform in the
trigger pair in the respects formalised below (rank via `K63`;
`ρ'` floor via the uniform `ν ≥ √(2^{-Dpar})/512`).

## §2. The ν adjustment and its floor/M5 effect

Sub316 `exists_params268` chose `ε = 1/2`, `ν = min 1 (√η/4)`,
`k = Dpar+2`, satisfying Sub292's `ν ≤ ε√η` and
`2·2^{-k} ≤ ε√η`. At `ε85 = 1/512` both conditions tighten by the
factor `256`: `exists_params271` chooses
`ν = min 1 (√η/512)`, `k = Dpar+10`, retaining the ν lower bound in
the weakened form `√(2^{-Dpar})/512 ≤ ν` (vs `/4`). The `ρ'` floor
(Sub298/Sub292: `((ρν·(1/2)²)/(10⁶·Γ²·(1+D263))) ≤ 2ρ'`) is monotone
in `ν`, so the weaker ν still yields the uniform floor
`ρ·(√(2^{-Dpar})/512)/(8·10⁶·Γ²·(1+D263)) ≤ ρ'`
(`rho'_floor_uniform271`, via Sub316 `rho'_ge_of_floor268`), uniform
over trigger pairs satisfying the η-fit `2^{-Dpar} ≤ η` -- this is
the M5-uniformity input for `sbound` (the remaining
`logb₂(2πR/ρ') ≤ (d0+2)²` step is Sub316's `exponent_domination268`
hypothesis, unchanged). Note `ν` is *not* consumed by Sub320's bridge
at all: it enters only through Sub298's radius floor/closeness.

## §3. What is proved

* §4 constants: `stage3_constants271`, `eps85_threshold271`
  (general `ε0`: `ε85 ≤ ε0/128`), `eps85_64_insufficient271`,
  `one_div_512_iff271`, `one_div_64_iff271`.
* §5 parameters: `exists_params271` (`ε = 1/512`, `ν = min 1 (√η/512)`,
  `k = Dpar+10`, uniform ν lower bound) from the η-fit
  `2^{-Dpar} ≤ η` alone (no `η ≤ 1` needed for the parameter list).
* §6 budget: `dexp_bound271` -- Sub317's
  `Dexp267 = C0268·p·kk²·log(2K)/(ε/2)² + 1` at `ε = 1/512`,
  `kk = Dpar+10`, `p = 3log(2/η) ≤ 3(Dpar+2)`, `log(2K) ≤ Dpar+2`
  is `≤ Css271·(Dpar+2)^6` (`Css271 = 78643200·C0268+1 = 322122625843201`);
  `rank_allowance271` (`4·D263 + 1 ≤ K63·(d0+2)^8` from
  `K63 ≥ 512·Css271+16`, `Dpar ≤ d0`, no `d0` threshold).
* §7 Ss51 at the M1a triple: `ss51_negF271` --
  `Ss51Output264 (A:=X)(M:=Y)(L:=negSublevel269 A2 (1/16)) (Dpar+10)
  (1/512) Dexp267` from `ss51_unconditional268`, modulo exactly the
  two hypotheses Sub317 needs that upstream routes (Sub326DblEta)
  supply/discuss: doubling `|X + Bohr(Γ₀,ρ)| ≤ K|X|` and
  (Eta) `|Y| ≤ |-F|` (`|-F| = |F|` by Sub320 `card_negSublevel269`).
* §8 h85 package: `h85_package271` (`M1aPackage271`) -- Sub298
  `exists_km85_of_ss51_output264` at `(X, Y, -F)`, `ε = 1/512`:
  `Δ, ρ', ν, T, X', z` with the `4·(1/512)`-scale invariance clause
  on `B' = bohrSet (Γ₀∪Δ) ρ'` (exactly Sub320's `hinv` shape),
  rank `≤ |Γ₀| + 4·D263 ≤ |Γ₀| + K63·(d0+2)^8`, the `ρ'` floor and
  its uniform form, closeness, `T ⊆ Bohr`, `X' = T - z`.
* §9 closure: `m1a_closed271` -- package + trigger
  (`≤ 1/128` at `εs = 1/16`) + a Prop-7.7-supplied progression
  `P ⊆ B'` for the produced `B'` ⟹ translate `P'` of `P` with
  `⟨densP', subInd262 A2 (1/16)⟩ ≤ 1/64` (Sub320
  `stage3_translate_of_h85_16` at `ε85 = 1/512`); and
  `dichotomy_closed271` -- the same package under
  `(510 ≤ Dpar ∧ field encoding)` or `(Dpar < 510 ∧ direct route)`,
  i.e. the `Dpar ≥ 510` tension is discharged in both branches.

Remaining explicit inputs (not hidden): (Dbl) doubling for `X`
against `Bohr(Γ₀,ρ)` with `K ≤ 2^{Dpar}`; (Eta) `|Y| ≤ |F|`;
η-fit `2^{-Dpar} ≤ |Y|/|F|` (at the assembly call site this is the
stage-2 ratio transported to the pair `(Y, -F)`); the trigger bound;
and a Prop-7.7 progression inside the produced `B'` (supplied in
assembly by `stage3_core268`'s h77 route). Uniformity of `sboud`
beyond the `ρ'` floor remains Sub316 M5 as flagged there.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub320M1a

namespace Erdos787Analytic.Sub330M1aResid

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. The enlarged absolute Ss51 constant -/

/-- `Css271 = 78643200·C0268 + 1 = 322122547200001`: the record
Ss51 constant at the *fixed* `ε85 = 1/512` and `kk = Dpar+10`
(factor `3·25·1048576 = 78643200` from `p ≤ 3D`, `kk² ≤ 25D²`,
`1/(ε/2)² = 1048576`; see `dexp_bound271`). -/
def Css271 : ℝ := 78643200 * C0268 + 1

theorem Css271_nonneg271 : 0 ≤ Css271 := by
  have h := C0268_pos268.le
  unfold Css271
  positivity

theorem Css271_pos271 : 0 < Css271 := by
  have h := C0268_pos268
  unfold Css271
  positivity

/-! ## §1. Log bounds (Sub318 shapes, reproved) -/

theorem log_two_le_one271 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `0 ≤ log (2/η) ≤ Dpar + 2` at `2^{-Dpar} ≤ η ≤ 1`. -/
theorem log_two_div_bounds271 {η : ℝ} {Dpar : ℕ}
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η) :
    0 ≤ Real.log (2 / η) ∧ Real.log (2 / η) ≤ (Dpar : ℝ) + 2 := by
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have h2le : (2 : ℝ) ≤ 2 / η := by
    rw [le_div_iff₀ hηpos]
    linarith
  have hlow : Real.log 2 ≤ Real.log (2 / η) :=
    Real.log_le_log (by norm_num) h2le
  have h1η : (1 : ℝ) / η ≤ (2 : ℝ) ^ Dpar := by
    have h := one_div_le_one_div_of_le
      (show (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar by positivity) hηge
    simpa using h
  have h2η : (2 : ℝ) / η ≤ (2 : ℝ) ^ (Dpar + 1) := by
    have heq : (2 : ℝ) / η = 2 * (1 / η) := by ring
    rw [heq, pow_succ, mul_comm ((2 : ℝ) ^ Dpar) 2]
    exact mul_le_mul_of_nonneg_left h1η (by norm_num)
  have hup : Real.log (2 / η) ≤ ((Dpar : ℝ) + 1) * Real.log 2 := by
    calc Real.log (2 / η) ≤ Real.log ((2 : ℝ) ^ (Dpar + 1)) :=
          Real.log_le_log (by positivity) h2η
      _ = ((Dpar : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]
          push_cast
          ring
  have hmul : ((Dpar : ℝ) + 1) * Real.log 2 ≤ ((Dpar : ℝ) + 1) * 1 :=
    mul_le_mul_of_nonneg_left log_two_le_one271 (by positivity)
  refine ⟨le_trans hlog2nn hlow, ?_⟩
  linarith [hup, hmul]

/-- `0 ≤ log (2K) ≤ Dpar + 2` at `1 ≤ K ≤ 2^Dpar`. -/
theorem log_two_mul_bounds271 {K : ℝ} {Dpar : ℕ}
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    0 ≤ Real.log (2 * K) ∧ Real.log (2 * K) ≤ (Dpar : ℝ) + 2 := by
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 :=
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have h2le : (2 : ℝ) ≤ 2 * K := by linarith
  have hlow : Real.log 2 ≤ Real.log (2 * K) :=
    Real.log_le_log (by norm_num) h2le
  have h2K : 2 * K ≤ (2 : ℝ) ^ (Dpar + 1) := by
    calc 2 * K ≤ 2 * (2 : ℝ) ^ Dpar :=
          mul_le_mul_of_nonneg_left hK (by norm_num)
      _ = (2 : ℝ) ^ (Dpar + 1) := by rw [pow_succ']
  have hup : Real.log (2 * K) ≤ ((Dpar : ℝ) + 1) * Real.log 2 := by
    calc Real.log (2 * K) ≤ Real.log ((2 : ℝ) ^ (Dpar + 1)) :=
          Real.log_le_log (by linarith) h2K
      _ = ((Dpar : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]
          push_cast
          ring
  have hmul : ((Dpar : ℝ) + 1) * Real.log 2 ≤ ((Dpar : ℝ) + 1) * 1 :=
    mul_le_mul_of_nonneg_left log_two_le_one271 (by positivity)
  refine ⟨le_trans hlog2nn hlow, ?_⟩
  linarith [hup, hmul]

/-- Product of four nonnegative factors, monotone in each factor. -/
theorem prod4_le271 {a b c d a' b' c' d' : ℝ}
    (_ha0 : 0 ≤ a) (ha : a ≤ a') (hb0 : 0 ≤ b) (hb : b ≤ b')
    (hc0 : 0 ≤ c) (hc : c ≤ c') (hd0 : 0 ≤ d) (hd : d ≤ d')
    (ha'0 : 0 ≤ a') (hb'0 : 0 ≤ b') (hc'0 : 0 ≤ c') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have h1 : a * b ≤ a' * b' := mul_le_mul ha hb hb0 ha'0
  have h2 : a * b * c ≤ a' * b' * c' :=
    mul_le_mul h1 hc hc0 (mul_nonneg ha'0 hb'0)
  exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg ha'0 hb'0) hc'0)

/-! ## §2. Constants chain: trigger, target, threshold, encodings -/

/-- Assembly constants at `ε0 = 1/4`: `εs = ε0/4 = 1/16`,
trigger `(ε0/4)/8 = 1/128`, target `(ε0/4)/4 = 1/64`. -/
theorem stage3_constants271 :
    ((1 / 4 : ℝ) / 4) = 1 / 16 ∧ ((1 / 4 : ℝ) / 4) / 8 = 1 / 128
      ∧ ((1 / 4 : ℝ) / 4) / 4 = 1 / 64 := by
  norm_num

/-- **General threshold**: trigger `δ0 ≤ (ε0/4)/8` and
`ε85 ≤ ε0/128` imply the translate bound `δ0 + 4ε85 ≤ (ε0/4)/4`
(the `Stage3Input810` target). At `ε0 = 1/4`: `ε85 ≤ 1/512`. -/
theorem eps85_threshold271 {ε0 ε85 δ0 : ℝ}
    (hδ0 : δ0 ≤ (ε0 / 4) / 8) (hε : ε85 ≤ ε0 / 128) :
    δ0 + 4 * ε85 ≤ (ε0 / 4) / 4 := by
  linarith

/-- The `ε85 = 1/64` suggestion is insufficient at the assembly
trigger: `1/128 + 4·(1/64) = 9/128 > 1/64 = 2/128`. -/
theorem eps85_64_insufficient271 :
    ¬ ((1 : ℝ) / 128 + 4 * (1 / 64) ≤ 1 / 64) := by
  norm_num

/-- **Field-encoding threshold at `1/512`**: `1/(Dpar+2) ≤ 1/512`
iff `510 ≤ Dpar`. This is the sole source of the `Dpar ≥ 510`
tension (the `hB1ss51`/`hSS51` field hypothesis
`1/(Dpar+2) ≤ ε` at `ε = 1/512`). -/
theorem one_div_512_iff271 {Dpar : ℕ} :
    (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ 1 / 512 ↔ 510 ≤ Dpar := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hltR : (Dpar : ℝ) + 2 < 512 := by
      have h510 : (Dpar : ℝ) < 510 := by exact_mod_cast hlt
      linarith
    have hpos : (0 : ℝ) < (Dpar : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) / 512 < 1 / ((Dpar : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hpos hltR
    linarith
  · intro h
    have h512 : (512 : ℝ) ≤ (Dpar : ℝ) + 2 := by
      have hR : (510 : ℝ) ≤ (Dpar : ℝ) := by exact_mod_cast h
      linarith
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 512) h512

/-- Field-encoding threshold at `1/64`: `1/(Dpar+2) ≤ 1/64` iff
`62 ≤ Dpar` (the origin of the `62` in the assignment premise;
insufficient for the Stage3 target by `eps85_64_insufficient271`). -/
theorem one_div_64_iff271 {Dpar : ℕ} :
    (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ 1 / 64 ↔ 62 ≤ Dpar := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hltR : (Dpar : ℝ) + 2 < 64 := by
      have h62 : (Dpar : ℝ) < 62 := by exact_mod_cast hlt
      linarith
    have hpos : (0 : ℝ) < (Dpar : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) / 64 < 1 / ((Dpar : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hpos hltR
    linarith
  · intro h
    have h64 : (64 : ℝ) ≤ (Dpar : ℝ) + 2 := by
      have hR : (62 : ℝ) ≤ (Dpar : ℝ) := by exact_mod_cast h
      linarith
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) h64

/-! ## §3. Parameter selection at fixed `ε85 = 1/512` -/

/-- **Parameters at `ε = 1/512`** (the `exists_params268` analogue,
tightened by `256`): from the η-fit `2^{-Dpar} ≤ η` alone,
`ν = min 1 (√η/512)`, `k = Dpar + 10` satisfy `0 < ν ≤ 1`,
`ν ≤ (1/512)·√η` (Sub292/Sub298 `hνle`), the uniform lower bound
`√(2^{-Dpar})/512 ≤ ν`, and the decay `2·2^{-k} ≤ (1/512)·√η`
(Sub292/Sub298 `hdecay2`). No hypothesis on `Dpar` beyond `ℕ`. -/
theorem exists_params271 {Dpar : ℕ} {η : ℝ} (hηpos : 0 < η)
    (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η) :
    ∃ (ν : ℝ) (k : ℕ),
      0 < ν ∧ ν ≤ 1 ∧ ν ≤ (1 / 512 : ℝ) * Real.sqrt η
        ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν
        ∧ 2 * (1 / 2 : ℝ) ^ k ≤ (1 / 512 : ℝ) * Real.sqrt η
        ∧ k = Dpar + 10 := by
  classical
  have hsqrtη : (1 / 2 : ℝ) ^ Dpar ≤ Real.sqrt η :=
    Sub316B3.sqrt_ge_pow_half268 hηge
  have hsle : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt η :=
    Real.sqrt_le_sqrt hηge
  have hs1 : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ 1 := by
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ 1 := by
      have heq : ((1 : ℝ) / (2 : ℝ) ^ Dpar) = (1 / 2 : ℝ) ^ Dpar := by
        rw [div_pow, one_pow]
      rw [heq]
      have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) (Nat.zero_le Dpar)
      simpa using h
    calc Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  have hsqrtpos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηpos
  refine ⟨min 1 (Real.sqrt η / 512), Dpar + 10,
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_, ?_, ?_, rfl⟩
  · calc min 1 (Real.sqrt η / 512) ≤ Real.sqrt η / 512 := min_le_right _ _
      _ = (1 / 512 : ℝ) * Real.sqrt η := by ring
  · apply le_min
    · have hnn := Real.sqrt_nonneg ((1 : ℝ) / (2 : ℝ) ^ Dpar)
      linarith [hs1]
    · exact (div_le_div_iff_of_pos_right (show (0 : ℝ) < 512 by norm_num)).mpr hsle
  · have hLHS : 2 * (1 / 2 : ℝ) ^ (Dpar + 10) = (1 / 2 : ℝ) ^ Dpar / 512 := by
      have h10 : (1 / 2 : ℝ) ^ 10 = 1 / 1024 := by norm_num
      rw [pow_add, h10]
      ring
    calc 2 * (1 / 2 : ℝ) ^ (Dpar + 10) = (1 / 2 : ℝ) ^ Dpar / 512 := hLHS
      _ ≤ Real.sqrt η / 512 :=
          (div_le_div_iff_of_pos_right (show (0 : ℝ) < 512 by norm_num)).mpr hsqrtη
      _ = (1 / 512 : ℝ) * Real.sqrt η := by ring

/-! ## §4. Ss51 budget at fixed `ε = 1/512`, `kk = Dpar + 10` -/

/-- **Dexp budget at fixed `ε85 = 1/512`** (no `1/(Dpar+2) ≤ ε`
hypothesis): Sub317's
`Dexp267 = C0268·p·kk²·log(2K)/(ε/2)² + 1` at `ε = 1/512`,
`kk = Dpar+10`, `p = 3log(2/η)`, under `2^{-Dpar} ≤ η ≤ 1` and
`1 ≤ K ≤ 2^{Dpar}`, is `≤ Css271·(Dpar+2)^6`. -/
theorem dexp_bound271 {Dpar : ℕ} {η K : ℝ}
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) :
    C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2 + 1
      ≤ Css271 * ((Dpar : ℝ) + 2) ^ 6 := by
  classical
  set D : ℝ := (Dpar : ℝ) + 2 with hDdef
  have hDge2 : (2 : ℝ) ≤ D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  obtain ⟨hlogη0, hlogηle⟩ := log_two_div_bounds271 hηpos hη1 hηge
  obtain ⟨hlogK0, hlogKle⟩ := log_two_mul_bounds271 hK1 hK
  have hp0 : (0 : ℝ) ≤ 3 * Real.log (2 / η) := by linarith
  have hp : 3 * Real.log (2 / η) ≤ 3 * D := by
    have hle : (Dpar : ℝ) + 2 ≤ D := le_rfl
    linarith [hlogηle, hle]
  have hkkcast : (((Dpar + 10 : ℕ)) : ℝ) = (Dpar : ℝ) + 10 := by push_cast; ring
  have hkkle : (Dpar : ℝ) + 10 ≤ 5 * D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hkk2 : (((Dpar + 10 : ℕ)) : ℝ) ^ 2 ≤ 25 * D ^ 2 := by
    rw [hkkcast]
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (Dpar : ℝ) + 10 by positivity)
      hkkle 2
    have heq : (5 * D) ^ 2 = 25 * D ^ 2 := by ring
    rwa [heq] at h
  have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have hnum : C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K)
      ≤ C0268 * (3 * D) * (25 * D ^ 2) * D :=
    prod4_le271 hC0nn le_rfl hp0 hp (by positivity) hkk2 hlogK0
      (by rw [hDdef]; exact hlogKle) hC0nn
      (by linarith [hDpos.le]) (by positivity)
  have hdiv1 : ((((1 / 512 : ℝ)) / 2) ^ 2) = (1 : ℝ) / 1048576 := by norm_num
  have hdiv : C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
        * Real.log (2 * K) / (((1 / 512 : ℝ)) / 2) ^ 2
      = (C0268 * (3 * Real.log (2 / η)) * (((Dpar + 10 : ℕ)) : ℝ) ^ 2
          * Real.log (2 * K)) * 1048576 := by
    rw [hdiv1]
    field_simp
  rw [hdiv]
  have hle := mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 1048576 by norm_num)
  have hboundeq : (C0268 * (3 * D) * (25 * D ^ 2) * D) * 1048576
      = 78643200 * C0268 * D ^ 4 := by ring
  rw [hboundeq] at hle
  have hD64 : D ^ 4 ≤ D ^ 6 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD61 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ hD1
  have hcoefnn : (0 : ℝ) ≤ 78643200 * C0268 := by positivity
  have hDle := mul_le_mul_of_nonneg_left hD64 hcoefnn
  have hCssEq : Css271 * D ^ 6 = 78643200 * C0268 * D ^ 6 + D ^ 6 := by
    unfold Css271
    ring
  linarith [hle, hDle, hD61, hCssEq.le]

/-- **Record rank allowance** (Sub318 `rank_allowance269` shape,
reproved at the enlarged `Css271`): with `D263 = 2·Css·(Dpar+2)^6 +
4log2`, `K63 ≥ 512·Css+16`, `Dpar ≤ d0`, one has
`4·D263 + 1 ≤ K63·(d0+2)^8` -- no `d0` threshold, the constant is
absorbed by `K63`. -/
theorem rank_allowance271 {Css : ℝ} {K63n : ℕ} {d0 : ℝ} {Dpar : ℕ}
    (hCss : 0 ≤ Css) (hK63ge : 512 * Css + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0) (hDpar : (Dpar : ℝ) ≤ d0) :
    4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) + 1
      ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
  have hD2 : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hpow1 : ((Dpar : ℝ) + 2) ^ 6 ≤ (d0 + 2) ^ 6 := by
    apply pow_le_pow_left₀ (by positivity)
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hpow2 : (d0 + 2) ^ 6 ≤ (d0 + 2) ^ 8 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hXnn : (0 : ℝ) ≤ (d0 + 2) ^ 8 := by positivity
  have hXge : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hD2 8
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one271
  have ha1 : Css * ((Dpar : ℝ) + 2) ^ 6 ≤ Css * (d0 + 2) ^ 8 :=
    mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) hCss
  have ha2 : (512 * Css + 16) * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 :=
    mul_le_mul_of_nonneg_right hK63ge hXnn
  have ha3 : (16 : ℝ) * Real.log 2 + 1 ≤ 16 * (d0 + 2) ^ 8 := by
    linarith [hXge, hlog2]
  have ha4 : (512 : ℝ) * Css * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
    have h16nn : (0 : ℝ) ≤ 16 * (d0 + 2) ^ 8 := by positivity
    linarith [ha2, h16nn]
  have hCssXnn : (0 : ℝ) ≤ Css * (d0 + 2) ^ 8 := mul_nonneg hCss hXnn
  have ha5 : 8 * (Css * ((Dpar : ℝ) + 2) ^ 6)
      ≤ 512 * (Css * (d0 + 2) ^ 8) := by
    have h8 := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ 8 by norm_num)
    linarith [h8, hCssXnn]
  linarith [ha5, ha4, ha3]

/-- Uniform `ρ'` floor: replacing `ν` by any uniform lower bound
`ν0 ≤ ν` in Sub316 `rho'_ge_of_floor268`. -/
theorem rho'_floor_uniform271 {ρ0 ν ν0 ρ' Γcard D263 : ℝ}
    (hρ0 : 0 ≤ ρ0) (hν0le : ν0 ≤ ν)
    (hden : 0 < 8000000 * Γcard ^ 2 * (1 + D263))
    (hfloor : ((ρ0 * ν * (1 / 2 : ℝ) ^ 2)
        / (1000000 * Γcard ^ 2 * (1 + D263))) ≤ 2 * ρ') :
    ρ0 * ν0 / (8000000 * Γcard ^ 2 * (1 + D263)) ≤ ρ' := by
  have hden1 : (0 : ℝ) < 1000000 * Γcard ^ 2 * (1 + D263) := by
    linarith [hden]
  have h1 := Sub316B3.rho'_ge_of_floor268 hden1 hfloor
  have hnum : ρ0 * ν0 ≤ ρ0 * ν := mul_le_mul_of_nonneg_left hν0le hρ0
  exact le_trans ((div_le_div_iff_of_pos_right hden).mpr hnum) h1

/-! ## §5. Ss51 at the M1a triple `(X, Y, -F)` -/

/-- **Ss51 at `(X, Y, -F)`, `ε = 1/512`** (via Sub317
`ss51_unconditional268` directly -- no `1/(Dpar+2) ≤ ε`, no
`Dpar` hypothesis at all): modulo exactly Sub317's two extra
hypotheses, made explicit -- doubling (Dbl) for `X` against
`bohrSet Γ₀ ρ` with constant `K`, and (Eta) `|Y| ≤ |-F|`
(`|-F| = |F|`, `F = sublevelFinset269 A2 (1/16)`, by Sub320
`card_negSublevel269`). -/
theorem ss51_negF271 {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ}
    (hρ : 0 ≤ ρ) (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ)) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := X) (M := Y)
      (L := negSublevel269 A2 (1 / 16)) (Dpar + 10) (1 / 512)
      (C0268 * (3 * Real.log (2 / ((Y.card : ℝ)
          / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
        * (((Dpar + 10 : ℕ)) : ℝ) ^ 2 * Real.log (2 * K)
        / (((1 / 512 : ℝ)) / 2) ^ 2 + 1) := by
  classical
  have hLne : (negSublevel269 A2 (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA2 (by norm_num)
  exact ss51_unconditional268 (Γ₀ := Γ₀) (ρ := ρ) (A := X) (M := Y)
    (L := negSublevel269 A2 (1 / 16)) (ε := 1 / 512) (K := K)
    (η := (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (p := 3 * Real.log (2 / ((Y.card : ℝ)
      / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
    hρ (by norm_num) (by norm_num) hY hLne rfl rfl hEta hK1 hdbl
    (kk := Dpar + 10)

/-! ## §6. The h85 package at `(X, Y, -F)` -/

/-- The h85 package at the M1a triple, as a definition (so the
dichotomy theorem can reuse it verbatim): Sub298's
`exists_km85_of_ss51_output264` conclusion at
`(A,M,L) = (X, Y, -F)`, `ε = 1/512`, `D263 = 2·Css271·(Dpar+2)^6 +
4log 2`, plus (i) the `K63·(d0+2)^8` rank bound and (ii) the
uniform `ρ'` floor at `ν0 = √(2^{-Dpar})/512`. -/
def M1aPackage271 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ} : Prop :=
  ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' : Finset G) (z : G),
    T ⊆ bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
    0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
    ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
      + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
    (((ρ * ν * (1 / 2 : ℝ) ^ 2)
        / (1000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
    (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
    (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
      ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
    (∀ γ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
          ‖fourierCoeff (densityOfSubset X') ψ‖),
      ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
    (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
        4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
    0 < ν ∧ ν ≤ 1
      ∧ ν ≤ (1 / 512 : ℝ)
          * Real.sqrt ((Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
    ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8

/-- **h85 at `(X, Y, -F)` with `ε85 = 1/512`** (via Sub317 Ss51 +
Sub298 assembly): modulo (Dbl) doubling, (Eta) `|Y| ≤ |F|`, the
η-fit `2^{-Dpar} ≤ |Y|/|F|`, and `K ≤ 2^{Dpar}` -- all explicit.
No `Dpar ≥ 510` (or any `Dpar`) hypothesis. -/
theorem h85_package271 {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ}
    (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
    (hd0 : 0 ≤ d0) (hDparle : (Dpar : ℝ) ≤ d0)
    (hK63ge : 512 * Css271 + 16 ≤ (K63n : ℝ)) :
    M1aPackage271 (Γ₀ := Γ₀) (ρ := ρ) (X := X) (Y := Y) (A2 := A2)
      (Dpar := Dpar) (d0 := d0) (K63n := K63n) := by
  classical
  have hLne : (negSublevel269 A2 (1 / 16)).Nonempty :=
    negSublevel269_nonempty hA2 (by norm_num)
  have hLpos : (0 : ℝ) < ((negSublevel269 A2 (1 / 16)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hY
  have hηpos : (0 : ℝ) < (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) :=
    div_pos hYpos hLpos
  have hη1 : (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hEta
  obtain ⟨ν, k, hν0, hν1, hνle, hνlow, hdecay, hkEq⟩ :=
    exists_params271 hηpos hηfit
  subst hkEq
  have hSS := ss51_negF271 (Γ₀ := Γ₀) (ρ := ρ) (K := K) (Dpar := Dpar)
    hρpos.le hX hY hA2 hEta hK1 hdbl
  have hdexp := dexp_bound271 (Dpar := Dpar)
    (η := (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ)) (K := K)
    hηpos hη1 hηfit hK1 hKle
  have hD263bd : 2 * (C0268 * (3 * Real.log (2 / ((Y.card : ℝ)
        / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
          * (((Dpar + 10 : ℕ)) : ℝ) ^ 2 * Real.log (2 * K)
          / (((1 / 512 : ℝ)) / 2) ^ 2 + 1) + 4 * Real.log 2
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 := by
    linarith [hdexp]
  obtain ⟨Δ, ρ', T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hsize, hclose, hinv, _hcs, _hD263T⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γ₀) (ρ := ρ) (A := X) (M := Y)
      (L := negSublevel269 A2 (1 / 16)) (ε := 1 / 512) (ν := ν)
      (η := (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
      (D263 := 2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)
      (Dexp := C0268 * (3 * Real.log (2 / ((Y.card : ℝ)
          / ((negSublevel269 A2 (1 / 16)).card : ℝ))))
        * (((Dpar + 10 : ℕ)) : ℝ) ^ 2 * Real.log (2 * K)
        / (((1 / 512 : ℝ)) / 2) ^ 2 + 1)
      (k := Dpar + 10)
      hρpos hρ2 hreg hdpos hY hLne (by norm_num) hν0 hν1 rfl hνle hdecay hSS hD263bd
  have hD263nn : (0 : ℝ)
      ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 := by
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (0 : ℝ) ≤ 2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 := by
      have hc := Css271_nonneg271
      positivity
    linarith
  have hden : (0 : ℝ) < 8000000 * (Γ₀.card : ℝ) ^ 2
      * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hdpos 2)) (by linarith [hD263nn])
  have hfloorU : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * (Γ₀.card : ℝ) ^ 2
          * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ' :=
    rho'_floor_uniform271 hρpos.le hνlow hden hfloor
  have hallo := rank_allowance271 Css271_nonneg271 hK63ge hd0 hDparle
  have hrankK63 : ((Γ₀ ∪ Δ).card : ℝ)
      ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 := by
    linarith [hrank, hallo]
  exact ⟨Δ, ρ', ν, T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hfloorU, hsize, hclose, hinv, hν0, hν1, hνle, hνlow,
    hrankK63⟩

/-! ## §7. Closure: stage-3 translate bound at `1/64`, and the dichotomy -/

/-- **M1a residual closed (package form)**: the h85 package at
`(X, Y, -F)` (§6) + the Stage3 trigger at `εs = 1/16`
(`≤ 1/128`) + a progression `P` inside the produced Bohr set
`B' = bohrSet (Γ₀∪Δ) ρ'` (supplied in assembly by Prop 7.7 after
h85, as in `Sub316B3.stage3_core268`) ⟹ a translate `P'` of `P`
with `⟨densP', subInd262 A2 (1/16)⟩ ≤ 1/64`, the exact
`Stage3Input810` conclusion at `ε0 = 1/4`. Via Sub320
`stage3_translate_of_h85_16` at `ε85 = 1/512`. -/
theorem m1a_closed271 {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ}
    (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
    (hd0 : 0 ≤ d0) (hDparle : (Dpar : ℝ) ≤ d0)
    (hK63ge : 512 * Css271 + 16 ≤ (K63n : ℝ))
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128)
    (hPof : ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ →
      IsRegularBohr (Γ₀ ∪ Δ) ρ' →
      ∃ P : Finset G, P.Nonempty ∧ P ⊆ bohrSet (Γ₀ ∪ Δ) ρ') :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' ν : ℝ) (T X' P P' : Finset G)
      (z : G) (t : G),
      T ⊆ bohrSet Γ₀ ρ ∧ X' = T.image (· - z) ∧ z ∈ T ∧
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ)
        + 4 * (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2)
          / (1000000 * (Γ₀.card : ℝ) ^ 2
            * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
      (ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
          / (8000000 * (Γ₀.card : ℝ) ^ 2
            * (1 + (2 * Css271 * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2))) ≤ ρ') ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A2 (1 / 16))) (x + t)
          - convExp (convExp (indFun263 X) (indFun263 Y))
              (indFun263 (negSublevel269 A2 (1 / 16))) x‖ ≤
          4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 ∧
      0 < ν ∧ ν ≤ 1
        ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 ≤ ν ∧
      P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
        innerExp259 (densR259 P') (subInd262 A2 (1 / 16)) ≤ 1 / 64 := by
  classical
  obtain ⟨Δ, ρ', ν, T, X', z, hTsub, hXeq, hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, hfloorU, _hsize, _hclose, hinv, hν0, hν1, _hνle,
    hνlow, hrankK63⟩ :=
    h85_package271 hρpos hρ2 hreg hdpos hX hY hA2 hEta hηfit hK1 hKle
      hdbl hd0 hDparle hK63ge
  obtain ⟨P, hPne, hPsub⟩ := hPof Δ ρ' hρ'pos hρ'le hreg'
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    Sub320M1a.stage3_translate_of_h85_16 (P := P) (X := X) (Y := Y)
      (B' := bohrSet (Γ₀ ∪ Δ) ρ') (A := A2) (ε85 := 1 / 512)
      hPne hX hY hPsub htrig hinv le_rfl
  exact ⟨Δ, ρ', ν, T, X', P, P', z, t, hTsub, hXeq, hzT, hρ'pos, hρ'le,
    hreg', hrank, hfloor, hfloorU, hinv, hrankK63, hν0, hν1, hνlow,
    hP'eq, hP'ne, ht⟩

/-- **Dichotomy closing the `Dpar ≥ 510` tension**: the full h85
package at `(X, Y, -F)` holds for every `Dpar`, in particular
split as (field encoding `1/(Dpar+2) ≤ 1/512` available, iff
`510 ≤ Dpar`) or (direct fixed-`ε85` route, `Dpar < 510`). The
`510` hypothesis is never needed: it only characterises when the
*record-field form* `hB1ss51` (with its `1/(Dpar+2) ≤ ε` encoding)
is applicable at `ε = 1/512`. -/
theorem dichotomy_closed271 {Γ₀ : Finset (AddChar G ℂ)} {ρ K : ℝ}
    {X Y A2 : Finset G} {Dpar : ℕ} {d0 : ℝ} {K63n : ℕ}
    (hρpos : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA2 : A2.Nonempty)
    (hEta : (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar
      ≤ (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ))
    (hK1 : (1 : ℝ) ≤ K) (hKle : K ≤ (2 : ℝ) ^ Dpar)
    (hdbl : ((sumset265 X (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (X.card : ℝ))
    (hd0 : 0 ≤ d0) (hDparle : (Dpar : ℝ) ≤ d0)
    (hK63ge : 512 * Css271 + 16 ≤ (K63n : ℝ)) :
    M1aPackage271 (Γ₀ := Γ₀) (ρ := ρ) (X := X) (Y := Y) (A2 := A2)
        (Dpar := Dpar) (d0 := d0) (K63n := K63n)
      ∧ ((510 ≤ Dpar ∧ (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ 1 / 512)
        ∨ (Dpar < 510 ∧ ¬ ((1 : ℝ) / ((Dpar : ℝ) + 2) ≤ 1 / 512))) := by
  have hpkg := h85_package271 hρpos hρ2 hreg hdpos hX hY hA2 hEta hηfit
    hK1 hKle hdbl hd0 hDparle hK63ge
  refine ⟨hpkg, ?_⟩
  by_cases h510 : 510 ≤ Dpar
  · exact Or.inl ⟨h510, (one_div_512_iff271).mpr h510⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [one_div_512_iff271]
    exact h510

/-! ## §8. Upstream shapes consumed (evidence) -/

#check @Erdos787Analytic.Sub320M1a.stage3_translate_of_h85_16
#check @Erdos787Analytic.Sub320M1a.inner_dens_conv_eq_smul_triple269
#check @Erdos787Analytic.Sub320M1a.card_negSublevel269
#check @Erdos787Analytic.Sub292Km85Dyadic.exists_km85_budget_fixed263
#check @Erdos787Analytic.Sub298CrootSisask.exists_km85_of_ss51_output264
#check @Erdos787Analytic.Sub317Sampling.ss51_unconditional268
#check @Erdos787Analytic.Sub316B3.stage3_core268
#check @Erdos787Analytic.Sub316B3.exists_params268
#check @Erdos787Analytic.Sub316B3.rho'_ge_of_floor268

#print axioms Erdos787Analytic.Sub330M1aResid.stage3_constants271
#print axioms Erdos787Analytic.Sub330M1aResid.eps85_threshold271
#print axioms Erdos787Analytic.Sub330M1aResid.eps85_64_insufficient271
#print axioms Erdos787Analytic.Sub330M1aResid.one_div_512_iff271
#print axioms Erdos787Analytic.Sub330M1aResid.exists_params271
#print axioms Erdos787Analytic.Sub330M1aResid.dexp_bound271
#print axioms Erdos787Analytic.Sub330M1aResid.rank_allowance271
#print axioms Erdos787Analytic.Sub330M1aResid.rho'_floor_uniform271
#print axioms Erdos787Analytic.Sub330M1aResid.ss51_negF271
#print axioms Erdos787Analytic.Sub330M1aResid.h85_package271
#print axioms Erdos787Analytic.Sub330M1aResid.m1a_closed271
#print axioms Erdos787Analytic.Sub330M1aResid.dichotomy_closed271

end Erdos787Analytic.Sub330M1aResid
