import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub292Km85Dyadic

/-!
# Sub269: discharging `KmInputs265.hB1ss51` from `ss51_unconditional268`

Scratch only: `C:\Temp\opencode\sub269_ss51forall.lean`
(+ report `C:\Temp\opencode\sub269_ss51forall.md`). No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`.
Verify with `lake env lean C:\Temp\opencode\sub269_ss51forall.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub318Ss51Forall`.

## Verbatim field (`Sub302KmAssembly.KmInputs265.hB1ss51`, lines 189-199)

```
hB1ss51 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hRelG : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ RelTransfer264 (G := G) c₀ c₁)
    {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
    {ε : ℝ} {Dpar : ℕ},
    0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
    A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
    (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
    (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
    (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
    ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
      Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L) k ε Dexp
```

## `ss51_unconditional268` (`Sub317Sampling`, lines 2093-2105, verbatim shape)

For `0 ≤ ρ`, `0 < ε ≤ 1`, `M,L` nonempty, `η = |M|/|L|`,
`p = 3 * Real.log (2 / η)`, `|M| ≤ |L|`, `1 ≤ K` and doubling
`|A + B| ≤ K * |A|` (`B = bohrSet Γ₀ ρ`, `sumset265`):
`Ss51Output264 ... kk ε (C0268 * p * kk^2 * log (2K) / (ε/2)^2 + 1)`
with `C0268 = 4096001` (Sub317 line 1896).

## What is proved here, and the two hypotheses the field is missing

`hB1ss51_of_ss51_unconditional` below proves the field-form conclusion
at the explicit `Css269 = 49152013 = 12 * C0268 + 1`, with two extra
hypotheses that `ss51_unconditional268` needs and the verbatim field
does **not** supply:

* (Dbl) `∃ K, 0 < K ∧ 1 ≤ K ∧ K ≤ 2^Dpar ∧ |A + B| ≤ K|A|` — the field's
  `∃ K` hypothesis has the bound `K ≤ 2^Dpar` but no doubling inequality
  for that `K` (Sub316 `exists_params268` supplies `K = 1` trivially).
  Without (Dbl) the density exponent `log (2K)` in Sub317 is uncontrolled:
  the true doubling ratio of an arbitrary `A` against `B` can be as large
  as `|G|`, while the field budget `Css * (Dpar+2)^6` does not see `|G|`.
* (Eta) `|M| ≤ |L|` (i.e. `η ≤ 1`) — the field only assumes
  `η ≥ 2^{-Dpar}`.  Sub317 needs `η ≤ 1` (then `p = 3 log (2/η) ≥ 3 log 2`,
  in fact `p ≥ 2` inside `ssSampling267`).

The other apparent mismatch, `ε ≤ 1` (Sub317) vs the field's
`ε ≥ 1/(Dpar+2)` with no upper bound, **is** discharged here: apply
Sub317 at the capped `ε' = min ε 1` (`1/(Dpar+2) ≤ ε'`, since
`Dpar+2 ≥ 2`) and use monotonicity of `Ss51Output264` in `ε`
(`ss51Output264_mono_eps269`).  The budget uses `1/ε' ≤ Dpar+2` in both
cases.  `hRelG` is not consumed (Sub317 needs no relative transfer).

Budget at field scale (`D = Dpar+2 ≥ 2`, `k ≤ D`, `1/D ≤ ε'`,
`η ≥ 2^{-Dpar}`, `1 ≤ K ≤ 2^Dpar`): `log (2/η) ≤ D`, `log (2K) ≤ D`
(crude, via `log 2 ≤ 1`), so `p ≤ 3D` and
`Dexp267 ≤ C0268 * (3D) * D^2 * D * (4D^2) + 1 = 12*C0268*D^6 + 1
≤ Css269 * D^6` (`dexp_bound269`).

## Budget at assembly scale (Sub292 `hD263` via Sub298)

`Ss51Output264` feeds Sub298 `exists_km85_of_ss51_output264`, whose
`hD263bd` is `2 * Dexp + 4 * log 2 ≤ D263` (lines 309-311); inside
Sub298 §4 this becomes Sub292's `hD263`
(`2 log (2|B|/|T|) + 2 log 2 ≤ D263`, `exists_km85_budget_fixed263`
lines 483-484), while `hcs263` (lines 477-482) is the smoothed bound
derived from `Ss51Output264` in Sub298, not `Ss51Output264` itself.
With `D263 := 2 * Css269 * (Dpar+2)^6 + 4 log 2` the allowance holds by
`allowance_choice269`; with `K63 ≥ 512 * Css269 + 16` and `Dpar ≤ d0`
the rank allowance `4 * D263 + 1 ≤ K63 * (d0+2)^8` holds with **no**
`d0` threshold (`rank_allowance269`, the shape of Sub312
`rankBudget267`).

At the Sub316 `exists_params268` scale `ε = 1/2` (so Sub317's
`epsp = ε/2 = 1/4`, factor `16`), `k ≤ d0+2`, `Dpar ≤ d0`:
`Dexp267 ≤ 48 * C0268 * (d0+2)^4 + 1` (`dexp267_at_half_le269`), and
even against the unit-coefficient allowance `(d0+2)^8` this fits once
`d0 ≥ 142` (`budget_threshold269`: `(d0+2)^4 ≥ 144^4 = 429981696`
absorbs `96 * C0268 = 393216096`).  So `C0268 = 4096001` does not blow
the budget at either scale; the record scale absorbs it into the
choice `Css269` (hence into `K63 ≥ 512 * Css269 + 16`), and the unit
scale absorbs it into `(d0+2)^4` past `d0 = 142`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub317Sampling

namespace Erdos787Analytic.Sub318Ss51Forall

/-- Explicit field constant: `Css269 = 12 * C0268 + 1 = 49152013`. -/
def Css269 : ℝ := 49152013

theorem Css269_eq269 : Css269 = 12 * C0268 + 1 := by
  norm_num [Css269, C0268]

theorem log_two_le_one269 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- Product of four nonnegative factors, monotone in each factor. -/
theorem prod4_le269 {a b c d a' b' c' d' : ℝ}
    (_ha0 : 0 ≤ a) (ha : a ≤ a') (hb0 : 0 ≤ b) (hb : b ≤ b')
    (hc0 : 0 ≤ c) (hc : c ≤ c') (hd0 : 0 ≤ d) (hd : d ≤ d')
    (ha'0 : 0 ≤ a') (hb'0 : 0 ≤ b') (hc'0 : 0 ≤ c') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have h1 : a * b ≤ a' * b' := mul_le_mul ha hb hb0 ha'0
  have h2 : a * b * c ≤ a' * b' * c' :=
    mul_le_mul h1 hc hc0 (mul_nonneg ha'0 hb'0)
  exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg ha'0 hb'0) hc'0)

/-- **Field-scale budget** (`dexp_bound269`): with `D ≥ 2`, `0 ≤ p ≤ 3D`,
`0 ≤ t ≤ D^2`, `0 ≤ u ≤ D`, `0 < e`, `1/D ≤ e`:
`C0268 * p * t * u / (e/2)^2 + 1 ≤ Css269 * D^6`. -/
theorem dexp_bound269 {D p t u e : ℝ}
    (hD : 2 ≤ D) (hp0 : 0 ≤ p) (hp : p ≤ 3 * D)
    (ht0 : 0 ≤ t) (ht : t ≤ D ^ 2) (hu0 : 0 ≤ u) (hu : u ≤ D)
    (he0 : 0 < e) (he : 1 / D ≤ e) :
    C0268 * p * t * u / (e / 2) ^ 2 + 1 ≤ Css269 * D ^ 6 := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have hnum : C0268 * p * t * u ≤ C0268 * (3 * D) * (D ^ 2) * D :=
    prod4_le269 hC0nn le_rfl hp0 hp ht0 ht hu0 hu hC0nn
      (by linarith [hDpos.le]) (by positivity)
  have hsq : (1 / (2 * D)) ^ 2 ≤ (e / 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (2 * D)) _ 2
    have heq : (1 : ℝ) / (2 * D) = (1 / D) / 2 := by
      field_simp
    rw [heq]
    linarith [he]
  have hinv : ((e / 2) ^ 2)⁻¹ ≤ 4 * D ^ 2 := by
    have h := one_div_le_one_div_of_le
      (show (0 : ℝ) < (1 / (2 * D)) ^ 2 by positivity) hsq
    have heq : (1 : ℝ) / ((1 / (2 * D)) ^ 2) = 4 * D ^ 2 := by
      field_simp
      ring
    rw [heq] at h
    rwa [one_div] at h
  have hdiv : C0268 * p * t * u / (e / 2) ^ 2
      ≤ (C0268 * (3 * D) * (D ^ 2) * D) * (4 * D ^ 2) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hnum hinv (inv_nonneg.mpr (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg hC0nn (by linarith [hDpos.le]))
        (by positivity)) hDpos.le)
  have hbound_eq : (C0268 * (3 * D) * (D ^ 2) * D) * (4 * D ^ 2)
      = 12 * C0268 * D ^ 6 := by ring
  have hD6 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ hD1
  have hCssEq : Css269 * D ^ 6 = 12 * C0268 * D ^ 6 + D ^ 6 := by
    rw [Css269_eq269]
    ring
  linarith [hdiv, hD6]

/-- Log bounds for `log (2/η)` at `2^{-Dpar} ≤ η ≤ 1`:
`0 ≤ log (2/η) ≤ Dpar + 2` (crude, via `log 2 ≤ 1`). -/
theorem log_two_div_bounds269 {η : ℝ} {Dpar : ℕ}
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
    mul_le_mul_of_nonneg_left log_two_le_one269 (by positivity)
  refine ⟨le_trans hlog2nn hlow, ?_⟩
  linarith [hup, hmul]

/-- Log bounds for `log (2K)` at `1 ≤ K ≤ 2^Dpar`:
`0 ≤ log (2K) ≤ Dpar + 2` (crude, via `log 2 ≤ 1`). -/
theorem log_two_mul_bounds269 {K : ℝ} {Dpar : ℕ}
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
    mul_le_mul_of_nonneg_left log_two_le_one269 (by positivity)
  refine ⟨le_trans hlog2nn hlow, ?_⟩
  linarith [hup, hmul]

/-- **`Ss51Output264` is monotone in `ε`** (same `T`, same `Dexp`):
the cap `ε' = min ε 1` used below loses nothing. -/
theorem ss51Output264_mono_eps269 {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} {k : ℕ} {Dexp ε ε' : ℝ} (hεε' : ε' ≤ ε)
    (h : Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L)
      k ε' Dexp) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L)
      k ε Dexp := by
  obtain ⟨T, hTsub, hTne, hdens, huv⟩ := h
  refine ⟨T, hTsub, hTne, hdens, fun a b ha hb x =>
    le_trans (huv a b ha hb x) ?_⟩
  exact mul_le_mul_of_nonneg_right hεε' (by positivity)

/-- **The `hB1ss51` field form from `ss51_unconditional268`**, at
`Css = Css269 = 49152013`, modulo exactly the two hypotheses Sub317
needs that the verbatim field omits: doubling (Dbl) for the bounded
`K`, and `|M| ≤ |L|` (Eta).  The field's `ε ≤ 1` mismatch is removed
by the cap `ε' = min ε 1`; `hRelG`, regularity and `ρ0 ≤ 2` are not
consumed by Sub317. -/
theorem hB1ss51_of_ss51_unconditional :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (_hRelG : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ RelTransfer264 (G := G) c₀ c₁)
      {Γ₀ : Finset (AddChar G ℂ)} {ρ0 : ℝ} {A M L : Finset G} {k : ℕ}
      {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ₀ ρ0 → 0 < (Γ₀.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
        ((sumset265 A (bohrSet Γ₀ ρ0)).card : ℝ) ≤ K * (A.card : ℝ)) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      (M.card : ℝ) ≤ (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css269 * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp := by
  intro G _ _ _ _hRelG Γ₀ ρ0 A M L k ε Dpar _hρ0pos _hρ2 _hreg _hdpos
    _hAne hMne hLne _hε0 hkle hεge hKex hηge hMleL
  obtain ⟨K, _hKpos, hK1, hKle, hdbl⟩ := hKex
  set D : ℝ := (Dpar : ℝ) + 2 with hDdef
  have hDge2 : (2 : ℝ) ≤ D := by
    rw [hDdef]
    have hnn : (0 : ℝ) ≤ (Dpar : ℝ) := Nat.cast_nonneg Dpar
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hM0 : (0 : ℝ) < (M.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hMne
  have hL0 : (0 : ℝ) < (L.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hηpos : (0 : ℝ) < (M.card : ℝ) / (L.card : ℝ) := div_pos hM0 hL0
  have hη1 : (M.card : ℝ) / (L.card : ℝ) ≤ 1 := by
    rw [div_le_one hL0]
    exact hMleL
  obtain ⟨hlogη0, hlogηle⟩ := log_two_div_bounds269 hηpos hη1 hηge
  obtain ⟨hlogK0, hlogKle⟩ := log_two_mul_bounds269 hK1 hKle
  set ε' : ℝ := min ε 1 with hε'def
  have hεpos : (0 : ℝ) < ε :=
    lt_of_lt_of_le (div_pos (by norm_num) hDpos) hεge
  have hε'pos : (0 : ℝ) < ε' := lt_min hεpos (by norm_num)
  have hε'le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'leε : ε' ≤ ε := min_le_left ε 1
  have hε'ge : (1 : ℝ) / D ≤ ε' := by
    by_cases hεle : ε ≤ 1
    · have hε'eq : ε' = ε := min_eq_left hεle
      rw [hε'eq]
      exact hεge
    · have hε'eq : ε' = 1 := min_eq_right (le_of_not_ge hεle)
      rw [hε'eq, div_le_one hDpos]
      linarith
  have hkD : (k : ℝ) ≤ D := hkle
  have hdexp := dexp_bound269 (D := D)
    (p := 3 * Real.log (2 / ((M.card : ℝ) / (L.card : ℝ))))
    (t := (k : ℝ) ^ 2) (u := Real.log (2 * K)) (e := ε')
    hDge2 (by linarith [hlogη0]) (by linarith [hlogηle])
    (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg k) hkD 2)
    hlogK0 hlogKle hε'pos hε'ge
  have hSS' := ss51_unconditional268 (Γ₀ := Γ₀) (ρ := ρ0) (A := A)
    (M := M) (L := L) (ε := ε') (K := K)
    (η := (M.card : ℝ) / (L.card : ℝ))
    (p := 3 * Real.log (2 / ((M.card : ℝ) / (L.card : ℝ))))
    _hρ0pos.le hε'pos hε'le1 hMne hLne rfl rfl hMleL hK1 hdbl (kk := k)
  have hSS := ss51Output264_mono_eps269 hε'leε hSS'
  exact ⟨_, hdexp, hSS⟩

/-- **Assembly-scale `Dexp267` bound at `ε = 1/2`** (Sub316
`exists_params268` scale; Sub317's internal `epsp = ε/2 = 1/4`):
`Dexp267 ≤ 48 * C0268 * (d0+2)^4 + 1` when `Dpar ≤ d0`, `k ≤ d0+2`,
`2^{-Dpar} ≤ η ≤ 1`, `1 ≤ K ≤ 2^Dpar`. -/
theorem dexp267_at_half_le269 {d0 : ℝ} {Dpar : ℕ} {η K : ℝ} {k : ℕ}
    (hd0 : 0 ≤ d0) (hDpar : (Dpar : ℝ) ≤ d0)
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) (hk : (k : ℝ) ≤ d0 + 2) :
    C0268 * (3 * Real.log (2 / η)) * (k : ℝ) ^ 2 * Real.log (2 * K) /
        (((1 / 2 : ℝ)) / 2) ^ 2 + 1
      ≤ 48 * C0268 * (d0 + 2) ^ 4 + 1 := by
  set X : ℝ := d0 + 2 with hXdef
  have hXpos : (0 : ℝ) < X := by rw [hXdef]; linarith
  obtain ⟨hlogη0, hlogηle⟩ := log_two_div_bounds269 hηpos hη1 hηge
  obtain ⟨hlogK0, hlogKle⟩ := log_two_mul_bounds269 hK1 hK
  have hp0 : (0 : ℝ) ≤ 3 * Real.log (2 / η) := by linarith
  have hp : 3 * Real.log (2 / η) ≤ 3 * X := by
    have hle : (Dpar : ℝ) + 2 ≤ X := by rw [hXdef]; linarith
    linarith [hlogηle, hle]
  have ht : (k : ℝ) ^ 2 ≤ X ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
  have hu : Real.log (2 * K) ≤ X := by
    have hle : (Dpar : ℝ) + 2 ≤ X := by rw [hXdef]; linarith
    linarith [hlogKle, hle]
  have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
  have hnum : C0268 * (3 * Real.log (2 / η)) * (k : ℝ) ^ 2 * Real.log (2 * K)
      ≤ C0268 * (3 * X) * (X ^ 2) * X :=
    prod4_le269 hC0nn le_rfl hp0 hp (by positivity) ht hlogK0 hu hC0nn
      (by linarith [hXpos.le]) (by positivity)
  have heq : C0268 * (3 * Real.log (2 / η)) * (k : ℝ) ^ 2 * Real.log (2 * K) /
        (((1 / 2 : ℝ)) / 2) ^ 2
      = (C0268 * (3 * Real.log (2 / η)) * (k : ℝ) ^ 2 * Real.log (2 * K)) * 16 := by
    ring
  rw [heq]
  have hle := mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 16 by norm_num)
  have hbound_eq : (C0268 * (3 * X) * (X ^ 2) * X) * 16
      = 48 * C0268 * X ^ 4 := by ring
  linarith [hle, hbound_eq.le]

/-- **Explicit-threshold budget** (`budget_threshold269`): at
`ε = 1/2` scale, even against the unit-coefficient allowance
`(d0+2)^8`, the Sub292/Sub298 allowance `2*Dexp + 4 log 2 ≤ D263`
fits for `d0 ≥ 142`: with `X = d0+2 ≥ 144`,
`X^4 ≥ 144^4 = 429981696 > 96 * C0268 = 393216096`. -/
theorem budget_threshold269 {d0 : ℝ} (hd0 : 142 ≤ d0) :
    2 * (48 * C0268 * (d0 + 2) ^ 4 + 1) + 4 * Real.log 2 ≤ (d0 + 2) ^ 8 := by
  have hC0eq : C0268 = (4096001 : ℝ) := rfl
  rw [hC0eq]
  set X : ℝ := d0 + 2 with hXdef
  have hX : (144 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one269
  have hY : (393216097 : ℝ) ≤ X ^ 4 := by
    calc (393216097 : ℝ) ≤ 144 ^ 4 := by norm_num
      _ ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
  have hYnn : (0 : ℝ) ≤ X ^ 4 := pow_nonneg (by linarith) 4
  have hYY : 393216097 * (X ^ 4) ≤ (X ^ 4) * (X ^ 4) :=
    mul_le_mul_of_nonneg_right hY hYnn
  have h8 : X ^ 8 = (X ^ 4) * (X ^ 4) := by ring
  rw [h8]
  linarith [hYY, hY, hlog2]

/-- Corollary: the full allowance `2*Dexp267 + 4 log 2 ≤ (d0+2)^8`
at `ε = 1/2` scale for `d0 ≥ 142`, `Dpar ≤ d0`. -/
theorem dexp_allowance_at_half269 {d0 : ℝ} {Dpar : ℕ} {η K : ℝ} {k : ℕ}
    (hd0 : 142 ≤ d0) (hDpar : (Dpar : ℝ) ≤ d0)
    (hηpos : 0 < η) (hη1 : η ≤ 1) (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (hK1 : 1 ≤ K) (hK : K ≤ (2 : ℝ) ^ Dpar) (hk : (k : ℝ) ≤ d0 + 2) :
    2 * (C0268 * (3 * Real.log (2 / η)) * (k : ℝ) ^ 2 * Real.log (2 * K) /
        (((1 / 2 : ℝ)) / 2) ^ 2 + 1) + 4 * Real.log 2 ≤ (d0 + 2) ^ 8 := by
  have h1 := dexp267_at_half_le269 (by linarith) hDpar hηpos hη1 hηge
    hK1 hK hk
  have h2 := budget_threshold269 hd0
  linarith [h1, h2]

/-- **Record allowance choice**: `D263 := 2*Css*(Dpar+2)^6 + 4 log 2`
satisfies Sub298's `hD263bd` form `2*Dexp + 4 log 2 ≤ D263` whenever
`Dexp ≤ Css*(Dpar+2)^6`. -/
theorem allowance_choice269 {Dexp Css : ℝ} {Dpar : ℕ}
    (hDexp : Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6) :
    2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 := by
  linarith [hDexp]

/-- **Record rank allowance** (`rank_allowance269`, Sub312
`rankBudget267` shape, reproved): with `D263` as in
`allowance_choice269`, `K63 ≥ 512*Css + 16`, `Dpar ≤ d0`, one has
`4*D263 + 1 ≤ K63 * (d0+2)^8` — no `d0` threshold needed, the constant
is absorbed by `K63`. -/
theorem rank_allowance269 {Css : ℝ} {K63n : ℕ} {d0 : ℝ} {Dpar : ℕ}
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
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one269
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
  have ha5 : 8 * (Css * ((Dpar : ℝ) + 2) ^ 6) ≤ 512 * (Css * (d0 + 2) ^ 8) := by
    have h8 := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ 8 by norm_num)
    linarith [h8, hCssXnn]
  linarith [ha5, ha4, ha3]

end Erdos787Analytic.Sub318Ss51Forall

#print axioms Erdos787Analytic.Sub318Ss51Forall.hB1ss51_of_ss51_unconditional
#print axioms Erdos787Analytic.Sub318Ss51Forall.dexp267_at_half_le269
#print axioms Erdos787Analytic.Sub318Ss51Forall.budget_threshold269
#print axioms Erdos787Analytic.Sub318Ss51Forall.rank_allowance269
