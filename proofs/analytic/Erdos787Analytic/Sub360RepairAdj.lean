import Erdos787Analytic.Sub349Ex73Adj
import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub315SmoothAlign

/-!
# Sub277: niceness (3) at the adjusted cube `m'` by μ₂ averaging at general `mm`

Scratch only: `C:\Temp\opencode\sub277_repairadj.lean` (+ report
`C:\Temp\opencode\sub277_repairadj.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub277_repairadj.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

Verbatim target field (Sub349Ex73Adj.hRepairAdjusted275, lines 393-412;
also Sub353Capstone5.KmInputs275.hRepairAdjusted275, lines 420-438):
prescribed cube `m' ≤ shrunkM265 δ N`, existential `(v, M, δ')`, last
conjunct niceness (3) at `cubeBox263 m'`:
`density261 A₀ (box261 N) / 2 ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
if v + b - b' ∈ A₀ then 1 else 0) / ((cubeBox263 m').card : ℝ) ^ 2`.

Contents:
* `niceness3_of_expectation277`: the `⁻¹·⁻¹·∑` (μ₂-expectation) form of
  niceness (3) converts to the `/ card ^ 2` form, for any centre `v`
  and any cube radius `mm` (including coordinates `mm i = 0`).
* `exists_v_niceness3_general277` (core): for `A₀ ⊆ box261 N`, any
  auxiliary sides `p`, any cube radius `mm` satisfying the two
  alignment bounds `2·mm i ≤ v810 δ p i` and `v810 δ p i + 2·mm i ≤
  p i + 1`, and the smoothing ratio bound
  `density/2 ≤ |A₀| / |transBox810 N p|`, there is a centre
  `v = a + v810 δ p` with `a ∈ transBox810 N p` satisfying niceness (3)
  at `cubeBox263 mm`. Proof: Sub347 `sum_mu2_general_268` (identical
  statement in Sub315) says the `a`-average of the μ₂ expectation at
  `mm` is exactly `|A₀| / |transBox|`; `exists_ge_avg810` picks `a`.
  `v ∈ A₀` is neither assumed nor concluded (and would not suffice:
  it gives only the `b = b'` term).
* `alignment_aux277`: for the concrete auxiliary sides
  `p i = ⌊δ * N i⌋₊` and `mm ≤ shrunkM265 δ N`, the two alignment
  bounds hold whenever `0 ≤ δ ≤ 1/2` (case split `mm i = 0` vs
  `mm i ≥ 1`, the latter forcing `δ * N i ≥ 12`).
* `ratio_aux277`: for the same `p`, under `3 ≤ δ * N i` for all `i`
  and `(r : ℝ) * δ ≤ 3 / 8`,
  `1/2 ≤ |box261 N| / |transBox810 N p|` (the `∑ (p+1)/(N+p+1) ≤ 1/2`
  estimate of Sub347 `smoothing810_272` / Sub315 `smoothing810_268`,
  with `(p i + 1) / N i ≤ δ + 1/N i ≤ 4δ/3`).
* `hRepairAdjusted275_discharge277`: niceness (3) at the adjusted cube
  `m'`, specialised to `mm := m'`, `p := auxP277 δ N`, under
  `IsNice810 δ N A₀` (only `A₀ ⊆ box261 N` and `0 < N i` are used),
  `m' ≤ shrunkM265 δ N`, `0 ≤ δ ≤ 1/2`, `∀ i, 3 ≤ δ * N i`, and
  `(r : ℝ) * δ ≤ 3 / 8`. At the step275 site `δ = (1/512)/(2r₀)` with
  rank `r ≤ r₀`, so `(r : ℝ) * δ ≤ 1/1024 ≤ 3/8`.
* `niceness3_at_paperV277`: the paper-centre form consumed by
  Sub349 `havg_at_adjusted275` would require the μ₂ expectation at
  `a = 0` (centre `paperV265 δ N`), which averaging does not provide;
  stated exactly, as a conversion corollary.
-/

open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub301Ex73

namespace Erdos787Analytic.Sub360RepairAdj

/-! ## §0. Conversion: μ₂-expectation form ↔ `∑ / card^2` form -/

/-- The cube is nonempty (contains `0`), for every radius `mm`,
including coordinates with `mm i = 0` (singleton coordinates). -/
theorem cubeBox277_nonempty {r : ℕ} (mm : Fin r → ℕ) :
    (cubeBox263 mm).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_cubeBox263]
  intro i
  simp only [Pi.zero_apply]
  omega

/-- Niceness (3) in `/ card ^ 2` form from the μ₂-expectation form
`μ ≤ card⁻¹ · card⁻¹ · ∑`, for any centre `v` and any cube radius `mm`. -/
theorem niceness3_of_expectation277 {r : ℕ} {mm : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {μ : ℝ} {v : Fin r → ℤ}
    (h : μ ≤ ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
      * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
          (if v + b - b' ∈ A₀ then (1 : ℝ) else 0)) :
    μ ≤ (∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
        (if v + b - b' ∈ A₀ then (1 : ℝ) else 0))
      / ((cubeBox263 mm).card : ℝ) ^ 2 := by
  have hcne : ((cubeBox263 mm).card : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Finset.card_pos.mpr (cubeBox277_nonempty mm))
  have heq : (∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
        (if v + b - b' ∈ A₀ then (1 : ℝ) else 0))
        / ((cubeBox263 mm).card : ℝ) ^ 2
      = ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
            (if v + b - b' ∈ A₀ then (1 : ℝ) else 0) := by
    rw [sq, div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  exact h

/-! ## §1. Core μ₂ averaging at a general cube radius `mm` -/

/-- **Core averaging theorem.** Niceness (3) at `cubeBox263 mm` for
some centre `v = a + v810 δ p`, `a ∈ transBox810 N p`
(Sub347Red810's definitions), from:
* `hA₀ : A₀ ⊆ box261 N` (Sub347 `sum_mu2_general_268` hypothesis);
* alignment bounds at `mm` w.r.t. the auxiliary sides `p`:
  `2·mm i ≤ v810 δ p i` and `v810 δ p i + 2·mm i ≤ p i + 1`
  (exactly the hypotheses of `sum_mu2_general_268`; no `mm i ≥ 1`
  needed — `mm i = 0` coordinates are singleton coordinates and the
  identity is unchanged);
* smoothing ratio bound `density/2 ≤ |A₀| / |transBox810 N p|`
  (the exact average supplied by `sum_mu2_general_268` is
  `|A₀| / |transBox810 N p|`; `ratio_aux277` §3 bounds this below by
  `density/2` at the concrete `p`).
No hypothesis `v ∈ A₀` is used or true in general for the averaging
centre; `v ∈ A₀` alone would give only one term of the sum. -/
theorem exists_v_niceness3_general277 {r : ℕ} {N p mm : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hA₀ : A₀ ⊆ box261 N)
    (hmv1 : ∀ i, 2 * ((mm i : ℕ) : ℤ)
      ≤ Erdos787Analytic.Sub347Red810.v810 δ p i)
    (hmv2 : ∀ i, Erdos787Analytic.Sub347Red810.v810 δ p i
      + 2 * ((mm i : ℕ) : ℤ) ≤ (p i : ℤ) + 1)
    (hratio : density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ)) :
    ∃ (v : Fin r → ℤ),
      ∃ a ∈ Erdos787Analytic.Sub347Red810.transBox810 N p,
        v = a + Erdos787Analytic.Sub347Red810.v810 δ p ∧
        density261 A₀ (box261 N) / 2
          ≤ (∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
              if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
            / ((cubeBox263 mm).card : ℝ) ^ 2 := by
  classical
  have hTne : (Erdos787Analytic.Sub347Red810.transBox810 N p).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Erdos787Analytic.Sub347Red810.mem_trans810_268]
    intro i
    simp only [Pi.zero_apply]
    omega
  have hsum := Erdos787Analytic.Sub347Red810.sum_mu2_general_268
    (δ := δ) (Ns := N) (p := p) (mm := mm) (A' := A₀) hA₀ hmv1 hmv2
  obtain ⟨a, haT, havg⟩ :=
    Erdos787Analytic.Sub347Red810.exists_ge_avg810
      (Erdos787Analytic.Sub347Red810.transBox810 N p) hTne
      (fun a => ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
            (if a + Erdos787Analytic.Sub347Red810.v810 δ p + b - b' ∈ A₀
              then (1 : ℝ) else 0))
  have hle : (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ)
      ≤ ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
            (if a + Erdos787Analytic.Sub347Red810.v810 δ p + b - b' ∈ A₀
              then (1 : ℝ) else 0) := by
    rw [← hsum]
    exact havg
  have hμ : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
            (if a + Erdos787Analytic.Sub347Red810.v810 δ p + b - b' ∈ A₀
              then (1 : ℝ) else 0) :=
    le_trans hratio hle
  exact ⟨a + Erdos787Analytic.Sub347Red810.v810 δ p, a, haT, rfl,
    niceness3_of_expectation277 hμ⟩

/-- General-`p` form at the prescribed adjusted cube `m'`: the
configuration of `hRepairAdjusted275` (`IsNice810 δ N A₀`,
`m' ≤ shrunkM265 δ N`), with the alignment bounds at `m'` (for the
auxiliary sides `p`) and the smoothing ratio bound at `p` as the
exact remaining hypotheses. §2–§3 discharge both for
`p := auxP277 δ N` under `0 ≤ δ ≤ 1/2`, `3 ≤ δ * N i`, `r * δ ≤ 3/8`. -/
theorem niceness3_at_adjusted_of_ratio277 {r : ℕ} {N p m' : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hNice : IsNice810 δ N A₀)
    (_hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hmv1 : ∀ i, 2 * ((m' i : ℕ) : ℤ)
      ≤ Erdos787Analytic.Sub347Red810.v810 δ p i)
    (hmv2 : ∀ i, Erdos787Analytic.Sub347Red810.v810 δ p i
      + 2 * ((m' i : ℕ) : ℤ) ≤ (p i : ℤ) + 1)
    (hratio : density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ)) :
    ∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  unfold IsNice810 at hNice
  obtain ⟨_, _, hA₀sub, _, _, _⟩ := hNice
  obtain ⟨v, _, _, _, hnic⟩ :=
    exists_v_niceness3_general277 hA₀sub hmv1 hmv2 hratio
  exact ⟨v, hnic⟩

/-! ## §2. Concrete auxiliary sides `p i = ⌊δ * N i⌋₊`: alignment at `m'` -/

/-- Auxiliary subcube sides for the μ₂ averaging at the adjusted
cube: `p i = ⌊δ * N i⌋₊`, so `p i ≤ δ * N i` and `p i + 1 ≤ δ * N i + 1`
(the bounded-`p` form `(p i + 1) / N i ≤ δ + 1 / N i ≤ 4δ/3` under
`3 ≤ δ * N i`, as in Sub347 `smoothing810_272`). -/
noncomputable def auxP277 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊δ * (N i : ℝ)⌋₊

/-- **Alignment at any `mm ≤ shrunkM265 δ N` for `p := auxP277 δ N`**,
under `0 ≤ δ ≤ 1/2`: `2·mm i ≤ v810 δ p i` and
`v810 δ p i + 2·mm i ≤ p i + 1` — the two hypotheses of
`sum_mu2_general_268` at `mm`. Per coordinate (write `D = δ * N i`,
`p = ⌊D⌋₊`, `m = mm i ≤ ⌊D/12⌋₊`): if `m = 0` the lower bound is
`0 ≤ v810` (the argument of the floor is `≥ 0`); if `m ≥ 1` then
`D ≥ 12`, and `v810 > p/2 - 1 > D/2 - 3/2 ≥ D/6 ≥ 2m`. The upper bound
is `v810 + 2m ≤ (1/2 + δ/2)·D + D/6 ≤ 11D/12 ≤ D < p + 1`. No scale
hypothesis `δ * N i ≥ 96` is needed; coordinates with `mm i = 0`
(including all coordinates when `δ * N i < 12`) are handled by the
first case. -/
theorem alignment_aux277 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ} {mm : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hmm : ∀ i, mm i ≤ shrunkM265 δ N i) :
    (∀ i, 2 * ((mm i : ℕ) : ℤ)
      ≤ Erdos787Analytic.Sub347Red810.v810 δ (auxP277 δ N) i) ∧
    (∀ i, Erdos787Analytic.Sub347Red810.v810 δ (auxP277 δ N) i
      + 2 * ((mm i : ℕ) : ℤ) ≤ ((auxP277 δ N i : ℕ) : ℤ) + 1) := by
  have key : ∀ i, (2 * ((mm i : ℕ) : ℤ)
        ≤ Erdos787Analytic.Sub347Red810.v810 δ (auxP277 δ N) i) ∧
      (Erdos787Analytic.Sub347Red810.v810 δ (auxP277 δ N) i
        + 2 * ((mm i : ℕ) : ℤ) ≤ ((auxP277 δ N i : ℕ) : ℤ) + 1) := by
    intro i
    have haux_eq : auxP277 δ N i = ⌊δ * (N i : ℝ)⌋₊ := rfl
    have hv_eq : Erdos787Analytic.Sub347Red810.v810 δ (auxP277 δ N) i
        = ⌊(1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ := rfl
    have hshr_eq : shrunkM265 δ N i = ⌊δ * (N i : ℝ) / 12⌋₊ := rfl
    have hmle_nat : mm i ≤ ⌊δ * (N i : ℝ) / 12⌋₊ := by
      rw [← hshr_eq]
      exact hmm i
    have hDnn : (0 : ℝ) ≤ δ * (N i : ℝ) :=
      mul_nonneg hδ0 (by positivity)
    have hp_le : ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) ≤ δ * (N i : ℝ) :=
      Nat.floor_le hDnn
    have hp_gt : δ * (N i : ℝ) < ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hm_le_real : ((mm i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 :=
      le_trans (by exact_mod_cast hmle_nat)
        (Nat.floor_le (div_nonneg hDnn (by norm_num)))
    have hv_arg_nn : (0 : ℝ)
        ≤ (1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (by positivity)
    have hv_nonneg : (0 : ℤ)
        ≤ ⌊(1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ :=
      Int.floor_nonneg.mpr hv_arg_nn
    have hv_lo : (1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) - 1
        < ((⌊(1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
      have h := Int.lt_floor_add_one
        ((1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ))
      linarith [h]
    have hv_hi : ((⌊(1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℤ) : ℝ)
        ≤ (1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) :=
      Int.floor_le _
    refine ⟨?_, ?_⟩
    · rw [hv_eq]
      by_cases hm0 : mm i = 0
      · rw [hm0]
        simpa using hv_nonneg
      · have hmge1 : 1 ≤ mm i := Nat.pos_of_ne_zero hm0
        have hDge12 : (12 : ℝ) ≤ δ * (N i : ℝ) := by
          have h1 : ((1 : ℕ) : ℝ) ≤ ((⌊δ * (N i : ℝ) / 12⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast le_trans hmge1 hmle_nat
          have h2 := Nat.floor_le (show (0 : ℝ) ≤ δ * (N i : ℝ) / 12 from
            div_nonneg hDnn (by norm_num))
          push_cast at h1
          linarith [h1, h2]
        have hhalf : ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) / 2
            ≤ (1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) := by
          have hnnmul : (0 : ℝ)
              ≤ (δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) :=
            mul_nonneg (by linarith) (by positivity)
          linarith [hnnmul]
        have hreal : (((2 * ((mm i : ℕ) : ℤ) : ℤ)) : ℝ)
            ≤ ((⌊(1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
          push_cast
          linarith [hv_lo, hp_gt, hm_le_real, hhalf, hDge12]
        exact_mod_cast hreal
    · rw [hv_eq, haux_eq]
      have hcoeff_le : (1 / 2 + δ / 2) * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)
          ≤ (1 / 2 + δ / 2) * (δ * (N i : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_le (by linarith)
      have hδDle : (δ / 2) * (δ * (N i : ℝ)) ≤ (1 / 4) * (δ * (N i : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hDnn
      have hreal : ((⌊(1 / 2 + δ / 2)
            * ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ)⌋ : ℤ) : ℝ)
          + 2 * ((mm i : ℕ) : ℝ)
          ≤ ((⌊δ * (N i : ℝ)⌋₊ : ℕ) : ℝ) + 1 := by
        linarith [hv_hi, hm_le_real, hcoeff_le, hδDle, hp_gt, hDnn]
      exact_mod_cast hreal
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-! ## §3. Concrete auxiliary sides: the smoothing ratio -/

/-- **Ratio bound at `p := auxP277 δ N`**:
`1/2 ≤ |box261 N| / |transBox810 N p|`, under `0 < N i`,
`0 ≤ δ`, `3 ≤ δ * N i` for all `i`, and `(r : ℝ) * δ ≤ 3/8`.
Proof as in Sub347 `smoothing810_272`: each factor
`c i = (p i + 1)/(N i + p i + 1) ≤ (p i + 1)/N i ≤ δ + 1/N i ≤ 4δ/3`
(using `p i ≤ δ * N i` and `1/(N i) ≤ δ/3` from `3 ≤ δ * N i`), so
`∑ c i ≤ (4/3)·r·δ ≤ 1/2`, and `∏ (1 - c i) ≥ 1 - ∑ c i ≥ 1/2`
(Sub347 `prod_one_sub_ge_268`). -/
theorem ratio_aux277 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    (hNpos : ∀ i, 0 < N i) (_hδ0 : 0 ≤ δ)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    (1 / 2 : ℝ)
      ≤ ((box261 N).card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N (auxP277 δ N)).card
          : ℝ) := by
  have hNposR : ∀ i, (0 : ℝ) < (N i : ℝ) :=
    fun i => by exact_mod_cast hNpos i
  set c : Fin r → ℝ := fun i =>
    ((auxP277 δ N i : ℝ) + 1) / ((N i : ℝ) + (auxP277 δ N i : ℝ) + 1) with hcdef
  have hc01 : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ c i ∧ c i ≤ 1 := by
    intro i _
    have hD : (0 : ℝ) < (N i : ℝ) + (auxP277 δ N i : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (auxP277 δ N i : ℝ) := by positivity
      linarith [hNposR i, h1]
    refine ⟨?_, ?_⟩
    · apply div_nonneg _ hD.le
      positivity
    · rw [hcdef]
      simp only []
      rw [div_le_one hD]
      have h1 : (0 : ℝ) ≤ (auxP277 δ N i : ℝ) := by positivity
      linarith [hNposR i, h1]
  have hprod_eq : ∏ i ∈ (Finset.univ : Finset (Fin r)), (1 - c i)
      = ∏ i, (N i : ℝ) / ((N i : ℝ) + (auxP277 δ N i : ℝ) + 1) := by
    apply Finset.prod_congr rfl
    intro i _
    have hDne : ((N i : ℝ) + (auxP277 δ N i : ℝ) + 1) ≠ 0 := by
      have h1 : (0 : ℝ) ≤ (auxP277 δ N i : ℝ) := by positivity
      have hD : (0 : ℝ) < (N i : ℝ) + (auxP277 δ N i : ℝ) + 1 := by
        linarith [hNposR i, h1]
      exact ne_of_gt hD
    rw [hcdef]
    simp only []
    rw [eq_div_iff hDne, sub_mul, one_mul, div_mul_cancel₀ _ hDne]
    ring
  have hsumc : ∑ i, c i ≤ 1 / 2 := by
    calc (∑ i, c i)
        ≤ ∑ i, ((auxP277 δ N i : ℝ) + 1) / (N i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [hcdef]
          simp only []
          apply div_le_div_of_nonneg_left (by positivity) (hNposR i)
          have h1 : (0 : ℝ) ≤ (auxP277 δ N i : ℝ) := by positivity
          linarith [h1]
      _ ≤ ∑ _i : Fin r, (4 / 3) * δ := by
          apply Finset.sum_le_sum
          intro i _
          have haux_le : (auxP277 δ N i : ℝ) ≤ δ * (N i : ℝ) := by
            simp only [auxP277]
            exact Nat.floor_le (by linarith [hlarge3 i])
          have h1N : (1 : ℝ) / (N i : ℝ) ≤ δ / 3 :=
            (div_le_iff₀ (hNposR i)).mpr (by linarith [hlarge3 i])
          have hpN : (auxP277 δ N i : ℝ) / (N i : ℝ) ≤ δ :=
            (div_le_iff₀ (hNposR i)).mpr haux_le
          calc ((auxP277 δ N i : ℝ) + 1) / (N i : ℝ)
              = (auxP277 δ N i : ℝ) / (N i : ℝ) + 1 / (N i : ℝ) := by
                rw [add_div]
            _ ≤ δ + δ / 3 := add_le_add hpN h1N
            _ = (4 / 3) * δ := by ring
      _ = (r : ℝ) * ((4 / 3) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ 1 / 2 := by
          have heq : (r : ℝ) * ((4 / 3) * δ) = (4 / 3) * ((r : ℝ) * δ) := by ring
          linarith [heq, hrδ]
  have hprod := Erdos787Analytic.Sub347Red810.prod_one_sub_ge_268
    (Finset.univ : Finset (Fin r)) c hc01
  rw [hprod_eq] at hprod
  have hpr : (1 / 2 : ℝ)
      ≤ ∏ i, (N i : ℝ) / ((N i : ℝ) + (auxP277 δ N i : ℝ) + 1) := by
    linarith [hprod, hsumc]
  rw [Finset.prod_div_distrib] at hpr
  rw [card_box261, Erdos787Analytic.Sub347Red810.card_trans810_real_268]
  push_cast
  exact hpr

/-! ## §4. Discharge of the niceness-(3) clause at the adjusted cube `m'` -/

/-- **Discharge of the niceness-(3) clause of `hRepairAdjusted275`
at the adjusted cube `m'`** (Sub349 lines 393-412, last conjunct).
Configuration as in `hRepairAdjusted275`: `IsNice810 δ N A₀` and
`m' ≤ shrunkM265 δ N` componentwise. Remaining hypotheses, exactly:
`0 ≤ δ ≤ 1/2` (alignment `alignment_aux277`), `∀ i, 3 ≤ δ * N i`
(the `hlarge3` scale used throughout Sub349 §2 downstream, here for
`1/N i ≤ δ/3` in `ratio_aux277`), and `(r : ℝ) * δ ≤ 3/8` (here for
`∑ c i ≤ 1/2`; at the step275 site `δ = (1/512)/(2r₀)`, `r ≤ r₀`,
giving `(r : ℝ) * δ ≤ 1/1024`).
Conclusion: `∃ v`, niceness (3) at `cubeBox263 m'` in the verbatim
`∑ / card^2` form. The centre `v` produced is
`a + v810 δ (auxP277 δ N)` for some `a ∈ transBox810 N (auxP277 δ N)`;
it is *not* asserted to lie in `A₀`, nor to equal `paperV265 δ N`
(see `niceness3_at_paperV277`). -/
theorem hRepairAdjusted275_discharge277 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    ∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  unfold IsNice810 at hNice
  obtain ⟨hprime, _, hA₀sub, _, _, _⟩ := hNice
  have hNpos : ∀ i, 0 < N i := fun i => (hprime i).1.pos
  have halign := alignment_aux277 hδ0 hδle hm'le
  have hratio_prod := ratio_aux277 hNpos hδ0 hlarge3 hrδ
  have hboxpos : (0 : ℝ) < ((box261 N).card : ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
  have hdensnn : (0 : ℝ) ≤ density261 A₀ (box261 N) :=
    density261_nonneg _ _
  have hratio : density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (auxP277 δ N)).card : ℝ) := by
    have hident : (A₀.card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (auxP277 δ N)).card : ℝ)
        = density261 A₀ (box261 N)
          * (((box261 N).card : ℝ)
            / ((Erdos787Analytic.Sub347Red810.transBox810 N
                (auxP277 δ N)).card : ℝ)) := by
      unfold density261
      rw [div_mul_div_comm,
        mul_comm ((A₀.card : ℝ)) (((box261 N).card : ℝ)),
        mul_div_mul_left _ _ (ne_of_gt hboxpos)]
    rw [hident]
    calc density261 A₀ (box261 N) / 2
        = (1 / 2) * density261 A₀ (box261 N) := by ring
      _ ≤ (((box261 N).card : ℝ)
            / ((Erdos787Analytic.Sub347Red810.transBox810 N
                (auxP277 δ N)).card : ℝ))
          * density261 A₀ (box261 N) :=
          mul_le_mul_of_nonneg_right hratio_prod hdensnn
      _ = density261 A₀ (box261 N)
          * (((box261 N).card : ℝ)
            / ((Erdos787Analytic.Sub347Red810.transBox810 N
                (auxP277 δ N)).card : ℝ)) := mul_comm _ _
  obtain ⟨v, _, _, _, hnic⟩ :=
    exists_v_niceness3_general277 hA₀sub halign.1 halign.2 hratio
  exact ⟨v, hnic⟩

/-- **Paper-centre form (exact missing hypothesis for the Sub349
`paperV265` downstream).** Sub349 `havg_at_adjusted275` /
`hvmid_at_adjusted275` use the centre `paperV265 δ N`. Niceness (3)
at `m'` for *that* centre is equivalent (by
`niceness3_of_expectation277`) to the μ₂ expectation at `a = 0` with
auxiliary sides `N` at cube `m'`,
`density/2 ≤ 𝔼_{b,b' ∈ cube(m')} 𝟙_{A₀}(paperV265 δ N + b - b')` —
stated here as hypothesis. μ₂ averaging (§1) provides this only for
*some* `a ∈ transBox810 N p`, `p = auxP277 δ N`, not for `a = 0`;
`IsNice810` clause (3) provides it only at the paper cube
`⌊δ * N i / 3⌋₊`, not at `m'`. Note `paperV265 δ N = v810 δ N`
definitionally (both are `fun i => ⌊(1/2 + δ/2) * N i⌋`). -/
theorem niceness3_at_paperV277 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hzero : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)) :
    density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2 :=
  niceness3_of_expectation277 hzero

end Erdos787Analytic.Sub360RepairAdj

#print axioms Erdos787Analytic.Sub360RepairAdj.niceness3_of_expectation277
#print axioms Erdos787Analytic.Sub360RepairAdj.exists_v_niceness3_general277
#print axioms Erdos787Analytic.Sub360RepairAdj.niceness3_at_adjusted_of_ratio277
#print axioms Erdos787Analytic.Sub360RepairAdj.alignment_aux277
#print axioms Erdos787Analytic.Sub360RepairAdj.ratio_aux277
#print axioms Erdos787Analytic.Sub360RepairAdj.hRepairAdjusted275_discharge277
#print axioms Erdos787Analytic.Sub360RepairAdj.niceness3_at_paperV277
