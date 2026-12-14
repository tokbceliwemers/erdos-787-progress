import Erdos787Analytic.Sub383Repair278
import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub360RepairAdj

/-!
# Sub284: discharge of the `hRepair283` field (Sub385Capstone10 `KmInputs280`)

Scratch only: `C:\Temp\opencode\sub284_repair283.lean` (+ report
`C:\Temp\opencode\sub284_repair283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub284_repair283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub388Repair283`.

## Verbatim field

`Erdos787Analytic.Sub385Capstone10.KmInputs280.hRepair283` (line 5666) is
`RepairAdjusted278` (Sub385Capstone10 lines 705-726): for all
`0 ≤ δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
`IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, there exist a single
centre `v`, a set `M` and `δ'` satisfying the 10 clauses
(1) `0 < δ'`, (2) `δ' ≤ 1/2`,
(3) `∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)`,
(4) `A₀ ⊆ upperBox262 δ' N`,
(5) `Set.InjOn (doubledPt264 N) ↑(cubeBox263 m')`,
(6) `Set.InjOn (modMap262 N) ↑A₀`,
(7) `∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M`,
(8) `∀ z ∈ A₀, z ∈ M → rPlus262 (A₀.image (modMap262 N))
      (modMap262 N z + modMap262 N z) = rPlus262 A₀ (z + z)`,
(9) `(A₀.image (modMap262 N)).card = A₀.card`,
(10) `density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2`,
with the SAME `v` in (7) and (10).

## What is proved here

* `hRepair283_discharge284` (main): the field body above at the single
  centre `v := paperV265 δ N`, `M := midBox265 δ N`, under
  `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
  `IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, and modulo
  *exactly* the hypothesis `hzero` of Sub360 `niceness3_at_paperV277`
  verbatim (the μ₂-expectation form of clause (10) at the paper centre
  over `cubeBox263 m'`, i.e. the `a = 0` averaging statement).
  Clauses (1)-(9) are Sub383 `repair278_split_discharge283` at
  `(paperV265 δ N, midBox265 δ N)`; clause (10) is
  `Sub360RepairAdj.niceness3_at_paperV277 hzero`. The `0 ≤ δ` form of
  the field antecedent is recovered in `hRepair283_field284` from
  `hlarge3` at any one coordinate (so `0 < δ` whenever `r ≥ 1`).
  `hRepair283_discharge284_at_site` is the same at
  `δ_nice = (1/512)/(2r₀)`, retaining `hlarge3site` and `hzero`.
* `niceness3_at_paperCube284`: what `IsNice810` clause (3) actually
  gives — niceness-(3) at the *paper* cube `fun i => ⌊δ * (N i)/3⌋₊`
  at `paperV265 δ N` (both centres are definitionally the same
  function). It does NOT give clause (10) at `m' ≤ shrunkM265`:
  shrinking the cube is not monotone for this average (Sub349
  lines 387-391), and μ₂ averaging (below) gives clause (10) at an
  averaging centre `a + v810 δ p`, `a ∈ transBox810 N p`, not at
  `a = 0`. Hence `hzero` is a genuine remaining hypothesis, not
  discharged here; see the report for the full obstruction analysis
  (in particular the hoped-for unconditional
  niceness-at-paper discharge from Prop 8.10 + smoothing alone is
  false as stated: with `p := N` the average is
  `|A₀| / ∏ (2Nᵢ+1) ≈ μ / 2^r`, and with `p := auxP277 δ N` the
  selected centre is `a + v810 δ p` for some `a`, not `a = 0`).
* Ratio route, correctly stated: `ratio_box_trans_le_one284`
  (`|box| / |transBox810 N p| ≤ 1`, since
  `|transBox810 N p| = ∏ (Nᵢ + pᵢ + 1) ≥ ∏ Nᵢ = |box|`);
  `density_div_trans_auxP284` (the verbatim ratio hypothesis
  `density/2 ≤ |A₀| / |transBox810 N (auxP277 δ N)|` IS discharged
  under `hlarge3` + `hrδ`, via Sub360 `ratio_aux277`);
  `mu2_average_auxP284` (the exact Sub347 `sum_mu2_general_268`
  average at `mm := m'`, `p := auxP277 δ N`, alignment from Sub360
  `alignment_aux277`);
  `exists_centre_niceness3_of_bounds284` (clause (10) at *some*
  averaging centre under the bounds — the split form, NOT the
  coupled field); and `ratio_auxP_site284` (the site counterexample:
  at `Ns' = (3,5,7,11,13)`, `δ = 1/5120`, `auxP277 δ Ns' = 0` and
  `|box| / |transBox| = 15015/32256 = 715/1536 < 1/2`, so the ratio
  bound is not automatic at the step280 site and `hlarge3` there is
  false). In particular `|transBox810 N p| = ∏ (pᵢ + 1)` is false
  (that product is the card of `box261` at sides `pᵢ+1`); the
  factor `|box|/|transBox|` is `≤ 1`, never `≥ 1` from `pᵢ ≤ Nᵢ`.
-/

open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub346Width

namespace Erdos787Analytic.Sub388Repair283

/-! ## §1. The `hzero` hypothesis is exactly clause (10) at the paper centre -/

/-- Reverse conversion of Sub360 `niceness3_of_expectation277`:
clause (10) at `paperV265 δ N` over `cubeBox263 m'` in `∑ / card^2`
form implies the μ₂-expectation form, i.e. the hypothesis `hzero`
of Sub360 `niceness3_at_paperV277`. So `hzero` is exactly clause
(10) at the paper centre, nothing stronger. -/
theorem expectation_of_sum284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (h : density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2) :
    density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0) := by
  have heq : (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
        (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0))
        / ((cubeBox263 m').card : ℝ) ^ 2
      = ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0) := by
    rw [sq, div_eq_mul_inv, mul_inv]
    ring
  rw [← heq]
  exact h

/-- What `IsNice810` clause (3) gives: clause (10) at the *paper*
cube `fun i => ⌊δ * (N i : ℝ) / 3⌋₊` at the paper centre
`paperV265 δ N` (the centre in clause (3),
`fun i => ⌊(1/2 + δ/2) * (N i : ℝ)⌋`, is definitionally
`paperV265 δ N`). This is at the paper cube, not at
`m' ≤ shrunkM265 δ N = ⌊δN/12⌋₊`, and does not imply clause (10)
at `m'` (no cube monotonicity; see header). -/
theorem niceness3_at_paperCube284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} (hNice : IsNice810 δ N A₀) :
    density261 A₀ (box261 N) / 2
      ≤ (∑ b ∈ cubeBox263 (fun i => ⌊δ * (N i : ℝ) / 3⌋₊),
          ∑ b' ∈ cubeBox263 (fun i => ⌊δ * (N i : ℝ) / 3⌋₊),
            if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 (fun i => ⌊δ * (N i : ℝ) / 3⌋₊)).card : ℝ) ^ 2 := by
  unfold IsNice810 at hNice
  obtain ⟨_, _, _, _, h3, _⟩ := hNice
  exact Erdos787Analytic.Sub360RepairAdj.niceness3_of_expectation277 h3

/-! ## §2. Split form (clauses (1)-(9) at the paper centre, (10) somewhere) -/

/-- **Split discharge** (Sub383 `repair278_split_discharge283`
restated): under `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`,
`(r : ℝ) * δ ≤ 3 / 8`, `IsNice810 δ N A₀`,
`∀ i, m' i ≤ shrunkM265 δ N i`: clauses (1)-(4) for some `δ'`,
clause (5), clause (6), clause (7) at `paperV265 δ N` into
`midBox265 δ N`, clause (8) at `midBox265 δ N`, clause (9), and
clause (10) at *some* centre (the Sub360 averaging centre). The
centres of (7) and (10) are not asserted equal. -/
theorem repair283_split284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N) ∧
    Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
    Set.InjOn (modMap262 N) ↑A₀ ∧
    (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      paperV265 δ N + b - b' ∈ midBox265 δ N) ∧
    (∀ z ∈ A₀, z ∈ midBox265 δ N →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z)) ∧
    (A₀.image (modMap262 N)).card = A₀.card ∧
    (∃ v : Fin r → ℤ,
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2) :=
  Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
    hNice hm'le hδ0 hδle hlarge3 hrδ

/-! ## §3. Main discharge: the coupled field modulo exactly `hzero` -/

/-- **`hRepair283_discharge284`**: the `hRepair283` field body
(`RepairAdjusted278` conclusions, 10 clauses verbatim) at a
prescribed adjusted cube `m'`, with the single centre
`v := paperV265 δ N` and `M := midBox265 δ N`, under
`0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
`IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, and modulo
exactly the hypothesis `hzero` below — Sub360
`niceness3_at_paperV277`'s hypothesis verbatim (the μ₂-expectation
`≥ μ/2` form of clause (10) at the paper centre over
`cubeBox263 m'`, i.e. μ₂ averaging at `a = 0`). Clauses (1)-(9)
from `repair283_split284` (Sub383) at `(paperV265, midBox265)`;
clause (10) from `niceness3_at_paperV277 hzero`. -/
theorem hRepair283_discharge284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hzero : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, h7paper, h8, h9, _⟩ :=
    repair283_split284 hNice hm'le hδ0 hδle hlarge3 hrδ
  exact ⟨paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    h7paper, h8, h9,
    Erdos787Analytic.Sub360RepairAdj.niceness3_at_paperV277 hzero⟩

/-- **`hRepair283_field284`**: the field antecedent form of
`RepairAdjusted278` (`0 ≤ δ` in place of `0 < δ`), recovered from
`hlarge3` at one coordinate `i0` (any site with `r ≥ 1` supplies
one; `N i0 > 0` from `IsNice810` primality). Modulo exactly
`hzero` (same verbatim hypothesis as in
`hRepair283_discharge284`) plus the extra site datum `i0`. -/
theorem hRepair283_field284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ} (i0 : Fin r)
    (_hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hzero : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  have hNi0 : (0 : ℝ) < (N i0 : ℝ) := by
    unfold IsNice810 at hNice
    have hpos := (hNice.1 i0).1.pos
    exact_mod_cast hpos
  have hmulpos : (0 : ℝ) < δ * (N i0 : ℝ) :=
    lt_of_lt_of_le (by norm_num) (hlarge3 i0)
  have hδpos : 0 < δ := by
    rcases mul_pos_iff.mp hmulpos with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · linarith [hNi0, h2]
  exact hRepair283_discharge284 hδpos hδle hlarge3 hrδ hNice hm'le hzero

/-- **Site form** at `δ_nice = (1/512)/(2r₀)`: the coupled field
body at `δ_nice`, under the retained site hypotheses
`hlarge3site` and `hzero` (verbatim at `paperV265 δ_nice N`).
The bounds `0 < δ_nice ≤ 1/2` and `(r : ℝ) * δ_nice ≤ 3/8` are
discharged by Sub383 `deltanice_pos283` / `deltanice_le283` /
`r_deltanice_le283` inside Sub383
`hRepair278_discharge283_at_site`. -/
theorem hRepair283_discharge284_at_site {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ))
    (hzero : density261 A₀ (box261 N) / 2
      ≤ ((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if paperV265 ((1 / 512) / (2 * (r0 : ℝ))) N + b - b' ∈ A₀
              then (1 : ℝ) else 0)) :
    ∃ (v : Fin r → ℤ) (M : Finset (Fin r → ℤ)) (δ' : ℝ),
      0 < δ' ∧ δ' ≤ 1 / 2 ∧
      (∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)) ∧
      A₀ ⊆ upperBox262 δ' N ∧
      Set.InjOn (doubledPt264 N) ↑(cubeBox263 m') ∧
      Set.InjOn (modMap262 N) ↑A₀ ∧
      (∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M) ∧
      (∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z)
          = rPlus262 A₀ (z + z)) ∧
      (A₀.image (modMap262 N)).card = A₀.card ∧
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  Erdos787Analytic.Sub383Repair278.hRepair278_discharge283_at_site hr0 hrle
    hNice hm'le hlarge3site
    (Erdos787Analytic.Sub360RepairAdj.niceness3_at_paperV277 hzero)

/-! ## §4. Ratio route: exact averages, the ratio bound, and its limits -/

/-- Card formula for the translate box (Sub347
`card_trans810_real_268` restated): `|transBox810 N p| = ∏ (Nᵢ + pᵢ + 1)`.
In particular `|transBox810 N p| = ∏ (pᵢ + 1)` is FALSE in general;
`∏ (pᵢ + 1)` is the card of `box261` at sides `pᵢ + 1`. -/
theorem card_transBox284 {r : ℕ} {N p : Fin r → ℕ} :
    ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ)
      = ∏ i, ((N i : ℝ) + (p i : ℝ) + 1) :=
  Erdos787Analytic.Sub347Red810.card_trans810_real_268

/-- The box/transBox ratio is `≤ 1`, never `≥ 1` from `pᵢ ≤ Nᵢ`:
`|box261 N| = ∏ Nᵢ ≤ ∏ (Nᵢ + pᵢ + 1) = |transBox810 N p|`. Hence
`|A₀|/|transBox| = density · (|box|/|transBox|) ≤ density`, and
the ratio hypothesis `density/2 ≤ |A₀|/|transBox|` is equivalent
(for `density > 0`) to `1/2 ≤ |box|/|transBox|` — a genuine bound,
not an automatic consequence of `pᵢ ≤ δNᵢ ≤ Nᵢ` (see the site
counterexample `ratio_auxP_site284` below). -/
theorem ratio_box_trans_le_one284 {r : ℕ} {N p : Fin r → ℕ}
    (hNpos : ∀ i, 0 < N i) :
    ((box261 N).card : ℝ)
      / ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ) ≤ 1 := by
  have hle : ((box261 N).card : ℝ)
      ≤ ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ) := by
    rw [card_box261, card_transBox284]
    push_cast
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      have hp0 : (0 : ℝ) ≤ (p i : ℝ) + 1 := by positivity
      linarith
  have hpos : (0 : ℝ)
      < ((Erdos787Analytic.Sub347Red810.transBox810 N p).card : ℝ) := by
    rw [card_transBox284]
    apply Finset.prod_pos
    intro i _
    have hNi : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast hNpos i
    have hp0 : (0 : ℝ) ≤ (p i : ℝ) := by positivity
    linarith
  rw [div_le_one hpos]
  exact hle

/-- The verbatim ratio hypothesis at `p := auxP277 δ N` IS
discharged under `hlarge3` + `hrδ` (Sub360 `ratio_aux277`:
`1/2 ≤ |box|/|transBox|`, in density form). This is the exact
hypothesis `hratio` of Sub360 `exists_v_niceness3_general277` /
Sub383 `niceness3_at_m'_of_ratio283` at the concrete `p`. -/
theorem density_div_trans_auxP284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    (hNpos : ∀ i, 0 < N i) (hδ0 : 0 ≤ δ)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8) :
    density261 A₀ (box261 N) / 2
      ≤ (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ) := by
  have hratio_prod :=
    Erdos787Analytic.Sub360RepairAdj.ratio_aux277 hNpos hδ0 hlarge3 hrδ
  have hboxpos : (0 : ℝ) < ((box261 N).card : ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
  have hdensnn : (0 : ℝ) ≤ density261 A₀ (box261 N) :=
    density261_nonneg _ _
  have hident : (A₀.card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 N
            (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)
      = density261 A₀ (box261 N)
        * (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)) := by
    unfold density261
    rw [div_mul_div_comm,
      mul_comm ((A₀.card : ℝ)) (((box261 N).card : ℝ)),
      mul_div_mul_left _ _ (ne_of_gt hboxpos)]
  rw [hident]
  calc density261 A₀ (box261 N) / 2
      = (1 / 2) * density261 A₀ (box261 N) := by ring
    _ ≤ (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ))
        * density261 A₀ (box261 N) :=
        mul_le_mul_of_nonneg_right hratio_prod hdensnn
    _ = density261 A₀ (box261 N)
        * (((box261 N).card : ℝ)
          / ((Erdos787Analytic.Sub347Red810.transBox810 N
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)) :=
        mul_comm _ _

/-- The exact μ₂ average at the adjusted cube (Sub347
`sum_mu2_general_268` at `mm := m'`, `p := auxP277 δ N`, divided by
`|transBox|`; alignment `2m' ≤ v810 ∧ v810 + 2m' ≤ p + 1` from
Sub360 `alignment_aux277` under `0 ≤ δ ≤ 1/2`,
`m' ≤ shrunkM265 δ N`). The average is `|A₀|/|transBox|`; averaging
selects some `a ∈ transBox`, i.e. a centre `a + v810 δ p` — NOT
`a = 0` (which for `p = auxP277 δ N` would give centre
`v810 δ p ≈ δN/2`, not `paperV265 δ N ≈ N/2`; and for `p := N`,
where `v810 δ N = paperV265 δ N` definitionally, the average is
`|A₀|/∏(2Nᵢ+1) = density · ∏ Nᵢ/(2Nᵢ+1) ≈ density/2^r`, far below
`density/2`). This is why `hzero` is not discharged by averaging. -/
theorem mu2_average_auxP284 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hA₀ : A₀ ⊆ box261 N) (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) :
    (∑ a ∈ Erdos787Analytic.Sub347Red810.transBox810 N
        (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N),
      (((cubeBox263 m').card : ℝ)⁻¹ * ((cubeBox263 m').card : ℝ)⁻¹
        * ∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            (if a + Erdos787Analytic.Sub347Red810.v810 δ
              (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N) + b - b' ∈ A₀
              then (1 : ℝ) else 0)))
    / ((Erdos787Analytic.Sub347Red810.transBox810 N
        (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ)
    = (A₀.card : ℝ)
      / ((Erdos787Analytic.Sub347Red810.transBox810 N
          (Erdos787Analytic.Sub360RepairAdj.auxP277 δ N)).card : ℝ) := by
  have halign :=
    Erdos787Analytic.Sub360RepairAdj.alignment_aux277 hδ0 hδle hm'le
  rw [Erdos787Analytic.Sub347Red810.sum_mu2_general_268 hA₀ halign.1 halign.2]

/-- Clause (10) at *some* averaging centre under the site bounds
(the split conclusion): the ratio hypothesis at `auxP277` is
discharged by `density_div_trans_auxP284`, alignment by Sub360
`alignment_aux277`, via Sub383 `niceness3_at_m'_of_ratio283`.
The centre produced is `a + v810 δ (auxP277 δ N)` for some
`a ∈ transBox810 N (auxP277 δ N)`; it is NOT asserted to satisfy
clause (7) into `midBox265`, so this does not close the coupled
field (that is `hRepair283_discharge284`, modulo `hzero`). -/
theorem exists_centre_niceness3_of_bounds284 {r : ℕ} {N : Fin r → ℕ}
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
  have hNpos : ∀ i, 0 < N i := by
    unfold IsNice810 at hNice
    intro i
    exact (hNice.1 i).1.pos
  exact Erdos787Analytic.Sub383Repair278.niceness3_at_m'_of_ratio283
    hNice hm'le hδ0 hδle
    (density_div_trans_auxP284 hNpos hδ0 hlarge3 hrδ)

/-! ## §5. Site counterexample: the ratio bound fails at `δ = 1/5120` -/

/-- The Sub383 site sides `Ns' = (3,5,7,11,13)` at rank `r = 5`,
where `δ_nice = (1/512)/(2·5) = 1/5120`. -/
def Nsite284 : Fin 5 → ℕ := ![3, 5, 7, 11, 13]

/-- At this site every `auxP277 (1/5120) Nsite284 i = ⌊Nᵢ/5120⌋₊ = 0`
(`Nᵢ ≤ 13 < 5120`). -/
theorem auxP_site284 : ∀ i,
    Erdos787Analytic.Sub360RepairAdj.auxP277 (1 / 5120) Nsite284 i = 0 := by
  intro i
  have hi13 : Nsite284 i ≤ 13 := by
    fin_cases i <;>
      norm_num [Nsite284, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
  have hxnn : (0 : ℝ) ≤ (1 / 5120 : ℝ) * (Nsite284 i : ℝ) := by positivity
  have hx1 : (1 / 5120 : ℝ) * (Nsite284 i : ℝ) < 1 := by
    have hle : (1 / 5120 : ℝ) * (Nsite284 i : ℝ) ≤ (1 / 5120) * 13 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast hi13
    linarith
  have hfloorle : ((⌊(1 / 5120 : ℝ) * (Nsite284 i : ℝ)⌋₊ : ℕ) : ℝ)
      ≤ (1 / 5120 : ℝ) * (Nsite284 i : ℝ) := Nat.floor_le hxnn
  have hlt1 : ⌊(1 / 5120 : ℝ) * (Nsite284 i : ℝ)⌋₊ < 1 := by
    have hltR : ((⌊(1 / 5120 : ℝ) * (Nsite284 i : ℝ)⌋₊ : ℕ) : ℝ) < 1 :=
      lt_of_le_of_lt hfloorle hx1
    exact_mod_cast hltR
  exact Nat.lt_one_iff.mp hlt1

/-- At this site `hlarge3` is false: `3 ≤ (1/5120) * Nsite284 0 = 3/5120`
is false. So the ratio_aux277 hypothesis `∀ i, 3 ≤ δ * (N i : ℝ)`
is NOT available at general step280 sites (RISK278-R3). -/
theorem not_hlarge3_site284 :
    ¬ ∀ i, 3 ≤ (1 / 5120 : ℝ) * (Nsite284 i : ℝ) := by
  intro h
  have h0 := h 0
  norm_num [Nsite284, Matrix.cons_val_zero] at h0

/-- **Site ratio failure**: at `Ns' = (3,5,7,11,13)`, `δ = 1/5120`
(`= δ_nice` at `r₀ = 5`), `auxP277 δ Ns' = 0`, so
`|box261 Ns'| / |transBox810 Ns' (auxP277 δ Ns')|
 = ∏ Nᵢ/(Nᵢ+1) = 15015/32256 = 715/1536 < 1/2`.
Hence the ratio bound `1/2 ≤ |box|/|transBox auxP|` (and a
fortiori its density form) is FALSE at this site: it is not
automatic from `pᵢ ≤ δNᵢ ≤ Nᵢ`. The `+1` in each factor
`Nᵢ + pᵢ + 1` and the product over the `r = 5` coordinates defeat
the `pᵢ < Nᵢ` heuristic — the correct inequality is
`ratio_box_trans_le_one284` (`≤ 1`), and `≥ 1/2` needs the
`hlarge3` + `hrδ` scale hypotheses (`ratio_aux277` /
`density_div_trans_auxP284`), both unavailable/false at this
site (`not_hlarge3_site284`); note `(r:ℝ)*δ = 1/1024 ≤ 3/8` holds
there, so it is `hlarge3` alone that fails. -/
theorem ratio_auxP_site284 :
    ¬ (1 / 2 : ℝ)
      ≤ ((box261 Nsite284).card : ℝ)
        / ((Erdos787Analytic.Sub347Red810.transBox810 Nsite284
            (Erdos787Analytic.Sub360RepairAdj.auxP277 (1 / 5120)
              Nsite284)).card : ℝ) := by
  have haux : Erdos787Analytic.Sub360RepairAdj.auxP277 (1 / 5120) Nsite284
      = fun _ => 0 := funext auxP_site284
  rw [haux, card_box261, card_transBox284]
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  norm_num [Nsite284, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.isValue]

end Erdos787Analytic.Sub388Repair283

#print axioms Erdos787Analytic.Sub388Repair283.expectation_of_sum284
#print axioms Erdos787Analytic.Sub388Repair283.niceness3_at_paperCube284
#print axioms Erdos787Analytic.Sub388Repair283.repair283_split284
#print axioms Erdos787Analytic.Sub388Repair283.hRepair283_discharge284
#print axioms Erdos787Analytic.Sub388Repair283.hRepair283_field284
#print axioms Erdos787Analytic.Sub388Repair283.hRepair283_discharge284_at_site
#print axioms Erdos787Analytic.Sub388Repair283.ratio_box_trans_le_one284
#print axioms Erdos787Analytic.Sub388Repair283.density_div_trans_auxP284
#print axioms Erdos787Analytic.Sub388Repair283.mu2_average_auxP284
#print axioms Erdos787Analytic.Sub388Repair283.exists_centre_niceness3_of_bounds284
#print axioms Erdos787Analytic.Sub388Repair283.ratio_auxP_site284
