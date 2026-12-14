import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub383Repair278
import Erdos787Analytic.Sub360RepairAdj

/-!
# Sub285: amended discharge of the `hRepair283` field (Sub385Capstone10)

Scratch only: `C:\Temp\opencode\sub285_repair283.lean` (+ report
`C:\Temp\opencode\sub285_repair283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub285_repair283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub392Repair283`.

## Verbatim field (Sub385Capstone10, lines 705-726; field at line 5666)

`KmInputs280.hRepair283 : RepairAdjusted278`, i.e. for all
`0 ≤ δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
`IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, there exist a
single centre `v`, a set `M` and `δ'` with the 10 clauses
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
with the SAME `v` in (7) and (10). Consumption site (old `hRepair279`
at Sub385 lines 3956-4019, the `step277`/`step280` repair site):
outputs feed `prop89_of_hRepairAdjusted275` there.

## What is proved here, and exactly what is modulo

Main theorem `hRepair283_discharge285` proves the amended field
`Repair283Amended285` (§2): clauses (1)-(9) verbatim at a single
centre `v`, and clause (10) amended to
`density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2) ≤ μ₂(v)` (same sum/card²
form). Witnesses: `M := midBox265 δ N`, `δ'` from Sub383, and
`v := a + paperV265 δ N` where `a ∈ cubeBox263 m'` is selected by
averaging over the *restricted* translate range `cubeBox263 m'`
(hence `v = a + v810 δ N` with `p := N` sides, since
`v810 δ N = paperV265 δ N` definitionally, §4). Hypotheses are the
bounded site hypotheses `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`,
`(r : ℝ) * δ ≤ 3 / 8`, `IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`,
plus exactly one further hypothesis `Ratio285` (§2): the restricted
average over `a ∈ cubeBox263 m'` of the μ₂ expectation at
`a + paperV265 δ N` is `≥ density / 2 ^ (r + 2)`.

* Clauses (1)-(6), (8), (9): Sub383 `repair278_split_discharge283`
  at `(paperV265 δ N, midBox265 δ N)` — centre-independent
  ((1)-(6), (9)) or `M`-only ((8) at `midBox265`), reused verbatim.
* Clause (7) at `v = a + paperV265 δ N`, `a ∈ cubeBox263 m'`:
  `hvmid_window285` (§3), new here. `v + b - b' = paperV + (a+b-b')`
  with `a+b-b'` in the coordinate cube of radius `3 * m'`, and
  `paperV ± 3m' ⊆ midBox265 δ N` under `m' ≤ shrunkM265 δ N` and
  `3 ≤ δ * N i` (lower bound needs the case split `m' i = 0` vs
  `m' i ≥ 1`, the latter forcing `δ * N i ≥ 12`).
* Amended (10): `exists_centre_amended285` (§3) from `Ratio285` by
  Sub347 `exists_ge_avg810` + Sub360 `niceness3_of_expectation277`.
* Card form of the ratio at the restricted range:
  `card_ratio285` (§5) proves
  `density / 2 ^ (r + 2) ≤ |A₀| / |cubeBox263 m'|` under
  `0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`, `0 < N i` (since
  `|cube(m')| = ∏ (2m'ᵢ+1) ≤ ∏ 2Nᵢ ≤ 2 ^ (r + 2) |box N|`).
  NOTE: the card ratio alone does NOT imply `Ratio285`: that would
  need the restricted counting identity
  `∑_{a ∈ cube(m')} μ₂(a + paperV) = |A₀|`, which is false for the
  restricted range (for fixed `x ∈ A₀`, `b, b'`, the translate
  `a = x - paperV - b + b'` lies in `cube(m')` only for `x` near
  `paperV`). The full-range identity `sum_mu2_general_268` is over
  `transBox810 N p = ∏ [-pᵢ, Nᵢ]`, not over the restricted cube.
  `Ratio285` is therefore retained in average form; see the report.
* Downstream: `havg_amended285` / `prop89_amended285` (§7) show the
  amended (10) feeds Sub295 `havg`/`prop89` with the exponent shifted
  by `r + 1`: with `d := d₀ + r + 1` (nat `d₀` from `hμd`),
  `hprob : (2 ^ (d + 1))⁻¹ ≤ good / card²` follows from amended (10)
  since `μ / 2 ^ (r + 2) ≥ 2 ^ (-(d₀ + r + 2))`. The choice
  `2 ^ (d + 1) ≤ (3 / 2) ^ k` is then satisfiable with
  `k = 4 * (d + 1)` as at the Sub385 site, `k' ≤ 22k`.

## Assignment claims corrected (see report for details)

* `transBox810 N p = ∏ [-pᵢ, Nᵢ]` (card `∏ (Nᵢ + pᵢ + 1)`), not
  `∏ [0, pᵢ]`; `|box| / |transBox| ≤ 1` (Sub388
  `ratio_box_trans_le_one284`), so the assignment's card-ratio
  direction (`≥ 1` from `pᵢ ≤ Nᵢ`) is wrong.
* The Sub360 averaging centre `a + v810 δ p`, `a ∈ transBox810 N p`,
  need not satisfy (7) into `midBox265 δ N`:
  `transBox_centre_not_midBox285` (§4) exhibits `a i = N i` in the
  transBox with centre outside `midBox265`. Hence (7) is proved here
  only after restricting `a` to `cubeBox263 m'` around `paperV265`
  (`p := N` parametrisation), and the restricted average is the
  retained hypothesis `Ratio285`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73

namespace Erdos787Analytic.Sub392Repair283

/-! ## §1. μ₂ expectation and the restricted ratio hypothesis -/

/-- μ₂ expectation at centre `v` over `cubeBox263 mm` (Sub360 form). -/
noncomputable def mu2Exp285 {r : ℕ} (mm : Fin r → ℕ)
    (A₀ : Finset (Fin r → ℤ)) (v : Fin r → ℤ) : ℝ :=
  ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
    * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
        (if v + b - b' ∈ A₀ then (1 : ℝ) else 0)

/-- **Restricted ratio hypothesis `Ratio285`**: the average over the
restricted translate range `a ∈ cubeBox263 m'` of the μ₂ expectation
at centre `a + paperV265 δ N` (i.e. `a + v810 δ N`, `p := N` sides)
is at least `density / 2 ^ (r + 2)`. This is the exact remaining
hypothesis of `hRepair283_discharge285`. The card-ratio form
`density / 2 ^ (r + 2) ≤ |A₀| / |cubeBox263 m'|` is proved
separately (`card_ratio285`, §5) but does not imply this average
form (no restricted sum identity; see header). -/
def Ratio285 {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {δ : ℝ} {m' : Fin r → ℕ} : Prop :=
  density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
    ≤ (∑ a ∈ cubeBox263 m', mu2Exp285 m' A₀ (a + paperV265 δ N))
      / ((cubeBox263 m').card : ℝ)

/-! ## §2. The amended field and the main discharge -/

/-- **Amended repair field `Repair283Amended285`**: the verbatim
`RepairAdjusted278` clauses (1)-(9) at a single centre `v` with
`M := midBox265 δ N` (existentially quantified as in the field),
and clause (10) amended from `density / 2` to
`density / 2 ^ (r + 2)`, under the bounded site hypotheses plus
`Ratio285`. -/
def Repair283Amended285 : Prop :=
  ∀ {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)} {δ : ℝ}
    {m' : Fin r → ℕ},
    0 < δ → δ ≤ 1 / 2 → (∀ i, 3 ≤ δ * (N i : ℝ)) →
    (r : ℝ) * δ ≤ 3 / 8 →
    IsNice810 δ N A₀ → (∀ i, m' i ≤ shrunkM265 δ N i) →
    Ratio285 (N := N) (A₀ := A₀) (δ := δ) (m' := m') →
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
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2

/-! ## §3. Clause (7) at restricted translates, and the averaging centre -/

/-- Real bound `m' i ≤ δ * N i / 12` from `m' ≤ shrunkM265 δ N`. -/
theorem m'_le_real285 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) (i : Fin r) :
    ((m' i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 := by
  have hle := hm'le i
  have hshr : shrunkM265 δ N i = ⌊δ * (N i : ℝ) / 12⌋₊ := rfl
  rw [hshr] at hle
  exact le_trans (by exact_mod_cast hle)
    (Nat.floor_le (div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _))
      (by norm_num)))

/-- **Clause (7) at restricted translates**: for
`a ∈ cubeBox263 m'`, every `a + paperV265 δ N + b - b'` with
`b, b' ∈ cubeBox263 m'` lies in `midBox265 δ N`, under `0 ≤ δ`,
`∀ i, 3 ≤ δ * (N i : ℝ)`, `∀ i, m' i ≤ shrunkM265 δ N i`.
Coordinatewise the offset `a + b - b'` is bounded by `3 * m' i ≤
δ * N i / 4`; the lower mid-box bound for `paperV` uses
`paperV265_bounds265` and the case split on `m' i = 0`
(then `a i = b i = b' i = 0` and `δ * N i ≥ 3` absorbs the floor)
vs `m' i ≥ 1` (then `δ * N i ≥ 12`). -/
theorem hvmid_window285 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    {a : Fin r → ℤ} (ha : a ∈ cubeBox263 m') :
    ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m',
      a + paperV265 δ N + b - b' ∈ midBox265 δ N := by
  intro b hb b' hb'
  rw [mem_midBox265]
  intro i
  have haI := (mem_cubeBox263.mp ha) i
  have hbI := (mem_cubeBox263.mp hb) i
  have hb'I := (mem_cubeBox263.mp hb') i
  have hmleR : ((m' i : ℕ) : ℝ) ≤ δ * (N i : ℝ) / 12 :=
    m'_le_real285 hδ0 hm'le i
  have hδNnn : (0 : ℝ) ≤ δ * (N i : ℝ) :=
    le_trans (by norm_num) (hlarge3 i)
  have hv := paperV265_bounds265 (n := N i) (δ := δ)
  have hvlo : (1 / 2 + δ / 2) * (N i : ℝ) - 1
      < ((paperV265 δ N i : ℤ) : ℝ) := hv.1
  have hvhi : ((paperV265 δ N i : ℤ) : ℝ)
      ≤ (1 / 2 + δ / 2) * (N i : ℝ) := hv.2
  have hai1 : -((m' i : ℕ) : ℝ) ≤ (a i : ℝ) := by exact_mod_cast haI.1
  have hai2 : (a i : ℝ) ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast haI.2
  have hb1 : -((m' i : ℕ) : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hbI.1
  have hb2 : (b i : ℝ) ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast hbI.2
  have hb'1 : -((m' i : ℕ) : ℝ) ≤ (b' i : ℝ) := by exact_mod_cast hb'I.1
  have hb'2 : (b' i : ℝ) ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast hb'I.2
  have heq : (((a + paperV265 δ N + b - b') i : ℤ) : ℝ)
      = (a i : ℝ) + ((paperV265 δ N i : ℤ) : ℝ) + (b i : ℝ) - (b' i : ℝ) := by
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  rw [heq]
  constructor
  · by_cases hm0 : m' i = 0
    · have hai0 : a i = 0 := by
        have h1 := haI.1
        have h2 := haI.2
        rw [hm0] at h1 h2
        simp only [Nat.cast_zero, neg_zero] at h1 h2
        omega
      have hbi0 : b i = 0 := by
        have h1 := hbI.1
        have h2 := hbI.2
        rw [hm0] at h1 h2
        simp only [Nat.cast_zero, neg_zero] at h1 h2
        omega
      have hb'i0 : b' i = 0 := by
        have h1 := hb'I.1
        have h2 := hb'I.2
        rw [hm0] at h1 h2
        simp only [Nat.cast_zero, neg_zero] at h1 h2
        omega
      rw [hai0, hbi0, hb'i0]
      simp only [Int.cast_zero]
      linarith [hvlo, hlarge3 i]
    · have hmge1 : 1 ≤ m' i := Nat.pos_of_ne_zero hm0
      have hshr1 : 1 ≤ shrunkM265 δ N i := le_trans hmge1 (hm'le i)
      have hδN12 : (12 : ℝ) ≤ δ * (N i : ℝ) := by
        have hshr_eq : shrunkM265 δ N i = ⌊δ * (N i : ℝ) / 12⌋₊ := rfl
        have h1 : ((1 : ℕ) : ℝ) ≤ ((shrunkM265 δ N i : ℕ) : ℝ) := by
          exact_mod_cast hshr1
        rw [hshr_eq] at h1
        have h2 := Nat.floor_le
          (show (0 : ℝ) ≤ δ * (N i : ℝ) / 12 from
            div_nonneg hδNnn (by norm_num))
        push_cast at h1
        linarith
      linarith [hvlo, hmleR, hai1, hb1, hb'2, hδN12]
  · linarith [hvhi, hmleR, hai2, hb2, hb'1, hδNnn]

/-- **Averaging centre at the restricted range**: `Ratio285` gives
some `a ∈ cubeBox263 m'` with amended niceness-(3) (threshold
`density / 2 ^ (r + 2)`) at centre `a + paperV265 δ N`. -/
theorem exists_centre_amended285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hratio : Ratio285 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ cubeBox263 m',
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  unfold Ratio285 at hratio
  obtain ⟨a, ha, havg⟩ :=
    Erdos787Analytic.Sub347Red810.exists_ge_avg810 (cubeBox263 m')
      (Erdos787Analytic.Sub360RepairAdj.cubeBox277_nonempty m')
      (fun a => mu2Exp285 m' A₀ (a + paperV265 δ N))
  have hμ : density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
      ≤ mu2Exp285 m' A₀ (a + paperV265 δ N) := le_trans hratio havg
  unfold mu2Exp285 at hμ
  exact ⟨a, ha,
    Erdos787Analytic.Sub360RepairAdj.niceness3_of_expectation277 hμ⟩

/-! ## §4. Centre parametrisation `v = a + v810 δ N` (`p := N`), and the
full-transBox obstruction -/

/-- `v810 δ N = paperV265 δ N` definitionally (both are
`fun i => ⌊(1/2 + δ/2) * N i⌋`; cf. Sub360 line 463). -/
theorem v810_N_eq_paperV285 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ} :
    Erdos787Analytic.Sub347Red810.v810 δ N = paperV265 δ N := rfl

/-- The restricted range sits in the full translate box at `p := N`:
`cubeBox263 m' ⊆ transBox810 N N` when `m' i ≤ N i` (from
`m' ≤ shrunkM265 δ N`, `0 ≤ δ ≤ 1/2`). -/
theorem cube_subset_transBox285 {r : ℕ} {N : Fin r → ℕ} {δ : ℝ}
    {m' : Fin r → ℕ} (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) :
    cubeBox263 m'
      ⊆ Erdos787Analytic.Sub347Red810.transBox810 N N := by
  intro a ha
  rw [Erdos787Analytic.Sub347Red810.mem_trans810_268]
  intro i
  have haI := (mem_cubeBox263.mp ha) i
  have hmR : ((m' i : ℕ) : ℝ) ≤ (N i : ℝ) := by
    have h1 := m'_le_real285 hδ0 hm'le i
    have h2 : δ * (N i : ℝ) ≤ (1 / 2) * (N i : ℝ) :=
      mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg _)
    have h3 : (0 : ℝ) ≤ (N i : ℝ) := Nat.cast_nonneg _
    linarith
  have hmN : m' i ≤ N i := by exact_mod_cast hmR
  have hmZi : ((m' i : ℕ) : ℤ) ≤ ((N i : ℕ) : ℤ) := by exact_mod_cast hmN
  constructor <;> omega

/-- **Full-transBox centres need not lie in `midBox265`**: the
translate `a i = N i` belongs to `transBox810 N p` for every `p`,
and if some `p i₀ ≥ 2` and `0 ≤ δ ≤ 1/2` then the averaging centre
`a + v810 δ p` is outside `midBox265 δ N` at `i₀` (with `b = b' = 0`).
Hence clause (7) into `midBox265` is not available at the Sub360
full-range averaging centre; the restricted range of §3 is needed. -/
theorem transBox_centre_not_midBox285 {r : ℕ} {N p : Fin r → ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2) {i₀ : Fin r} (hp : 2 ≤ p i₀) :
    (fun i => ((N i : ℕ) : ℤ))
        ∈ Erdos787Analytic.Sub347Red810.transBox810 N p ∧
      (fun i => ((N i : ℕ) : ℤ))
        + Erdos787Analytic.Sub347Red810.v810 δ p
        ∉ midBox265 δ N := by
  constructor
  · rw [Erdos787Analytic.Sub347Red810.mem_trans810_268]
    intro i
    constructor <;> omega
  · intro hmem
    rw [mem_midBox265] at hmem
    have hup := (hmem i₀).2
    have hp2R : (2 : ℝ) ≤ ((p i₀ : ℕ) : ℝ) := by exact_mod_cast hp
    have hv1 : (1 : ℤ) ≤ Erdos787Analytic.Sub347Red810.v810 δ p i₀ := by
      have harg : (1 : ℝ) ≤ (1 / 2 + δ / 2) * ((p i₀ : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ (δ / 2) * ((p i₀ : ℕ) : ℝ) :=
          mul_nonneg (by linarith) (by positivity)
        have heq : (1 / 2 + δ / 2) * ((p i₀ : ℕ) : ℝ)
            = ((p i₀ : ℕ) : ℝ) / 2 + (δ / 2) * ((p i₀ : ℕ) : ℝ) := by ring
        rw [heq]
        linarith
      exact Int.le_floor.mpr (by exact_mod_cast harg)
    have hv1R : (1 : ℝ)
        ≤ ((Erdos787Analytic.Sub347Red810.v810 δ p i₀ : ℤ) : ℝ) := by
      exact_mod_cast hv1
    have hcoord : ((((fun i => ((N i : ℕ) : ℤ))
        + Erdos787Analytic.Sub347Red810.v810 δ p) i₀ : ℤ) : ℝ)
        = ((N i₀ : ℕ) : ℝ)
          + ((Erdos787Analytic.Sub347Red810.v810 δ p i₀ : ℤ) : ℝ) := by
      simp only [Pi.add_apply]
      push_cast
      ring
    rw [hcoord] at hup
    have hδNle : δ * ((N i₀ : ℕ) : ℝ) ≤ ((N i₀ : ℕ) : ℝ) / 2 := by
      have h := mul_le_mul_of_nonneg_right hδle
        (show (0 : ℝ) ≤ ((N i₀ : ℕ) : ℝ) by positivity)
      linarith
    linarith

/-- Centre form requested in the assignment, at `p := N`: some
`a ∈ cubeBox263 m'` (hence `a ∈ transBox810 N N`) with amended
niceness-(3) at `v = a + v810 δ N`. -/
theorem exists_centre_v810285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio285 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ Erdos787Analytic.Sub347Red810.transBox810 N N,
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + Erdos787Analytic.Sub347Red810.v810 δ N + b - b' ∈ A₀
              then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨a, ha, ha10⟩ := exists_centre_amended285 hratio
  refine ⟨a, cube_subset_transBox285 hδ0 hδle hm'le ha, ?_⟩
  rw [v810_N_eq_paperV285]
  exact ha10

/-! ## §5. Card-ratio form at the restricted range (proved; insufficient alone) -/

/-- **Card ratio at the restricted range**: under `0 < N i`,
`0 ≤ δ ≤ 1/2`, `m' ≤ shrunkM265 δ N`,
`density / 2 ^ (r + 2) ≤ |A₀| / |cubeBox263 m'|`, because
`|cube(m')| = ∏ (2m'ᵢ + 1) ≤ 2 ^ (r + 2) |box N|`. This is the
`|A₀| / |transBox_restricted| ≥ density / 2 ^ (r + 2)` form at the
restricted set `cubeBox263 m'`; it does not by itself give the
average form `Ratio285` (see header). -/
theorem card_ratio285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hNpos : ∀ i, 0 < N i) (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i) :
    density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
      ≤ (A₀.card : ℝ) / ((cubeBox263 m').card : ℝ) := by
  have hboxpos : (0 : ℝ) < ((box261 N).card : ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
  have hcubepos : (0 : ℝ) < ((cubeBox263 m').card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      (Erdos787Analytic.Sub360RepairAdj.cubeBox277_nonempty m')
  have hper : ∀ i, 2 * ((m' i : ℕ) : ℝ) + 1 ≤ 2 * ((N i : ℕ) : ℝ) := by
    intro i
    have h1 := m'_le_real285 hδ0 hm'le i
    have h2 : δ * (N i : ℝ) ≤ (1 / 2) * (N i : ℝ) :=
      mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg _)
    have hNi1 : (1 : ℝ) ≤ ((N i : ℕ) : ℝ) := by exact_mod_cast hNpos i
    linarith
  have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 2) := by
    calc (2 : ℝ) ^ r = (2 : ℝ) ^ r * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (r + 2) := by rw [← pow_add]
  have hcube_le : ((cubeBox263 m').card : ℝ)
      ≤ (2 : ℝ) ^ (r + 2) * ((box261 N).card : ℝ) := by
    rw [card_box261, Erdos787Analytic.Sub347Red810.card_cubeBox810]
    push_cast
    calc (∏ i, (2 * ((m' i : ℕ) : ℝ) + 1))
        ≤ ∏ i, (2 * ((N i : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hper i)
      _ = (2 : ℝ) ^ r * ∏ i, ((N i : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ (r + 2) * ∏ i, ((N i : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow
            (Finset.prod_nonneg fun i _ => by positivity)
  have hratio1 : (1 : ℝ) / (2 : ℝ) ^ (r + 2)
      ≤ ((box261 N).card : ℝ) / ((cubeBox263 m').card : ℝ) := by
    have heq : ((box261 N).card : ℝ)
          / ((2 : ℝ) ^ (r + 2) * ((box261 N).card : ℝ))
        = (1 : ℝ) / (2 : ℝ) ^ (r + 2) := by
      rw [div_eq_div_iff
        (mul_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
          (ne_of_gt hboxpos))
        (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
      ring
    rw [← heq]
    exact div_le_div_of_nonneg_left hboxpos.le hcubepos hcube_le
  have hdensnn : (0 : ℝ) ≤ density261 A₀ (box261 N) :=
    density261_nonneg _ _
  have hident : (A₀.card : ℝ) / ((cubeBox263 m').card : ℝ)
      = density261 A₀ (box261 N)
        * (((box261 N).card : ℝ) / ((cubeBox263 m').card : ℝ)) := by
    unfold density261
    rw [div_mul_div_comm,
      mul_comm ((A₀.card : ℝ)) (((box261 N).card : ℝ)),
      mul_div_mul_left _ _ (ne_of_gt hboxpos)]
  rw [hident]
  calc density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
      = ((1 : ℝ) / (2 : ℝ) ^ (r + 2)) * density261 A₀ (box261 N) := by ring
    _ ≤ (((box261 N).card : ℝ) / ((cubeBox263 m').card : ℝ))
          * density261 A₀ (box261 N) :=
        mul_le_mul_of_nonneg_right hratio1 hdensnn
    _ = density261 A₀ (box261 N)
          * (((box261 N).card : ℝ) / ((cubeBox263 m').card : ℝ)) :=
        mul_comm _ _

/-! ## §6. Main discharge -/

/-- **`hRepair283_discharge285`**: the amended field
`Repair283Amended285` at a prescribed adjusted cube `m'`, under
`0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
`IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, modulo exactly
`Ratio285` (the restricted-average hypothesis of §1). Witnesses:
`v := a + paperV265 δ N` for the `a ∈ cubeBox263 m'` of
`exists_centre_amended285` (equivalently `a + v810 δ N`),
`M := midBox265 δ N`, `δ'` from Sub383. Clauses (1)-(6), (8), (9)
are Sub383 `repair278_split_discharge283`; clause (7) is
`hvmid_window285`; amended clause (10) is `exists_centre_amended285`. -/
theorem hRepair283_discharge285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio285 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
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
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, _, h8, h9, _⟩ :=
    Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
      hNice hm'le hδ0 hδle hlarge3 hrδ
  obtain ⟨a, ha, ha10⟩ := exists_centre_amended285 hratio
  exact ⟨a + paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    hvmid_window285 hδ0.le hlarge3 hm'le ha, h8, h9, ha10⟩

/-- Field-form package: `Repair283Amended285` is proved modulo
`Ratio285` (the remaining hypothesis is inside the definition). -/
theorem hRepair283Amended285_proved : Repair283Amended285 := by
  intro r N A₀ δ m' hδ0 hδle hlarge3 hrδ hNice hm'le hratio
  exact hRepair283_discharge285 hδ0 hδle hlarge3 hrδ hNice hm'le hratio

/-- Field-antecedent (`0 ≤ δ`) form: `0 < δ` recovered from
`hlarge3` at one coordinate `i0` (any site with `r ≥ 1`). -/
theorem hRepair283_field285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ} (i0 : Fin r)
    (_hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio285 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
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
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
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
    · linarith
  exact hRepair283_discharge285 hδpos hδle hlarge3 hrδ hNice hm'le hratio

/-- Site form at `δ_nice = (1/512) / (2r₀)`, `r ≤ r₀`: the amended
field body at `δ_nice`, retaining `hlarge3site` and `Ratio285` at
`δ_nice` verbatim (the bounds `0 < δ_nice ≤ 1/2`,
`(r : ℝ) * δ_nice ≤ 3 / 8` are discharged by Sub383 site lemmas). -/
theorem hRepair283_discharge285_at_site {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ))
    (hratio : Ratio285 (N := N) (A₀ := A₀)
      (δ := ((1 / 512) / (2 * (r0 : ℝ)))) (m' := m')) :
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
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  hRepair283_discharge285
    (Erdos787Analytic.Sub383Repair278.deltanice_pos283 hr0)
    (Erdos787Analytic.Sub383Repair278.deltanice_le283 hr0)
    hlarge3site
    (Erdos787Analytic.Sub383Repair278.r_deltanice_le283 hr0 hrle)
    hNice hm'le hratio

/-! ## §7. Downstream: amended (10) feeds `havg`/`prop89` with `d` shifted by `r + 1` -/

/-- **Sub295 `havg` at the amended threshold**: same inputs as
`havg_of_niceness34_264` except niceness-(3) is the amended
`density / 2 ^ (r + 2)` form at `v`, and the conclusion exponent is
`d := d₀ + r + 1` (nat `d₀` with `hμd : (2 ^ d₀)⁻¹ ≤ density`).
Proof is Sub295's `hprob` derivation with
`(2 ^ (d₀ + r + 2))⁻¹ = (2 ^ d₀)⁻¹ * (2 ^ (r + 2))⁻¹ ≤ density / 2 ^ (r + 2)`. -/
theorem havg_amended285 {r : ℕ} {N m' : Fin r → ℕ} [∀ i, NeZero (N i)]
    {v : Fin r → ℤ} {A₀ M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m'))
    (hvmid : ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M)
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d0 k : ℕ}
    (h3am : density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d0)⁻¹ ≤ density261 A₀ (box261 N)) :
    ((2 : ℝ) ^ ((d0 + r + 1) + 1))⁻¹ * (3 / 4) ^ k
      ≤ knormPowLoc261
          (translate261 (starDens259 (doubledCube263 N m'))
            (modMap262 N v + modMap262 N v))
          (fun x => convR260 (densR259 (A₀.image (modMap262 N)))
            (densR259 (A₀.image (modMap262 N))) x - 1) k := by
  classical
  have hprob : ((2 : ℝ) ^ ((d0 + r + 1) + 1))⁻¹
      ≤ ((goodCube264 v m' A₀).card : ℝ) / ((cubeBox263 m').card : ℝ) ^ 2 := by
    rw [prob_goodCube_eq264]
    have hexp : (d0 + r + 1) + 1 = d0 + (r + 2) := by omega
    calc ((2 : ℝ) ^ ((d0 + r + 1) + 1))⁻¹
        = ((2 : ℝ) ^ d0)⁻¹ * ((2 : ℝ) ^ (r + 2))⁻¹ := by
          rw [hexp, pow_add, mul_inv]
      _ ≤ density261 A₀ (box261 N) * ((2 : ℝ) ^ (r + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hμd
            (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
      _ = density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2) :=
          (div_eq_mul_inv _ _).symm
      _ ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := h3am
  have hpointCube : ∀ p ∈ goodCube264 v m' A₀,
      convR260 (densR259 (A₀.image (modMap262 N)))
          (densR259 (A₀.image (modMap262 N)))
        ((doubledPt264 N p.1 - doubledPt264 N p.2)
          + (modMap262 N v + modMap262 N v)) ≤ 1 / 4 := by
    intro p hp
    have hp' := mem_goodCube264.mp hp
    have hconv := conv_le_quarter_of_niceness4_264 hA₀ hBoxpos hR hcardIm
      hcardK h4 hp'.2.2 (hvmid p.1 hp'.1 p.2 hp'.2.1)
    rwa [doubledEq264 v p.1 p.2] at hconv
  exact havg_of_goodCube264 hA₀ hinj hprob hpointCube

/-- **Prop 8.9 norm bound at the amended threshold**: from
`havg_amended285` plus the paper choice
`2 ^ (d + 1) ≤ (3 / 2) ^ k` at `d := d₀ + r + 1` (satisfiable with
`k = 4 * (d + 1)`), the cube equality at `m'`, and regularity at the
same `ρ`: `∃ k' ≤ 22k` with norm bound `≥ 1 + 1/4`, exactly as
Sub295 `prop89_bohr_of_niceness34_264` at the shifted exponent. -/
theorem prop89_amended285 {r : ℕ} {N m' : Fin r → ℕ} [∀ i, NeZero (N i)]
    {v : Fin r → ℤ} {A₀ M : Finset (Fin r → ℤ)}
    (hA₀ : A₀.Nonempty) (hBoxpos : 0 < ((box261 N).card : ℝ))
    (hinj : Set.InjOn (doubledPt264 N) ↑(cubeBox263 m'))
    (hvmid : ∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M)
    (hR : ∀ z ∈ A₀, z ∈ M →
      rPlus262 (A₀.image (modMap262 N))
          (modMap262 N z + modMap262 N z)
        = rPlus262 A₀ (z + z))
    (hcardIm : (A₀.image (modMap262 N)).card = A₀.card)
    (hcardK : ((Fintype.card (∀ i, ZMod (N i))) : ℝ)
      = ((box261 N).card : ℝ))
    (h4 : ∀ z ∈ A₀, (rPlus262 A₀ (z + z) : ℝ)
      ≤ ((A₀.card : ℝ) / ((box261 N).card : ℝ)) / 4 * (A₀.card : ℝ))
    {d0 k : ℕ} (hkE : Even k) (hk2 : 2 ≤ k)
    (hchoice : (2 : ℝ) ^ ((d0 + r + 1) + 1) ≤ (3 / 2) ^ k)
    (h3am : density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
      ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
          if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
        / ((cubeBox263 m').card : ℝ) ^ 2)
    (hμd : ((2 : ℝ) ^ d0)⁻¹ ≤ density261 A₀ (box261 N))
    {Γ : Finset (AddChar (∀ i, ZMod (N i)) ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB_eq : doubledCube263 N m' = bohrSet Γ ρ)
    (_hreg : IsRegularBohr Γ ρ) :
    ∃ k' : ℕ, 0 < k' ∧ (k' : ℝ) ≤ 22 * (k : ℝ)
      ∧ 1 + 1 / 4 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
          (starDens259 (A₀.image (modMap262 N))) k' := by
  have havg := havg_amended285 hA₀ hBoxpos hinj hvmid hR hcardIm hcardK
    h4 h3am hμd (d0 := d0) (k := k)
  rw [hB_eq] at havg
  exact prop89_of_avg262 (hA₀.image _) ⟨0, zero_mem_bohrSet hρ⟩
    hkE hk2 _ hchoice havg

end Erdos787Analytic.Sub392Repair283

#print axioms Erdos787Analytic.Sub392Repair283.m'_le_real285
#print axioms Erdos787Analytic.Sub392Repair283.hvmid_window285
#print axioms Erdos787Analytic.Sub392Repair283.exists_centre_amended285
#print axioms Erdos787Analytic.Sub392Repair283.v810_N_eq_paperV285
#print axioms Erdos787Analytic.Sub392Repair283.cube_subset_transBox285
#print axioms Erdos787Analytic.Sub392Repair283.transBox_centre_not_midBox285
#print axioms Erdos787Analytic.Sub392Repair283.exists_centre_v810285
#print axioms Erdos787Analytic.Sub392Repair283.card_ratio285
#print axioms Erdos787Analytic.Sub392Repair283.hRepair283_discharge285
#print axioms Erdos787Analytic.Sub392Repair283.hRepair283Amended285_proved
#print axioms Erdos787Analytic.Sub392Repair283.hRepair283_field285
#print axioms Erdos787Analytic.Sub392Repair283.hRepair283_discharge285_at_site
#print axioms Erdos787Analytic.Sub392Repair283.havg_amended285
#print axioms Erdos787Analytic.Sub392Repair283.prop89_amended285
