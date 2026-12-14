import Erdos787Analytic.Sub395Capstone12
import Erdos787Analytic.Sub392Repair283

/-!
# Sub286: full (single-centre) discharge of the `hRepair283` field,
modulo exactly one restricted-average ratio hypothesis.

Scratch only: `C:\Temp\opencode\sub286_repair283full.lean` (+ report
`C:\Temp\opencode\sub286_repair283full.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub286_repair283full.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub396Repair283Full`.

## Verbatim field read (Sub395Capstone12)

* `KmInputs280.hRepair283 : RepairAdjusted278` (Sub395 lines
  5680-5686, 725-746); in `KmInputs282` the field is replaced by
  `repair283_discharge285` (lines 6460-6492, at the *paper* centre,
  modulo theorem-level `hzero`) + the field `hRatio285` (lines
  6043-6051, 6110) — see the ratio-form correction below.
* `RepairAdjusted278` body: for `0 ≤ δ ≤ 1/2`,
  `∀ i, 3 ≤ δ * (N i : ℝ)`, `(r : ℝ) * δ ≤ 3 / 8`,
  `IsNice810 δ N A₀`, `∀ i, m' i ≤ shrunkM265 δ N i`, there exist a
  **single** centre `v`, a set `M` and `δ'` with 10 clauses:
  (1) `0 < δ'`, (2) `δ' ≤ 1/2`,
  (3) `∀ i, ((4 * m' i + 1 : ℕ) : ℝ) ≤ δ' * (N i : ℝ)`,
  (4) `A₀ ⊆ upperBox262 δ' N`,
  (5) `Set.InjOn (doubledPt264 N) ↑(cubeBox263 m')`,
  (6) `Set.InjOn (modMap262 N) ↑A₀`,
  (7) `∀ b ∈ cubeBox263 m', ∀ b' ∈ cubeBox263 m', v + b - b' ∈ M`,
  (8) `∀ z ∈ A₀, z ∈ M →
        rPlus262 (A₀.image (modMap262 N))
            (modMap262 N z + modMap262 N z) = rPlus262 A₀ (z + z)`,
  (9) `(A₀.image (modMap262 N)).card = A₀.card`,
  (10) `density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2`,
  with the SAME `v` in (7) and (10). Consumption site (verbatim
  `hRepair279`/`hRepair283` outputs feed
  `Sub349Ex73Adj.prop89_of_hRepairAdjusted275`): Sub385Capstone10
  lines 3955-4019 (outputs at lines 3956-3958, consumed at
  line 4018); the same site in Sub395Capstone12's `step277` chain.

## Two different `Ratio285`s — assignment correction

There are two distinct definitions both named `Ratio285`:

* **Sub392** (`Sub392Repair283.Ratio285`, lines 134-138): the
  restricted-average form used here,
  `density / 2^(r+2) ≤ (∑ a ∈ cubeBox263 m',
     mu2Exp285 m' A₀ (a + paperV265 δ N)) / |cubeBox263 m'|`.
* **Sub395** (`Sub395Capstone12.Ratio285`, lines 6043-6051): the
  card/transBox form of the field `hRatio285`,
  `density / 2 ≤ |A₀| / |transBox810 N (auxP277 δ N)|`.
  The site counterexample in the assignment
  (`Ns' = (3,5,7,11,13)`, `δ = 1/5120`, abs-ratio `0.4655 < 1/2`)
  is for **this Sub395 card form** at `auxP = 0`:
  `∏ Nᵢ/(Nᵢ+1) = 0.46549…` (report §3). It is not a statement
  about Sub392's restricted average.

Consequently the threshold in the assignment's parenthetical
cannot be taken literally for the verbatim field: Sub392's
`/2^(r+2)` ratio yields only the *amended* clause (10)
(`Repair283Amended285`, Sub392 lines 167-170), never the verbatim
`/2` clause (10) of `RepairAdjusted278`. This file therefore
delivers **both** forms, each modulo exactly its own ratio, at a
single centre `v = a + paperV265 δ N` with `a ∈ cubeBox263 m'`
(the restricted range, **not** the full `transBox810` range —
Sub392 `transBox_centre_not_midBox285` shows full-range centres
need not satisfy (7) into `midBox265 δ N`):

* `Ratio286` (§1): Sub392's restricted-average *form* with the
  verbatim-field threshold `density / 2`. Main theorem
  `hRepair283_discharge286` (§3): the verbatim 10 clauses
  (including (7) and (10) at the same `v`, and (8) at
  `M := midBox265 δ N`) modulo exactly `Ratio286`.
* `Ratio286Weak` (§1): Sub392's `Ratio285` **verbatim**
  (`density / 2^(r+2)`), proved `Iff`-equivalent to
  `Sub392Repair283.Ratio285`. Theorem
  `hRepair283_discharge286_amended` (§3): clauses (1)-(9)
  verbatim + amended (10) at the same single centre, modulo
  exactly `Ratio286Weak` (this is Sub392
  `hRepair283_discharge285` restated with the ratio named 286).
  `Ratio286 → Ratio286Weak` (`ratio286Weak_of_ratio286`).

## Centre choice and clause assembly

`v := a + paperV265 δ N`, `a ∈ cubeBox263 m'` selected by
averaging over the restricted range (`exists_centre286` /
Sub392 `exists_centre_amended285`, via Sub347
`exists_ge_avg810` + Sub360 `niceness3_of_expectation277`;
`paperV265 δ N = v810 δ N` definitionally, Sub392
`v810_N_eq_paperV285`). Clause (7) at this `v`:
Sub392 `hvmid_window285` — `v + b - b' = paperV + (a+b-b')`
with `a+b-b'` in the radius-`3m'` cube and
`paperV ± 3m' ⊆ midBox265 δ N` under `m' ≤ shrunkM265 δ N`
(this is the monotonicity content of Sub349
`hinj_at_adjusted275`/`hvmid_at_adjusted275`/
`adjusted_downstream275`, here at the shifted centre).
Clauses (1)-(6), (8), (9): Sub383 `repair278_split_discharge283`
at `(paperV265 δ N, midBox265 δ N)` (centre-independent or
`M`-only), reused verbatim. Clause (10): the selected `a`.

`Ratio286`/`Ratio286Weak` are **not** discharged from
`IsNice810` here: the restricted counting identity
`∑_{a ∈ cube(m')} μ₂(a + paperV) = |A₀|` is false for the
restricted range (full-range identity is Sub347
`sum_mu2_general_268` over `transBox810`), and the restricted
average can be `0` while `density > 0` for sets avoiding the
`paperV ± 3m'` window (report §2, with the small-coordinate
site analysis). The card form
`density / 2^(r+2) ≤ |A₀| / |cube(m')|` (Sub392 `card_ratio285`)
is proved in-tree but does not imply the average form.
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

namespace Erdos787Analytic.Sub396Repair283Full

/-! ## §1. The ratio hypotheses `Ratio286` (verbatim threshold)
and `Ratio286Weak` (Sub392 `Ratio285` verbatim) -/

/-- **Sub392's `Ratio285` verbatim** (restricted-average form):
`density / 2^(r+2) ≤ (∑ a ∈ cubeBox263 m',
  mu2Exp285 m' A₀ (a + paperV265 δ N)) / |cubeBox263 m'|`.
This is the exact remaining hypothesis of the *amended* discharge
(`hRepair283_discharge286_amended`). -/
def Ratio286Weak {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {δ : ℝ} {m' : Fin r → ℕ} : Prop :=
  density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
    ≤ (∑ a ∈ cubeBox263 m',
        Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
          (a + paperV265 δ N))
      / ((cubeBox263 m').card : ℝ)

/-- `Ratio286Weak` is definitionally Sub392's `Ratio285`. -/
theorem ratio286Weak_iff285 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ} :
    Ratio286Weak (N := N) (A₀ := A₀) (δ := δ) (m' := m')
      ↔ Erdos787Analytic.Sub392Repair283.Ratio285
          (N := N) (A₀ := A₀) (δ := δ) (m' := m') := by
  unfold Ratio286Weak Erdos787Analytic.Sub392Repair283.Ratio285
  exact Iff.rfl

/-- **Ratio hypothesis `Ratio286`** (the exact remaining hypothesis
of the verbatim discharge `hRepair283_discharge286`): Sub392's
restricted-average form with the verbatim-field threshold,
`density / 2 ≤ (∑ a ∈ cubeBox263 m',
  mu2Exp285 m' A₀ (a + paperV265 δ N)) / |cubeBox263 m'|`. -/
def Ratio286 {r : ℕ} {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {δ : ℝ} {m' : Fin r → ℕ} : Prop :=
  density261 A₀ (box261 N) / 2
    ≤ (∑ a ∈ cubeBox263 m',
        Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
          (a + paperV265 δ N))
      / ((cubeBox263 m').card : ℝ)

/-- The verbatim-field ratio implies Sub392's weak ratio
(`density / 2^(r+2) ≤ density / 2` since `density ≥ 0`). -/
theorem ratio286Weak_of_ratio286 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (h : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    Ratio286Weak (N := N) (A₀ := A₀) (δ := δ) (m' := m') := by
  have hdnn : (0 : ℝ) ≤ density261 A₀ (box261 N) :=
    density261_nonneg _ _
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ (r + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  unfold Ratio286 at h
  unfold Ratio286Weak
  exact le_trans (div_le_div_of_nonneg_left hdnn (by norm_num) h2le) h

/-! ## §2. Averaging centres at the restricted range -/

/-- **Averaging centre at the verbatim threshold**: `Ratio286`
gives some `a ∈ cubeBox263 m'` with verbatim niceness-(3)
(threshold `density / 2`) at centre `a + paperV265 δ N`.
Proof: Sub347 `exists_ge_avg810` over `cubeBox263 m'` +
Sub360 `niceness3_of_expectation277` (Sub392
`exists_centre_amended285` at `/2`). -/
theorem exists_centre286 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hratio : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ cubeBox263 m',
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  unfold Ratio286 at hratio
  obtain ⟨a, ha, havg⟩ :=
    Erdos787Analytic.Sub347Red810.exists_ge_avg810 (cubeBox263 m')
      (Erdos787Analytic.Sub360RepairAdj.cubeBox277_nonempty m')
      (fun a => Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
        (a + paperV265 δ N))
  have hμ : density261 A₀ (box261 N) / 2
      ≤ Erdos787Analytic.Sub392Repair283.mu2Exp285 m' A₀
          (a + paperV265 δ N) := le_trans hratio havg
  unfold Erdos787Analytic.Sub392Repair283.mu2Exp285 at hμ
  exact ⟨a, ha,
    Erdos787Analytic.Sub360RepairAdj.niceness3_of_expectation277 hμ⟩

/-- **Averaging centre at the amended threshold**: Sub392's
`exists_centre_amended285` (`density / 2^(r+2)`), restated with
`Ratio286Weak`. -/
theorem exists_centre286_amended {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hratio : Ratio286Weak (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ cubeBox263 m',
      density261 A₀ (box261 N) / (2 : ℝ) ^ (r + 2)
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + paperV265 δ N + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  Erdos787Analytic.Sub392Repair283.exists_centre_amended285
    (ratio286Weak_iff285.mp hratio)

/-- Centre form at `p := N` (Sub360 parametrisation): some
`a ∈ cubeBox263 m'` with verbatim niceness-(3) at
`v = a + v810 δ N` (`v810 δ N = paperV265 δ N` definitionally). -/
theorem exists_centre286_v810 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hratio : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
    ∃ a ∈ cubeBox263 m',
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if a + Erdos787Analytic.Sub347Red810.v810 δ N + b - b' ∈ A₀
              then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 := by
  obtain ⟨a, ha, ha10⟩ := exists_centre286 hratio
  refine ⟨a, ha, ?_⟩
  rw [Erdos787Analytic.Sub392Repair283.v810_N_eq_paperV285]
  exact ha10

/-! ## §3. Main discharges: verbatim field modulo `Ratio286`,
amended field modulo `Ratio286Weak` -/

/-- **`hRepair283_discharge286`**: the verbatim `hRepair283`
field body (`RepairAdjusted278` conclusions, 10 clauses at a
**single centre** `v := a + paperV265 δ N`,
`a ∈ cubeBox263 m'`, `M := midBox265 δ N`) under the bounded
site hypotheses `0 < δ ≤ 1/2`, `∀ i, 3 ≤ δ * (N i : ℝ)`,
`(r : ℝ) * δ ≤ 3 / 8`, `IsNice810 δ N A₀`,
`∀ i, m' i ≤ shrunkM265 δ N i`, modulo exactly `Ratio286`.
Assembly: clauses (1)-(6), (8), (9) from Sub383
`repair278_split_discharge283`; clause (7) at the shifted
centre from Sub392 `hvmid_window285`; clause (10) from
`exists_centre286`. -/
theorem hRepair283_discharge286 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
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
  obtain ⟨⟨δ', h1, h2, h3, h4⟩, h5, h6, _, h8, h9, _⟩ :=
    Erdos787Analytic.Sub383Repair278.repair278_split_discharge283
      hNice hm'le hδ0 hδle hlarge3 hrδ
  obtain ⟨a, ha, ha10⟩ := exists_centre286 hratio
  exact ⟨a + paperV265 δ N, midBox265 δ N, δ', h1, h2, h3, h4, h5, h6,
    Erdos787Analytic.Sub392Repair283.hvmid_window285 hδ0.le hlarge3
      hm'le ha, h8, h9, ha10⟩

/-- **Amended discharge** `hRepair283_discharge286_amended`:
clauses (1)-(9) verbatim at the single centre
`v := a + paperV265 δ N` and clause (10) amended to
`density / 2^(r+2)` (Sub392 `Repair283Amended285` form),
modulo exactly `Ratio286Weak` (Sub392 `Ratio285` verbatim).
This is Sub392 `hRepair283_discharge285`. -/
theorem hRepair283_discharge286_amended {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio286Weak (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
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
  Erdos787Analytic.Sub392Repair283.hRepair283_discharge285
    hδ0 hδle hlarge3 hrδ hNice hm'le (ratio286Weak_iff285.mp hratio)

/-- Field-antecedent (`0 ≤ δ`) form of the verbatim discharge:
`0 < δ` recovered from `hlarge3` at one coordinate `i0`
(Sub392 `hRepair283_field285` argument). The conclusion is the
verbatim `RepairAdjusted278` body at a single centre. -/
theorem hRepair283_field286 {r : ℕ} {N : Fin r → ℕ}
    {A₀ : Finset (Fin r → ℤ)} {δ : ℝ} {m' : Fin r → ℕ} (i0 : Fin r)
    (_hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 2)
    (hlarge3 : ∀ i, 3 ≤ δ * (N i : ℝ))
    (hrδ : (r : ℝ) * δ ≤ 3 / 8)
    (hNice : IsNice810 δ N A₀)
    (hm'le : ∀ i, m' i ≤ shrunkM265 δ N i)
    (hratio : Ratio286 (N := N) (A₀ := A₀) (δ := δ) (m' := m')) :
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
    · linarith
  exact hRepair283_discharge286 hδpos hδle hlarge3 hrδ hNice hm'le hratio

/-! ## §4. Site forms at `δ_nice = (1/512) / (2r₀)` -/

/-- **Site verbatim form** at `δ_nice = (1/512)/(2r₀)`, `r ≤ r₀`
(step280/step277 repair site: `Ns'` prime sides from the
Prop 8.10 outcome, `m'` from the Ex73 discharge Sub349
`hEx73_273_discharge_full275` at that `δ`): the `δ_nice` bounds
`0 < δ_nice ≤ 1/2`, `(r:ℝ) * δ_nice ≤ 3/8` are discharged by
Sub383 site lemmas; `hlarge3site` and `Ratio286` at `δ_nice`
are retained verbatim (see report §3: at small prime sides
`hlarge3site` already fails, since `δ_nice * Ns' i ≪ 3`). -/
theorem hRepair283_discharge286_at_site {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ))
    (hratio : Ratio286 (N := N) (A₀ := A₀)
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
      density261 A₀ (box261 N) / 2
        ≤ (∑ b ∈ cubeBox263 m', ∑ b' ∈ cubeBox263 m',
            if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
          / ((cubeBox263 m').card : ℝ) ^ 2 :=
  hRepair283_discharge286
    (Erdos787Analytic.Sub383Repair278.deltanice_pos283 hr0)
    (Erdos787Analytic.Sub383Repair278.deltanice_le283 hr0)
    hlarge3site
    (Erdos787Analytic.Sub383Repair278.r_deltanice_le283 hr0 hrle)
    hNice hm'le hratio

/-- **Site amended form** at `δ_nice`: clauses (1)-(9) verbatim +
amended (10) `density / 2^(r+2)`, modulo exactly `Ratio286Weak`
at `δ_nice` (plus retained `hlarge3site`). -/
theorem hRepair283_discharge286_amended_at_site {r0 r : ℕ} (hr0 : 0 < r0)
    (hrle : r ≤ r0) {N : Fin r → ℕ} {A₀ : Finset (Fin r → ℤ)}
    {m' : Fin r → ℕ}
    (hNice : IsNice810 ((1 / 512) / (2 * (r0 : ℝ))) N A₀)
    (hm'le : ∀ i, m' i
      ≤ shrunkM265 ((1 / 512) / (2 * (r0 : ℝ))) N i)
    (hlarge3site : ∀ i, 3 ≤ ((1 / 512) / (2 * (r0 : ℝ))) * (N i : ℝ))
    (hratio : Ratio286Weak (N := N) (A₀ := A₀)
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
  hRepair283_discharge286_amended
    (Erdos787Analytic.Sub383Repair278.deltanice_pos283 hr0)
    (Erdos787Analytic.Sub383Repair278.deltanice_le283 hr0)
    hlarge3site
    (Erdos787Analytic.Sub383Repair278.r_deltanice_le283 hr0 hrle)
    hNice hm'le hratio

end Erdos787Analytic.Sub396Repair283Full

#print axioms Erdos787Analytic.Sub396Repair283Full.ratio286Weak_iff285
#print axioms Erdos787Analytic.Sub396Repair283Full.ratio286Weak_of_ratio286
#print axioms Erdos787Analytic.Sub396Repair283Full.exists_centre286
#print axioms Erdos787Analytic.Sub396Repair283Full.exists_centre286_amended
#print axioms Erdos787Analytic.Sub396Repair283Full.exists_centre286_v810
#print axioms Erdos787Analytic.Sub396Repair283Full.hRepair283_discharge286
#print axioms Erdos787Analytic.Sub396Repair283Full.hRepair283_discharge286_amended
#print axioms Erdos787Analytic.Sub396Repair283Full.hRepair283_field286
#print axioms Erdos787Analytic.Sub396Repair283Full.hRepair283_discharge286_at_site
#print axioms Erdos787Analytic.Sub396Repair283Full.hRepair283_discharge286_amended_at_site
