import Erdos787Analytic.Sub307Prop810
import Erdos787Analytic.Sub301Ex73

/-!
# Sub268: discharge of `SmoothingInput810` + `AlignmentInput810` (Sub307)

Scratch only: `C:\Temp\opencode\sub268_smoothalign.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`.

Verbatim Sub307 definitions discharged here (Sub307Prop810.lean:496-514,
621-637): `v810 δ p i = ⌊(1/2+δ/2)(p i)⌋`, `m810 δ p i = ⌊δ(p i)/3⌋₊`,
`mu1_810`, `mu2_810`, `transBox810 Ns p = ∏[-p_i,N_i]`,
`SmoothingInput810`, `AlignmentInput810`
(`a+v810+b-b' ∈ upperSubBox810 δ a p` for `b,b' ∈ cubeBox263 (m810 δ p)`).

Findings (see report `sub268_smoothalign.md`):
* Smoothing: both translate averages are *exactly* `|A'|/|transBox|`
  (counting identities `sum_mu1_810_eq_268`, `sum_mu2_810_eq_268`;
  the μ₂ identity needs `2m_i ≤ v_i`, `v_i+2m_i ≤ p_i+1`). The
  `(1-ε/2)` lower bound then reduces to `∏ N_i/(N_i+p_i+1) ≥ 1-ε/2`,
  which needs the extra hypothesis `(p_i+1) ≤ δN_i` (counterexample
  to `p_i ≤ δN_i` alone in the report).
* Alignment: at Sub307's target `upperSubBox810` (relative lower edge
  `lo_i = ⌊2δp_i⌋₊+1 ≈ 2δp_i`), the paper constants *do* work for
  `δ ≤ 1/40`, `3 ≤ p_i` (`alignment810_268`). This is NOT Sub301's
  `hvmid` target `midBox265` (`[N/2, N/2+δN]`, false at paper constants
  by `Sub301Ex73.not_hvmid_paper265`); `v810 = paperV265` and
  `m810 = paperM265` as functions, but the target sets differ.
  The shrunk cube `mS810268 δ p = ⌊δp/12⌋₊ = shrunkM265 δ p` version
  (`alignment810_shrunk_268`) and the Sub301-form mid-box bounds
  (`midBox_bounds810_268`, `alignment_midBox810_268`) are also proved.
  `AlignmentInput810` quantified over *all* `p` is false (`p ≡ 0`,
  `not_forall_alignment810_268`), so Sub307's `∀ p` alignment
  hypothesis is unsatisfiable as stated; `prop810810268` below is
  Sub307's proof with the smoothing/alignment inputs required only
  for bounded (supplied) `p`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub301Ex73

namespace Erdos787Analytic.Sub315SmoothAlign

variable {r : ℕ}

/-! ## §A. Product bound `∏(1-c_i) ≥ 1 - Σ c_i` -/

theorem prod_one_sub_ge_268 {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    (∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) → 1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 - c i) := by
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s has ih =>
    intro hc
    have hca := hc a (Finset.mem_insert_self a s)
    have hcs : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1 :=
      fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have ih' := ih hcs
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have hsum0 : 0 ≤ ∑ i ∈ s, c i :=
      Finset.sum_nonneg fun i hi => (hcs i hi).1
    have hmul := mul_le_mul_of_nonneg_left ih' (show (0 : ℝ) ≤ 1 - c a by linarith [hca.2])
    have hexp : (1 - c a) * (1 - ∑ i ∈ s, c i)
        = 1 - (c a + ∑ i ∈ s, c i) + c a * (∑ i ∈ s, c i) := by ring
    linarith [hmul, hexp, mul_nonneg hca.1 hsum0]

/-! ## §B. Floor arithmetic at the paper constants (δ ≤ 1/40, n ≥ 3) -/

/-- Lower alignment bound: `lo ≤ v - 2m` at paper constants
(`lo = ⌊2δn⌋₊+1`, `v = ⌊(½+δ/2)n⌋`, `m = ⌊δn/3⌋₊`). For `n ≥ 5` this is
the real estimate `2 ≤ n(½ - 13δ/6)`; for `n ∈ {3,4}`, `m = 0`, `lo = 1`,
`v ≥ 1` directly. -/
theorem floor_lower_268 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 40) {n : ℕ}
    (hn : 3 ≤ n) :
    ((⌊2 * δ * (n : ℝ)⌋₊ + 1 : ℕ) : ℤ)
      ≤ ⌊(1 / 2 + δ / 2) * (n : ℝ)⌋ - 2 * ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℤ) := by
  by_cases hn5 : 5 ≤ n
  · have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hδn : δ * (n : ℝ) ≤ (n : ℝ) / 40 := by
      have h := mul_le_mul_of_nonneg_right hδle (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      linarith [h]
    have hδn0 : (0 : ℝ) ≤ δ * (n : ℝ) := mul_nonneg hδ0 (by positivity)
    have hf1 := Nat.floor_le (show (0 : ℝ) ≤ 2 * δ * (n : ℝ) from
      mul_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity))
    have hf2 := Int.lt_floor_add_one ((1 / 2 + δ / 2) * (n : ℝ))
    have hf3 := Nat.floor_le (show (0 : ℝ) ≤ δ * (n : ℝ) / 3 from
      div_nonneg (mul_nonneg hδ0 (by positivity)) (by norm_num))
    have hreal : (((⌊2 * δ * (n : ℝ)⌋₊ + 1 : ℕ) : ℤ) : ℝ)
        ≤ ((⌊(1 / 2 + δ / 2) * (n : ℝ)⌋
          - 2 * ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith [hf1, hf2, hf3, hδn, hnR, hδn0]
    exact_mod_cast hreal
  · have hn4 : n ≤ 4 := by omega
    have hδn : δ * (n : ℝ) ≤ 1 / 10 := by
      have h1 := mul_le_mul hδle (show (n : ℝ) ≤ 4 by exact_mod_cast hn4)
        (by positivity) (by norm_num)
      linarith [h1]
    have hm0 : ⌊δ * (n : ℝ) / 3⌋₊ = 0 := by
      have hmle : ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℝ) ≤ δ * (n : ℝ) / 3 :=
        Nat.floor_le (div_nonneg (mul_nonneg hδ0 (by positivity)) (by norm_num))
      have hltR : ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℝ) < 1 :=
        lt_of_le_of_lt hmle (by linarith [hδn])
      have hlt : ⌊δ * (n : ℝ) / 3⌋₊ < 1 := by exact_mod_cast hltR
      omega
    have hf0 : ⌊2 * δ * (n : ℝ)⌋₊ = 0 := by
      have hfle : ((⌊2 * δ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * δ * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity))
      have hltR : ((⌊2 * δ * (n : ℝ)⌋₊ : ℕ) : ℝ) < 1 :=
        lt_of_le_of_lt hfle (by linarith [hδn])
      have hlt : ⌊2 * δ * (n : ℝ)⌋₊ < 1 := by exact_mod_cast hltR
      omega
    have hv1 : (1 : ℤ) ≤ ⌊(1 / 2 + δ / 2) * (n : ℝ)⌋ := by
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hδn0 : (0 : ℝ) ≤ δ * (n : ℝ) := mul_nonneg hδ0 (by positivity)
      have h1r : (1 : ℝ) ≤ (1 / 2 + δ / 2) * (n : ℝ) := by linarith [hnR, hδn0]
      exact Int.le_floor.mpr (by exact_mod_cast h1r)
    rw [hm0, hf0]
    simpa using hv1

/-- Upper alignment bound: `v + 2m ≤ n` at paper constants. -/
theorem floor_upper_268 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 40) {n : ℕ} :
    ⌊(1 / 2 + δ / 2) * (n : ℝ)⌋ + 2 * ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℤ) ≤ (n : ℤ) := by
  have hδn : δ * (n : ℝ) ≤ (n : ℝ) / 40 := by
    have h := mul_le_mul_of_nonneg_right hδle (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    linarith [h]
  have hf1 := Int.floor_le ((1 / 2 + δ / 2) * (n : ℝ))
  have hf2 := Nat.floor_le (show (0 : ℝ) ≤ δ * (n : ℝ) / 3 from
    div_nonneg (mul_nonneg hδ0 (by positivity)) (by norm_num))
  have hreal : ((⌊(1 / 2 + δ / 2) * (n : ℝ)⌋
      + 2 * ((⌊δ * (n : ℝ) / 3⌋₊ : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((n : ℤ)) : ℝ) := by
    push_cast
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hf1, hf2, hδn, hn0]
  exact_mod_cast hreal

/-- `lo_i ≤ p_i + 1` for `δ ≤ 1/40` (needed for `mem_upper_iff810`). -/
theorem lo810_le_succ_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    ∀ i, lo810 δ p i ≤ p i + 1 := by
  intro i
  have hδn : δ * (p i : ℝ) ≤ (p i : ℝ) / 40 := by
    have h := mul_le_mul_of_nonneg_right hδle (show (0 : ℝ) ≤ (p i : ℝ) by positivity)
    linarith [h]
  have hf := Nat.floor_le (show (0 : ℝ) ≤ 2 * δ * (p i : ℝ) from
    mul_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity))
  have hreal : ((lo810 δ p i : ℕ) : ℝ) ≤ (((p i + 1 : ℕ)) : ℝ) := by
    unfold lo810
    push_cast
    have hp0 : (0 : ℝ) ≤ (p i : ℝ) := by positivity
    linarith [hf, hδn, hp0]
  exact_mod_cast hreal

/-- `lo_i ≤ p_i`, so the upper portion has positive side lengths. -/
theorem lo810_le_self_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    ∀ i, lo810 δ p i ≤ p i := by
  intro i
  have hδn : δ * (p i : ℝ) ≤ (p i : ℝ) / 40 := by
    have h := mul_le_mul_of_nonneg_right hδle (show (0 : ℝ) ≤ (p i : ℝ) by positivity)
    linarith [h]
  have hf := Nat.floor_le (show (0 : ℝ) ≤ 2 * δ * (p i : ℝ) from
    mul_nonneg (mul_nonneg (by norm_num) hδ0) (by positivity))
  have hreal : ((lo810 δ p i : ℕ) : ℝ) ≤ ((p i : ℕ) : ℝ) := by
    unfold lo810
    push_cast
    have hnR : (3 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp3 i
    linarith [hf, hδn, hnR]
  exact_mod_cast hreal

theorem upLen810_pos_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    ∀ i, 0 < upLen810 δ p i := by
  intro i
  have h := lo810_le_self_268 hδ0 hδle hp3 i
  unfold upLen810
  omega

/-- `2m_i ≤ v_i` (from `lo_i ≥ 1` and the lower alignment bound). -/
theorem two_m810_le_v810_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    ∀ i, 2 * ((m810 δ p i : ℕ) : ℤ) ≤ v810 δ p i := by
  intro i
  have hlow := floor_lower_268 hδ0 hδle (hp3 i) (n := p i)
  have h1 : (1 : ℤ) ≤ ((⌊2 * δ * (p i : ℝ)⌋₊ + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ ⌊2 * δ * (p i : ℝ)⌋₊ + 1 by omega)
  simp only [m810, v810]
  omega

/-- `v_i + 2m_i ≤ p_i + 1` (from the upper alignment bound). -/
theorem v810_add_two_m810_le_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    ∀ i, v810 δ p i + 2 * ((m810 δ p i : ℕ) : ℤ) ≤ (p i : ℤ) + 1 := by
  intro i
  have hup := floor_upper_268 hδ0 hδle (n := p i)
  simp only [m810, v810]
  omega

/-! ## §C. Alignment: paper cube, shrunk cube, and the Sub301 mid-box form -/

/-- Shrunk cube radius `m'_i = ⌊δp_i/12⌋₊` (Sub301 `shrunkM265 δ p`). -/
noncomputable def mS810268 (δ : ℝ) (p : Fin r → ℕ) : Fin r → ℕ :=
  fun i => ⌊δ * (p i : ℝ) / 12⌋₊

theorem mS810_le_m810_268 {δ : ℝ} (hδ0 : 0 ≤ δ) {p : Fin r → ℕ} :
    ∀ i, mS810268 δ p i ≤ m810 δ p i := by
  intro i
  simp only [mS810268, m810]
  apply Nat.le_floor
  calc ((⌊δ * (p i : ℝ) / 12⌋₊ : ℕ) : ℝ) ≤ δ * (p i : ℝ) / 12 :=
        Nat.floor_le (div_nonneg (mul_nonneg hδ0 (by positivity)) (by norm_num))
    _ ≤ δ * (p i : ℝ) / 3 := by
        linarith [mul_nonneg hδ0 (show (0 : ℝ) ≤ (p i : ℝ) by positivity)]

/-- **Alignment at paper constants for Sub307's upper sub-box**:
`a + v + b - b' ∈ U_a` for `b, b' ∈ cubeBox263 (m810 δ p)`, whenever
`0 ≤ δ ≤ 1/40` and `3 ≤ p_i`. (Sub307's `AlignmentInput810 δ p`.) -/
theorem alignment810_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    AlignmentInput810 δ p := by
  intro a b b' hb hb'
  rw [mem_upper_iff810 (lo810_le_succ_268 hδ0 hδle hp3)]
  intro i
  have hbI := (mem_cubeBox263.mp hb) i
  have hbI' := (mem_cubeBox263.mp hb') i
  have hlow_i : ((lo810 δ p i : ℕ) : ℤ)
      ≤ v810 δ p i - 2 * ((m810 δ p i : ℕ) : ℤ) := by
    have h := floor_lower_268 hδ0 hδle (hp3 i) (n := p i)
    simpa only [lo810, v810, m810] using h
  have hup_i : v810 δ p i + 2 * ((m810 δ p i : ℕ) : ℤ) ≤ ((p i : ℕ) : ℤ) := by
    have h := floor_upper_268 hδ0 hδle (n := p i)
    simpa only [v810, m810] using h
  simp only [Pi.add_apply, Pi.sub_apply]
  constructor <;> omega

/-- Shrunk-cube alignment input (corrected form, Sub301 radius). -/
def AlignmentInput810S268 (δ : ℝ) (p : Fin r → ℕ) : Prop :=
  ∀ (a : Fin r → ℤ) (b b' : Fin r → ℤ),
    b ∈ cubeBox263 (mS810268 δ p) → b' ∈ cubeBox263 (mS810268 δ p) →
    a + v810 δ p + b - b' ∈ upperSubBox810 δ a p

/-- **Shrunk alignment** `alignment810_shrunk`: follows from the paper
version by cube inclusion `mS810268 ≤ m810`. -/
theorem alignment810_shrunk_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i) :
    AlignmentInput810S268 δ p := by
  intro a b b' hb hb'
  have hle : ∀ i, ((mS810268 δ p i : ℕ) : ℤ) ≤ ((m810 δ p i : ℕ) : ℤ) :=
    fun i => by exact_mod_cast mS810_le_m810_268 hδ0 i
  have hb2 : b ∈ cubeBox263 (m810 δ p) := by
    rw [mem_cubeBox263]
    intro i
    have h1 := (mem_cubeBox263.mp hb) i
    have hlei := hle i
    constructor <;> omega
  have hb2' : b' ∈ cubeBox263 (m810 δ p) := by
    rw [mem_cubeBox263]
    intro i
    have h1 := (mem_cubeBox263.mp hb') i
    have hlei := hle i
    constructor <;> omega
  exact alignment810_268 hδ0 hδle hp3 a b b' hb2 hb2'

/-- The Sub301-form bounds at Prop810's centre `v810 = paperV265` and the
shrunk radius: `p_i/2 + 2m'_i ≤ v_i` and `v_i + 2m'_i ≤ p_i/2 + δp_i`
(needs `3 ≤ δp_i`, Sub301's `hlarge`). -/
theorem midBox_bounds810_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hlarge : ∀ i, 3 ≤ δ * (p i : ℝ)) :
    ∀ i, (p i : ℝ) / 2 + 2 * ((mS810268 δ p i : ℕ) : ℝ) ≤ ((v810 δ p i : ℤ) : ℝ)
      ∧ ((v810 δ p i : ℤ) : ℝ) + 2 * ((mS810268 δ p i : ℕ) : ℝ)
        ≤ (p i : ℝ) / 2 + δ * (p i : ℝ) := by
  intro i
  have hv := paperV265_bounds265 (n := p i) (δ := δ)
  have hmle : ((mS810268 δ p i : ℕ) : ℝ) ≤ δ * (p i : ℝ) / 12 := by
    simp only [mS810268]
    exact Nat.floor_le (div_nonneg (mul_nonneg hδ0 (by positivity)) (by norm_num))
  simp only [v810]
  constructor <;> linarith [hv.1, hv.2, hmle, hlarge i]

/-- Sub301's shrunk `hvmid` restated at `v810`/`mS810268`: the centre cube
lands in the mid-box `midBox265 δ p`. This is the downstream-compatible
form used by `Sub301Ex73.havg_of_niceness34_shrunk265`; note its target
(mid-box) differs from `AlignmentInput810`'s target (upper sub-box). -/
theorem alignment_midBox810_268 {δ : ℝ} {p : Fin r → ℕ} (hδ0 : 0 ≤ δ)
    (hlarge : ∀ i, 3 ≤ δ * (p i : ℝ)) :
    ∀ b ∈ cubeBox263 (mS810268 δ p), ∀ b' ∈ cubeBox263 (mS810268 δ p),
      v810 δ p + b - b' ∈ midBox265 δ p := by
  intro b hb b' hb'
  have h := Sub301Ex73.hvmid_shrunk265 (δ := δ) (N := p) hδ0 hlarge b hb b' hb'
  have hv_eq : v810 δ p = paperV265 δ p := rfl
  rw [hv_eq]
  exact h

/-- Sub307's `halign` hypothesis `∀ p, AlignmentInput810 δ p` is
unsatisfiable: at `p ≡ 0` the upper sub-box is empty (any `upLen_i = 0`,
needs `r ≥ 1`) while `b = b' = 0` are in the cube. -/
theorem not_forall_alignment810_268 (hr : 0 < r) (δ : ℝ) :
    ¬ ∀ p : Fin r → ℕ, AlignmentInput810 δ p := by
  intro h
  have hmem := h (fun _ => 0) 0 0 0
    (by rw [mem_cubeBox263]; intro i; simp [m810])
    (by rw [mem_cubeBox263]; intro i; simp [m810])
  unfold upperSubBox810 at hmem
  obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hmem
  rw [mem_box261] at hy
  obtain ⟨h1, h2⟩ := hy ⟨0, hr⟩
  simp [upLen810, lo810] at h2
  omega

/-! ## §D. Translate counting: exact averages of `μ₁''` and `μ₂''` -/

theorem mem_trans810_268 {Ns p : Fin r → ℕ} {a : Fin r → ℤ} :
    a ∈ transBox810 Ns p ↔ ∀ i, -(p i : ℤ) ≤ a i ∧ a i ≤ (Ns i : ℤ) := by
  simp [transBox810, Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_trans810_real_268 {Ns p : Fin r → ℕ} :
    ((transBox810 Ns p).card : ℝ) = ∏ i, ((Ns i : ℝ) + (p i : ℝ) + 1) := by
  unfold transBox810
  rw [Fintype.card_piFinset]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  have heq : (Ns i : ℤ) + 1 - (-(p i : ℤ)) = (((Ns i + p i + 1 : ℕ)) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]
  push_cast
  ring

theorem lo810_ge_one_268 {δ : ℝ} {p : Fin r → ℕ} :
    ∀ i, (1 : ℤ) ≤ ((lo810 δ p i : ℕ) : ℤ) := by
  intro i
  simp only [lo810]
  omega

/-- **μ₁ translate-counting identity**: `Σ_{a∈T} μ₁''(a) = |A'|`.
For each `x ∈ box Ns`, the translates `a ∈ ∏[-p_i,N_i]` with
`x ∈ U_a` are exactly `a_i ∈ [x_i-p_i, x_i-lo_i]`, `∏ upLen_i = |U_a|`
many (the interval lies inside `[-p_i, N_i]` since `1 ≤ x_i ≤ N_i`). -/
theorem sum_mu1_810_eq_268 {δ : ℝ} {Ns p : Fin r → ℕ}
    {A' : Finset (Fin r → ℤ)} (hA' : A' ⊆ box261 Ns)
    (hlo : ∀ i, lo810 δ p i ≤ p i + 1) (hup : ∀ i, 0 < upLen810 δ p i) :
    ∑ a ∈ transBox810 Ns p, mu1_810 δ A' a p = (A'.card : ℝ) := by
  classical
  have hU : ∀ a : Fin r → ℤ,
      ((upperSubBox810 δ a p).card : ℝ) = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
    intro a
    rw [card_upperSubBox810]
    push_cast
    rfl
  have hUpos : (0 : ℝ) < ∏ i, ((upLen810 δ p i : ℕ) : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hup i)
  have hterm : ∀ a : Fin r → ℤ, mu1_810 δ A' a p
      = ((A' ∩ upperSubBox810 δ a p).card : ℝ)
        / ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
    intro a
    unfold mu1_810 density261
    rw [hU a]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_div]
  have hswap : (∑ a ∈ transBox810 Ns p,
        ((A' ∩ upperSubBox810 δ a p).card : ℝ))
      = (A'.card : ℝ) * ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
    have h1 : ∀ a : Fin r → ℤ, ((A' ∩ upperSubBox810 δ a p).card : ℝ)
        = ∑ x ∈ A', (if x ∈ upperSubBox810 δ a p then (1 : ℝ) else 0) := by
      intro a
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_comm]
    have hinner : ∀ x ∈ A',
        (∑ a ∈ transBox810 Ns p,
          (if x ∈ upperSubBox810 δ a p then (1 : ℝ) else 0))
          = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      intro x hx
      have hxbox := (mem_box261 _ _).mp (hA' hx)
      have hfilter_eq : (transBox810 Ns p).filter
            (fun a => x ∈ upperSubBox810 δ a p)
          = Fintype.piFinset (fun i =>
            Finset.Icc (x i - (p i : ℤ)) (x i - ((lo810 δ p i : ℕ) : ℤ))) := by
        ext a
        simp only [Finset.mem_filter, mem_trans810_268, Fintype.mem_piFinset,
          Finset.mem_Icc, mem_upper_iff810 hlo]
        constructor
        · intro h i
          have hh := h.2 i
          constructor <;> omega
        · intro h
          constructor
          · intro i
            have hxi := hxbox i
            have hh := h i
            have hlo1 := lo810_ge_one_268 (δ := δ) (p := p) i
            constructor <;> omega
          · intro i
            have hh := h i
            constructor <;> omega
      calc (∑ a ∈ transBox810 Ns p,
              (if x ∈ upperSubBox810 δ a p then (1 : ℝ) else 0))
          = (((transBox810 Ns p).filter
              (fun a => x ∈ upperSubBox810 δ a p)).card : ℝ) := Finset.sum_boole _ _
        _ = ((Fintype.piFinset (fun i =>
              Finset.Icc (x i - (p i : ℤ))
                (x i - ((lo810 δ p i : ℕ) : ℤ)))).card : ℝ) := by rw [hfilter_eq]
        _ = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
            rw [Fintype.card_piFinset]
            push_cast
            apply Finset.prod_congr rfl
            intro i _
            rw [Int.card_Icc]
            have heq : x i - ((lo810 δ p i : ℕ) : ℤ) + 1 - (x i - (p i : ℤ))
                = ((upLen810 δ p i : ℕ) : ℤ) := by
              unfold upLen810
              rw [Nat.cast_sub (hlo i)]
              push_cast
              ring
            rw [heq, Int.toNat_natCast]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  exact mul_div_cancel_right₀ _ (ne_of_gt hUpos)

/-- **μ₂ translate-counting identity, general cube radius `mm`**:
`Σ_{a∈T} 𝔼_{b,b'∈cube(mm)} 𝟙_{A'}(a+v+b-b') = |A'|`, provided
`2mm_i ≤ v_i` and `v_i + 2mm_i ≤ p_i + 1` coordinatewise (so the
preimage of every `x ∈ A'` under `a ↦ a+v+b-b'` lies in `T`). -/
theorem sum_mu2_general_268 {δ : ℝ} {Ns p mm : Fin r → ℕ}
    {A' : Finset (Fin r → ℤ)} (hA' : A' ⊆ box261 Ns)
    (hmv1 : ∀ i, 2 * ((mm i : ℕ) : ℤ) ≤ v810 δ p i)
    (hmv2 : ∀ i, v810 δ p i + 2 * ((mm i : ℕ) : ℤ) ≤ (p i : ℤ) + 1) :
    ∑ a ∈ transBox810 Ns p,
        (((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
          * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
              (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0))
      = (A'.card : ℝ) := by
  classical
  have hBpos : (0 : ℝ) < ((cubeBox263 mm).card : ℝ) := by
    have hne : (cubeBox263 mm).Nonempty := by
      refine ⟨0, ?_⟩
      rw [mem_cubeBox263]
      intro i
      simp
    exact_mod_cast Finset.card_pos.mpr hne
  have hCne : ((cubeBox263 mm).card : ℝ) ≠ 0 := ne_of_gt hBpos
  have hinner : ∀ b ∈ cubeBox263 mm, ∀ b' ∈ cubeBox263 mm,
      (∑ a ∈ transBox810 Ns p,
        (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0)) = (A'.card : ℝ) := by
    intro b hb b' hb'
    have hbI := mem_cubeBox263.mp hb
    have hbI' := mem_cubeBox263.mp hb'
    have hcbij : ((transBox810 Ns p).filter
          (fun a => a + v810 δ p + b - b' ∈ A')).card = A'.card := by
      apply Finset.card_bij (fun a _ => a + v810 δ p + b - b')
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a1 _ a2 _ h
        linear_combination h
      · intro x hx
        refine ⟨x - v810 δ p - b + b', ?_, by abel⟩
        rw [Finset.mem_filter]
        constructor
        · rw [mem_trans810_268]
          intro i
          have hxbox := ((mem_box261 _ _).mp (hA' hx)) i
          have hbi := hbI i
          have hb'i := hbI' i
          have h1 := hmv1 i
          have h2 := hmv2 i
          simp only [Pi.add_apply, Pi.sub_apply]
          constructor <;> omega
        · have heq : (x - v810 δ p - b + b') + v810 δ p + b - b' = x := by abel
          rw [heq]
          exact hx
    calc (∑ a ∈ transBox810 Ns p,
            (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0))
        = (((transBox810 Ns p).filter
            (fun a => a + v810 δ p + b - b' ∈ A')).card : ℝ) := Finset.sum_boole _ _
      _ = (A'.card : ℝ) := by exact_mod_cast hcbij
  have hsum : (∑ a ∈ transBox810 Ns p, ∑ b ∈ cubeBox263 mm,
        ∑ b' ∈ cubeBox263 mm,
          (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0))
      = ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
          ∑ a ∈ transBox810 Ns p,
            (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_comm
  calc (∑ a ∈ transBox810 Ns p,
          (((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
            * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
                (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0)))
      = ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
          * ∑ a ∈ transBox810 Ns p, ∑ b ∈ cubeBox263 mm,
              ∑ b' ∈ cubeBox263 mm,
                (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]
    _ = ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
          * ∑ b ∈ cubeBox263 mm, ∑ b' ∈ cubeBox263 mm,
              ∑ a ∈ transBox810 Ns p,
                (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0) := by
        rw [hsum]
    _ = ((cubeBox263 mm).card : ℝ)⁻¹ * ((cubeBox263 mm).card : ℝ)⁻¹
          * ∑ _b ∈ cubeBox263 mm, ∑ _b' ∈ cubeBox263 mm, (A'.card : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun b hb =>
          Finset.sum_congr rfl fun b' hb' => hinner b hb b' hb'
    _ = (A'.card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp [hCne]

/-- μ₂ identity at the paper cube (`mu2_810`). -/
theorem sum_mu2_810_eq_268 {δ : ℝ} {Ns p : Fin r → ℕ}
    {A' : Finset (Fin r → ℤ)} (hA' : A' ⊆ box261 Ns)
    (hmv1 : ∀ i, 2 * ((m810 δ p i : ℕ) : ℤ) ≤ v810 δ p i)
    (hmv2 : ∀ i, v810 δ p i + 2 * ((m810 δ p i : ℕ) : ℤ) ≤ (p i : ℤ) + 1) :
    ∑ a ∈ transBox810 Ns p, mu2_810 δ A' a p = (A'.card : ℝ) := by
  simp only [mu2_810]
  exact sum_mu2_general_268 hA' hmv1 hmv2

/-- μ₂ at the shrunk cube. -/
noncomputable def mu2S810268 (δ : ℝ) (A' : Finset (Fin r → ℤ)) (a : Fin r → ℤ)
    (p : Fin r → ℕ) : ℝ :=
  ((cubeBox263 (mS810268 δ p)).card : ℝ)⁻¹
    * ((cubeBox263 (mS810268 δ p)).card : ℝ)⁻¹
    * ∑ b ∈ cubeBox263 (mS810268 δ p), ∑ b' ∈ cubeBox263 (mS810268 δ p),
        (if a + v810 δ p + b - b' ∈ A' then (1 : ℝ) else 0)

/-- μ₂ identity at the shrunk cube. -/
theorem sum_mu2S_268 {δ : ℝ} {Ns p : Fin r → ℕ}
    {A' : Finset (Fin r → ℤ)} (hA' : A' ⊆ box261 Ns)
    (hmv1 : ∀ i, 2 * ((mS810268 δ p i : ℕ) : ℤ) ≤ v810 δ p i)
    (hmv2 : ∀ i, v810 δ p i + 2 * ((mS810268 δ p i : ℕ) : ℤ) ≤ (p i : ℤ) + 1) :
    ∑ a ∈ transBox810 Ns p, mu2S810268 δ A' a p = (A'.card : ℝ) := by
  simp only [mu2S810268]
  exact sum_mu2_general_268 hA' hmv1 hmv2

/-- Shrunk-cube smoothing input (μ₂ replaced by `mu2S810268`). -/
def SmoothingInput810S268 (δ ε : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
    (p : Fin r → ℕ) : Prop :=
  ∀ A' ⊆ A,
    (1 - ε / 2) * density261 A' (box261 Ns)
        ≤ (∑ a ∈ transBox810 Ns p, mu1_810 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)
      ∧ (1 - ε / 2) * density261 A' (box261 Ns)
        ≤ (∑ a ∈ transBox810 Ns p, mu2S810268 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)

/-! ## §E. From exact identities to the `(1-ε/2)` lower bound -/

/-- `∏ N_i/(N_i+p_i+1) ≥ 1-ε/2` under `(p_i+1) ≤ δN_i` and `rδ = ε/2`. -/
theorem prod_ratio_ge_268 {δ ε : ℝ} {Ns p : Fin r → ℕ}
    (hN : ∀ i, 0 < Ns i) (hpsucc : ∀ i, (p i : ℝ) + 1 ≤ δ * (Ns i : ℝ))
    (hεrel : (r : ℝ) * δ = ε / 2) :
    1 - ε / 2 ≤ ∏ i, (Ns i : ℝ) / ((Ns i : ℝ) + (p i : ℝ) + 1) := by
  set c : Fin r → ℝ := fun i => ((p i : ℝ) + 1) / ((Ns i : ℝ) + (p i : ℝ) + 1) with hcdef
  have hNposR : ∀ i, (0 : ℝ) < (Ns i : ℝ) := fun i => by exact_mod_cast hN i
  have hc01 : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ c i ∧ c i ≤ 1 := by
    intro i _
    have hD : (0 : ℝ) < (Ns i : ℝ) + (p i : ℝ) + 1 := by
      have hp0 : (0 : ℝ) ≤ (p i : ℝ) := by positivity
      linarith [hNposR i, hp0]
    refine ⟨?_, ?_⟩
    · apply div_nonneg _ hD.le
      positivity
    · rw [hcdef]
      simp only []
      rw [div_le_one hD]
      linarith [hNposR i, show (0 : ℝ) ≤ (p i : ℝ) from by positivity]
  have hprod_eq : ∏ i ∈ (Finset.univ : Finset (Fin r)), (1 - c i)
      = ∏ i, (Ns i : ℝ) / ((Ns i : ℝ) + (p i : ℝ) + 1) := by
    apply Finset.prod_congr rfl
    intro i _
    have hDne : ((Ns i : ℝ) + (p i : ℝ) + 1) ≠ 0 := by
      have hp0 : (0 : ℝ) ≤ (p i : ℝ) := by positivity
      have hD : (0 : ℝ) < (Ns i : ℝ) + (p i : ℝ) + 1 := by linarith [hNposR i, hp0]
      exact ne_of_gt hD
    rw [hcdef]
    simp only []
    rw [eq_div_iff hDne, sub_mul, one_mul, div_mul_cancel₀ _ hDne]
    ring
  have hsumc : ∑ i, c i ≤ ε / 2 := by
    calc (∑ i, c i) ≤ ∑ i, ((p i : ℝ) + 1) / (Ns i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [hcdef]
          simp only []
          apply div_le_div_of_nonneg_left (by positivity) (hNposR i)
          have hp0 : (0 : ℝ) ≤ (p i : ℝ) := by positivity
          linarith [hp0]
      _ ≤ ∑ _i : Fin r, δ := by
          apply Finset.sum_le_sum
          intro i _
          rw [div_le_iff₀ (hNposR i)]
          exact hpsucc i
      _ = (r : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ε / 2 := hεrel
  have hprod := prod_one_sub_ge_268 (Finset.univ : Finset (Fin r)) c hc01
  rw [hprod_eq] at hprod
  linarith [hprod, hsumc]

/-- **Smoothing discharged** (paper μ₂ and shrunk μ₂S forms): both
translate averages equal `|A'|/|transBox|`, and
`∏ N_i/(N_i+p_i+1) ≥ 1-ε/2` under `(p_i+1) ≤ δN_i`, `rδ = ε/2`.
Hypotheses: `A ⊆ box261 Ns`, `0 < N_i`, `0 ≤ δ ≤ 1/40`, `3 ≤ p_i`. -/
theorem smoothing810_268 {δ ε : ℝ} {Ns p : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hA : A ⊆ box261 Ns) (hN : ∀ i, 0 < Ns i) (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ 1 / 40) (hp3 : ∀ i, 3 ≤ p i)
    (hpsucc : ∀ i, (p i : ℝ) + 1 ≤ δ * (Ns i : ℝ))
    (hεrel : (r : ℝ) * δ = ε / 2) :
    SmoothingInput810 δ ε Ns A p ∧ SmoothingInput810S268 δ ε Ns A p := by
  have hlo := lo810_le_succ_268 hδ0 hδle hp3 (p := p)
  have hup := upLen810_pos_268 hδ0 hδle hp3 (p := p)
  have hmv1 := two_m810_le_v810_268 hδ0 hδle hp3 (p := p)
  have hmv2 := v810_add_two_m810_le_268 hδ0 hδle hp3 (p := p)
  have hmv1S : ∀ i, 2 * ((mS810268 δ p i : ℕ) : ℤ) ≤ v810 δ p i := by
    intro i
    have hle : ((mS810268 δ p i : ℕ) : ℤ) ≤ ((m810 δ p i : ℕ) : ℤ) := by
      exact_mod_cast mS810_le_m810_268 hδ0 i
    have h := hmv1 i
    omega
  have hmv2S : ∀ i, v810 δ p i + 2 * ((mS810268 δ p i : ℕ) : ℤ) ≤ (p i : ℤ) + 1 := by
    intro i
    have hle : ((mS810268 δ p i : ℕ) : ℤ) ≤ ((m810 δ p i : ℕ) : ℤ) := by
      exact_mod_cast mS810_le_m810_268 hδ0 i
    have h := hmv2 i
    omega
  have hboxpos : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hN i)
  have hTpos : (0 : ℝ) < ((transBox810 Ns p).card : ℝ) := by
    rw [card_trans810_real_268]
    apply Finset.prod_pos
    intro i _
    have hNi : (0 : ℝ) < (Ns i : ℝ) := by exact_mod_cast hN i
    have hpi : (0 : ℝ) ≤ (p i : ℝ) := by positivity
    linarith
  have hratio : 1 - ε / 2
      ≤ ((box261 Ns).card : ℝ) / ((transBox810 Ns p).card : ℝ) := by
    have hpr := prod_ratio_ge_268 hN hpsucc hεrel (δ := δ) (ε := ε) (Ns := Ns) (p := p)
    rw [Finset.prod_div_distrib] at hpr
    rw [card_box261, card_trans810_real_268]
    push_cast
    exact hpr
  have hbound : ∀ A' ⊆ A, (1 - ε / 2) * density261 A' (box261 Ns)
      ≤ (A'.card : ℝ) / ((transBox810 Ns p).card : ℝ) := by
    intro A' hA'
    have hdensnn : 0 ≤ density261 A' (box261 Ns) := density261_nonneg _ _
    have hident : (A'.card : ℝ) / ((transBox810 Ns p).card : ℝ)
        = density261 A' (box261 Ns)
          * (((box261 Ns).card : ℝ) / ((transBox810 Ns p).card : ℝ)) := by
      unfold density261
      rw [div_mul_div_comm,
        mul_comm ((A'.card : ℝ)) (((box261 Ns).card : ℝ)),
        mul_div_mul_left _ _ (ne_of_gt hboxpos)]
    rw [hident]
    calc (1 - ε / 2) * density261 A' (box261 Ns)
        ≤ (((box261 Ns).card : ℝ) / ((transBox810 Ns p).card : ℝ))
          * density261 A' (box261 Ns) :=
          mul_le_mul_of_nonneg_right hratio hdensnn
      _ = density261 A' (box261 Ns)
          * (((box261 Ns).card : ℝ) / ((transBox810 Ns p).card : ℝ)) := mul_comm _ _
  have havg1 : ∀ A' ⊆ A,
      (∑ a ∈ transBox810 Ns p, mu1_810 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)
        = (A'.card : ℝ) / ((transBox810 Ns p).card : ℝ) := by
    intro A' hA'
    rw [sum_mu1_810_eq_268 (hA'.trans hA) hlo hup]
  have havg2 : ∀ A' ⊆ A,
      (∑ a ∈ transBox810 Ns p, mu2_810 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)
        = (A'.card : ℝ) / ((transBox810 Ns p).card : ℝ) := by
    intro A' hA'
    rw [sum_mu2_810_eq_268 (hA'.trans hA) hmv1 hmv2]
  have havg2S : ∀ A' ⊆ A,
      (∑ a ∈ transBox810 Ns p, mu2S810268 δ A' a p)
          / ((transBox810 Ns p).card : ℝ)
        = (A'.card : ℝ) / ((transBox810 Ns p).card : ℝ) := by
    intro A' hA'
    rw [sum_mu2S_268 (hA'.trans hA) hmv1S hmv2S]
  refine ⟨fun A' hA' => ?_, fun A' hA' => ?_⟩
  · exact ⟨by rw [havg1 A' hA']; exact hbound A' hA',
      by rw [havg2 A' hA']; exact hbound A' hA'⟩
  · exact ⟨by rw [havg1 A' hA']; exact hbound A' hA',
      by rw [havg2S A' hA']; exact hbound A' hA'⟩


/-! ## §F. Prop 8.10 with supplied-`p` inputs only
(Sub307 `prop810810` proof verbatim, except: the alignment input is
required only for `p` in the prime-supply range (Sub307's `∀ p`
form is unsatisfiable, `not_forall_alignment810_268`), and
`factor_nice810` is qualified to Sub307's version.) -/

set_option maxHeartbeats 3200000 in
/-- **Prop 8.10** (KM `obtaining-nice-config`), in Sub294's exact
outcome form `Prop810Outcome810`, with `Cprog, Csize` chosen depending
on `ε` (paper footnote), under `2 ≤ r` (see header: the Sub294 form is
false at `r = 1`), the prime-supply input, the one-sided smoothing
input, and the middle-slice alignment input. -/
theorem prop810810268 {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hprime : PrimeSupply810 (ε / (2 * (r : ℝ))) Ns)
    (hsmooth : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ)) →
      SmoothingInput810 (ε / (2 * (r : ℝ))) ε Ns A p)
    (halign : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ)) →
      AlignmentInput810 (ε / (2 * (r : ℝ))) p) :
    ∃ Cprog Csize : ℝ, 0 ≤ Cprog ∧ 0 ≤ Csize
      ∧ Prop810Outcome810 Ns A ε Cprog Csize := by
  classical
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have hε2le : ε ^ 2 ≤ 1 := by
    have h := mul_le_mul hε1 hε1 hε0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [h]
  have hlog24 : (0 : ℝ) ≤ Real.logb 2 (24 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  have hlog8 : (0 : ℝ) ≤ Real.logb 2 (8 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr (by linarith))
  have hlog256 : (0 : ℝ) ≤ Real.logb 2 (256 / ε ^ 2) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le]))
  set Cp : ℝ := 2 + Real.logb 2 (256 / ε ^ 2) with hCpdef
  set Cs : ℝ := 3 + Real.logb 2 (24 / ε ^ 2) + Real.logb 2 (8 / ε) with hCsdef
  refine ⟨Cp, Cs, by rw [hCpdef]; linarith [hlog256],
    by rw [hCsdef]; linarith [hlog24, hlog8], ?_⟩
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    -- abbreviations and basic bounds
    set δ : ℝ := ε / (2 * (r : ℝ)) with hδdef
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hδpos : 0 < δ := by
      rw [hδdef]
      positivity
    have hδle : δ ≤ 1 / 40 := by
      rw [hδdef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
      linarith [hε1, hr2]
    have hδhalf : δ / 2 = ε / (4 * (r : ℝ)) := by
      rw [hδdef]
      field_simp
      ring
    have hNpos : ∀ i, 0 < Ns i := by
      obtain ⟨a0, ha0⟩ := hAne
      have h := hA ha0
      rw [mem_box261] at h
      intro i
      have hi1 := (h i).1
      have hi2 := (h i).2
      omega
    obtain ⟨p, hpinj, hp⟩ := hprime
    have hpbound : ∀ i, δ * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ δ * (Ns i : ℝ) :=
      fun i => ⟨(hp i).2.2.1, (hp i).2.2.2⟩
    have hppos : ∀ i, 0 < (p i : ℝ) := by
      intro i
      exact_mod_cast (hp i).1.pos
    set Apr : Finset (Fin r → ℤ) := prune810 A ε with hAprdef
    set μ : ℝ := density261 A (box261 Ns) with hμdef
    set μ' : ℝ := density261 Apr (box261 Ns) with hμ'def
    have hboxposR : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
      rw [card_box261]
      exact_mod_cast Finset.prod_pos (fun i _ => hNpos i)
    have hμpos : 0 < μ := by
      rw [hμdef]
      unfold density261
      exact div_pos (by exact_mod_cast Finset.card_pos.mpr hAne) hboxposR
    have hμnn : 0 ≤ μ := hμpos.le
    have hμ'nn : 0 ≤ μ' := density261_nonneg _ _
    have hprune_card : (1 - ε / 4) * (A.card : ℝ) ≤ (Apr.card : ℝ) := by
      have h := prune_card_ge810 hε0 hAne
      rwa [← hAprdef] at h
    have hμ'ge : (1 - ε / 4) * μ ≤ μ' := by
      rw [hμdef, hμ'def]
      unfold density261
      rw [← mul_div_assoc]
      gcongr
    have hμ'pos : 0 < μ' := by
      have h1 : (0 : ℝ) < (1 - ε / 4) * μ :=
        mul_pos (by linarith) hμpos
      linarith [hμ'ge]
    -- factor `μ ≤ (1+ε)μ'` (used in both increment branches)
    have hfac1 : (1 : ℝ) ≤ (1 + ε) * (1 - ε / 4) :=
      le_trans (by linarith) (factor_increment810 hε0.le (by linarith))
    have hμleμ' : μ ≤ (1 + ε) * μ' := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ ((1 + ε) * (1 - ε / 4)) * μ :=
            mul_le_mul_of_nonneg_right hfac1 hμnn
        _ = (1 + ε) * ((1 - ε / 4) * μ) := by ring
        _ ≤ (1 + ε) * μ' :=
            mul_le_mul_of_nonneg_left hμ'ge (by linarith)
    -- products
    have hboxNsR : ((box261 Ns).card : ℝ) = ∏ i, (Ns i : ℝ) := by
      rw [card_box261]
      push_cast
      rfl
    have hprodNspos : (0 : ℝ) < ∏ i, (Ns i : ℝ) :=
      Finset.prod_pos (fun i _ => by exact_mod_cast hNpos i)
    have hprod_p_ge : (δ / 2) ^ r * (∏ i, (Ns i : ℝ)) ≤ ∏ i, (p i : ℝ) := by
      have h1 : ∏ i, (δ * (Ns i : ℝ) / 2) ≤ ∏ i, (p i : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => by positivity) (fun i _ => (hpbound i).1)
      have h2 : (∏ i, (δ * (Ns i : ℝ) / 2))
          = (δ / 2) ^ r * ∏ i, (Ns i : ℝ) := by
        have h3 : ∀ i : Fin r, δ * (Ns i : ℝ) / 2 = (δ / 2) * (Ns i : ℝ) :=
          fun i => by ring
        rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rwa [h2] at h1
    have hAcard_eq : (A.card : ℝ) = μ * ∏ i, (Ns i : ℝ) := by
      rw [hμdef]
      unfold density261
      rw [hboxNsR, div_mul_cancel₀ _ (ne_of_gt hprodNspos)]
    have hAcardnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    -- upper-portion lengths
    have hflp : ∀ i, (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ 2 * δ * (p i : ℝ) :=
      fun i => Nat.floor_le (by positivity)
    have hlo_le : ∀ i, lo810 δ p i ≤ p i + 1 := by
      intro i
      have hle2 : 2 * δ * (p i : ℝ) ≤ (p i : ℝ) := by
        calc 2 * δ * (p i : ℝ) ≤ 1 * (p i : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith [hδle]) (by positivity)
          _ = (p i : ℝ) := one_mul _
      have hle : (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) ≤ (p i : ℝ) :=
        le_trans (hflp i) hle2
      have hnat : ⌊2 * δ * (p i : ℝ)⌋₊ ≤ p i := by exact_mod_cast hle
      unfold lo810
      omega
    have hup_ge : ∀ i, (1 - 2 * δ) * (p i : ℝ)
        ≤ ((upLen810 δ p i : ℕ) : ℝ) := by
      intro i
      have hcast : ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hloR : ((lo810 δ p i : ℕ) : ℝ)
          = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
        unfold lo810
        push_cast
        ring
      rw [hcast, hloR]
      have h := hflp i
      linarith
    have hup_pos : ∀ i, 0 < upLen810 δ p i := by
      intro i
      have hpos : (0 : ℝ) < (1 - 2 * δ) * (p i : ℝ) :=
        mul_pos (by linarith [hδle]) (hppos i)
      have h : (0 : ℝ) < ((upLen810 δ p i : ℕ) : ℝ) :=
        lt_of_lt_of_le hpos (hup_ge i)
      exact_mod_cast h
    have hUcardR : ∀ a : Fin r → ℤ,
        ((upperSubBox810 δ a p).card : ℝ)
          = ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      intro a
      rw [card_upperSubBox810]
      push_cast
      rfl
    have hPcardR : ∀ a : Fin r → ℤ,
        ((subBox810 a p).card : ℝ) = ∏ i, (p i : ℝ) := by
      intro a
      rw [card_subBox810]
      push_cast
      rfl
    have hprod_p_pos : (0 : ℝ) < ∏ i, (p i : ℝ) :=
      Finset.prod_pos (fun i _ => hppos i)
    have hUP_ratio_ge : (1 - ε) * (∏ i, (p i : ℝ))
        ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
      have h1 : ∏ i, ((1 - 2 * δ) * (p i : ℝ))
          ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (by linarith [hδle]) (by positivity))
          (fun i _ => hup_ge i)
      have h2 : (∏ i, ((1 - 2 * δ) * (p i : ℝ)))
          = (1 - 2 * δ) ^ r * ∏ i, (p i : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hδr : (r : ℝ) * δ = ε / 2 := by
        rw [hδdef]
        field_simp
      have hbern : (1 : ℝ) - ε ≤ (1 - 2 * δ) ^ r := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -2 * δ by linarith) r
        have hbase : (1 : ℝ) + -2 * δ = 1 - 2 * δ := by ring
        rw [hbase] at h
        have h2δr : (2 : ℝ) * (r : ℝ) * δ = ε := by linarith [hδr]
        linarith [h, h2δr]
      calc (1 - ε) * (∏ i, (p i : ℝ))
          ≤ (1 - 2 * δ) ^ r * (∏ i, (p i : ℝ)) :=
            mul_le_mul_of_nonneg_right hbern hprod_p_pos.le
        _ = ∏ i, ((1 - 2 * δ) * (p i : ℝ)) := h2.symm
        _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := h1
    -- `r`-power constants for the outcome factors
    have hrpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := by
      intro x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrpow3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := by
      intro x
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrsize1 : (r : ℝ) ^ (-Cs) ≤ ε / (8 * (r : ℝ)) := by
      have ht : (1 : ℝ) ≤ 8 / ε := (one_le_div hε0).mpr (by linarith)
      have h1 := rpow_neg_le810 (t := 8 / ε) (k := 2) ht (by norm_num) hr2
      have hCs2 : 2 + Real.logb 2 (8 / ε) ≤ Cs := by
        rw [hCsdef]; linarith [hlog24]
      have h2 : (r : ℝ) ^ (-Cs)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (8 / ε))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs2])
      have h3 : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ (2 : ℝ))
          ≤ ε / (8 * (r : ℝ)) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((8 / ε) * (r : ℝ) ^ 2)
            = ε / (8 * (r : ℝ) ^ 2) := by
          field_simp
        rw [heq]
        exact div_le_div_of_nonneg_left hε0.le (by positivity)
          (by nlinarith [hr1, hr0])
      exact le_trans h2 (le_trans h1 h3)
    have hrsize2 : (r : ℝ) ^ (-Cs) ≤ ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
      have ht : (1 : ℝ) ≤ 24 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 24 / ε ^ 2) (k := 3) ht (by norm_num) hr2
      have hCs3 : 3 + Real.logb 2 (24 / ε ^ 2) ≤ Cs := by
        rw [hCsdef]; linarith [hlog8]
      have h2 : (r : ℝ) ^ (-Cs)
          ≤ (r : ℝ) ^ (-(3 + Real.logb 2 (24 / ε ^ 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hCs3])
      have h3 : (1 : ℝ) / ((24 / ε ^ 2) * (r : ℝ) ^ (3 : ℝ))
          ≤ ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
        rw [hrpow3]
        have heq : (1 : ℝ) / ((24 / ε ^ 2) * (r : ℝ) ^ 3)
            = ε ^ 2 / (24 * (r : ℝ) ^ 3) := by
          field_simp
        rw [heq]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hrr : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          calc (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (r : ℝ) ^ 2 * (r : ℝ) :=
                mul_le_mul_of_nonneg_left hr1 (by positivity)
            _ = (r : ℝ) ^ 3 := by ring
        nlinarith [hrr]
      exact le_trans h2 (le_trans h1 h3)
    have hrprog : (r : ℝ) ^ (-Cp) ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
      have ht : (1 : ℝ) ≤ 256 / ε ^ 2 :=
        (one_le_div (pow_pos hε0 2)).mpr (by nlinarith [hε2le])
      have h1 := rpow_neg_le810 (t := 256 / ε ^ 2) (k := 2) ht (by norm_num) hr2
      have h3 : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ (2 : ℝ))
          ≤ (ε / 64) * (ε / (4 * (r : ℝ))) := by
        rw [hrpow2]
        have heq : (1 : ℝ) / ((256 / ε ^ 2) * (r : ℝ) ^ 2)
            = ε ^ 2 / (256 * (r : ℝ) ^ 2) := by
          field_simp
        have heq2 : ε ^ 2 / (256 * (r : ℝ) ^ 2) ≤ ε ^ 2 / (256 * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [hr1, hr0])
        have heq3 : ε ^ 2 / (256 * (r : ℝ))
            = (ε / 64) * (ε / (4 * (r : ℝ))) := by
          field_simp
          ring
        rw [heq]
        exact le_trans heq2 (le_of_eq heq3)
      have hCp' : (r : ℝ) ^ (-Cp)
          ≤ (r : ℝ) ^ (-(2 + Real.logb 2 (256 / ε ^ 2))) := by
        rw [← hCpdef]
      exact le_trans hCp' (le_trans h1 h3)
    have hfacsize : ((r : ℝ) ^ (-Cs)) ^ r ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := by
      have h1 : ((r : ℝ) ^ (-Cs)) ^ r ≤ (ε / (8 * (r : ℝ))) ^ r :=
        pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize1 r
      have h2 : (ε / (8 * (r : ℝ))) ^ r ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := by
        have heq : ε / (8 * (r : ℝ)) = (1 / 2) * (ε / (4 * (r : ℝ))) := by
          field_simp
          ring
        rw [heq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_self810 (by norm_num) (by norm_num) (by omega))
          (by positivity)
      exact le_trans h1 h2
    -- smoothing averages and the dichotomy
    obtain ⟨hsm1, hsm2⟩ := hsmooth p hpbound Apr (prune810_subset810 A ε)
    rw [← hμ'def] at hsm1 hsm2
    have hTne : (transBox810 Ns p).Nonempty := by
      refine ⟨0, ?_⟩
      unfold transBox810
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      simp
    obtain hdich := dichotomy810 (transBox810 Ns p) hTne
      (fun a => mu1_810 δ Apr a p) (fun a => mu2_810 δ Apr a p) μ' ε
      hμ'pos hsm1 hsm2
    rcases hdich with ⟨a, _haT, hinc⟩ | ⟨a, _haT, hmu1le, hmu2le, hmu1ge, hmu2ge⟩
    · -- increment cases
      rcases hinc with hinc1 | hinc2
      · -- μ₁'' increment onto U_a, box = upLen810
        have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
          rw [hUcardR]
          exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
        have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc1]
        have hcard_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
            = mu1_810 δ Apr a p * ((upperSubBox810 δ a p).card : ℝ) := by
          unfold mu1_810 density261
          rw [div_mul_cancel₀ _ (ne_of_gt hUpos)]
        have hdens_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ)
            = mu1_810 δ Apr a p := by
          have hboxup : ((box261 (upLen810 δ p)).card : ℝ)
              = ((upperSubBox810 δ a p).card : ℝ) := by
            rw [card_box261, hUcardR]
            push_cast
            rfl
          rw [hboxup, hcard_eq]
          exact mul_div_cancel_right₀ _ (ne_of_gt hUpos)
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810]
          have step1 : μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
            rw [hcard_eq, hUcardR]
            have hc1 : μ ≤ mu1_810 δ Apr a p := le_trans hμleμ' hinc1
            have hc2 : (1 - ε) * (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := by
              have hge : (1 - ε) * (∏ i, (p i : ℝ))
                  ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hUP_ratio_ge
              have hpge : (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  ≤ ∏ i, (p i : ℝ) := by
                rw [← hδhalf]
                exact hprod_p_ge
              calc (1 - ε) * (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
                  = (1 - ε) * ((ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (1 - ε) * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hpge (by linarith)
                _ ≤ ∏ i, ((upLen810 δ p i : ℕ) : ℝ) := hge
            have hc2nn : (0 : ℝ) ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ) :=
              mul_nonneg (mul_nonneg (by linarith) (by positivity))
                (Finset.prod_nonneg fun i _ => by positivity)
            exact mul_le_mul hc1 hc2 hc2nn hmu1nn
          have step2 : ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              ≤ μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                  * ∏ i, (Ns i : ℝ)) := by
            rw [hAcard_eq]
            have hfac : ((r : ℝ) ^ (-Cs)) ^ r
                ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r := by
              have h := hfacsize
              have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
              calc ((r : ℝ) ^ (-Cs)) ^ r
                  ≤ (1 / 2) * (ε / (4 * (r : ℝ))) ^ r := h
                _ ≤ (1 - ε) * (ε / (4 * (r : ℝ))) ^ r :=
                    mul_le_mul_of_nonneg_right h12 (by positivity)
            calc ((r : ℝ) ^ (-Cs)) ^ r * (μ * ∏ i, (Ns i : ℝ))
                = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by ring
              _ ≤ μ * ((1 - ε) * (ε / (4 * (r : ℝ))) ^ r
                    * ∏ i, (Ns i : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hfac hprodNspos.le) hμnn
          exact le_trans step2 step1
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
              / ((box261 (upLen810 δ p)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ mu1_810 δ Apr a p := hinc1
        unfold Prop810Outcome810
        refine Or.inr ⟨r, upLen810 δ p, Apr ∩ upperSubBox810 δ a p,
          fun x => x - (a + shift810 δ p), ?_, ?_, ?_, le_refl r, hsize,
          Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxU
          have hxy : x - (a + shift810 δ p) = y := by
            rw [← hyx]
            exact add_sub_cancel_left _ _
          show x - (a + shift810 δ p) ∈ box261 (upLen810 δ p)
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          exact hdens_inc
      · -- μ₂'' increment onto a translate of B, box = 2m810+1
        have hBmne : (cubeBox263 (m810 δ p)).Nonempty := by
          refine ⟨0, ?_⟩
          rw [mem_cubeBox263]
          intro i
          simp
        have hBmcardpos : (0 : ℝ) < ((cubeBox263 (m810 δ p)).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hBmne
        set g : (Fin r → ℤ) → ℝ := fun b' =>
          ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
            * ∑ b ∈ cubeBox263 (m810 δ p),
                (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) with hgdef
        have hmu2eq : mu2_810 δ Apr a p
            = (∑ b' ∈ cubeBox263 (m810 δ p), g b')
              / ((cubeBox263 (m810 δ p)).card : ℝ) := by
          have hsumg : (∑ b' ∈ cubeBox263 (m810 δ p), g b')
              = ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                * ∑ b ∈ cubeBox263 (m810 δ p), ∑ b' ∈ cubeBox263 (m810 δ p),
                    (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            rw [← Finset.mul_sum, Finset.sum_comm]
          rw [hsumg]
          unfold mu2_810
          rw [div_eq_inv_mul]
          ring
        obtain ⟨b', hb', hgle⟩ := exists_ge_avg810 _ hBmne g
        rw [← hmu2eq] at hgle
        set c0 : Fin r → ℤ := a + v810 δ p - b' with hc0def
        set Sbox : Finset (Fin r → ℤ) :=
          (cubeBox263 (m810 δ p)).image (fun b => c0 + b) with hSdef
        have hScard : (Sbox.card : ℝ) = ((cubeBox263 (m810 δ p)).card : ℝ) := by
          rw [hSdef, Finset.card_image_of_injective _ (add_right_injective c0)]
        have hBcard : ((cubeBox263 (m810 δ p)).card : ℝ)
            = ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
          rw [card_cubeBox810]
          push_cast
          rfl
        have hApre_eq : Apr ∩ Sbox
            = ((cubeBox263 (m810 δ p)).filter
                (fun b => a + v810 δ p + b - b' ∈ Apr)).image
                (fun b => c0 + b) := by
          ext x
          simp only [hSdef, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          have hcb : ∀ b : Fin r → ℤ, c0 + b = a + v810 δ p + b - b' := by
            intro b
            rw [hc0def]
            abel
          constructor
          · rintro ⟨hxApr, b, hb, hbx⟩
            refine ⟨b, ⟨hb, ?_⟩, hbx⟩
            rw [← hcb b, hbx]
            exact hxApr
          · rintro ⟨b, ⟨hb, hbApr⟩, hbx⟩
            refine ⟨?_, b, hb, hbx⟩
            rw [← hbx, hcb b]
            exact hbApr
        have hAprecard : ((Apr ∩ Sbox).card : ℝ)
            = g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := by
          have h1 : ((Apr ∩ Sbox).card : ℝ)
              = ((cubeBox263 (m810 δ p)).filter
                  (fun b => a + v810 δ p + b - b' ∈ Apr)).card := by
            rw [hApre_eq, Finset.card_image_of_injective _
              (add_right_injective c0)]
          rw [h1]
          have h2 : g b' * ((cubeBox263 (m810 δ p)).card : ℝ)
              = ∑ b ∈ cubeBox263 (m810 δ p),
                  (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
            rw [hgdef]
            simp only []
            have hcne : ((cubeBox263 (m810 δ p)).card : ℝ) ≠ 0 :=
              ne_of_gt hBmcardpos
            rw [mul_comm (((cubeBox263 (m810 δ p)).card : ℝ)⁻¹ * _)
              ((cubeBox263 (m810 δ p)).card : ℝ), ← mul_assoc,
              mul_inv_cancel₀ hcne, one_mul]
          rw [h2, Finset.sum_boole]
        have hmu2nn : 0 ≤ mu2_810 δ Apr a p := by
          have h := mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hμ'nn
          linarith [hinc2]
        have hdens_eq : ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ) = g b' := by
          have hbox : ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ)
              = ((cubeBox263 (m810 δ p)).card : ℝ) := by
            rw [card_box261, hBcard]
            push_cast
            rfl
          rw [hbox, hAprecard]
          exact mul_div_cancel_right₀ _ (ne_of_gt hBmcardpos)
        have hdens_inc : (1 + ε / 2) * μ
            ≤ ((Apr ∩ Sbox).card : ℝ)
              / ((box261 (fun i => 2 * m810 δ p i + 1)).card : ℝ) := by
          rw [hdens_eq]
          calc (1 + ε / 2) * μ ≤ (1 + ε) * ((1 - ε / 4) * μ) := by
                have h := mul_le_mul_of_nonneg_right
                  (factor_increment810 hε0.le (by linarith)) hμnn
                have heq : ((1 + ε) * (1 - ε / 4)) * μ
                    = (1 + ε) * ((1 - ε / 4) * μ) := by ring
                rwa [heq] at h
            _ ≤ (1 + ε) * μ' :=
                mul_le_mul_of_nonneg_left hμ'ge (by linarith)
            _ ≤ mu2_810 δ Apr a p := hinc2
            _ ≤ g b' := hgle
        have hmlow : ∀ i, δ * (p i : ℝ) / 3
            ≤ ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
          intro i
          have hcast : ((2 * m810 δ p i + 1 : ℕ) : ℝ)
              = 2 * (⌊δ * (p i : ℝ) / 3⌋₊ : ℝ) + 1 := by
            unfold m810
            push_cast
            ring
          rw [hcast]
          have hxnn : (0 : ℝ) ≤ δ * (p i : ℝ) / 3 := by positivity
          have hf1 := Nat.floor_le hxnn
          have hf2 := Nat.lt_floor_add_one (δ * (p i : ℝ) / 3)
          by_cases hx1 : δ * (p i : ℝ) / 3 ≤ 1
          · have hnn : (0 : ℝ) ≤ (⌊δ * (p i : ℝ) / 3⌋₊ : ℝ) := by positivity
            linarith
          · linarith
        have hsize : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
            ≤ ((Apr ∩ Sbox).card : ℝ) := by
          rw [rpow_neg_mul_eq_pow810, hAprecard]
          have hprod1 : ∏ i, (δ * (p i : ℝ) / 3)
              ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hmlow i)
          have hprod2 : (∏ i, (δ * (p i : ℝ) / 3))
              = (δ / 3) ^ r * ∏ i, (p i : ℝ) := by
            have h3 : ∀ i : Fin r, δ * (p i : ℝ) / 3 = (δ / 3) * (p i : ℝ) :=
              fun i => by ring
            rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_mul_distrib,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hgnn : (0 : ℝ) ≤ g b' := le_trans hmu2nn hgle
          have hstep : μ * ((δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ))
              ≤ g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := by
            rw [hBcard]
            have hgle' : (1 + ε) * μ' ≤ g b' := le_trans hinc2 hgle
            have hc1 : μ ≤ g b' := le_trans hμleμ' hgle'
            have hc2 : (δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)
                ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := by
              have heq : (δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)
                  = ((δ / 3) * (δ / 2)) ^ r * ∏ i, (Ns i : ℝ) := by ring_nf
              rw [heq, mul_pow]
              calc ((δ / 3) ^ r * (δ / 2) ^ r) * ∏ i, (Ns i : ℝ)
                  = (δ / 3) ^ r * ((δ / 2) ^ r * ∏ i, (Ns i : ℝ)) := by ring
                _ ≤ (δ / 3) ^ r * ∏ i, (p i : ℝ) :=
                    mul_le_mul_of_nonneg_left hprod_p_ge (by positivity)
                _ = ∏ i, (δ * (p i : ℝ) / 3) := hprod2.symm
                _ ≤ ∏ i, ((2 * m810 δ p i + 1 : ℕ) : ℝ) := hprod1
            exact mul_le_mul hc1 hc2 (by positivity) hgnn
          have hδ6 : δ ^ 2 / 6 = ε ^ 2 / (24 * (r : ℝ) ^ 2) := by
            rw [hδdef]
            field_simp
            ring
          calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
              = μ * (((r : ℝ) ^ (-Cs)) ^ r * ∏ i, (Ns i : ℝ)) := by
                rw [hAcard_eq]; ring
            _ ≤ μ * ((ε ^ 2 / (24 * (r : ℝ) ^ 2)) ^ r * ∏ i, (Ns i : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrsize2 r)
                    hprodNspos.le) hμnn
            _ = μ * ((δ ^ 2 / 6) ^ r * ∏ i, (Ns i : ℝ)) := by rw [← hδ6]
            _ ≤ g b' * ((cubeBox263 (m810 δ p)).card : ℝ) := hstep
        unfold Prop810Outcome810
        refine Or.inr ⟨r, fun i => 2 * m810 δ p i + 1, Apr ∩ Sbox,
          fun x => x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1))), ?_, ?_, ?_,
          le_refl r, hsize, Or.inr ?_⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxS : x ∈ Sbox := (Finset.mem_inter.mp hx).2
          rw [hSdef] at hxS
          obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxS
          show x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1))) ∈ _
          rw [mem_box261]
          intro i
          have hbi := (mem_cubeBox263.mp hb) i
          have hxi : x i = c0 i + b i := by
            have h := congrFun hbx i
            simpa only [Pi.add_apply] using h.symm
          have hφi : (x + (-c0 + (fun i => ((m810 δ p i : ℤ) + 1)))) i
              = b i + (m810 δ p i : ℤ) + 1 := by
            simp only [Pi.add_apply, Pi.neg_apply]
            rw [hxi]
            ring
          have hcast : (((2 * m810 δ p i + 1 : ℕ)) : ℤ)
              = 2 * (m810 δ p i : ℤ) + 1 := by
            push_cast
            ring
          rw [hφi, hcast]
          constructor <;> omega
        · exact freiman2_add_const810 _
        · rw [← hμdef]
          exact hdens_inc
    · -- dichotomy right case: nice configuration or many progressions
      have hUpos : (0 : ℝ) < ((upperSubBox810 δ a p).card : ℝ) := by
        rw [hUcardR]
        exact Finset.prod_pos (fun i _ => by exact_mod_cast hup_pos i)
      have hPpos : (0 : ℝ) < ((subBox810 a p).card : ℝ) := by
        rw [hPcardR]
        exact hprod_p_pos
      have hdens_ratio := dens_eq810 (A' := Apr) (a := a) (p := p) hUpos hPpos
      have hratio_ge : (1 - ε)
          ≤ ((upperSubBox810 δ a p).card : ℝ) / ((subBox810 a p).card : ℝ) := by
        rw [le_div_iff₀ hPpos, hUcardR, hPcardR]
        exact hUP_ratio_ge
      have hupcast : ∀ i, ((upLen810 δ p i : ℕ) : ℝ)
          = (p i : ℝ) + 1 - (lo810 δ p i : ℝ) := by
        intro i
        unfold upLen810
        rw [Nat.cast_sub (hlo_le i)]
        push_cast
        ring
      have hratio_le : ((upperSubBox810 δ a p).card : ℝ)
          / ((subBox810 a p).card : ℝ) ≤ 1 := by
        rw [div_le_one hPpos, hUcardR, hPcardR]
        apply Finset.prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        rw [hupcast i]
        have hlo1 : (1 : ℝ) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
          unfold lo810
          have hnn : (0 : ℝ) ≤ (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) := by positivity
          push_cast
          linarith
        linarith
      have hmu1nn : 0 ≤ mu1_810 δ Apr a p := by
        have h := mul_pos (show (0 : ℝ) < 1 - 2 * ε by linarith) hμ'pos
        linarith [hmu1ge]
      have hdens_ge : (1 - ε) * mu1_810 δ Apr a p ≤ dens_810 δ Apr a p := by
        rw [hdens_ratio]
        exact mul_le_mul_of_nonneg_right hratio_ge hmu1nn
      have hdens_le : dens_810 δ Apr a p ≤ mu1_810 δ Apr a p := by
        rw [hdens_ratio]
        calc ((upperSubBox810 δ a p).card : ℝ)
              / ((subBox810 a p).card : ℝ) * mu1_810 δ Apr a p
            ≤ 1 * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_right hratio_le hmu1nn
          _ = mu1_810 δ Apr a p := one_mul _
      have hμdens_ge : (1 - 5 * ε) * μ ≤ dens_810 δ Apr a p := by
        calc (1 - 5 * ε) * μ
            ≤ (1 - ε) * (1 - 2 * ε) * (1 - ε / 4) * μ :=
              mul_le_mul_of_nonneg_right (Erdos787Analytic.Sub307Prop810.factor_nice810 hε0.le hε1) hμnn
          _ = ((1 - ε) * (1 - 2 * ε)) * ((1 - ε / 4) * μ) := by ring
          _ ≤ ((1 - ε) * (1 - 2 * ε)) * μ' :=
              mul_le_mul_of_nonneg_left hμ'ge
                (mul_nonneg (by linarith) (by linarith))
          _ = (1 - ε) * ((1 - 2 * ε) * μ') := by ring
          _ ≤ (1 - ε) * mu1_810 δ Apr a p :=
              mul_le_mul_of_nonneg_left hmu1ge (by linarith)
          _ ≤ dens_810 δ Apr a p := hdens_ge
      have hcardApre_eq : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
          = dens_810 δ Apr a p * ((subBox810 a p).card : ℝ) := by
        unfold dens_810 density261
        rw [div_mul_cancel₀ _ (ne_of_gt hPpos)]
      have hApre_size : (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [hcardApre_eq, hPcardR]
        have hd1 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
          le_trans (mul_le_mul_of_nonneg_right
            (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn) hμdens_ge
        have hpge : (ε / (4 * (r : ℝ))) ^ r * ∏ i, (Ns i : ℝ)
            ≤ ∏ i, (p i : ℝ) := by
          rw [← hδhalf]
          exact hprod_p_ge
        have hdnn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
          le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
        calc (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ)
            = ((1 / 2) * μ) * ((ε / (4 * (r : ℝ))) ^ r
                * ∏ i, (Ns i : ℝ)) := by
              rw [hAcard_eq]; ring
          _ ≤ dens_810 δ Apr a p * ∏ i, (p i : ℝ) :=
              mul_le_mul hd1 hpge (by positivity) hdnn
      have hsize_out : (r : ℝ) ^ (-(Cs * (r : ℝ))) * (A.card : ℝ)
          ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := by
        rw [rpow_neg_mul_eq_pow810]
        calc ((r : ℝ) ^ (-Cs)) ^ r * (A.card : ℝ)
            ≤ ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right hfacsize hAcardnn
          _ = (1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ) := by ring
          _ ≤ ((Apr ∩ upperSubBox810 δ a p).card : ℝ) := hApre_size
      have himage_card :
          ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)).card
            = (Apr ∩ upperSubBox810 δ a p).card :=
        Finset.card_image_of_injective _
          (fun x y h => by linear_combination h)
      have hdens_image : density261
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) (box261 p)
          = dens_810 δ Apr a p := by
        unfold dens_810 density261
        rw [himage_card, card_box261, card_subBox810]
      by_cases hnice4 : ∀ w ∈ (Apr ∩ upperSubBox810 δ a p).image
            (fun x => x - a),
          (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
            (w + w) : ℝ)
            ≤ (density261 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (box261 p) / 4)
              * (((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)).card : ℝ)
      · -- nice branch: verify IsNice810 (1)--(4)
        have hnice : IsNice810 (ε / (2 * (r : ℝ))) p
            ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)) := by
          unfold IsNice810
          refine ⟨?_, hpinj, ?_, ?_, ?_, hnice4⟩
          · intro i
            exact ⟨(hp i).1, (hp i).2.1⟩
          · intro w hw
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            have hxP := upper_subset_subBox810 hlo_le a hxU
            unfold subBox810 at hxP
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
            have hxy : x - a = y := by linear_combination -hyx
            show x - a ∈ box261 p
            rw [hxy]
            exact hy
          · intro w hw i
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
            have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
            rw [mem_upper_iff810 hlo_le] at hxU
            have h1 := (hxU i).1
            have h2 : (2 * δ * (p i : ℝ)) ≤ ((lo810 δ p i : ℕ) : ℝ) := by
              have hlt := Nat.lt_floor_add_one (2 * δ * (p i : ℝ))
              have hloR : ((lo810 δ p i : ℕ) : ℝ)
                  = (⌊2 * δ * (p i : ℝ)⌋₊ : ℝ) + 1 := by
                unfold lo810
                push_cast
                ring
              rw [hloR]
              linarith
            have hcast : ((lo810 δ p i : ℕ) : ℝ)
                ≤ (((x - a) i : ℤ) : ℝ) := by
              have h1' : ((lo810 δ p i : ℕ) : ℝ) ≤ ((x i - a i : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa only [Pi.sub_apply] using h1'
            rw [← hδdef]
            linarith [h2, hcast]
          · show density261 ((Apr ∩ upperSubBox810 δ a p).image
                  (fun x => x - a)) (box261 p) / 2
                ≤ ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 (m810 δ p),
                      ∑ b' ∈ cubeBox263 (m810 δ p),
                        (if v810 δ p + b - b'
                          ∈ (Apr ∩ upperSubBox810 δ a p).image
                            (fun x => x - a) then (1 : ℝ) else 0)
            have hsum_eq : (∑ b ∈ cubeBox263 (m810 δ p),
                  ∑ b' ∈ cubeBox263 (m810 δ p),
                    (if v810 δ p + b - b'
                      ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
                      then (1 : ℝ) else 0))
                = ∑ b ∈ cubeBox263 (m810 δ p),
                    ∑ b' ∈ cubeBox263 (m810 δ p),
                      (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro b' hb'
              have hiff : (v810 δ p + b - b'
                    ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                  ↔ (a + v810 δ p + b - b' ∈ Apr) := by
                constructor
                · intro hw
                  obtain ⟨x, hx, hxx⟩ := Finset.mem_image.mp hw
                  have hxeq : x = a + v810 δ p + b - b' := by
                    linear_combination hxx
                  rw [hxeq] at hx
                  exact (Finset.mem_inter.mp hx).1
                · intro hw
                  refine Finset.mem_image.mpr ⟨a + v810 δ p + b - b',
                    Finset.mem_inter.mpr ⟨hw, halign p hpbound a b b' hb hb'⟩, ?_⟩
                  abel
              by_cases hmem : v810 δ p + b - b'
                  ∈ (Apr ∩ upperSubBox810 δ a p).image (fun x => x - a)
              · rw [if_pos hmem, if_pos (hiff.mp hmem)]
              · rw [if_neg hmem, if_neg (fun h => hmem (hiff.mpr h))]
            have hmu2form : mu2_810 δ Apr a p
                = ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ((cubeBox263 (m810 δ p)).card : ℝ)⁻¹
                  * ∑ b ∈ cubeBox263 (m810 δ p),
                      ∑ b' ∈ cubeBox263 (m810 δ p),
                        (if a + v810 δ p + b - b' ∈ Apr then (1 : ℝ) else 0) :=
              rfl
            rw [hdens_image, hsum_eq, ← hmu2form]
            have hd1 : dens_810 δ Apr a p ≤ (1 + ε) * μ' :=
              le_trans hdens_le hmu1le
            have hd2 : ((1 + ε) / 2) * μ' ≤ (1 - 2 * ε) * μ' :=
              mul_le_mul_of_nonneg_right (by linarith [hε1]) hμ'nn
            linarith [hd1, hd2, hmu2ge]
        unfold Prop810Outcome810
        refine Or.inr ⟨r, p, Apr ∩ upperSubBox810 δ a p, fun x => x - a,
          ?_, ?_, ?_, le_refl r, hsize_out, Or.inl ⟨?_, hnice⟩⟩
        · exact Finset.inter_subset_left.trans (prune810_subset810 A ε)
        · intro x hx
          have hxU : x ∈ upperSubBox810 δ a p := (Finset.mem_inter.mp hx).2
          have hxP := upper_subset_subBox810 hlo_le a hxU
          unfold subBox810 at hxP
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxP
          have hxy : x - a = y := by linear_combination -hyx
          show x - a ∈ box261 p
          rw [hxy]
          exact hy
        · exact freiman2_sub_const810 _
        · rw [← hμdef]
          have hdens_out : ((Apr ∩ upperSubBox810 δ a p).card : ℝ)
                / ((box261 p).card : ℝ) = dens_810 δ Apr a p := by
            unfold dens_810 density261
            rw [card_box261, card_subBox810]
          rw [hdens_out]
          exact hμdens_ge
      · -- many progressions: niceness (4) fails
        push_neg at hnice4
        obtain ⟨w, hw, hlt⟩ := hnice4
        obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
        have hzApr : z ∈ Apr := (Finset.mem_inter.mp hz).1
        have hRimg : rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w)
            = rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) := by
          have hφeq : (fun x : Fin r → ℤ => x - a) = (fun x => x + (-a)) := by
            funext x i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          have hz2 : z - a = z + (-a) := by
            funext i
            simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          rw [← hzw, hφeq, hz2]
          exact rPlus_image_add_const810 (Apr ∩ upperSubBox810 δ a p) (-a) z
        have hRle : (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image
              (fun x => x - a)) (w + w) : ℝ) ≤ (4 / ε) * avgR810 A := by
          calc (rPlus262 ((Apr ∩ upperSubBox810 δ a p).image (fun x => x - a))
                (w + w) : ℝ)
              = (rPlus262 (Apr ∩ upperSubBox810 δ a p) (z + z) : ℝ) := by
                rw [hRimg]
            _ ≤ (rPlus262 Apr (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 Finset.inter_subset_left _
            _ ≤ (rPlus262 A (z + z) : ℝ) := by
                exact_mod_cast rPlus_mono810 (prune810_subset810 A ε) _
            _ ≤ (4 / ε) * avgR810 A := prune_spec810 hzApr
        have hlt' : (dens_810 δ Apr a p / 4)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            < (4 / ε) * avgR810 A := by
          have h1 := lt_of_lt_of_le hlt hRle
          rwa [hdens_image, himage_card] at h1
        have hSumge : (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
              * (((Apr ∩ upperSubBox810 δ a p).card : ℝ))
            ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
          have hAposR : (0 : ℝ) < (A.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hAne
          have h1 := mul_lt_mul_of_pos_right hlt' hAposR
          have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < ε / 4 by linarith)
          have hRHS : ((4 / ε) * avgR810 A) * (A.card : ℝ) * (ε / 4)
              = ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := by
            rw [sum_rPlus_eq_avg810 hAne]
            field_simp
          have hLHS : ((dens_810 δ Apr a p / 4)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)))
                * (A.card : ℝ) * (ε / 4)
              = (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by ring
          rw [hRHS, hLHS] at h2
          exact le_of_lt h2
        have hSumge2 : (r : ℝ) ^ (-(Cp * (r : ℝ))) * μ * (A.card : ℝ) ^ 2
            ≤ (midCount261 A : ℝ) := by
          rw [midCount_eq_sum_rPlus810, rpow_neg_mul_eq_pow810]
          have hd1 : μ / 2 ≤ dens_810 δ Apr a p := by
            have h := mul_le_mul_of_nonneg_right
              (show (1 / 2 : ℝ) ≤ 1 - 5 * ε by linarith) hμnn
            have h2 : (1 / 2) * μ ≤ dens_810 δ Apr a p :=
              le_trans h hμdens_ge
            linarith
          have hstep1 : ((r : ℝ) ^ (-Cp)) ^ r
              ≤ (ε / 64) * (ε / (4 * (r : ℝ))) ^ r := by
            calc ((r : ℝ) ^ (-Cp)) ^ r
                ≤ ((ε / 64) * (ε / (4 * (r : ℝ)))) ^ r :=
                  pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hrprog r
              _ = (ε / 64) ^ r * (ε / (4 * (r : ℝ))) ^ r := mul_pow _ _ _
              _ ≤ (ε / 64) * (ε / (4 * (r : ℝ))) ^ r :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_self810 (by linarith) (by linarith [hε1]) (by omega))
                    (by positivity)
          have hdn : (0 : ℝ) ≤ dens_810 δ Apr a p :=
            le_trans (mul_nonneg (by linarith) hmu1nn) hdens_ge
          have hstep2 : (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ
                * (A.card : ℝ) ^ 2
              ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
            have hprod : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ))
                ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := by
              apply mul_le_mul _ hApre_size _ _
              · have h := mul_le_mul_of_nonneg_left hd1
                  (show (0 : ℝ) ≤ ε / 16 by linarith)
                exact mul_le_mul_of_nonneg_right h hAcardnn
              · positivity
              · exact mul_nonneg (mul_nonneg (by linarith) hdn) hAcardnn
            have heq : (ε / 16) * (μ / 2) * (A.card : ℝ)
                  * ((1 / 2) * (ε / (4 * (r : ℝ))) ^ r * (A.card : ℝ))
                = (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ
                  * (A.card : ℝ) ^ 2 := by ring
            rwa [heq] at hprod
          calc ((r : ℝ) ^ (-Cp)) ^ r * μ * (A.card : ℝ) ^ 2
              = (((r : ℝ) ^ (-Cp)) ^ r) * (μ * (A.card : ℝ) ^ 2) := by ring
            _ ≤ ((ε / 64) * (ε / (4 * (r : ℝ))) ^ r) * (μ * (A.card : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hstep1
                  (mul_nonneg hμnn (by positivity))
            _ = (ε / 64) * (ε / (4 * (r : ℝ))) ^ r * μ * (A.card : ℝ) ^ 2 := by
                ring
            _ ≤ (ε / 16) * dens_810 δ Apr a p * (A.card : ℝ)
                  * (((Apr ∩ upperSubBox810 δ a p).card : ℝ)) := hstep2
            _ ≤ ∑ z ∈ A, (rPlus262 A (z + z) : ℝ) := hSumge
        unfold Prop810Outcome810
        refine Or.inl ?_
        rw [← hμdef]
        exact hSumge2


/-! ## §G. Discharged corollary of the corrected Prop 8.10 -/

/-- **Prop 8.10 with smoothing and alignment discharged for bounded `p`**:
Sub307's `prop810810268` (supplied-`p` inputs only) with
`hsmooth`/`halign` supplied by `smoothing810_268`/`alignment810_268`.
Remaining hypotheses beyond Sub307's: `0 < N_i`, and for every `p` in the
prime-supply range: `3 ≤ p_i` and `(p_i+1) ≤ δN_i` (the latter is exactly
what the `(1-ε/2)` smoothing bound needs, cf. the counterexample in the
report to `p_i ≤ δN_i` alone). Prime supply itself is still assumed. -/
theorem prop810810268_discharged {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr : 2 ≤ r) (hA : A ⊆ box261 Ns)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hprime : PrimeSupply810 (ε / (2 * (r : ℝ))) Ns)
    (hN : ∀ i, 0 < Ns i)
    (hp3b : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ)) → ∀ i, 3 ≤ p i)
    (hpsuccb : ∀ p : Fin r → ℕ,
      (∀ i, ε / (2 * (r : ℝ)) * (Ns i : ℝ) / 2 ≤ (p i : ℝ)
        ∧ (p i : ℝ) ≤ ε / (2 * (r : ℝ)) * (Ns i : ℝ))
      → ∀ i, (p i : ℝ) + 1 ≤ (ε / (2 * (r : ℝ))) * (Ns i : ℝ)) :
    ∃ Cprog Csize : ℝ, 0 ≤ Cprog ∧ 0 ≤ Csize
      ∧ Prop810Outcome810 Ns A ε Cprog Csize := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hδ0 : (0 : ℝ) ≤ ε / (2 * (r : ℝ)) := by positivity
  have hδle : ε / (2 * (r : ℝ)) ≤ 1 / 40 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    linarith [hε1, hr2]
  have hεrel : (r : ℝ) * (ε / (2 * (r : ℝ))) = ε / 2 := by field_simp
  exact prop810810268 hr hA hε0 hε1 hprime
    (fun p hb => (smoothing810_268 (δ := ε / (2 * (r : ℝ))) (ε := ε)
      hA hN hδ0 hδle (hp3b p hb) (hpsuccb p hb) hεrel).1)
    (fun p hb => alignment810_268 hδ0 hδle (hp3b p hb))

end Erdos787Analytic.Sub315SmoothAlign

#print axioms Erdos787Analytic.Sub315SmoothAlign.smoothing810_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.alignment810_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.alignment810_shrunk_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.alignment_midBox810_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.sum_mu1_810_eq_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.sum_mu2_810_eq_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.not_forall_alignment810_268
#print axioms Erdos787Analytic.Sub315SmoothAlign.prop810810268
#print axioms Erdos787Analytic.Sub315SmoothAlign.prop810810268_discharged
