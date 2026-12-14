import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub440Config

/-!
# Sub496 — Gain438-shaped C2/G2k gains via the high row (no sampler, no KM)

Scratch only: `C:\Temp\opencode\sub496_c2gain.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub556C2gain`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub496_c2gain.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## What is proved

`c2_gain496` / `g2k_gain496`: at iterator step data (`X' W : Fin k → Finset (ZMod N)`,
`γ : Fin k → ℝ`, exact in-tree C2/G2k fail predicates of `Sub441GraphInd.two_sided438`
on `Sub457Iter.kernel455`), failure at a pair `i < j` produces, with
`c496 = log 2 / 16`,

* a prefix `xs` (`r < 2` resp. `r < 2k`) and thin box
  `T = box (Edge) xs ⊆ X' j` (Sub436 `grid_to_set`, via the shared
  `grid_extract496`, copied from Sub457 `c2_grid_gain455`'s extraction half);
* a high row `x₀ ∈ X' i` (Sub439 `exists_high_row438` + `gain_root438`, shared
  `row_gain_of_moment496`) with raw gain
  `γ_j (1 + (log 2)·p/(8s)) < rowAvg438 W_j T x₀`, `s = 9216k²(p+1)` resp. `s = kp`;
* the translated piece `P = x₀ + T`, on which `density438 W_j P = rowAvg438 W_j T x₀`
  (`density438_image_add496`): this is the gain, with **no** `Sampler438`
  transfer and no `(1-δs)` loss — the raw factor is strictly stronger than the
  sampler route's `1 + (log 2)/(32·9216k²)` resp. `1 + (log 2)/(32k)`;
* weakened to the verbatim `Gain438` (Sub440) factors with `c = c496`:
  `γ_j (1 + c496/(9216k²)) ≤ γ'_j`, resp. `γ_j (1 + c496/k) ≤ γ'_j`, for
  `γ' = Function.update γ j (density438 W_j P)`;
* successor data `X'' = update X' j T`, `W'' = update W j (W_j ∩ P)`:
  `γ'` monotone (`γ ≤ γ'` coordinatewise, `0 < γ' ≤ 1`), `X'' ⊆ S`,
  `W''` doubled from `S` (inherited from `W`), and
  `γ'_j = |W''_j|/|P| = |{y ∈ T : x₀+y ∈ W_j}|/|T|`;
* volume accounting (the Sub406 `nice_to_box` analogue, with rank cost `0` —
  no Bohr set is produced): `|P| = |T|`, `γ_j² ≤ |P|/|X'_j|` (C2),
  `γ_j^{2k} ≤ |P|/|X'_j|` (G2k), and `γ_j^{r+1} ≤ |P|/|X'_j|`.

Ledger: `c2_steps_bound496` / `g2k_steps_bound496` (via Sub440 `ledger438` +
`prod_gain_single438`): a product potential starting `≥ exp(-L)` gaining
`(1+δ)` per step for `n` steps has `n ≤ (2/δ)·L`, with
`δ = c496/(9216k²)` resp. `c496/k`; `prod_exp_le496` instantiates
`L = 5000·k·H` from per-coordinate floors `γ_j ≥ exp(-5000H)`;
`log_ratio_le496` / `log_inv_le_of_exp_le496` give the per-step log-volume
loss `log(|X'_j|/|P|) ≤ R·log γ_j⁻¹ ≤ R·5000H`.

## What is NOT proved (honest verdict, details in `.md`)

* `P = x₀ + T` is a translate of a thin box, **not** a regular Bohr set, and
  `P ⊄ B_j` in general; `X''_j = T ⊄ P` in general. So this does **not**
  discharge `Sampler438`'s regular-sub-Bohr conclusion, nor the geometric
  successor coherence (`γ'_j = density in a Bohr `B'_j ⊇ X''_j` with
  `W_j = 2(S ∩ B_j/2)` form, Sub447 `gammaVal442`) needed to feed the next
  `kernel455` test with `Z438` preserved. That coherence is still the
  Sub454 `Iter452` construction gap. Numerically (Gain438 clause + ledger)
  the sampler is bypassed; geometrically the regular-Bohr recentring gap
  remains, now isolated to this single step.
* The KM routes (a)/(b) suggested in the assignment do **not** work:
  Sub406 `reduced_step` is a ℤ-box statement whose surface hypotheses contain
  no disc-deviation slot (its increment comes from `AdjustedNice` →
  `prop89` knorm at the hard-coded `θ = 1/4` downstream), and Sub551's
  Bohr-world disc/knorm forms need `knorm ≥ 1+θ` with the `θ = 1/4` discharge
  hard-coded in Sub405. The deviation forced by C2Fail is only
  `u ≈ (log 2)/(18432k²)` (relative row deviation, proved here), hence by
  `theta_ge_of_dev496` (contrapositive of Sub551 `disc_sub_beta_le495`'s
  shape) any knorm deviation it could force is `θ ≥ dev⁴/(3C⁴)`, i.e. a
  guaranteed gain `1 + O(u⁴γ⁴β⁴)` — far below the `1/4` trigger and with a
  ledger that explodes through the `β = |B|/|G|`, `γ` factors. The direct
  high-row argument above avoids disc/knorm entirely.
* `box_density_not_gain496`: the thin box `T` itself has **no** `W`-density
  gain in general (explicit `ZMod 5` example: row average `1`, density in
  `T` is `0`, and `x₀ + T ⊄ T`). The translate is essential.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub445G2k
open Erdos787Analytic.Sub457Iter

namespace Erdos787Analytic.Sub556C2gain

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Absolute gain constant: `c496 = log 2 / 16` (the `Gain438` constant of
`c2_gain496`/`g2k_gain496`; twice the sampler route's `log 2 / 32`, since
there is no `(1-δs)` sampler loss). -/
noncomputable def c496 : ℝ := Real.log 2 / 16

theorem c496_pos496 : 0 < c496 := by
  unfold c496
  have h : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

theorem c496_le_one496 : c496 ≤ 1 := by
  unfold c496
  linarith [Real.log_two_lt_d9]

/-! ## §1. Elementary density/row identities -/

theorem density438_le_one496 {W P : Finset G} (hP : P.Nonempty) :
    density438 W P ≤ 1 := by
  unfold density438
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  rw [div_le_one hPpos]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- Row average as a filter density: `rowAvg438 W T x₀` is the density in
`T` of the flat piece `{y ∈ T : x₀ + y ∈ W}`. -/
theorem rowAvg_eq_card_filter496 {W T : Finset G} (x₀ : G) :
    rowAvg438 W T x₀ =
      ((T.filter (fun y => x₀ + y ∈ W)).card : ℝ) / (T.card : ℝ) := by
  unfold rowAvg438
  have hsum : (∑ y ∈ T, (if x₀ + y ∈ W then (1 : ℝ) else 0)) =
      ((T.filter (fun y => x₀ + y ∈ W)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- **Density in the translated piece is the row average**:
`density438 W (x₀ + T) = rowAvg438 W T x₀`. This identity is the whole
direct route: the high row *is* a density gain, in the translate `x₀ + T`. -/
theorem density438_image_add496 {W T : Finset G} (x₀ : G) :
    density438 W (T.image (fun y => x₀ + y)) = rowAvg438 W T x₀ := by
  have hinj : Function.Injective (fun y : G => x₀ + y) :=
    fun _a _b h => add_left_cancel h
  have hcard : (T.image (fun y => x₀ + y)).card = T.card :=
    Finset.card_image_of_injective T hinj
  have hinter : (T.filter (fun y => x₀ + y ∈ W)).card =
      (W ∩ T.image (fun y => x₀ + y)).card := by
    apply Finset.card_bij (fun y _hy => x₀ + y)
    · intro y hy
      obtain ⟨hyT, hyW⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_inter.mpr
        ⟨hyW, Finset.mem_image.mpr ⟨y, hyT, rfl⟩⟩
    · intro y _hy z _hz h
      exact add_left_cancel h
    · intro w hw
      obtain ⟨hwW, hwim⟩ := Finset.mem_inter.mp hw
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hwim
      exact ⟨y, Finset.mem_filter.mpr ⟨hyT, hwW⟩, rfl⟩
  unfold density438
  rw [hcard, ← hinter, rowAvg_eq_card_filter496]

/-- **The thin box itself has no density gain** (mapping warning, explicit):
in `ZMod 5` with `T = {0}`, `W = {1}`, `x₀ = 1`, the row average is `1`
(the maximum possible gain over any `γ ≤ 1`), yet the density of `W` in
`T` is `0` and `x₀ + T ⊄ T`. The gain lives in the translate, not in `T`. -/
theorem box_density_not_gain496 :
    ∃ (T W : Finset (ZMod 5)) (x₀ : ZMod 5),
      rowAvg438 W T x₀ = 1 ∧ density438 W T = 0 ∧
        ¬ T.image (fun y => x₀ + y) ⊆ T := by
  refine ⟨{0}, {1}, 1, ?_, ?_, ?_⟩
  · unfold rowAvg438
    simp
  · unfold density438
    have hdisj : ({1} : Finset (ZMod 5)) ∩ {0} = ∅ := by decide
    rw [hdisj]
    simp
  · decide

/-! ## §2. High row + root gain (Sub439 core, no sampler) -/

/-- **High row with raw root gain.** From the `s`-moment bound
`2^{p/2}-1 < E_{x∈X} (rowAvg/γ)^s` (the `grid_extract496` output), some
`x₀ ∈ X` has `γ(1 + (log 2)p/(8s)) < rowAvg438 W T x₀`. This is Sub439
`exists_high_row438` + `gain_root438` with no sampler loss. -/
theorem row_gain_of_moment496 {W T X : Finset G} {γd : ℝ} {p s : ℕ}
    (hX : X.Nonempty) (hγpos : 0 < γd) (hp16 : 16 ≤ p) (hs : 0 < s)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γd) ^ s)) :
    ∃ x₀ ∈ X, γd * (1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ))) <
      rowAvg438 W T x₀ := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γd :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hs hE0 hrow
  refine ⟨x₀, hx₀, ?_⟩
  have h2 : γd * (rowAvg438 W T x₀ / γd) = rowAvg438 W T x₀ :=
    mul_div_cancel₀ _ hγpos.ne'
  have h3 := mul_lt_mul_of_pos_left hgain hγpos
  rwa [h2] at h3

/-! ## §3. Grid extraction (Sub436 `grid_to_set`, Sub457 extraction half) -/

/-- **Grid failure ⇒ thin box + row moment** at abstract `(R, s)`:
the extraction half of Sub457 `c2_grid_gain455` (its lines 546–580),
without the sampler conclusion. Threshold supplied as
`(1 + (2^{p/2}-1))^R < moment`; the C2/G2k specialisations below supply
`(1+L)² = 2^p ≤ 2^{p+1}` resp. `(1+L)^{2k} = 2^{kp}`. -/
theorem grid_extract496 {Wd Xi Xj : Finset G} {γd : ℝ} {R s p : ℕ}
    (hXi : Xi.Nonempty) (hXj : Xj.Nonempty)
    (hγpos : 0 < γd) (hγ1 : γd ≤ 1)
    (hgrid : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ R <
      uniformGridRawMoment R s
        (Sub436Prefix435.normalized (Edge442 Wd Xi Xj) γd⁻¹)) :
    ∃ r < R, ∃ xs : Fin r → ↥Xi, ∃ T : Finset G,
      T = (Sub436Prefix435.box (Edge442 Wd Xi Xj) xs).image Subtype.val ∧
      T ⊆ Xj ∧ T.Nonempty ∧
      (∀ y ∈ T, ∀ t, (xs t : G) + y ∈ Wd) ∧
      γd ^ R ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
      γd ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) ∧
      (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
        avg438 Xi (fun x => (rowAvg438 Wd T x / γd) ^ s) := by
  classical
  have hXjne := hXj
  obtain ⟨x0, hx0⟩ := hXi
  obtain ⟨y0, hy0⟩ := hXj
  haveI : Nonempty ↥Xi := ⟨⟨x0, hx0⟩⟩
  haveI : Nonempty ↥Xj := ⟨⟨y0, hy0⟩⟩
  have hB : (0 : ℝ) < γd⁻¹ := inv_pos.mpr hγpos
  obtain ⟨r, hr, xs, hcard, hmom⟩ :=
    Sub436Prefix435.grid_to_set (R := R) (s := s)
      (Edge442 Wd Xi Xj) hB lprefix_nonneg442 hgrid
  set boxf := Sub436Prefix435.box (Edge442 Wd Xi Xj) xs with hboxdef
  have hboxpos : (0 : ℝ) < (boxf.card : ℝ) :=
    pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (Fintype.card ↥Xj : ℝ)) hcard)
      (pow_pos hB _).le
  have hboxne : boxf.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hboxpos)
  set T : Finset G := boxf.image Subtype.val with hTdef
  have hTsub : T ⊆ Xj := by
    intro y hy
    obtain ⟨⟨y, hyXj⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact hyXj
  have hTne : T.Nonempty := hboxne.image _
  have hTcard : ((T.card : ℝ)) = (boxf.card : ℝ) := by
    rw [hTdef, Finset.card_image_of_injective boxf Subtype.val_injective]
  have hXjpos : (0 : ℝ) < (Xj.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXjne
  have hcard' : (Xj.card : ℝ) ≤ (γd⁻¹) ^ (r + 1) * (T.card : ℝ) := by
    rw [Fintype.card_coe] at hcard
    rwa [hTcard]
  have hratio1 : γd ^ (r + 1) ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    audit_grid_ratio438 hγpos hγ1 hXjpos (Nat.cast_nonneg _) hcard' le_rfl
  have hratioR : γd ^ R ≤ (T.card : ℝ) / (Xj.card : ℝ) :=
    audit_grid_ratio438 hγpos hγ1 hXjpos (Nat.cast_nonneg _) hcard' (by omega)
  have hmomavg : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 Xi (fun x => (rowAvg438 Wd T x / γd) ^ s) := by
    have h := hmom
    simp_rw [rowOn_subtype442 hγpos hboxne] at h
    rwa [uniformExpect_subtype442
      (fun x => (rowAvg438 Wd T x / γd) ^ s)] at h
  refine ⟨r, hr, xs, T, hTdef, hTsub, hTne, ?_, hratioR, hratio1, hmomavg⟩
  intro y hy i
  obtain ⟨y', hybox, rfl⟩ := Finset.mem_image.mp hy
  rw [hboxdef] at hybox
  simp only [Sub436Prefix435.box, Finset.mem_filter, Finset.mem_univ,
    true_and] at hybox
  exact hybox i

/-! ## §4. Gain factors at the Gain438 shapes -/

/-- C2 factor comparison: with `s = 9216k²(p+1)`, `p ≥ 1`,
`(log 2 / 16)/(9216k²) ≤ (log 2)·p/(8s)` (the `p/(p+1) ≥ 1/2` step). -/
theorem c2_factor_le496 {k p : ℕ} (hk : 0 < k) (hp : 1 ≤ p) :
    c496 / (9216 * (k : ℝ) ^ 2) ≤
      Real.log 2 * (p : ℝ) / (8 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcast : (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ) =
      9216 * (k : ℝ) ^ 2 * ((p : ℝ) + 1) := by
    push_cast
    ring
  rw [hcast]
  have hD : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  unfold c496
  rw [div_le_div_iff₀ hD (by positivity :
    (0 : ℝ) < 8 * (9216 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)))]
  have hkey : (0 : ℝ) ≤ Real.log 2 * (9216 * (k : ℝ) ^ 2) * ((p : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hlog2.le hD.le) (by linarith)
  nlinarith [hkey]

/-- G2k factor comparison: with `s = kp`, `(log 2 / 16)/k ≤ (log 2)·p/(8kp)`
(equality up to the factor `2`: the root gain is `(log 2)/(8k)`). -/
theorem g2k_factor_le496 {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    c496 / (k : ℝ) ≤
      Real.log 2 * (p : ℝ) / (8 * (((k * p) : ℕ) : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcast : (((k * p) : ℕ) : ℝ) = (k : ℝ) * (p : ℝ) := by
    push_cast
    ring
  rw [hcast]
  unfold c496
  rw [div_le_div_iff₀ hkR (by positivity : (0 : ℝ) < 8 * ((k : ℝ) * (p : ℝ)))]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ Real.log 2 * (k : ℝ) * (p : ℝ) :=
    mul_nonneg (mul_nonneg hlog2 hkR.le) hpR.le
  nlinarith [hnn]

/-- C2 threshold: `(1 + (2^{p/2}-1))² = 2^p` (Sub457 `hthr` verbatim). -/
theorem c2_threshold496 {p : ℕ} :
    (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 = (2 : ℝ) ^ p := by
  have h1 : (1 : ℝ) + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1) =
      (2 : ℝ) ^ ((p : ℝ) / 2) := by ring
  rw [h1, ← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast (2 : ℝ) p]
  congr 1
  push_cast
  ring

/-- `kernel455` is the normalized edge kernel `normalized (Edge442 ·) γ⁻¹`
on subtypes (the form `grid_to_set` consumes). -/
theorem kernel455_eq_normalized496 {k N : ℕ}
    {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {i j : Fin k} :
    kernel455 X' W γ i j =
      Sub436Prefix435.normalized (Edge442 (W j) (X' i) (X' j)) (γ j)⁻¹ := by
  funext x y
  by_cases h : (x : ZMod N) + (y : ZMod N) ∈ W j <;>
    simp [kernel455, Sub436Prefix435.normalized, Edge442, h]

/-! ## §5. Main theorems -/

/-- **C2 gain via the high row (`c2_gain496`).** At iterator step data
(`X' W γ`, `X' ⊆ S`, `W` doubled from `S`, `γ ∈ (0,1]^k`) with `16 ≤ p`,
C2 failure at `i < j` in the exact `two_sided438` form
`2^{p+1} < uniformGridRawMoment 2 (9216k²(p+1)) (kernel455 i j)` produces
the successor package displayed in §5 of the header: raw gain
`γ_j(1 + (log 2)p/(8s)) < γ'_j`, weakened Gain438 gain
`γ_j(1 + c496/(9216k²)) ≤ γ'_j` with `c496 = log 2/16`, monotone `γ'`,
`X'' ⊆ S`, `W''` doubled from `S`, `γ'_j = |W''_j|/|P|`, volume
`|P| = |T| ≥ γ_j²|X'_j|` (and `≥ γ_j^{r+1}|X'_j|`, `r < 2`). No sampler,
no KM, no rank increase; `P` is not a regular Bohr piece (see header). -/
theorem c2_gain496 {k N : ℕ} [NeZero N]
    {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {S : Finset (ZMod N)}
    {p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hX'ne : ∀ i, (X' i).Nonempty)
    (hγpos : ∀ j, 0 < γ j) (hγ1 : ∀ j, γ j ≤ 1)
    (hX'S : ∀ i, X' i ⊆ S)
    (hWdbl : ∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z)
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (p + 1) <
        uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
          (kernel455 X' W γ i j)) :
    ∃ i j, i < j ∧ ∃ r, r < 2 ∧ ∃ xs : Fin r → ↥(X' i),
      ∃ x₀ ∈ X' i, ∃ T P : Finset (ZMod N),
      ∃ γ' : Fin k → ℝ, ∃ X'' W'' : Fin k → Finset (ZMod N),
        T = (Sub436Prefix435.box (Edge442 (W j) (X' i) (X' j)) xs).image
            Subtype.val ∧
        T ⊆ X' j ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ t, (xs t : ZMod N) + y ∈ W j) ∧
        P = T.image (fun y => x₀ + y) ∧ P.Nonempty ∧ P.card = T.card ∧
        γ' = Function.update γ j (density438 (W j) P) ∧
        X'' = Function.update X' j T ∧
        W'' = Function.update W j (W j ∩ P) ∧
        γ j * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤ γ' j ∧
        (∀ ℓ, γ ℓ ≤ γ' ℓ) ∧ (∀ ℓ, 0 < γ' ℓ) ∧ (∀ ℓ, γ' ℓ ≤ 1) ∧
        (∀ ℓ, X'' ℓ ⊆ S) ∧
        (∀ ℓ, ∀ w ∈ W'' ℓ, ∃ z ∈ S, w = z + z) ∧
        γ' j = ((W'' j).card : ℝ) / (P.card : ℝ) ∧
        γ' j = ((T.filter (fun y => x₀ + y ∈ W j)).card : ℝ) / (T.card : ℝ) ∧
        (γ j) ^ 2 ≤ (P.card : ℝ) / ((X' j).card : ℝ) ∧
        (γ j) ^ (r + 1) ≤ (P.card : ℝ) / ((X' j).card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 (X' i)
            (fun x => (rowAvg438 (W j) T x / γ j) ^ ((9216 * k ^ 2) * (p + 1))) ∧
        γ j * (1 + Real.log 2 * (p : ℝ) /
            (8 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) < γ' j := by
  classical
  obtain ⟨i, j, hij, hgridfail⟩ := hfail
  rw [kernel455_eq_normalized496] at hgridfail
  have hgrid' : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ 2 <
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (Sub436Prefix435.normalized (Edge442 (W j) (X' i) (X' j)) (γ j)⁻¹) := by
    rw [c2_threshold496]
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)
    exact lt_of_le_of_lt h2p hgridfail
  obtain ⟨r, hr, xs, T, hTeq, hTsub, hTne, hTprop, hvolR, hvolr, hmomavg⟩ :=
    grid_extract496 (hX'ne i) (hX'ne j) (hγpos j) (hγ1 j) hgrid'
  have hk2 : 0 < k ^ 2 := Nat.pow_pos hk
  have hspos : 0 < (9216 * k ^ 2) * (p + 1) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hk2) (by omega)
  obtain ⟨x₀, hx₀, hrowgain⟩ :=
    row_gain_of_moment496 (hX'ne i) (hγpos j) hp16 hspos hmomavg
  set P : Finset (ZMod N) := T.image (fun y => x₀ + y) with hPdef
  have hinjP : Function.Injective (fun y : ZMod N => x₀ + y) :=
    fun _a _b h => add_left_cancel h
  have hPcardnat : P.card = T.card :=
    Finset.card_image_of_injective T hinjP
  have hPcardR : (P.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hPcardnat
  have hPne : P.Nonempty := hTne.image _
  have hdensEq : density438 (W j) P = rowAvg438 (W j) T x₀ :=
    density438_image_add496 x₀
  set γ' : Fin k → ℝ := Function.update γ j (density438 (W j) P) with hγ'def
  set X'' : Fin k → Finset (ZMod N) := Function.update X' j T with hX''def
  set W'' : Fin k → Finset (ZMod N) :=
    Function.update W j (W j ∩ P) with hW''def
  have hγ'j : γ' j = density438 (W j) P := by
    rw [hγ'def, Function.update_self]
  have hX''j : X'' j = T := by
    rw [hX''def, Function.update_self]
  have hW''j : W'' j = W j ∩ P := by
    rw [hW''def, Function.update_self]
  have hu_nonneg : (0 : ℝ) ≤
      Real.log 2 * (p : ℝ) / (8 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ)) := by
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    positivity
  have hγjle : γ j ≤ γ' j := by
    rw [hγ'j, hdensEq]
    nlinarith [hrowgain, mul_nonneg (hγpos j).le hu_nonneg]
  have hgainfac : γ j * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤ γ' j := by
    rw [hγ'j, hdensEq]
    refine le_trans ?_ hrowgain.le
    refine mul_le_mul_of_nonneg_left ?_ (hγpos j).le
    have hfac := c2_factor_le496 hk (show 1 ≤ p by omega)
    linarith
  have hrawgain : γ j * (1 + Real.log 2 * (p : ℝ) /
        (8 * (((9216 * k ^ 2) * (p + 1) : ℕ) : ℝ))) < γ' j := by
    rw [hγ'j, hdensEq]
    exact hrowgain
  refine ⟨i, j, hij, r, hr, xs, x₀, hx₀, T, P, γ', X'', W'',
    hTeq, hTsub, hTne, hTprop, hPdef, hPne, hPcardnat,
    hγ'def, hX''def, hW''def, hgainfac, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hmomavg, hrawgain⟩
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ]
      exact hγjle
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hγ'j, hdensEq]
      nlinarith [hrowgain, mul_nonneg (hγpos j).le hu_nonneg, hγpos j]
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hγpos ℓ
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hγ'j]
      exact density438_le_one496 hPne
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hγ1 ℓ
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hX''j]
      exact hTsub.trans (hX'S j)
    · have hℓeq : X'' ℓ = X' ℓ := by
        rw [hX''def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hX'S ℓ
  · intro ℓ w hw
    by_cases hℓ : ℓ = j
    · rw [hℓ] at hw
      rw [hW''j] at hw
      exact hWdbl j w (Finset.mem_inter.mp hw).1
    · have hℓeq : W'' ℓ = W ℓ := by
        rw [hW''def, Function.update_of_ne hℓ]
      rw [hℓeq] at hw
      exact hWdbl ℓ w hw
  · rw [hγ'j, hW''j]
    rfl
  · rw [hγ'j, hdensEq, rowAvg_eq_card_filter496]
  · rw [hPcardR]
    exact hvolR
  · rw [hPcardR]
    exact hvolr

/-- **G2k gain via the high row (`g2k_gain496`).** G2k analogue of
`c2_gain496`: failure `2^{kp} < uniformGridRawMoment (2k) (kp) (kernel455 i j)`
(exact `two_sided438` form) produces `r < 2k`, raw gain
`γ_j(1 + (log 2)/(8k)) < γ'_j` (via `γ_j(1 + (log 2)p/(8kp))`), weakened
Gain438 gain `γ_j(1 + c496/k) ≤ γ'_j`, and the same successor/volume
package with `γ_j^{2k} ≤ |P|/|X'_j|`. -/
theorem g2k_gain496 {k N : ℕ} [NeZero N]
    {X' W : Fin k → Finset (ZMod N)} {γ : Fin k → ℝ} {S : Finset (ZMod N)}
    {p : ℕ}
    (hk : 0 < k) (hp16 : 16 ≤ p)
    (hX'ne : ∀ i, (X' i).Nonempty)
    (hγpos : ∀ j, 0 < γ j) (hγ1 : ∀ j, γ j ≤ 1)
    (hX'S : ∀ i, X' i ⊆ S)
    (hWdbl : ∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z)
    (hfail : ∃ i j, i < j ∧
      (2 : ℝ) ^ (k * p) <
        uniformGridRawMoment (2 * k) (k * p)
          (kernel455 X' W γ i j)) :
    ∃ i j, i < j ∧ ∃ r, r < 2 * k ∧ ∃ xs : Fin r → ↥(X' i),
      ∃ x₀ ∈ X' i, ∃ T P : Finset (ZMod N),
      ∃ γ' : Fin k → ℝ, ∃ X'' W'' : Fin k → Finset (ZMod N),
        T = (Sub436Prefix435.box (Edge442 (W j) (X' i) (X' j)) xs).image
            Subtype.val ∧
        T ⊆ X' j ∧ T.Nonempty ∧
        (∀ y ∈ T, ∀ t, (xs t : ZMod N) + y ∈ W j) ∧
        P = T.image (fun y => x₀ + y) ∧ P.Nonempty ∧ P.card = T.card ∧
        γ' = Function.update γ j (density438 (W j) P) ∧
        X'' = Function.update X' j T ∧
        W'' = Function.update W j (W j ∩ P) ∧
        γ j * (1 + c496 / (k : ℝ)) ≤ γ' j ∧
        (∀ ℓ, γ ℓ ≤ γ' ℓ) ∧ (∀ ℓ, 0 < γ' ℓ) ∧ (∀ ℓ, γ' ℓ ≤ 1) ∧
        (∀ ℓ, X'' ℓ ⊆ S) ∧
        (∀ ℓ, ∀ w ∈ W'' ℓ, ∃ z ∈ S, w = z + z) ∧
        γ' j = ((W'' j).card : ℝ) / (P.card : ℝ) ∧
        γ' j = ((T.filter (fun y => x₀ + y ∈ W j)).card : ℝ) / (T.card : ℝ) ∧
        (γ j) ^ (2 * k) ≤ (P.card : ℝ) / ((X' j).card : ℝ) ∧
        (γ j) ^ (r + 1) ≤ (P.card : ℝ) / ((X' j).card : ℝ) ∧
        (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
          avg438 (X' i)
            (fun x => (rowAvg438 (W j) T x / γ j) ^ (k * p)) ∧
        γ j * (1 + Real.log 2 * (p : ℝ) /
            (8 * (((k * p) : ℕ) : ℝ))) < γ' j := by
  classical
  obtain ⟨i, j, hij, hgridfail⟩ := hfail
  rw [kernel455_eq_normalized496] at hgridfail
  have hgrid' : (1 + ((2 : ℝ) ^ ((p : ℝ) / 2) - 1)) ^ (2 * k) <
      uniformGridRawMoment (2 * k) (k * p)
        (Sub436Prefix435.normalized (Edge442 (W j) (X' i) (X' j)) (γ j)⁻¹) := by
    rw [g2k_threshold442]
    exact hgridfail
  obtain ⟨r, hr, xs, T, hTeq, hTsub, hTne, hTprop, hvolR, hvolr, hmomavg⟩ :=
    grid_extract496 (hX'ne i) (hX'ne j) (hγpos j) (hγ1 j) hgrid'
  have hspos : 0 < k * p := Nat.mul_pos hk (by omega)
  obtain ⟨x₀, hx₀, hrowgain⟩ :=
    row_gain_of_moment496 (hX'ne i) (hγpos j) hp16 hspos hmomavg
  set P : Finset (ZMod N) := T.image (fun y => x₀ + y) with hPdef
  have hinjP : Function.Injective (fun y : ZMod N => x₀ + y) :=
    fun _a _b h => add_left_cancel h
  have hPcardnat : P.card = T.card :=
    Finset.card_image_of_injective T hinjP
  have hPcardR : (P.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hPcardnat
  have hPne : P.Nonempty := hTne.image _
  have hdensEq : density438 (W j) P = rowAvg438 (W j) T x₀ :=
    density438_image_add496 x₀
  set γ' : Fin k → ℝ := Function.update γ j (density438 (W j) P) with hγ'def
  set X'' : Fin k → Finset (ZMod N) := Function.update X' j T with hX''def
  set W'' : Fin k → Finset (ZMod N) :=
    Function.update W j (W j ∩ P) with hW''def
  have hγ'j : γ' j = density438 (W j) P := by
    rw [hγ'def, Function.update_self]
  have hX''j : X'' j = T := by
    rw [hX''def, Function.update_self]
  have hW''j : W'' j = W j ∩ P := by
    rw [hW''def, Function.update_self]
  have hu_nonneg : (0 : ℝ) ≤
      Real.log 2 * (p : ℝ) / (8 * (((k * p) : ℕ) : ℝ)) := by
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    positivity
  have hγjle : γ j ≤ γ' j := by
    rw [hγ'j, hdensEq]
    nlinarith [hrowgain, mul_nonneg (hγpos j).le hu_nonneg]
  have hgainfac : γ j * (1 + c496 / (k : ℝ)) ≤ γ' j := by
    rw [hγ'j, hdensEq]
    refine le_trans ?_ hrowgain.le
    refine mul_le_mul_of_nonneg_left ?_ (hγpos j).le
    have hfac := g2k_factor_le496 hk (show 0 < p by omega)
    linarith
  have hrawgain : γ j * (1 + Real.log 2 * (p : ℝ) /
        (8 * (((k * p) : ℕ) : ℝ))) < γ' j := by
    rw [hγ'j, hdensEq]
    exact hrowgain
  refine ⟨i, j, hij, r, hr, xs, x₀, hx₀, T, P, γ', X'', W'',
    hTeq, hTsub, hTne, hTprop, hPdef, hPne, hPcardnat,
    hγ'def, hX''def, hW''def, hgainfac, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hmomavg, hrawgain⟩
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ]
      exact hγjle
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hγ'j, hdensEq]
      nlinarith [hrowgain, mul_nonneg (hγpos j).le hu_nonneg, hγpos j]
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hγpos ℓ
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hγ'j]
      exact density438_le_one496 hPne
    · have hℓeq : γ' ℓ = γ ℓ := by
        rw [hγ'def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hγ1 ℓ
  · intro ℓ
    by_cases hℓ : ℓ = j
    · rw [hℓ, hX''j]
      exact hTsub.trans (hX'S j)
    · have hℓeq : X'' ℓ = X' ℓ := by
        rw [hX''def, Function.update_of_ne hℓ]
      rw [hℓeq]
      exact hX'S ℓ
  · intro ℓ w hw
    by_cases hℓ : ℓ = j
    · rw [hℓ] at hw
      rw [hW''j] at hw
      exact hWdbl j w (Finset.mem_inter.mp hw).1
    · have hℓeq : W'' ℓ = W ℓ := by
        rw [hW''def, Function.update_of_ne hℓ]
      rw [hℓeq] at hw
      exact hWdbl ℓ w hw
  · rw [hγ'j, hW''j]
    rfl
  · rw [hγ'j, hdensEq, rowAvg_eq_card_filter496]
  · rw [hPcardR]
    exact hvolR
  · rw [hPcardR]
    exact hvolr

/-! ## §6. Ledger consequences -/

/-- Product potential start from per-coordinate floors:
`γ₀ⱼ ≥ exp(-5000H)` for all `j` gives `∏γ₀ ≥ exp(-5000kH)`. -/
theorem prod_exp_le496 {k : ℕ} {H : ℝ} {γ0 : Fin k → ℝ}
    (h : ∀ j, Real.exp (-(5000 * H)) ≤ γ0 j) :
    Real.exp (-(5000 * (k : ℝ) * H)) ≤ ∏ j, γ0 j := by
  have hprod : (∏ _j : Fin k, Real.exp (-(5000 * H))) ≤ ∏ j, γ0 j :=
    Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j _ => h j)
  have heq : (∏ _j : Fin k, Real.exp (-(5000 * H))) =
      Real.exp (-(5000 * (k : ℝ) * H)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    congr 1
    ring
  rwa [heq] at hprod

/-- Per-step log-volume loss from the volume ratio `γ^R ≤ |P|/|X'|`:
`log(|X'|/|P|) ≤ R·log γ⁻¹`. -/
theorem log_ratio_le496 {γd Xc Pc : ℝ} {R : ℕ}
    (hγ : 0 < γd) (hX : 0 < Xc) (hP : 0 < Pc)
    (hvol : γd ^ R ≤ Pc / Xc) :
    Real.log (Xc / Pc) ≤ (R : ℝ) * Real.log γd⁻¹ := by
  have h1 : Xc / Pc ≤ (γd ^ R)⁻¹ := by
    have hle := inv_anti₀ (pow_pos hγ R) hvol
    rwa [inv_div] at hle
  calc Real.log (Xc / Pc) ≤ Real.log ((γd ^ R)⁻¹) :=
        Real.log_le_log (div_pos hX hP) h1
    _ = (R : ℝ) * Real.log γd⁻¹ := by
        rw [Real.log_inv, Real.log_pow, Real.log_inv]
        ring

/-- `log γ⁻¹ ≤ 5000H` from the floor `γ ≥ exp(-5000H)`. -/
theorem log_inv_le_of_exp_le496 {γd H : ℝ} (hγ : 0 < γd)
    (h : Real.exp (-(5000 * H)) ≤ γd) :
    Real.log γd⁻¹ ≤ 5000 * H := by
  have hlog : -(5000 * H) ≤ Real.log γd := by
    have hh := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at hh
  rw [Real.log_inv]
  linarith

/-- **C2 step count.** A density sequence gaining `(1 + c496/(9216k²))` on
the product at every step (one coordinate gains, all monotone — exactly
`c2_gain496`'s successor shape, via Sub440 `prod_gain_single438`) from
initial product `≥ exp(-L)` runs at most `(2/δC)·L` steps,
`δC = c496/(9216k²)`. With `L = 5000kH` (`prod_exp_le496`) this is
`≤ (2·9216·16/log 2)·5000·k³H ≈ 2.13×10⁹·k³H` steps; at per-step log-loss
`≤ 14000H` (vs `B_j`, incl. `log(1/α) ≤ 4000H`) the total log-loss is
`≤ 3×10¹³·k³H² ≪ k¹³H⁹` (details in `.md`). -/
theorem c2_steps_bound496 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {L : ℝ}
    (hk : 0 < k) (hL : 0 ≤ L)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hInit : Real.exp (-L) ≤ ∏ j, γseq 0 j)
    (hstep : ∀ n, (∀ ℓ, γseq n ℓ ≤ γseq (n + 1) ℓ) ∧
      ∃ j, γseq n j * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤
        γseq (n + 1) j) :
    ∀ n : ℕ, (n : ℝ) ≤ (2 / (c496 / (9216 * (k : ℝ) ^ 2))) * L := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hδpos : (0 : ℝ) < c496 / (9216 * (k : ℝ) ^ 2) :=
    div_pos c496_pos496 (by positivity)
  have hδ1 : c496 / (9216 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 9216 * (k : ℝ) ^ 2)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith [c496_le_one496]
  have hprod : ∀ m, (∏ j, γseq m j) * (1 + c496 / (9216 * (k : ℝ) ^ 2)) ≤
      ∏ j, γseq (m + 1) j :=
    fun m => prod_gain_single438 (hpos m) (hstep m).1 (hstep m).2
  intro n
  obtain ⟨-, hbound, -⟩ := ledger438 (rankseq := fun _ : ℕ => 0) (R438 := 0)
    hδpos hδ1 (Real.exp_pos _) hInit hpos hle1 hprod (fun _ => le_refl 0) n
  have hlogα : Real.log (Real.exp (-L))⁻¹ = L := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rwa [hlogα] at hbound

/-- **G2k step count.** Same with `δG = c496/k`: at most `(2/δG)·L` steps;
with `L = 5000kH`, `≤ (32/log 2)·5000·k²H ≈ 2.31×10⁵·k²H` steps, total
log-loss `≤ 2.4×10⁹·k³H²` at per-step loss `≤ 10000kH + 4000H`. -/
theorem g2k_steps_bound496 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {L : ℝ}
    (hk : 0 < k) (hL : 0 ≤ L)
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hInit : Real.exp (-L) ≤ ∏ j, γseq 0 j)
    (hstep : ∀ n, (∀ ℓ, γseq n ℓ ≤ γseq (n + 1) ℓ) ∧
      ∃ j, γseq n j * (1 + c496 / (k : ℝ)) ≤ γseq (n + 1) j) :
    ∀ n : ℕ, (n : ℝ) ≤ (2 / (c496 / (k : ℝ))) * L := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hδpos : (0 : ℝ) < c496 / (k : ℝ) := div_pos c496_pos496 hkR
  have hδ1 : c496 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkR]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [c496_le_one496]
  have hprod : ∀ m, (∏ j, γseq m j) * (1 + c496 / (k : ℝ)) ≤
      ∏ j, γseq (m + 1) j :=
    fun m => prod_gain_single438 (hpos m) (hstep m).1 (hstep m).2
  intro n
  obtain ⟨-, hbound, -⟩ := ledger438 (rankseq := fun _ : ℕ => 0) (R438 := 0)
    hδpos hδ1 (Real.exp_pos _) hInit hpos hle1 hprod (fun _ => le_refl 0) n
  have hlogα : Real.log (Real.exp (-L))⁻¹ = L := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rwa [hlogα] at hbound

/-! ## §7. KM trigger mismatch (pure form of Sub551 §1b contrapositive) -/

theorem sqrt_sqrt_four496 {θ : ℝ} (hθ : 0 ≤ θ) :
    (Real.sqrt (Real.sqrt (2 * θ + θ ^ 2))) ^ 4 = 2 * θ + θ ^ 2 := by
  have hx : (0 : ℝ) ≤ 2 * θ + θ ^ 2 := by nlinarith [sq_nonneg θ]
  have h1 : (Real.sqrt (Real.sqrt (2 * θ + θ ^ 2))) ^ 2 =
      Real.sqrt (2 * θ + θ ^ 2) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : (Real.sqrt (2 * θ + θ ^ 2)) ^ 2 = 2 * θ + θ ^ 2 :=
    Real.sq_sqrt hx
  calc (Real.sqrt (Real.sqrt (2 * θ + θ ^ 2))) ^ 4
      = ((Real.sqrt (Real.sqrt (2 * θ + θ ^ 2))) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (2 * θ + θ ^ 2)) ^ 2 := by rw [h1]
    _ = 2 * θ + θ ^ 2 := h2

/-- **Trigger mismatch, quantitative form.** If a disc deviation `dev`
(at the centre `β` of Sub551 `disc_sub_beta_le495`, with constant
`C = |B|/√(|W||A|)`) satisfies `dev ≤ C·√√(2θ+θ²)` — the shape of
Sub551's bound under `knorm ≤ 1+θ` — and `θ ≤ 1`, then
`θ ≥ dev⁴/(3C⁴)`. Contrapositively, a deviation of relative size
`u ≈ (log 2)/(18432k²)` (C2Fail, §2) forces no `θ` better than
`dev⁴/(3C⁴) = u⁴β⁴/(3C⁴)`; with `C⁴ = |B|⁴/(|W|²|A|²)` this is
`(u⁴/3)·(|W||A|/|G|²)²`, i.e. a guaranteed Lemma-8.4 gain
`1 + θ/8` of size `O(u⁴γ²β⁴)` — the `θ = 1/4` trigger of
Sub405/Sub406 `nice_to_box` is not reachable, and the
`θ`-general gain cannot carry the ledger (see `.md`). -/
theorem theta_ge_of_dev496 {θ dev C : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 < C) (hdev : 0 ≤ dev)
    (h : dev ≤ C * Real.sqrt (Real.sqrt (2 * θ + θ ^ 2))) :
    dev ^ 4 / (3 * C ^ 4) ≤ θ := by
  have h4 : dev ^ 4 ≤ C ^ 4 * (2 * θ + θ ^ 2) := by
    have hh := pow_le_pow_left₀ hdev h 4
    rwa [mul_pow, sqrt_sqrt_four496 hθ] at hh
  have hθθ : θ * (1 - θ) ≥ 0 := mul_nonneg hθ (by linarith)
  have hle : 2 * θ + θ ^ 2 ≤ 3 * θ := by nlinarith [hθθ]
  have h5 : dev ^ 4 ≤ θ * (3 * C ^ 4) := by
    have h6 := le_trans h4
      (mul_le_mul_of_nonneg_left hle (pow_nonneg hC.le 4))
    have heq : θ * (3 * C ^ 4) = C ^ 4 * (3 * θ) := by ring
    rw [heq]
    exact h6
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hC 4))]
  exact h5

#print axioms c2_gain496
#print axioms g2k_gain496
#print axioms c2_steps_bound496
#print axioms g2k_steps_bound496
#print axioms theta_ge_of_dev496
#print axioms box_density_not_gain496

end

end Erdos787Analytic.Sub556C2gain
