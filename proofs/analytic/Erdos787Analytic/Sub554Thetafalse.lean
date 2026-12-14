import Erdos787Analytic.Sub547Rowkept

/-!
# Sub496 — ThetaInt495 is FALSE as stated: finite digit-cube countermodel

Scratch only: `C:\Temp\opencode\sub496_thetafalse.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub554Thetafalse`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub496_thetafalse.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Exact forms read in tree

* `Sub547Rowkept.ThetaInt495` (:413-417): for `T ⊆ Xtil`,
  `(1/(kf:ℝ)^31)/2 ≤ |T|/(M+1)` implies
  `(∑ x∈T, (rowMeanInt495 Xtil γz T x - 1)^2 ≤ θ|T|) ∨ HasAP495 Xtil`,
  where `rowMeanInt495 A γz T x = (∑_{y∈T} [x+y ∈ 2A] γz⁻¹)/|T|`
  (`Wint495 A = A.image (·+·)`, :394-400) and
  `HasAP495 (kf) Xtil` is a full AP of length `2kf` (:404-405).
* Bridge `thetaInterface495_of_thetaInt495` (:439-448) assumes
  `dens_Xtil ≥ kf^{-31}` (a *threshold*, Sub547:444) and transfers to
  `ThetaInterface495` (diagonal ZMod form, :157-160) consumed by
  `rowKept494_of_theta495` (:323).  No in-tree lemma gives
  `γz = kf^{-31}`: in-tree `γ0 = gamma0of B X0 = |W0of X0|/|B|`
  (Sub519Dom2:99-100, `W0of X0 = 2X0`), `α/2 ≤ γ0 ≤ 1`,
  `α ≥ 1/(17·Dd(k)^4)` (Sub548Moment495:19-25, flagging exactly this).
  The ℤ analogue of `γ0` with carrier `B = [0,12]` is `9/13` below.
* `θ = theta495 k = 1/(10000·k·(9216k²)³)` (Sub547:163-164).

## Finite countermodel (§1-§2)

`Tfin496 = {0,1,2,5,6,7,10,11,12}`: base-5 digit cube `{0,1,2}²`.
Row counts `count496 x = #{y∈T : x+y ∈ 2T}` are `4,2,4,2,1,2,4,2,4`
(`decide`); the count is `2^(#{digits ≠ 1})`.

* `AP4free496 Tfin496` (`decide`): no 4-term AP with `d ≠ 0`, hence
  `¬HasAP495 (kf:=kf)` for **every** `kf ≥ 2` (an AP of length `2kf`
  starts with an AP4).  Digit reason: signed base-5 digits in
  `{-2,…,2}` are unique, and a 4-term AP in `{0,1,2}` per coordinate
  is constant.
* Disc normalisation `γz = 25/81` (mean row `= 1`):
  `Σ(R-1)² = 936/625`, i.e. `Var = 104/625 ≥ 1/8`;
  `¬ThetaInt495 (kf:=kf) Tfin 12 (25/81) (theta495 k)` for all
  `kf ≥ 2`, `k ≥ 1` (`theta495 k ≤ 1/10000`).
* Density normalisation `γz = 9/13 = |2T|/|[0,12]|` (the `gamma0of`
  analogue): `Σ(R-1)² = 248/81`; same refutation.
* Relative form: `Var/disc² = 104/625 ≫ θ` — also false
  (`not_relative_var496`).  Density `9/13 ≥ (kf^{-31})/2` holds.

## Sphere facts (§3), two-block arithmetic and scaling (§4)

* Single sphere in `(Fin d → ℝ)`: AP3 with endpoints/midpoint on one
  sphere forces endpoints equal (`sphere_ap3free496`, parallelogram
  identity).  Endpoints on a smaller sphere, midpoint on a larger
  one, is impossible (`sphere_lt_mid_false496`).  The mixed case
  (larger endpoints, smaller midpoint) is *possible* in `ℝ^d`, and
  an AP3-free sphere has all row counts `= 1`: the task's
  two-sphere equidistribution computation therefore cannot be
  read literally for Behrend spheres (see `.md`).
* Idealised two-block numbers (task): `R = 5/4, 9/4`, disc `7/4`,
  `Var = 1/4`, `E(R-1)² = 13/16`, `Var/disc² = 4/49`; with the ℤ
  parity factor `1/2`: `5/8, 9/8`, `Var = 1/16`, relative `4/49`
  again — both `≫ θ` (`ideal_two_cluster496`).  In that
  normalisation both rows are `≥ 1-1/d`, so RowKept keeps the full
  set there (`ideal_rows_kept496`).
* Digit-cube variance at dimension `d` is `(27/25)^d - 1`
  (`digit_cube_var_growth496`: `≥ 1/8` for `d ≥ 2`), and the
  two-block size threshold `exp(kf^13/4096)` is met at
  `log M ≈ kf^13/1024`, density `1.5·kf^{-31}`
  (`log_size_two_cluster496`; numerics in `.md`).

## Verdict

`ThetaInt495` as stated (∀ `Xtil`, `T`, with only the
`kf^{-31}/2` density threshold) is **FALSE**, in both centred-at-1
and relative (`Var ≤ θ·disc²`) forms, already at the finite model
above for every `kf ≥ 2`, `k ≥ 1`.  Hence the Sub547 RowKept494
route *via ThetaInt495 as a universal interface* is dead: any
rescue must add produced-tuple hypotheses (equidistribution /
dyadic `θ_J` bad-mass route, sibling) not present in
`ThetaInt495`.  Caveat, stated plainly: the finite model is not
itself a produced tuple (size `exp(kf^13/4096)`, `kf ≥ 2^88`
scale); it refutes the interface as stated, not RowKept494 at
produced tuples.  Genuine-scale equidistributed AP_{2kf}-free
blocks are not supplied by the sphere argument (`.md`).
-/

open Erdos787Analytic.Sub547Rowkept

namespace Erdos787Analytic.Sub554Thetafalse

/-! ## §1. Finite model: digit cube, row counts, AP4-free -/

/-- Finite countermodel: base-5 digit cube `{0,1,2}²`. -/
def Tfin496 : Finset ℤ := {0, 1, 2, 5, 6, 7, 10, 11, 12}

/-- Row count `#{y ∈ Tfin496 : x + y ∈ Wint495 Tfin496}` (Sub547 `Wint495`). -/
noncomputable def count496 (x : ℤ) : ℕ :=
  (Tfin496.filter (fun y => x + y ∈ Wint495 Tfin496)).card

theorem Tfin_card496 : Tfin496.card = 9 := by decide

theorem count_0_496 : count496 0 = 4 := by decide
theorem count_1_496 : count496 1 = 2 := by decide
theorem count_2_496 : count496 2 = 4 := by decide
theorem count_5_496 : count496 5 = 2 := by decide
theorem count_6_496 : count496 6 = 1 := by decide
theorem count_7_496 : count496 7 = 2 := by decide
theorem count_10_496 : count496 10 = 4 := by decide
theorem count_11_496 : count496 11 = 2 := by decide
theorem count_12_496 : count496 12 = 4 := by decide

/-- `rowMeanInt495` over `Tfin496` is `count496 x / (γ·9)`. -/
theorem rowMean_eq_count496 {γ : ℝ} (x : ℤ) :
    rowMeanInt495 Tfin496 γ Tfin496 x = ((count496 x : ℝ)) / (γ * 9) := by
  classical
  have hcard : ((Tfin496.card : ℝ)) = 9 := by
    rw [Tfin_card496]; norm_num
  have hsum : (∑ y ∈ Tfin496, if x + y ∈ Wint495 Tfin496 then γ⁻¹ else 0)
      = ((count496 x : ℝ)) * γ⁻¹ := by
    calc (∑ y ∈ Tfin496, if x + y ∈ Wint495 Tfin496 then γ⁻¹ else 0)
        = ∑ y ∈ Tfin496, (if x + y ∈ Wint495 Tfin496 then (1 : ℝ) else 0) * γ⁻¹ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : x + y ∈ Wint495 Tfin496 <;> simp [hy]
      _ = (∑ y ∈ Tfin496, if x + y ∈ Wint495 Tfin496 then (1 : ℝ) else 0) * γ⁻¹ := by
          rw [Finset.sum_mul]
      _ = ((count496 x : ℝ)) * γ⁻¹ := by
          unfold count496
          rw [Finset.sum_boole]
  unfold rowMeanInt495
  rw [hcard, hsum, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Disc normalisation: `γz = 25/81`, row `= 9·count/25`. -/
theorem Rdisc_eq496 (x : ℤ) :
    rowMeanInt495 Tfin496 (25 / 81) Tfin496 x = 9 * ((count496 x : ℝ)) / 25 := by
  rw [rowMean_eq_count496]
  have e : ((25 / 81 : ℝ) * 9) = 25 / 9 := by norm_num
  rw [e]
  field_simp

/-- Density normalisation: `γz = 9/13`, row `= 13·count/81`. -/
theorem Rden_eq496 (x : ℤ) :
    rowMeanInt495 Tfin496 (9 / 13) Tfin496 x = 13 * ((count496 x : ℝ)) / 81 := by
  rw [rowMean_eq_count496]
  have e : ((9 / 13 : ℝ) * 9) = 81 / 13 := by norm_num
  rw [e]
  field_simp

/-- Sums over the explicit model expand to the nine numerals. -/
theorem sum_Tfin496 {f : ℤ → ℝ} :
    (∑ x ∈ Tfin496, f x) = f 0 + f 1 + f 2 + f 5 + f 6 + f 7 + f 10 + f 11 + f 12 := by
  have e : Tfin496 = insert 0 (insert 1 (insert 2 (insert 5
      (insert 6 (insert 7 (insert 10 (insert 11 {12}))))))) := rfl
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- No 4-term AP (with equal consecutive differences) in `Tfin496`. -/
def AP4free496 (T : Finset ℤ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ w ∈ T,
    y - x = z - y → z - y = w - z → x = y

theorem Tfin_AP4free496 : AP4free496 Tfin496 := by
  unfold AP4free496
  decide

/-- Hence no `HasAP495` of length `2kf ≥ 4`, for every `kf ≥ 2`. -/
theorem noAP496 {kf : ℕ} (hkf : 2 ≤ kf) :
    ¬ HasAP495 (kf := kf) Tfin496 := by
  rintro ⟨a, d, hd, hfull⟩
  have hm0 : a ∈ Tfin496 := by
    have h := hfull 0 (by omega); simpa using h
  have hm1 : a + d ∈ Tfin496 := by
    have h := hfull 1 (by omega); simpa using h
  have hm2 : a + 2 * d ∈ Tfin496 := by
    have h := hfull 2 (by omega); simpa using h
  have hm3 : a + 3 * d ∈ Tfin496 := by
    have h := hfull 3 (by omega); simpa using h
  have heq := Tfin_AP4free496 a hm0 (a + d) hm1 (a + 2 * d) hm2 (a + 3 * d) hm3
    (by ring) (by ring)
  exact hd (by linarith [heq])

/-- Density threshold of `ThetaInt495` at `M = 12`, every `kf ≥ 1`:
`9/13 ≥ (kf^{-31})/2`. -/
theorem dens_thresh496 {kf : ℕ} (hkf : 1 ≤ kf) :
    (1 / (kf : ℝ) ^ 31) / 2 ≤ ((Tfin496.card : ℝ)) / (((12 : ℕ) : ℝ) + 1) := by
  have hkR : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by
    exact_mod_cast (show 0 < kf by omega)
  have hpow : (1 : ℝ) ≤ (kf : ℝ) ^ 31 := one_le_pow₀ hkR
  have hpos : (0 : ℝ) < (kf : ℝ) ^ 31 := pow_pos hkpos 31
  have hle1 : (1 : ℝ) / (kf : ℝ) ^ 31 ≤ 1 := by
    rw [div_le_one hpos]; exact hpow
  have h9 : ((Tfin496.card : ℝ)) / (((12 : ℕ) : ℝ) + 1) = 9 / 13 := by
    rw [Tfin_card496]; norm_num
  rw [h9]
  have hhalf : (1 : ℝ) / 2 ≤ 9 / 13 := by norm_num
  linarith [hle1, hhalf]

/-- `θ = theta495 k ≤ 1/10000` for `k ≥ 1` (Sub547:163). -/
theorem theta495_le496 {k : ℕ} (hk : 0 < k) : theta495 k ≤ 1 / 10000 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  have h2 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by nlinarith [hksq]
  have h3 : (1 : ℝ) ≤ (9216 * (k : ℝ) ^ 2) ^ 3 := one_le_pow₀ h2
  have hden : (10000 : ℝ) ≤ 10000 * (k : ℝ) * (9216 * (k : ℝ) ^ 2) ^ 3 := by
    have step := le_mul_of_one_le_right (a := 10000 * (k : ℝ)) (by positivity) h3
    linarith [step, hkR]
  unfold theta495
  exact one_div_le_one_div_of_le (by norm_num) hden

/-! ## §2. Variance sums and the refutation -/

theorem sum_sq_disc496 :
    (∑ x ∈ Tfin496, (rowMeanInt495 Tfin496 (25 / 81) Tfin496 x - 1) ^ 2) = 936 / 625 := by
  rw [sum_Tfin496]
  simp only [Rdisc_eq496, count_0_496, count_1_496, count_2_496, count_5_496,
    count_6_496, count_7_496, count_10_496, count_11_496, count_12_496]
  norm_num

theorem sum_sq_den496 :
    (∑ x ∈ Tfin496, (rowMeanInt495 Tfin496 (9 / 13) Tfin496 x - 1) ^ 2) = 248 / 81 := by
  rw [sum_Tfin496]
  simp only [Rden_eq496, count_0_496, count_1_496, count_2_496, count_5_496,
    count_6_496, count_7_496, count_10_496, count_11_496, count_12_496]
  norm_num

theorem sum_R_disc496 :
    (∑ x ∈ Tfin496, rowMeanInt495 Tfin496 (25 / 81) Tfin496 x) = 9 := by
  rw [sum_Tfin496]
  simp only [Rdisc_eq496, count_0_496, count_1_496, count_2_496, count_5_496,
    count_6_496, count_7_496, count_10_496, count_11_496, count_12_496]
  norm_num

/-- Disc of the disc-normalised model is exactly `1`. -/
theorem mean_disc496 :
    (∑ y ∈ Tfin496, rowMeanInt495 Tfin496 (25 / 81) Tfin496 y) / 9 = 1 := by
  rw [sum_R_disc496]; norm_num

/-- Centred variance is `104/625 ≥ 1/8` (`104/625 = 0.1664`). -/
theorem var_disc496_eq :
    (∑ x ∈ Tfin496, (rowMeanInt495 Tfin496 (25 / 81) Tfin496 x
      - (∑ y ∈ Tfin496, rowMeanInt495 Tfin496 (25 / 81) Tfin496 y) / 9) ^ 2) / 9
      = 104 / 625 := by
  rw [mean_disc496, sum_sq_disc496]; norm_num

/-- **ThetaInt495 is false at the density normalisation `γz = 9/13`**,
every `kf ≥ 2`, `k ≥ 1` (take `T = Xtil = Tfin496`, `M = 12`). -/
theorem not_thetaInt_den496 {kf k : ℕ} (hkf : 2 ≤ kf) (hk : 0 < k) :
    ¬ ThetaInt495 (kf := kf) Tfin496 12 (9 / 13) (theta495 k) := by
  intro hΘ
  rcases hΘ Tfin496 (Finset.Subset.refl _) (dens_thresh496 (by omega)) with hvar | hAP
  · rw [sum_sq_den496, Tfin_card496] at hvar
    have hθ := theta495_le496 hk
    norm_num at hvar
    linarith [hvar, hθ]
  · exact noAP496 hkf hAP

/-- **ThetaInt495 is false at the disc normalisation `γz = 25/81`**,
every `kf ≥ 2`, `k ≥ 1`. -/
theorem not_thetaInt_disc496 {kf k : ℕ} (hkf : 2 ≤ kf) (hk : 0 < k) :
    ¬ ThetaInt495 (kf := kf) Tfin496 12 (25 / 81) (theta495 k) := by
  intro hΘ
  rcases hΘ Tfin496 (Finset.Subset.refl _) (dens_thresh496 (by omega)) with hvar | hAP
  · rw [sum_sq_disc496, Tfin_card496] at hvar
    have hθ := theta495_le496 hk
    norm_num at hvar
    linarith [hvar, hθ]
  · exact noAP496 hkf hAP

/-- Combined verdict: both normalisations, every `kf ≥ 2`, `k ≥ 1`. -/
theorem thetaInt495_false496 {kf k : ℕ} (hkf : 2 ≤ kf) (hk : 0 < k) :
    (¬ ThetaInt495 (kf := kf) Tfin496 12 (25 / 81) (theta495 k)) ∧
    (¬ ThetaInt495 (kf := kf) Tfin496 12 (9 / 13) (theta495 k)) :=
  ⟨not_thetaInt_disc496 hkf hk, not_thetaInt_den496 hkf hk⟩

/-- **Relative form is also false**: `Var ≤ θ·disc²` fails
(`Var = 104/625`, `disc = 1`, `θ ≤ 1/10000`).  This form is
`γz`-invariant, so no recentring/rescaling rescues it. -/
theorem not_relative_var496 {k : ℕ} (hk : 0 < k) :
    ¬ ((∑ x ∈ Tfin496, (rowMeanInt495 Tfin496 (25 / 81) Tfin496 x
        - (∑ y ∈ Tfin496, rowMeanInt495 Tfin496 (25 / 81) Tfin496 y) / 9) ^ 2) / 9
      ≤ theta495 k *
        (((∑ y ∈ Tfin496, rowMeanInt495 Tfin496 (25 / 81) Tfin496 y) / 9) ^ 2)) := by
  intro h
  rw [var_disc496_eq, mean_disc496] at h
  have hθ := theta495_le496 hk
  norm_num at h
  linarith [h, hθ]

/-! ## §3. Sphere facts in `Fin d → ℝ` (parallelogram identity) -/

/-- Parallelogram identity along `x + z = 2y`, summed over coordinates. -/
theorem sum_sub_sq_eq496 {d : ℕ} {x z y : Fin d → ℝ}
    (h : ∀ i, x i + z i = 2 * y i) :
    (∑ i, (x i - z i) ^ 2) = 2 * (∑ i, (x i) ^ 2) + 2 * (∑ i, (z i) ^ 2)
      - 4 * (∑ i, (y i) ^ 2) := by
  have step : ∀ i ∈ Finset.univ,
      (x i - z i) ^ 2 = 2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2 := by
    intro i _
    calc (x i - z i) ^ 2 = 2 * (x i) ^ 2 + 2 * (z i) ^ 2 - (x i + z i) ^ 2 := by ring
      _ = 2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2 := by rw [h i]; ring
  rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Endpoints on a sphere of squared radius `ra`, midpoint on a strictly
larger sphere `rb > ra`: impossible (strict convexity, one mixed case). -/
theorem sphere_lt_mid_false496 {d : ℕ} {ra rb : ℝ} {x z y : Fin d → ℝ}
    (hx : (∑ i, (x i) ^ 2) = ra) (hz : (∑ i, (z i) ^ 2) = ra)
    (hy : (∑ i, (y i) ^ 2) = rb) (h : ∀ i, x i + z i = 2 * y i)
    (hlt : ra < rb) : False := by
  have hid := sum_sub_sq_eq496 h
  rw [hx, hz, hy] at hid
  have hnn : (0 : ℝ) ≤ ∑ i, (x i - z i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [hid, hnn, hlt]

/-- One sphere is AP3-free: endpoints and midpoint on a common sphere
force the endpoints equal. -/
theorem sphere_ap3free496 {d : ℕ} {r : ℝ} {x z y : Fin d → ℝ}
    (hx : (∑ i, (x i) ^ 2) = r) (hz : (∑ i, (z i) ^ 2) = r)
    (hy : (∑ i, (y i) ^ 2) = r) (h : ∀ i, x i + z i = 2 * y i) :
    x = z := by
  have hid := sum_sub_sq_eq496 h
  rw [hx, hz, hy] at hid
  have h0 : (∑ i, (x i - z i) ^ 2) = 0 := by linarith [hid]
  funext i
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (x i - z i))).mp h0 i (Finset.mem_univ i)
  have hzi : x i - z i = 0 := (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hall
  exact sub_eq_zero.mp hzi

/-! ## §4. Two-block arithmetic, digit-cube growth, scale threshold -/

/-- Idealised two-cluster arithmetic (task model).  No-parity
normalisation: rows `5/4, 9/4`, disc `7/4`, `Var = 1/4`,
`E(R-1)² = 13/16`, `Var/disc² = 4/49 ≈ 0.082`.  With the ℤ parity
factor `1/2`: rows `5/8, 9/8`, disc `7/8`, `Var = 1/16`,
`E(R-1)² = 5/64`, relative form again `4/49`.  All `≫ θ ≤ 1/10000`. -/
theorem ideal_two_cluster496 :
    ((1 / 2 : ℝ) * (5 / 4 - 7 / 4) ^ 2 + (1 / 2) * (9 / 4 - 7 / 4) ^ 2 = 1 / 4) ∧
    (((5 / 4 - 1) ^ 2 + (9 / 4 - 1) ^ 2) / 2 = 13 / 16) ∧
    ((1 / 4 : ℝ) / (7 / 4) ^ 2 = 4 / 49) ∧
    ((1 / 2 : ℝ) * (5 / 8 - 7 / 8) ^ 2 + (1 / 2) * (9 / 8 - 7 / 8) ^ 2 = 1 / 16) ∧
    (((5 / 8 - 1) ^ 2 + (9 / 8 - 1) ^ 2) / 2 = 5 / 64) ∧
    ((1 / 16 : ℝ) / (7 / 8) ^ 2 = 4 / 49) ∧
    (1 / 16 : ℝ) > 1 / 10000 := by
  norm_num

/-- In the (no-parity) two-block normalisation both rows clear the
RowKept threshold `1 - 1/d`, `d = 9216k²`: RowKept494 itself
survives *that* model (kept set is everything). -/
theorem ideal_rows_kept496 {k : ℕ} (hk : 0 < k) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ 5 / 4 ∧
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ 9 / 4 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnn : (0 : ℝ) ≤ 1 / (9216 * (k : ℝ) ^ 2) := by positivity
  constructor <;> linarith [hnn]

/-- Digit-cube variance growth: disc-normalised variance of the
base-5 `{0,1,2}^d` cube is `(27/25)^d - 1` (per-coordinate counts
`2,1,2`; see `.md`), hence `≥ 1/8` for `d ≥ 2`. -/
theorem digit_cube_var_growth496 {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) / 8 ≤ (27 / 25) ^ d - 1 := by
  have h : (27 / 25 : ℝ) ^ 2 ≤ (27 / 25) ^ d :=
    pow_le_pow_right₀ (by norm_num) hd
  norm_num at h
  linarith [h]

/-- Scale threshold arithmetic: at `log M = kf^13/1024` and density
`1.5·kf^{-31}`, `log|T| = kf^13/1024 - 31·log kf + log(3/2)` clears
the produced floor `kf^13/4096` (Sub540/Sub552) for `kf ≥ 3`:
`31·log kf ≤ 3·kf^13/4096`. -/
theorem log_size_two_cluster496 {kf : ℕ} (hkf : 3 ≤ kf) :
    (kf : ℝ) ^ 13 / 4096 ≤ (kf : ℝ) ^ 13 / 1024 - 31 * Real.log (kf : ℝ) := by
  have hkR : (0 : ℝ) < (kf : ℝ) := by
    exact_mod_cast (show 0 < kf by omega)
  have hk3 : (3 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hlog : Real.log (kf : ℝ) ≤ (kf : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hkR) (by linarith)
  have h12 : (42326 : ℝ) ≤ (kf : ℝ) ^ 12 := by
    calc (42326 : ℝ) ≤ (3 : ℝ) ^ 12 := by norm_num
      _ ≤ (kf : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hk3 12
  have h13 : (kf : ℝ) * (kf : ℝ) ^ 12 = (kf : ℝ) ^ 13 := by ring
  have hge : (42326 : ℝ) * (kf : ℝ) ≤ (kf : ℝ) ^ 13 := by
    have hmul := mul_le_mul_of_nonneg_left h12 hkR.le
    rw [mul_comm (42326 : ℝ) (kf : ℝ)]
    rw [← h13]
    exact hmul
  have h31 : (31 : ℝ) * (kf : ℝ) ≤ 3 * (kf : ℝ) ^ 13 / 4096 := by
    linarith [hge]
  linarith [hlog, h31]

end Erdos787Analytic.Sub554Thetafalse

#print axioms Erdos787Analytic.Sub554Thetafalse.Tfin_AP4free496
#print axioms Erdos787Analytic.Sub554Thetafalse.not_thetaInt_disc496
#print axioms Erdos787Analytic.Sub554Thetafalse.not_thetaInt_den496
#print axioms Erdos787Analytic.Sub554Thetafalse.not_relative_var496
#print axioms Erdos787Analytic.Sub554Thetafalse.sphere_ap3free496
