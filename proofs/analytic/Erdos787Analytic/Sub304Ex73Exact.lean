import Erdos787Analytic.Sub301Ex73

/-!
# Sub266 (KM Ex. 7.3, exact form): slice intervals, intersection,
# and a regular radius in the intersection under a width hypothesis

Scratch only: `C:\Temp\opencode\sub266_ex73exact.lean` (+ report
`C:\Temp\opencode\sub266_ex73exact.md`). No edits to `proofs/`.

Setting (Sub301Ex73, integrated): `N i` prime `≠ 2`,
`Γ = gamma265 N = {γᵢ}`, `γᵢ(x) = stdCharᵢ(αᵢ xᵢ)` with
`αᵢ = invTwoNat265 (N i)`, `2αᵢ = 1` in `ZMod (N i)`;
`doubledCube263 N m = {modMap (2b) : b ∈ ∏[-mᵢ,mᵢ]}`;
shrunk cube `mᵢ = ⌊δNᵢ/12⌋₊` (`shrunkM265`).

Contents:
* §1 exact coordinate slices: for `m+1 ≤ N/2`,
  `‖stdChar a - 1‖ ≤ ρ ↔ ∃b, b = a in ZMod N ∧ |b| ≤ m` holds for
  all `a` **iff** `ρ ∈ [2sin(πm/N), 2sin(π(m+1)/N))`
  (`norm_stdChar_le_iff_of_mem266`,
  `mem_interval_of_norm_stdChar_equiv266`).  Chord identity
  `‖e^{2πib/N}-1‖ = 2|sin(πb/N)|` is Sub301's
  `norm_exp_sub_one_eq265` + `stdChar265_intCast_exp265`;
  monotonicity is `Real.sin_le_sin_of_le_of_le_pi_div_two` on
  `[0, π/2]` (sharper than the Jordan bounds `4|b|/N ≤ · ≤ 2π|b|/N`
  used for Sub301's sandwich).
* §2 product decomposition: `bohrSet (gamma265 N) ρ = doubledCube263 N m`
  **iff** `ρ` lies in every coordinate slice interval
  (`bohrSet_gamma265_eq_doubledCube_iff266`), via
  `alphaChar265_apply` and supported points `Pi.single i (2a)`.
* §3 for the shrunk `mᵢ = ⌊δNᵢ/12⌋₊` with `0 < δ ≤ 1/2` and
  `δNᵢ ≥ 12`: the cross inequality
  `mᵢ/Nᵢ ≤ δ/12 < (mⱼ+1)/Nⱼ` for **all** pairs `(i,j)`, hence
  `sliceLo i < sliceHi j` for all pairs and the intersection of the
  slice intervals is nonempty
  (`exists_mem_sliceInterval_shrunk266`, point `maxᵢ sliceLo i`).
* §4 regular point: **an extra pairwise width hypothesis is
  necessary and is stated explicitly.**  A radius in the slice
  interval but within relative distance
  `< (jump)/(100r)` of an endpoint is irregular (a multiplicative
  step just across the endpoint jumps one coordinate slice by
  `2/(2m+1)` while the allowed factor is `1+100·step·r`); the
  slice interval can be far narrower than `1/(100r)`
  (its relative width is governed by Diophantine gaps
  `(mⱼ+1)/Nⱼ - mᵢ/Nᵢ`, which can be `≪ 1/(r·mᵢ)`), so the
  assignment's suggested "geometric pigeonhole with tiny η lands a
  regular point in `I`" does **not** work as stated in general:
  Sub290's `exists_km_hsize_dilate263` controls growth at one
  prescribed `η` for *some* dilate in `[ρ/2, ρ]`, not all
  `δ ≤ 1/(100r)` at a prescribed point of `I`.  Under the pairwise
  width hypothesis `∀ i j, ((100r+1)/(100r-1))·sliceLo i < sliceHi j`
  we exhibit `ρ' = maxᵢ sliceLo / (1 - 1/(100r))` whose whole
  regularity window `[(1-δ)ρ', (1+δ)ρ']`, `δ ≤ 1/(100r)`, stays in
  the slice interval; the Bohr set is then constant on the window
  and `IsRegularBohr` is trivial
  (`exists_regular_bohr_eq_doubledCube_shrunk266`, main deliverable).
  The hypothesis is non-vacuous (e.g. `r = 1`, `m₁` small: ratio
  `sliceHi/sliceLo ≈ (m₁+1)/m₁`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub291Km89Stage

namespace Erdos787Analytic.Sub304Ex73Exact

/-! ## §0. Slice endpoints -/

/-- Lower endpoint of coordinate `i`'s slice interval:
`2sin(πmᵢ/Nᵢ)`. -/
noncomputable def sliceLo266 {r : ℕ} (N m : Fin r → ℕ) (i : Fin r) : ℝ :=
  2 * Real.sin (Real.pi * (m i : ℝ) / (N i : ℝ))

/-- Upper endpoint (excluded) of coordinate `i`'s slice interval:
`2sin(π(mᵢ+1)/Nᵢ)`. -/
noncomputable def sliceHi266 {r : ℕ} (N m : Fin r → ℕ) (i : Fin r) : ℝ :=
  2 * Real.sin (Real.pi * ((m i : ℝ) + 1) / (N i : ℝ))

/-- `ρ` lies in every coordinate slice interval. -/
def inSliceInterval266 {r : ℕ} (N m : Fin r → ℕ) (ρ : ℝ) : Prop :=
  ∀ i, sliceLo266 N m i ≤ ρ ∧ ρ < sliceHi266 N m i

/-! ## §1. Exact coordinate slices -/

theorem pi_mul_div_le_pi_div_two266 {x n : ℝ} (hn : 0 < n) (hx : x ≤ n / 2) :
    Real.pi * x / n ≤ Real.pi / 2 := by
  rw [div_le_iff₀ hn]
  have h := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  linarith [h]

theorem pi_mul_div_mono266 {x y n : ℝ} (hn : 0 < n) (h : x ≤ y) :
    Real.pi * x / n ≤ Real.pi * y / n := by
  rw [div_le_iff₀ hn, div_mul_cancel₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

theorem abs_real_le_half_of_two_mul_abs_le266 {n : ℕ} {b : ℤ}
    (hb : 2 * |b| ≤ (n : ℤ)) : |(b : ℝ)| ≤ (n : ℝ) / 2 := by
  have hcast : ((2 * |b| : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast hb
  push_cast at hcast
  linarith

/-- Integer-cast form of Sub301's `two_mul_invTwoNat_cast265`:
`α * (2a) = a`. -/
theorem invTwo_mul_two266 {n : ℕ} [NeZero n] (hn1 : 1 < n) (hodd : Odd n)
    (a : ZMod n) :
    (((invTwoNat265 n : ℕ) : ZMod n)) * (2 * a) = a := by
  have h2a := two_mul_invTwoNat_cast265 hn1 hodd
  calc (((invTwoNat265 n : ℕ) : ZMod n)) * (2 * a)
      = ((2 : ZMod n) * (((invTwoNat265 n : ℕ) : ZMod n))) * a := by ring
    _ = a := by rw [h2a, one_mul]

/-- `α * (2b cast) = b cast` (the doubled-point identity of
Sub301's `alphaChar_coord_doubled_norm_le265`, as an equality). -/
theorem invTwo_mul_intCast_two266 {n : ℕ} [NeZero n] (hn1 : 1 < n)
    (hodd : Odd n) (b : ℤ) :
    (((invTwoNat265 n : ℕ) : ZMod n)) * (((2 * b : ℤ) : ZMod n)) =
      ((b : ℤ) : ZMod n) := by
  have h2a := two_mul_invTwoNat_cast265 hn1 hodd
  calc (((invTwoNat265 n : ℕ) : ZMod n)) * (((2 * b : ℤ) : ZMod n))
      = ((2 : ZMod n) * (((invTwoNat265 n : ℕ) : ZMod n))) *
          ((b : ℤ) : ZMod n) := by push_cast; ring
    _ = ((b : ℤ) : ZMod n) := by rw [h2a, one_mul]

/-- Chord identity: `‖stdChar(b)-1‖ = 2|sin(πb/N)|`. -/
theorem norm_stdChar_intCast_eq266 {n : ℕ} [NeZero n] (hn1 : 1 < n) (b : ℤ) :
    ‖stdChar265 (n := n) ((b : ZMod n)) - 1‖ =
      2 * |Real.sin (Real.pi * (b : ℝ) / (n : ℝ))| := by
  rw [stdChar265_intCast_exp265 hn1 b, norm_exp_sub_one_eq265]
  have heq : (2 * Real.pi * (b : ℝ) / (n : ℝ)) / 2 =
      Real.pi * (b : ℝ) / (n : ℝ) := by ring
  rw [heq]

/-- For `|b| ≤ n/2`: `|sin(πb/n)| = sin(π|b|/n)`. -/
theorem abs_sin_pi_mul_div_eq266 {n : ℕ} (hn : 0 < n) {b : ℤ}
    (hb : |(b : ℝ)| ≤ (n : ℝ) / 2) :
    |Real.sin (Real.pi * (b : ℝ) / (n : ℝ))| =
      Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have habsle : Real.pi * |(b : ℝ)| / (n : ℝ) ≤ Real.pi / 2 :=
    pi_mul_div_le_pi_div_two266 hnR hb
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hnR.le)
      (le_trans habsle (by linarith [Real.pi_pos]))
  rcases le_total (0 : ℝ) (b : ℝ) with hb0 | hb0
  · have hsin_nn' : 0 ≤ Real.sin (Real.pi * (b : ℝ) / (n : ℝ)) := by
      rwa [abs_of_nonneg hb0] at hsin_nn
    rw [abs_of_nonneg hb0, abs_of_nonneg hsin_nn']
  · have hbabs_eq : |(b : ℝ)| = -(b : ℝ) := abs_of_nonpos hb0
    have hsin_nn' : 0 ≤ Real.sin (Real.pi * (-(b : ℝ)) / (n : ℝ)) := by
      rwa [hbabs_eq] at hsin_nn
    have heq : Real.pi * (b : ℝ) / (n : ℝ) =
        -(Real.pi * (-(b : ℝ)) / (n : ℝ)) := by ring
    rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn', hbabs_eq]

/-- Chord identity in monotone form: for `2|b| ≤ n`,
`‖stdChar(b)-1‖ = 2sin(π|b|/n)`. -/
theorem norm_stdChar_intCast_eq_sin266 {n : ℕ} [NeZero n] (hn1 : 1 < n)
    {b : ℤ} (hb : 2 * |b| ≤ (n : ℤ)) :
    ‖stdChar265 (n := n) ((b : ZMod n)) - 1‖ =
      2 * Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) := by
  rw [norm_stdChar_intCast_eq266 hn1 b,
    abs_sin_pi_mul_div_eq266 (by omega) (abs_real_le_half_of_two_mul_abs_le266 hb)]

theorem two_mul_add_one_le_of_half266 {n m : ℕ}
    (h : (m : ℝ) + 1 ≤ (n : ℝ) / 2) : 2 * ((m : ℤ) + 1) ≤ (n : ℤ) := by
  have hR : ((2 * ((m : ℤ) + 1) : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by
    push_cast
    linarith [h]
  exact_mod_cast hR

/-- **Slice `⇒` interval (sufficiency).** If
`2sin(πm/n) ≤ ρ < 2sin(π(m+1)/n)` (and `m+1 ≤ n/2`), then
`‖stdChar a - 1‖ ≤ ρ` iff `a` has a representative `b` with
`|b| ≤ m`. -/
theorem norm_stdChar_le_iff_of_mem266 {n m : ℕ} [NeZero n] (hn1 : 1 < n)
    (hodd : Odd n) (hmhalf : (m : ℝ) + 1 ≤ (n : ℝ) / 2) {ρ : ℝ}
    (hρlo : 2 * Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) ≤ ρ)
    (hρhi : ρ < 2 * Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)))
    {a : ZMod n} :
    ‖stdChar265 (n := n) a - 1‖ ≤ ρ ↔
      ∃ b : ℤ, ((b : ZMod n)) = a ∧ |b| ≤ (m : ℤ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans (by norm_num) hn1)
  have hmhalf_int : 2 * ((m : ℤ) + 1) ≤ (n : ℤ) :=
    two_mul_add_one_le_of_half266 hmhalf
  constructor
  · intro ha
    obtain ⟨b, hbz, hb2⟩ := exists_intCast_rep265 hn1 hodd a
    refine ⟨b, hbz, ?_⟩
    by_contra hgt
    push Not at hgt
    have hge : (m : ℤ) + 1 ≤ |b| := hgt
    have hbhalfR : |(b : ℝ)| ≤ (n : ℝ) / 2 :=
      abs_real_le_half_of_two_mul_abs_le266 hb2
    have hnormeq : ‖stdChar265 (n := n) a - 1‖ =
        2 * Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) := by
      rw [← hbz]
      exact norm_stdChar_intCast_eq_sin266 hn1 hb2
    have hgeR : (m : ℝ) + 1 ≤ |(b : ℝ)| := by
      have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) ≤ ((|b| : ℤ) : ℝ) := by
        exact_mod_cast hge
      push_cast at hcast
      exact hcast
    have hsin_ge : Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)) ≤
        Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · have hnn : 0 ≤ Real.pi * ((m : ℝ) + 1) / (n : ℝ) := by positivity
        linarith [hnn, Real.pi_pos]
      · exact pi_mul_div_le_pi_div_two266 hnR hbhalfR
      · exact pi_mul_div_mono266 hnR hgeR
    have h1 : 2 * Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)) ≤ ρ := by
      have h2 : 2 * Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)) ≤
          ‖stdChar265 (n := n) a - 1‖ := by
        rw [hnormeq]
        exact mul_le_mul_of_nonneg_left hsin_ge (by norm_num)
      exact le_trans h2 ha
    exact absurd h1 (not_le.mpr hρhi)
  · rintro ⟨b, hbz, hbabs⟩
    have hb2 : 2 * |b| ≤ (n : ℤ) := by omega
    have hnormeq : ‖stdChar265 (n := n) a - 1‖ =
        2 * Real.sin (Real.pi * |(b : ℝ)| / (n : ℝ)) := by
      rw [← hbz]
      exact norm_stdChar_intCast_eq_sin266 hn1 hb2
    rw [hnormeq]
    refine le_trans ?_ hρlo
    have hbabsR : |(b : ℝ)| ≤ (m : ℝ) := by
      have hcast : ((|b| : ℤ) : ℝ) ≤ (((m : ℤ)) : ℝ) := by exact_mod_cast hbabs
      push_cast at hcast
      exact hcast
    have hmle : (m : ℝ) ≤ (n : ℝ) / 2 := by linarith [hmhalf]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · have hnn : 0 ≤ Real.pi * |(b : ℝ)| / (n : ℝ) :=
        div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hnR.le
      linarith [hnn, Real.pi_pos]
    · exact pi_mul_div_le_pi_div_two266 hnR hmle
    · exact pi_mul_div_mono266 hnR hbabsR

/-- **Slice (all residues) `⇒` interval (necessity).** If the slice
equivalence holds for every residue `a`, then
`ρ ∈ [2sin(πm/n), 2sin(π(m+1)/n))`. -/
theorem mem_interval_of_norm_stdChar_equiv266 {n m : ℕ} [NeZero n]
    (hn1 : 1 < n) (hodd : Odd n) (hmhalf : (m : ℝ) + 1 ≤ (n : ℝ) / 2)
    {ρ : ℝ}
    (h : ∀ a : ZMod n, ‖stdChar265 (n := n) a - 1‖ ≤ ρ ↔
      ∃ b : ℤ, ((b : ZMod n)) = a ∧ |b| ≤ (m : ℤ)) :
    2 * Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) ≤ ρ ∧
      ρ < 2 * Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)) := by
  have hmhalf_int : 2 * ((m : ℤ) + 1) ≤ (n : ℤ) :=
    two_mul_add_one_le_of_half266 hmhalf
  have habs_m : |((m : ℤ))| = (m : ℤ) := by simp
  have habs_m1 : |((m : ℤ) + 1)| = (m : ℤ) + 1 :=
    abs_of_nonneg (by positivity)
  constructor
  · have hb2m : 2 * |((m : ℤ))| ≤ (n : ℤ) := by omega
    have hnormm : ‖stdChar265 (n := n) (((m : ℤ) : ZMod n)) - 1‖ =
        2 * Real.sin (Real.pi * (m : ℝ) / (n : ℝ)) := by
      have h1 := norm_stdChar_intCast_eq_sin266 (n := n) hn1 hb2m
      have habsR : |(((m : ℤ) : ℝ))| = (m : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        norm_cast
      rwa [habsR] at h1
    have hle : ‖stdChar265 (n := n) (((m : ℤ) : ZMod n)) - 1‖ ≤ ρ :=
      (h _).mpr ⟨(m : ℤ), rfl, by simp⟩
    rw [hnormm] at hle
    exact hle
  · by_contra hnot
    push Not at hnot
    have hb2m1 : 2 * |((m : ℤ) + 1)| ≤ (n : ℤ) := by omega
    have hnormm1 : ‖stdChar265 (n := n) ((((m : ℤ) + 1 : ℤ)) : ZMod n) - 1‖ =
        2 * Real.sin (Real.pi * ((m : ℝ) + 1) / (n : ℝ)) := by
      have h1 := norm_stdChar_intCast_eq_sin266 (n := n) hn1 hb2m1
      have habsR : |(((m : ℤ) + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        push_cast
        ring
      rwa [habsR] at h1
    have hle : ‖stdChar265 (n := n) ((((m : ℤ) + 1 : ℤ)) : ZMod n) - 1‖ ≤ ρ := by
      rw [hnormm1]
      exact hnot
    obtain ⟨b, hbz, hbabs⟩ := (h _).mp hle
    have hmod : b ≡ ((m : ℤ) + 1) [ZMOD (n : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hbz
    have htri : |b - ((m : ℤ) + 1)| ≤ |b| + |(m : ℤ) + 1| := by
      calc |b - ((m : ℤ) + 1)| = |b + (-((m : ℤ) + 1))| := by rw [sub_eq_add_neg]
        _ ≤ |b| + |-((m : ℤ) + 1)| := abs_add_le _ _
        _ = |b| + |(m : ℤ) + 1| := by rw [abs_neg]
    have habslt : |b - ((m : ℤ) + 1)| < (n : ℤ) := by
      rw [habs_m1] at htri
      omega
    have heq : b = (m : ℤ) + 1 :=
      eq_of_modEq_of_abs_lt262 (by omega) hmod habslt
    rw [heq, habs_m1] at hbabs
    omega

/-! ## §2. Product decomposition -/

/-- **Product decomposition, sufficiency:** if `ρ` is in every slice
interval, `bohrSet (gamma265 N) ρ = doubledCube263 N m`. -/
theorem bohrSet_gamma265_eq_doubledCube_of_mem266 {r : ℕ} {N m : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    (hmhalf : ∀ i, ((m i : ℝ) + 1) ≤ (N i : ℝ) / 2)
    {ρ : ℝ} (hρ : inSliceInterval266 N m ρ) :
    bohrSet (gamma265 N) ρ = doubledCube263 N m := by
  ext y
  constructor
  · intro hy
    have hcoord : ∀ i, ∃ b : ℤ,
        ((b : ZMod (N i))) =
          (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * y i) ∧
        |b| ≤ ((m i : ℕ) : ℤ) := by
      intro i
      obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
      have hnorm := mem_bohrSet.mp hy (alphaChar265 N i) (alphaChar265_mem_gamma265 i)
      rw [alphaChar265_apply] at hnorm
      have hρi := hρ i
      have hρlo : 2 * Real.sin (Real.pi * (m i : ℝ) / (N i : ℝ)) ≤ ρ := hρi.1
      have hρhi : ρ < 2 * Real.sin (Real.pi * ((m i : ℝ) + 1) / (N i : ℝ)) := hρi.2
      exact (norm_stdChar_le_iff_of_mem266 hn1 hodd (hmhalf i) hρlo hρhi).mp hnorm
    choose b hbz hbabs using hcoord
    have hbmem : b ∈ cubeBox263 m := by
      rw [mem_cubeBox263]
      intro i
      exact abs_le.mp (hbabs i)
    refine Finset.mem_image.mpr ⟨b, hbmem, ?_⟩
    funext i
    obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
    have h2a := two_mul_invTwoNat_cast265 hn1 hodd
    show (modMap262 N (fun j => 2 * b j)) i = y i
    simp only [modMap262]
    calc (((2 * b i : ℤ) : ZMod (N i)))
        = (2 : ZMod (N i)) * ((b i : ZMod (N i))) := by push_cast; ring
      _ = (2 : ZMod (N i)) *
          ((((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * y i)) := by rw [hbz i]
      _ = ((2 : ZMod (N i)) *
          (((invTwoNat265 (N i) : ℕ) : ZMod (N i)))) * y i := by ring
      _ = y i := by rw [h2a, one_mul]
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_bohrSet]
    intro γ hγ
    obtain ⟨i, rfl⟩ := mem_gamma265.mp hγ
    rw [alphaChar265_apply]
    obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
    have hρi := hρ i
    have hρlo : 2 * Real.sin (Real.pi * (m i : ℝ) / (N i : ℝ)) ≤ ρ := hρi.1
    have hρhi : ρ < 2 * Real.sin (Real.pi * ((m i : ℝ) + 1) / (N i : ℝ)) := hρi.2
    have hcast : ((b i : ZMod (N i))) =
        (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) *
          (modMap262 N (fun j => 2 * b j)) i) := by
      simp only [modMap262]
      exact (invTwo_mul_intCast_two266 hn1 hodd (b i)).symm
    have hbabs : |b i| ≤ ((m i : ℕ) : ℤ) :=
      abs_le.mpr (mem_cubeBox263.mp hb i)
    exact (norm_stdChar_le_iff_of_mem266 hn1 hodd (hmhalf i) hρlo hρhi).mpr
      ⟨b i, hcast, hbabs⟩

/-- **Slice equivalence from a global equality**, via supported
points `Pi.single i (2a)`. -/
theorem slice_equiv_of_bohrSet_eq_doubledCube266 {r : ℕ} {N m : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {ρ : ℝ} (heq : bohrSet (gamma265 N) ρ = doubledCube263 N m) :
    ∀ i, ∀ a : ZMod (N i), ‖stdChar265 (n := N i) a - 1‖ ≤ ρ ↔
      ∃ b : ℤ, ((b : ZMod (N i))) = a ∧ |b| ≤ ((m i : ℕ) : ℤ) := by
  intro i a
  obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
  set y : ∀ j, ZMod (N j) := Pi.single i (2 * a) with hydef
  have hcoord_self : y i = 2 * a := Pi.single_eq_same i _
  have hα2a : (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * y i) = a := by
    rw [hcoord_self]
    exact invTwo_mul_two266 hn1 hodd a
  constructor
  · intro hnorm
    have hρnn : 0 ≤ ρ := le_trans (norm_nonneg _) hnorm
    have hybohr : y ∈ bohrSet (gamma265 N) ρ := by
      rw [mem_bohrSet]
      intro γ hγ
      obtain ⟨j, rfl⟩ := mem_gamma265.mp hγ
      rw [alphaChar265_apply]
      by_cases hji : j = i
      · subst hji
        rw [hα2a]
        exact hnorm
      · rw [hydef, Pi.single_eq_of_ne hji]
        simp [hρnn]
    rw [heq] at hybohr
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hybohr
    have hcoord : ((2 * b i : ℤ) : ZMod (N i)) = 2 * a := by
      have h := congrFun hbeq i
      simp only [modMap262] at h
      rw [hcoord_self] at h
      exact h
    refine ⟨b i, ?_, abs_le.mpr (mem_cubeBox263.mp hb i)⟩
    calc ((b i : ZMod (N i)))
        = (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) *
            (((2 * b i : ℤ) : ZMod (N i)))) :=
          (invTwo_mul_intCast_two266 hn1 hodd (b i)).symm
      _ = (((invTwoNat265 (N i) : ℕ) : ZMod (N i)) * (2 * a)) := by rw [hcoord]
      _ = a := invTwo_mul_two266 hn1 hodd a
  · rintro ⟨b, hbz, hbabs⟩
    set bvec : Fin r → ℤ := Pi.single i b with hbvecdef
    have hbmem : bvec ∈ cubeBox263 m := by
      rw [mem_cubeBox263]
      intro j
      by_cases hji : j = i
      · rw [hji, hbvecdef, Pi.single_eq_same]
        exact abs_le.mp hbabs
      · rw [hbvecdef, Pi.single_eq_of_ne hji]
        constructor
        · have hnn : (0 : ℤ) ≤ ((m j : ℕ) : ℤ) := by simp
          omega
        · simp
    have hydoubled : y ∈ doubledCube263 N m := by
      refine Finset.mem_image.mpr ⟨bvec, hbmem, ?_⟩
      funext j
      by_cases hji : j = i
      · rw [hji]
        show (modMap262 N (fun k => 2 * bvec k)) i = y i
        simp only [modMap262, hbvecdef, Pi.single_eq_same, hcoord_self]
        calc (((2 * b : ℤ) : ZMod (N i)))
            = (2 : ZMod (N i)) * ((b : ZMod (N i))) := by push_cast; ring
          _ = 2 * a := by rw [hbz]
      · show (modMap262 N (fun k => 2 * bvec k)) j = y j
        simp only [modMap262, hbvecdef, hydef, Pi.single_eq_of_ne hji]
        simp
    have hybohr : y ∈ bohrSet (gamma265 N) ρ := by
      rw [← heq] at hydoubled
      exact hydoubled
    have hnorm := mem_bohrSet.mp hybohr (alphaChar265 N i) (alphaChar265_mem_gamma265 i)
    rw [alphaChar265_apply, hα2a] at hnorm
    exact hnorm

/-- **Product decomposition, iff form:**
`bohrSet (gamma265 N) ρ = doubledCube263 N m` iff `ρ` is in every
coordinate slice interval (assuming `mᵢ+1 ≤ Nᵢ/2`). -/
theorem bohrSet_gamma265_eq_doubledCube_iff266 {r : ℕ} {N m : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    (hmhalf : ∀ i, ((m i : ℝ) + 1) ≤ (N i : ℝ) / 2)
    {ρ : ℝ} :
    bohrSet (gamma265 N) ρ = doubledCube263 N m ↔ inSliceInterval266 N m ρ := by
  constructor
  · intro heq i
    obtain ⟨hn1, hodd⟩ := prime_one_lt_and_odd265 (hprime i).1 (hprime i).2
    have hpair := mem_interval_of_norm_stdChar_equiv266 hn1 hodd (hmhalf i)
      (slice_equiv_of_bohrSet_eq_doubledCube266 hprime heq i)
    exact hpair
  · intro hρ
    exact bohrSet_gamma265_eq_doubledCube_of_mem266 hprime hmhalf hρ

/-! ## §3. The shrunk cube: cross inequalities and nonempty intersection -/

/-- Floor bounds for `m = ⌊δn/12⌋₊`. -/
theorem shrunk_floor_bounds266 {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) :
    ((⌊δ * (n : ℝ) / 12⌋₊ : ℕ) : ℝ) ≤ δ * (n : ℝ) / 12 ∧
      δ * (n : ℝ) / 12 < ((⌊δ * (n : ℝ) / 12⌋₊ : ℕ) : ℝ) + 1 := by
  constructor
  · apply Nat.floor_le
    exact div_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (by norm_num)
  · have h := Nat.lt_floor_add_one (δ * (n : ℝ) / 12)
    linarith [h]

/-- **Cross inequality for the shrunk cube:** for all pairs,
`mᵢ/Nᵢ ≤ δ/12 < (mⱼ+1)/Nⱼ`. -/
theorem shrunk_cross_lt266 {r : ℕ} {N : Fin r → ℕ}
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∀ i j, ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) <
      (((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ) := by
  intro i j
  have hNiR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
  have hNjR : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast (hprime j).1.pos
  have hbi := shrunk_floor_bounds266 (n := N i) hδ0.le
  have hbj := shrunk_floor_bounds266 (n := N j) hδ0.le
  have h1 : ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) ≤ δ / 12 := by
    rw [div_le_iff₀ hNiR]
    have hle := hbi.1
    simp only [shrunkM265]
    linarith [hle]
  have h2 : δ / 12 < (((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ) := by
    rw [lt_div_iff₀ hNjR]
    have hlt := hbj.2
    simp only [shrunkM265]
    linarith [hlt]
  linarith [h1, h2]

/-- For the shrunk cube with `δ ≤ 1/2` and `δNᵢ ≥ 12`:
`mᵢ + 1 ≤ Nᵢ/2` (so all slice angles lie in `[0, π/2]`). -/
theorem shrunk_add_one_le_half266 {r : ℕ} {N : Fin r → ℕ}
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∀ i, ((shrunkM265 δ N i : ℕ) : ℝ) + 1 ≤ (N i : ℝ) / 2 := by
  intro i
  have hNiR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
  have hδNle : δ * (N i : ℝ) ≤ (N i : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hδle hNiR.le
    linarith [h]
  have hbi := shrunk_floor_bounds266 (n := N i) hδ0.le
  have hle := hbi.1
  have h1le : (1 : ℝ) ≤ δ * (N i : ℝ) / 12 := by linarith [hlarge i]
  simp only [shrunkM265]
  linarith [hle, h1le, hδNle, hNiR.le]

/-- Cross slice inequality: `sliceLo i < sliceHi j` for all pairs
(shrunk cube). -/
theorem shrunk_sliceLo_lt_sliceHi266 {r : ℕ} {N : Fin r → ℕ}
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∀ i j, sliceLo266 N (shrunkM265 δ N) i < sliceHi266 N (shrunkM265 δ N) j := by
  intro i j
  have hNiR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
  have hNjR : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast (hprime j).1.pos
  have hhalf := shrunk_add_one_le_half266 hprime hδ0 hδle hlarge
  have hcross := shrunk_cross_lt266 hprime hδ0 hlarge i j
  have hangle : Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) <
      Real.pi * (((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcross Real.pi_pos
    calc Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)
        = Real.pi * (((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) := by ring
      _ < Real.pi * ((((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ)) := h
      _ = Real.pi * (((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ) := by ring
  have hsin : Real.sin (Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ)) <
      Real.sin (Real.pi * (((shrunkM265 δ N j : ℕ) : ℝ) + 1) / (N j : ℝ)) := by
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ hangle
    · have hnn : 0 ≤ Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) := by
        positivity
      linarith [hnn, Real.pi_pos]
    · exact pi_mul_div_le_pi_div_two266 hNjR (hhalf j)
  show sliceLo266 N (shrunkM265 δ N) i < sliceHi266 N (shrunkM265 δ N) j
  unfold sliceLo266 sliceHi266
  linarith [hsin]

/-- **The slice intersection is nonempty** for the shrunk cube
(point: `maxᵢ sliceLo i`; uses the cross inequality for all pairs). -/
theorem exists_mem_sliceInterval_shrunk266 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∃ ρ, inSliceInterval266 N (shrunkM265 δ N) ρ := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0max⟩ :=
    Finset.exists_max_image Finset.univ (sliceLo266 N (shrunkM265 δ N)) hne
  refine ⟨sliceLo266 N (shrunkM265 δ N) i0, ?_⟩
  intro j
  exact ⟨hi0max j (Finset.mem_univ j),
    shrunk_sliceLo_lt_sliceHi266 hprime hδ0 hδle hlarge i0 j⟩

/-- Lower slice endpoints are nonnegative for the shrunk cube. -/
theorem shrunk_sliceLo_nonneg266 {r : ℕ} {N : Fin r → ℕ}
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ)) :
    ∀ i, 0 ≤ sliceLo266 N (shrunkM265 δ N) i := by
  intro i
  have hNiR : (0 : ℝ) < (N i : ℝ) := by exact_mod_cast (hprime i).1.pos
  have hhalf := shrunk_add_one_le_half266 hprime hδ0 hδle hlarge i
  have hmle : ((shrunkM265 δ N i : ℕ) : ℝ) ≤ (N i : ℝ) / 2 := by linarith [hhalf]
  have hangle_le : Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) ≤
      Real.pi / 2 :=
    pi_mul_div_le_pi_div_two266 hNiR hmle
  have hnn : 0 ≤ Real.pi * ((shrunkM265 δ N i : ℕ) : ℝ) / (N i : ℝ) := by
    positivity
  unfold sliceLo266
  exact mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi hnn
      (le_trans hangle_le (by linarith [Real.pi_pos])))

/-! ## §4. Regular point in the intersection, under a width hypothesis -/

/-- If the Bohr set is constant on the whole regularity window
`[(1-δ)ρ, (1+δ)ρ]` for every `δ ≤ 1/(100·#Γ)`, then `ρ` is regular
(both bounds are then trivial: the factors are `≤ 1` resp. `≥ 1`
times the same cardinality). -/
theorem IsRegularBohr_of_const_on_window266
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hconst : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (100 * (Γ.card : ℝ)) →
      bohrSet Γ ((1 - δ) * ρ) = bohrSet Γ ρ ∧
        bohrSet Γ ((1 + δ) * ρ) = bohrSet Γ ρ) :
    IsRegularBohr Γ ρ := by
  intro δ hδ0 hδle
  obtain ⟨hc1, hc2⟩ := hconst δ hδ0 hδle
  have hcardpos : (0 : ℝ) < (Γ.card : ℝ) := by
    by_contra hc
    push Not at hc
    have hcard0 : (Γ.card : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
    rw [hcard0] at hδle
    simp at hδle
    linarith [hδle, hδ0]
  have hfac : 100 * δ * (Γ.card : ℝ) ≤ 1 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 100 * (Γ.card : ℝ) by positivity)).mp hδle
    nlinarith [h]
  have hcardnn : (0 : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := Nat.cast_nonneg _
  have hprodnn : 0 ≤ 100 * δ * (Γ.card : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hδ0.le) (Nat.cast_nonneg _)
  rw [hc1, hc2]
  constructor
  · calc (1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ)
        ≤ 1 * ((bohrSet Γ ρ).card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hfac, hprodnn]) hcardnn
      _ = ((bohrSet Γ ρ).card : ℝ) := one_mul _
  · calc ((bohrSet Γ ρ).card : ℝ) = 1 * ((bohrSet Γ ρ).card : ℝ) := (one_mul _).symm
      _ ≤ (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hprodnn]) hcardnn

/-- **Main deliverable (exact Ex. 7.3 at `γ265`, with width).**
For the shrunk cube `mᵢ = ⌊δNᵢ/12⌋₊`, `0 < δ ≤ 1/2`, `δNᵢ ≥ 12`,
prime `Nᵢ ≠ 2`, `0 < r`, **and the pairwise width hypothesis**
`∀ i j, ((100r+1)/(100r-1))·sliceLo i < sliceHi j`, there is a single
radius `ρ'` with
`doubledCube263 N (shrunkM265 δ N) = bohrSet (gamma265 N) ρ'` and
`IsRegularBohr (gamma265 N) ρ'`.  The radius is
`ρ' = (maxᵢ sliceLo i) / (1 - 1/(100r))`; its regularity window stays
inside the slice interval, where the Bohr set equals the doubled
cube.  See the file header / report for why some width hypothesis
is necessary in general. -/
theorem exists_regular_bohr_eq_doubledCube_shrunk266 {r : ℕ} {N : Fin r → ℕ}
    [∀ i, NeZero (N i)]
    (hr : 0 < r)
    (hprime : ∀ i, Nat.Prime (N i) ∧ N i ≠ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hlarge : ∀ i, 12 ≤ δ * (N i : ℝ))
    (hwidth : ∀ i j,
      ((100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1)) *
          sliceLo266 N (shrunkM265 δ N) i <
        sliceHi266 N (shrunkM265 δ N) j) :
    ∃ ρ' : ℝ, doubledCube263 N (shrunkM265 δ N) = bohrSet (gamma265 N) ρ' ∧
      IsRegularBohr (gamma265 N) ρ' ∧
      inSliceInterval266 N (shrunkM265 δ N) ρ' ∧
      (gamma265 N).card = r := by
  have hcardΓ : (gamma265 N).card = r := gamma265_card265 hprime
  have hmhalf := shrunk_add_one_le_half266 hprime hδ0 hδle hlarge
  have hLo_nn := shrunk_sliceLo_nonneg266 hprime hδ0 hδle hlarge
  have hrRpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  -- Maximising coordinate for the lower endpoints.
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0max⟩ :=
    Finset.exists_max_image Finset.univ (sliceLo266 N (shrunkM265 δ N)) hne
  set L0 : ℝ := sliceLo266 N (shrunkM265 δ N) i0 with hL0def
  set dmax : ℝ := 1 / (100 * (r : ℝ)) with hdmaxdef
  set ρ' : ℝ := L0 / (1 - dmax) with hρ'def
  set C : ℝ := (100 * (r : ℝ) + 1) / (100 * (r : ℝ) - 1) with hCdef
  have hdmax_pos : 0 < dmax := by
    rw [hdmaxdef]
    positivity
  have hdmax_le : dmax ≤ 1 / 100 := by
    rw [hdmaxdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hrR1]
  have hden_pos : (0 : ℝ) < 1 - dmax := by linarith [hdmax_le]
  have hden_le_one : (1 : ℝ) - dmax ≤ 1 := by linarith [hdmax_pos.le]
  have hL0nn : 0 ≤ L0 := hLo_nn i0
  have hρ'nn : 0 ≤ ρ' := div_nonneg hL0nn hden_pos.le
  have hρ'geL0 : L0 ≤ ρ' := by
    rw [hρ'def, le_div_iff₀ hden_pos]
    have h := mul_le_mul_of_nonneg_left hden_le_one hL0nn
    nlinarith [h]
  have hCeq : (1 + dmax) * ρ' = C * L0 := by
    rw [hρ'def, hCdef, hdmaxdef]
    have hrne : (r : ℝ) ≠ 0 := hrRpos.ne'
    have h100 : (0 : ℝ) < 100 * (r : ℝ) - 1 := by nlinarith [hrR1]
    field_simp
  have hupper : ∀ j, (1 + dmax) * ρ' < sliceHi266 N (shrunkM265 δ N) j := by
    intro j
    rw [hCeq]
    exact hwidth i0 j
  have hρ'_lt_Hi : ∀ j, ρ' < sliceHi266 N (shrunkM265 δ N) j := by
    intro j
    refine lt_of_le_of_lt ?_ (hupper j)
    have hnn : 0 ≤ dmax * ρ' := mul_nonneg hdmax_pos.le hρ'nn
    linarith [hnn]
  have hρ'mem : inSliceInterval266 N (shrunkM265 δ N) ρ' := by
    intro i
    exact ⟨le_trans (hi0max i (Finset.mem_univ i)) hρ'geL0, hρ'_lt_Hi i⟩
  have hmain_eq : bohrSet (gamma265 N) ρ' =
      doubledCube263 N (shrunkM265 δ N) :=
    bohrSet_gamma265_eq_doubledCube_of_mem266 hprime hmhalf hρ'mem
  refine ⟨ρ', hmain_eq.symm, ?_, hρ'mem, hcardΓ⟩
  apply IsRegularBohr_of_const_on_window266
  intro ε hε0 hεleΓ
  have hεle : ε ≤ dmax := by
    rw [hdmaxdef]
    rwa [hcardΓ] at hεleΓ
  -- Lower window radius is in the slice interval.
  have hmem_lo : inSliceInterval266 N (shrunkM265 δ N) ((1 - ε) * ρ') := by
    intro i
    constructor
    · refine le_trans (hi0max i (Finset.mem_univ i)) ?_
      have hge : (1 - dmax) * ρ' ≤ (1 - ε) * ρ' :=
        mul_le_mul_of_nonneg_right (by linarith [hεle]) hρ'nn
      have heq0 : (1 - dmax) * ρ' = L0 := by
        rw [hρ'def, mul_div_cancel₀ _ hden_pos.ne']
      linarith [hge, heq0.le]
    · have hle : (1 - ε) * ρ' ≤ ρ' := by
        have hnn : 0 ≤ ε * ρ' := mul_nonneg hε0.le hρ'nn
        linarith [hnn]
      exact lt_of_le_of_lt hle (hρ'_lt_Hi i)
  -- Upper window radius is in the slice interval.
  have hmem_hi : inSliceInterval266 N (shrunkM265 δ N) ((1 + ε) * ρ') := by
    intro i
    constructor
    · have hge : ρ' ≤ (1 + ε) * ρ' := by
        have hnn : 0 ≤ ε * ρ' := mul_nonneg hε0.le hρ'nn
        linarith [hnn]
      exact le_trans (le_trans (hi0max i (Finset.mem_univ i)) hρ'geL0) hge
    · have hle : (1 + ε) * ρ' ≤ (1 + dmax) * ρ' :=
        mul_le_mul_of_nonneg_right (by linarith [hεle]) hρ'nn
      exact lt_of_le_of_lt hle (hupper i)
  have hEqLo := bohrSet_gamma265_eq_doubledCube_of_mem266 hprime hmhalf hmem_lo
  have hEqHi := bohrSet_gamma265_eq_doubledCube_of_mem266 hprime hmhalf hmem_hi
  exact ⟨hEqLo.trans hmain_eq.symm, hEqHi.trans hmain_eq.symm⟩

end Erdos787Analytic.Sub304Ex73Exact

#print axioms Erdos787Analytic.Sub304Ex73Exact.norm_stdChar_le_iff_of_mem266
#print axioms Erdos787Analytic.Sub304Ex73Exact.mem_interval_of_norm_stdChar_equiv266
#print axioms Erdos787Analytic.Sub304Ex73Exact.bohrSet_gamma265_eq_doubledCube_iff266
#print axioms Erdos787Analytic.Sub304Ex73Exact.exists_mem_sliceInterval_shrunk266
#print axioms Erdos787Analytic.Sub304Ex73Exact.exists_regular_bohr_eq_doubledCube_shrunk266
