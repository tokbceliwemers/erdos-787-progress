import Erdos787Analytic.Sub307Prop810
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Combinatorics.Hall.Basic

/-!
# Sub267: PrimeSupply810 at large scales, from Mathlib's PNT

Scratch only: `C:\Temp\opencode\sub267_primesupply.lean` (+ report
`C:\Temp\opencode\sub267_primesupply.md`). No edits outside scratch.

Target (verbatim from `Erdos787Analytic/Sub307Prop810.lean`, lines 613-615):

```
def PrimeSupply810 (δ : ℝ) (Ns : Fin r → ℕ) : Prop :=
  ∃ p : Fin r → ℕ, Function.Injective p ∧ ∀ i, Nat.Prime (p i) ∧ p i ≠ 2
    ∧ δ * (Ns i : ℝ) / 2 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ δ * (Ns i : ℝ)
```

Consumption in `prop810810` (Sub307 line 650): `δ = ε / (2r)`, `2 ≤ r`,
`0 < ε ≤ 1/10`, arbitrary `Ns` (only forced `Ns i > 0` from `A ⊆ box261 Ns`
nonempty). Injectivity and `Prime ∧ ≠ 2` are used only for niceness (1)
`IsNice810` (Sub307 line 1344); the bounds `δN_i/2 ≤ p_i ≤ δN_i` are used
throughout the averaging core.

**The unrestricted statement is false at small scales** (see
`primeSupply810_false_small` below: `δ = 1/40`, `Ns ≡ 1` has no prime in
`[1/80, 1/40]`). What is true, and proved here, is the large-scale form:

`∃ X₀, ∀ δ Ns, (∀ i, X₀ ≤ δ * N_i) → PrimeSupply810 δ Ns`

with `X₀` depending only on `r` (nonconstructive, extracted from the PNT
asymptotic; Mathlib gives no explicit error term).

Proof route:
1. Mathlib PNT (`Nat.isEquivalent_primeCounting`,
   `Mathlib.NumberTheory.LSeries.WeakPNT`): `π(⌊x⌋₊) ~ x / log x`.
   Hence `x / log x → ∞` and ratio bounds `3/4 < π(y)/(y/log y) < 5/4`
   eventually. For `x ≥ 128`, `log x ≤ (7/6) log (x/2)`, so
   `π(x) - π(x/2) ≥ (1/48) * (x / log x)` eventually, in particular
   `π(x) - π(x/2) ≥ r` eventually: each interval `(x/2, x]` contains
   at least `r` primes, all `≠ 2`.
2. Distinctness across coordinates: Hall's marriage theorem
   (`Finset.all_card_le_biUnion_card_iff_exists_injective`). For any
   `s ⊆ Fin r` nonempty, `s.biUnion t ⊇ t i₀` for `i₀ ∈ s`, so
   `#s ≤ r ≤ #(t i₀) ≤ #(s.biUnion t)`. This is the greedy/Hall argument:
   each interval individually has `≥ r` primes, so overlaps are harmless.

Small scales (`δN_i < X₀` for some `i`) are NOT discharged here: at those
scales `PrimeSupply810` can be false, and `prop810810` as stated in Sub307
consumes it for all `Ns`. Handling small coordinates in Prop 8.10 needs
the paper's separate small-coordinate fixing (projection/rank drop,
Sub307 §3 core `exists_slice_ge810`), i.e. a modified consumption of the
prime supply, not this lemma. See report.
-/

open Filter Asymptotics
open scoped Topology

namespace Erdos787Analytic.Sub309PrimeSupply

/-- `x / log x → ∞`, from `π(⌊x⌋₊) → ∞` and PNT `π ~ x / log x`
(`IsEquivalent.tendsto_atTop`). -/
theorem tendsto_x_div_log_atTop :
    Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have hpi : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)
  exact Nat.isEquivalent_primeCounting.tendsto_atTop hpi

/-- **Many primes in `(x/2, x]`**: for every real `R`, eventually
`π(⌊x⌋₊) - π(⌊x/2⌋₊) ≥ R` (as reals). Proof: ratio bounds `3/4, 5/4`
from PNT at `x` and `x/2`, plus `log x ≤ (7/6) log (x/2)` for `x ≥ 128`
(`log(x/2) ≥ log 64 = 6 log 2`), giving
`π(x) - π(x/2) ≥ (3/4 - (5/4)(1/2)(7/6)) (x/log x) = (1/48)(x/log x)`. -/
theorem eventually_primeCounting_sub_ge (R : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      R ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  have hPNT := Nat.isEquivalent_primeCounting
  have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hratio : Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hPNT
    simpa only [Pi.div_def] using h
  have hhalfAtTop : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)
  have hratio_half : Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)
        / ((x / 2) / Real.log (x / 2))) atTop (𝓝 1) :=
    hratio.comp hhalfAtTop
  have hev1 : ∀ᶠ x : ℝ in atTop,
      (3 / 4 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)
        ∧ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 5 / 4 :=
    hratio.eventually (Ioo_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 5 / 4 by norm_num))
  have hev2 : ∀ᶠ x : ℝ in atTop,
      (3 / 4 : ℝ) < (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)
          / ((x / 2) / Real.log (x / 2))
        ∧ (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)
          / ((x / 2) / Real.log (x / 2)) < 5 / 4 :=
    hratio_half.eventually (Ioo_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 5 / 4 by norm_num))
  have hlarge := tendsto_x_div_log_atTop.eventually_ge_atTop (48 * R)
  filter_upwards [hev1, hev2, hlarge, eventually_ge_atTop (128 : ℝ)]
    with x h1 h2 h3 hx128
  have hxpos : (0 : ℝ) < x := by linarith
  have hhpos : (0 : ℝ) < x / 2 := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogh : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
  have hlog64 : Real.log (64 : ℝ) ≤ Real.log (x / 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog64eq : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    norm_num
  have hlogrel : Real.log x ≤ (7 / 6) * Real.log (x / 2) := by
    have heq : Real.log x = Real.log 2 + Real.log (x / 2) := by
      calc Real.log x = Real.log (2 * (x / 2)) := by congr 1; ring
        _ = Real.log 2 + Real.log (x / 2) :=
            Real.log_mul (by norm_num) hhpos.ne'
    have h2le : 6 * Real.log 2 ≤ Real.log (x / 2) := by
      rw [← hlog64eq]; exact hlog64
    rw [heq]
    linarith
  have hden : (0 : ℝ) < x / Real.log x := div_pos hxpos hlogx
  have hdenh : (0 : ℝ) < (x / 2) / Real.log (x / 2) := div_pos hhpos hlogh
  have hlow : (3 / 4 : ℝ) * (x / Real.log x)
      < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    (lt_div_iff₀ hden).mp h1.1
  have hup0 : (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)
      < (5 / 4 : ℝ) * ((x / 2) / Real.log (x / 2)) :=
    (div_lt_iff₀ hdenh).mp h2.2
  have hkey : (5 / 4 : ℝ) * ((x / 2) / Real.log (x / 2))
      ≤ (35 / 48 : ℝ) * (x / Real.log x) := by
    have hmul := mul_le_mul_of_nonneg_left hlogrel
      (show (0 : ℝ) ≤ (5 / 8) * x by positivity)
    have hcross : ((5 / 4 : ℝ) * (x / 2)) * Real.log x
        ≤ ((35 / 48 : ℝ) * x) * Real.log (x / 2) := by
      calc ((5 / 4 : ℝ) * (x / 2)) * Real.log x
          = ((5 / 8) * x) * Real.log x := by ring
        _ ≤ ((5 / 8) * x) * ((7 / 6) * Real.log (x / 2)) := hmul
        _ = ((35 / 48 : ℝ) * x) * Real.log (x / 2) := by ring
    calc (5 / 4 : ℝ) * ((x / 2) / Real.log (x / 2))
        = ((5 / 4 : ℝ) * (x / 2)) / Real.log (x / 2) :=
          (mul_div_assoc _ _ _).symm
      _ ≤ ((35 / 48 : ℝ) * x) / Real.log x :=
          (div_le_div_iff₀ hlogh hlogx).mpr hcross
      _ = (35 / 48 : ℝ) * (x / Real.log x) := mul_div_assoc _ _ _
  have hup : (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)
      ≤ (35 / 48 : ℝ) * (x / Real.log x) := le_trans hup0.le hkey
  linarith [hlow, hup, h3]

/-- Nonconstructive threshold: `∃ X₀ ≥ 128`, beyond which the half-interval
`(x/2, x]` contains at least `r` primes (counted with multiplicity-free
`primeCounting` difference, over ℝ). Depends only on `r`. -/
theorem exists_threshold (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (r : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)
        - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (eventually_primeCounting_sub_ge (r : ℝ))
  exact ⟨max a 128, le_max_right _ _,
    fun x hx => ha x (le_trans (le_max_left _ _) hx)⟩

/-- Odd primes in the half-interval `(x/2, x]` as a finset:
`primesLE ⌊x⌋₊ \ primesLE ⌊x/2⌋₊`. -/
noncomputable def halfIntervalPrimes267 (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x / 2⌋₊

/-- Membership spec: every member is an odd prime in `[x/2, x]`
(`x ≥ 128` forces `> 64`, hence `≠ 2`). -/
theorem halfIntervalPrimes267_spec {x : ℝ} (hx : 128 ≤ x) {p : ℕ}
    (hp : p ∈ halfIntervalPrimes267 x) :
    p.Prime ∧ p ≠ 2 ∧ x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  rw [halfIntervalPrimes267, Finset.mem_sdiff] at hp
  obtain ⟨hpLE, hpnot⟩ := hp
  have hprime : p.Prime := (Nat.mem_primesLE.mp hpLE).2
  have hslow : ⌊x / 2⌋₊ < p := by
    by_contra hle
    push_neg at hle
    exact hpnot (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  have hge : x / 2 ≤ (p : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x / 2)
    have h2 : (⌊x / 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hslow
    linarith
  have hle : (p : ℝ) ≤ x := by
    have hple : p ≤ ⌊x⌋₊ := (Nat.mem_primesLE.mp hpLE).1
    have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hple
    have h2 := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
    linarith
  refine ⟨hprime, ?_, hge, hle⟩
  rintro rfl
  norm_num at hge
  linarith

/-- Cardinality: at or beyond the threshold `X₀` (for this `r`), the
half-interval finset has at least `r` elements. -/
theorem card_halfIntervalPrimes267_ge {r : ℕ} {X₀ x : ℝ} (hX : 128 ≤ X₀)
    (hthr : ∀ y : ℝ, X₀ ≤ y → (r : ℝ)
      ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ)
        - (Nat.primeCounting ⌊y / 2⌋₊ : ℝ))
    (hx : X₀ ≤ x) :
    r ≤ (halfIntervalPrimes267 x).card := by
  have hx128 : 128 ≤ x := le_trans hX hx
  have hmono : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Nat.primesLE ⌊x / 2⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ :=
    Nat.primesLE_mono hmono
  have hcard : (halfIntervalPrimes267 x).card
      = Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ := by
    rw [halfIntervalPrimes267, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hpi_mono : Nat.primeCounting ⌊x / 2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting hmono
  have hcast : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ)
        - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    Nat.cast_sub hpi_mono
  have hreal : (r : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    rw [hcast]; exact hthr x hx
  rw [hcard]
  exact_mod_cast hreal

/-- **Discharge of `PrimeSupply810` at large scales.** There is a threshold
`X₀` (depending only on `r`, `≥ 128`) such that for every `δ` and `Ns` with
`δ * N_i ≥ X₀` for all `i`, `PrimeSupply810 δ Ns` holds verbatim (Sub307
definition): distinct odd primes `p_i ∈ [δN_i/2, δN_i]`.

Distinctness is by Hall: each coordinate's prime finset has `≥ r` elements,
so for any `s ⊆ Fin r`, `#s ≤ r ≤ #(t i₀) ≤ #(s.biUnion t)` for `i₀ ∈ s`. -/
theorem exists_primeSupply810_threshold (r : ℕ) :
    ∃ X₀ : ℝ, ∀ (δ : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X₀ ≤ δ * (Ns i : ℝ)) →
        Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns := by
  obtain ⟨X₀, hX128, hthr⟩ := exists_threshold r
  refine ⟨X₀, fun δ Ns hlarge => ?_⟩
  have hcardt : ∀ i, r ≤ (halfIntervalPrimes267 (δ * (Ns i : ℝ))).card :=
    fun i => card_halfIntervalPrimes267_ge hX128 hthr (hlarge i)
  have hhall : ∀ s : Finset (Fin r),
      s.card ≤ (s.biUnion fun i => halfIntervalPrimes267 (δ * (Ns i : ℝ))).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      calc s.card ≤ r := by
            have h := Finset.card_le_univ s
            simpa [Fintype.card_fin] using h
        _ ≤ (halfIntervalPrimes267 (δ * (Ns i₀ : ℝ))).card := hcardt i₀
        _ ≤ (s.biUnion fun i => halfIntervalPrimes267 (δ * (Ns i : ℝ))).card :=
            Finset.card_le_card
              (Finset.subset_biUnion_of_mem
                (fun i => halfIntervalPrimes267 (δ * (Ns i : ℝ))) hi₀)
  obtain ⟨p, hpinj, hpmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => halfIntervalPrimes267 (δ * (Ns i : ℝ)))).mp hhall
  unfold Erdos787Analytic.Sub307Prop810.PrimeSupply810
  refine ⟨p, hpinj, fun i => ?_⟩
  have hspec := halfIntervalPrimes267_spec
    (x := δ * (Ns i : ℝ)) (le_trans hX128 (hlarge i)) (hpmem i)
  exact hspec

/-- The form consumed by `prop810810` (Sub307 line 650), at large scales:
with `δ = ε / (2r)`, `PrimeSupply810 δ Ns` holds once every
`δ * N_i ≥ X₀(r)`. -/
theorem exists_primeSupply810_eps_threshold (r : ℕ) :
    ∃ X₀ : ℝ, ∀ (ε : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X₀ ≤ (ε / (2 * (r : ℝ))) * (Ns i : ℝ)) →
        Erdos787Analytic.Sub307Prop810.PrimeSupply810
          (ε / (2 * (r : ℝ))) Ns := by
  obtain ⟨X₀, hX₀⟩ := exists_primeSupply810_threshold r
  exact ⟨X₀, fun _ Ns hlarge => hX₀ _ Ns hlarge⟩

/-- **Small scales are genuinely false**: `PrimeSupply810 (1/40) (fun _ => 1)`
fails for any nonempty index type (the interval `[1/80, 1/40]` contains no
prime `≥ 2`). Hence Sub307's `prop810810` hypothesis `hprime`, stated for
all `Ns`, cannot be discharged at all scales by any prime-distribution
result; Prop 8.10 at small coordinates needs the separate small-coordinate
fixing (rank drop) from the paper, not a prime supply. -/
theorem primeSupply810_false_small {r : ℕ} (i₀ : Fin r) :
    ¬ @Erdos787Analytic.Sub307Prop810.PrimeSupply810 r (1 / 40)
      (fun _ : Fin r => (1 : ℕ)) := by
  rintro ⟨p, -, hp⟩
  have hprime : (p i₀).Prime := (hp i₀).1
  have hle : (p i₀ : ℝ) ≤ (1 / 40) * ((fun _ => 1) i₀ : ℝ) := (hp i₀).2.2.2
  have h2 : (2 : ℝ) ≤ (p i₀ : ℝ) := by exact_mod_cast hprime.two_le
  simp at hle
  linarith

end Erdos787Analytic.Sub309PrimeSupply

-- Inventory checks (exact Mathlib names used above).
#check @Nat.isEquivalent_primeCounting
#check @Nat.tendsto_primeCounting
#check @Finset.all_card_le_biUnion_card_iff_exists_injective
#check @Erdos787Analytic.Sub307Prop810.PrimeSupply810
#check @Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold
#check @Erdos787Analytic.Sub309PrimeSupply.primeSupply810_false_small

#print axioms Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold
