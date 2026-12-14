import Erdos787Analytic.Sub368RankSplit
import Erdos787Analytic.Sub348Red273
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub315SmoothAlign
import Erdos787Analytic.Sub309PrimeSupply
import Erdos787Analytic.Sub329Rank1Fix
import Erdos787Analytic.Sub342Capstone2
import Erdos787Analytic.Sub322KmRecord2

/-!
# Sub279: rank-1 configurations via the rank-2 split (Sub368) at `r' = 2`

Scratch only: `C:\Temp\opencode\sub279_rank2red.lean` (+ report
`C:\Temp\opencode\sub279_rank2red.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub279_rank2red.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub369Rank2Red`.

## Effective parameters (large case)

Original rank `r = 1`; effective δ-rank `R = max(r,2) = 2`, reduced rank
`r' = 2`, `δ = delta269 2 = 1/2048`, `ε = 1/512`.
Threshold side
`B279 = ⌈1024·2·T271Strong273 2⌉₊` (`T271Strong273` = Sub338).
For a split box with both sides `≥ B279`,
`δ·side ≥ T271Strong273 2 ≥ X0S273 2 + 1` (Sub338, §1 below), so
Sub338 `exists_primeSupply810_threshold_strong273` at `r' = 2` applies.
The split is Sub368 `rank_one_split` (needs `N ≥ 4·B279·(B279+1)`):
`|A| ≤ 4|A'|`, no density loss `μ ≤ μ'`, `midCount (image) ≤ midCount A`,
`Freiman2Hom261`, sides `≥ B279`.

`Reduced810Form273` (Sub348, discharged by Sub347
`reduced810Form272_variant`) is applied at `(r', R) = (2, 2)`:
`Cp272_512 2 2 = 28`, `Cs272_512 2 2 = 33 + log₂24` (§3; the
`2·log₂(R/r')` terms vanish). Its bounded-`p` premises are discharged
unconditionally here:
* smoothing: Sub315 `smoothing810_268` (needs `(pᵢ+1) ≤ δNᵢ`, supplied
  as a Reduced premise, and `r'·δ = ε/2`, i.e. `2·(1/2048) = 1/1024` ✓,
  `δ ≤ 1/40`);
* alignment: Sub315 `alignment810_268` (`0 ≤ δ ≤ 1/40`, `3 ≤ pᵢ`).

## Terminal constants audit (load-bearing discrepancy)

The many branch of `Outcome270` at `(r',Cp) = (2,28)` is
`2^(-56)·μ'·|A'|² ≤ midCount(image)`. With `μ' ≥ μ` and
`|A| ≤ 4|A'|` this gives only
`2^(-60)·μ·|A|² ≤ midCount A` (factor `2^(-56)/16`).
Hence the often-quoted "`κ = 1/4` (Outcome) `↦ κ = 1/64`
(ManyProps270-form) by the factor-16 transfer" is **false** for the
actual `Outcome270` many branch: it ignores the factor
`(r')^(-(Cp·r')) = 2^(-56)`. Numerically `2^(-60) < 1/64`
(`transfer_coeff_lt_kappa64_279` below), so `ManyProps270` at
`κ = 1/4` (resp. a bare `κ = 1/64` at rank 1, where the
`(rank)^(-(Cprog·rank))` factor is `1`) does **not** follow.
The honest amended terminal predicate proved here is
`ManyProps279` with coefficient `(1/64)·2^(-56) = 2^(-62)` at rank 1
(`many279_coeff_eq279`): the nominal `1/64` times the rank-2
`Cp`-factor. In `final_arith` exponent terms this is a shift of
`62` (not `6`): `D + 62 ≤ 2·D^12` for `D ≥ 2`
(`D_add_sixtytwo_le279`; `D_add_six_le279` is also proved — it is the
correct arithmetic for a hypothetical bare `κ = 1/64`, insufficient
for the actual transfer). The `+2` coefficient of `C0total` still
absorbs `D+62` at `D ≥ 2` since `62 ≤ 2^12`, so no constant change
is needed beyond amending the terminal predicate to `ManyProps279`.

Successor (`StepProps270`, Sub342) rank field is
`(c'.1:ℝ) ≤ (c.1:ℝ) + K63·(d0+2)^8` — **not** `c'.1 ≤ c.1`. So a
rank-2 successor of a rank-1 config is legitimate iff
`2 ≤ 1 + K63·(d0+2)^8` (`rankStep279`, from `1 ≤ K63`, `d0 ≥ 0`).
The increment branch of `Outcome270` has factor
`1 + ε/2 = 1 + 1/1024` ✓ exactly `StepProps270`'s. Its size retention
needs `2 + 2·Cs272_512 2 2 ≤ loss270 … 1` (`lossDom279`); at rank 1
the `Csize·r·log₂r` term of `loss270` vanishes, so this must come
from the `C10·(d0+2)^10` term: `1 ≤ C10` already gives
`loss270 … 1 ≥ 1025 > 78 ≥ 2 + 2·Cs272_512 2 2`
(`lossDom279_of_C10ge279`, using `log₂24 ≤ 5`).

The **nice** branch of `Outcome270` is not itself a `StepProps270`
successor (density retention `(1-5ε)μ'`, no increment); it is
returned verbatim as the third disjunct `NiceInterm279` of
`LargeOutcome279` — exactly the `IsNice810 (delta269 2)`-input that
Sub342 `step270`'s nice-branch machinery (`hRepair` + Prop 8.9 +
Lemma 8.4 + B3) consumes at rank 2. Converting it to a
`StepProps270` successor of the rank-1 config needs that record
machinery (and a loss comparison `loss270 … 2` vs `loss270 … 1`);
it is not claimed here.

## Two-case form (`Rank1Form279`)

* **Large** `N ≥ 4·B279·(B279+1)`: unconditional
  `LargeOutcome279` = `ManyProps279 ∨ StepProps270-successor ∨
  NiceInterm279` (split + Sub348 variant + Sub338 prime supply
  (incl. the strict `(pᵢ+1) ≤ δNᵢ` supply of §2) + Sub315
  smoothing/alignment).
* **Small** `N < 4·B279·(B279+1)`: the rank-2 route's prime supply
  genuinely fails at mid-range `N` (sides `≥ B'` from an optimal
  split satisfy `δ·side ≥ X0S273 2` only for the threshold `B279`).
  Small case is therefore the `Rank1Needed271` form (κ = 1/4,
  `μ ≤ 1/2`) modulo Sub329 `RothInput271`, converted to
  `ManyProps279 ∨ StepProps270` (`StepProps269` of Sub329/Sub322
  converts definitionally to `StepProps270`, §4). Diagonal
  `μ|A| ≤ 2` is unconditional (Sub329 `many14_of_small271`).
-/

open Erdos787Analytic.Sub281Km6

namespace Erdos787Analytic.Sub369Rank2Red

/-! ## §1. The threshold side `B279` and `δ·side ≥ X0S273 2` -/

/-- Threshold side: `B279 = ⌈1024·2·T271Strong273 2⌉₊`. -/
noncomputable def B279 : ℕ :=
  ⌈(1024 * 2
    * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2 : ℝ)⌉₊

theorem B279_pos279 : 1 ≤ B279 := by
  unfold B279
  exact Nat.ceil_pos.mpr
    (mul_pos (by norm_num)
      (Erdos787Analytic.Sub338PrimeStrong.T271Strong273_pos273 2))

theorem B279_ge279 :
    (2048 : ℝ)
      * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2
      ≤ (B279 : ℝ) := by
  have h := Nat.le_ceil
    (1024 * 2
      * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2 : ℝ)
  unfold B279
  calc (2048 : ℝ)
        * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2
      = 1024 * 2
          * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2 := by ring
    _ ≤ ((⌈(1024 * 2
          * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2 : ℝ)⌉₊ : ℕ)
          : ℝ) := h

theorem T271Strong273_two_ge279 :
    Erdos787Analytic.Sub338PrimeStrong.X0S273 2 + 1
      ≤ Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2 := by
  unfold Erdos787Analytic.Sub338PrimeStrong.T271Strong273
  have hmem : (2 : ℕ) ∈ Finset.range (2 + 1) :=
    Finset.mem_range.mpr (by norm_num)
  exact Finset.single_le_sum
    (f := fun k => Erdos787Analytic.Sub338PrimeStrong.X0S273 k + 1)
    (fun i _ => by
      have h := Erdos787Analytic.Sub338PrimeStrong.X0S273_pos273 i
      linarith) hmem

theorem delta269_two279 :
    Erdos787Analytic.Sub324PrimeSmall.delta269 2 = 1 / 2048 := by
  unfold Erdos787Analytic.Sub324PrimeSmall.delta269
  norm_num

/-- Sides `≥ B279` meet the Sub338 strong threshold at `r' = 2`:
`X0S273 2 ≤ delta269 2 · side`. -/
theorem X0S273_two_le_delta_mul279 {Ns' : Fin 2 → ℕ}
    (hside : ∀ j, B279 ≤ Ns' j) (j : Fin 2) :
    Erdos787Analytic.Sub338PrimeStrong.X0S273 2
      ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' j : ℝ) := by
  have hTX := T271Strong273_two_ge279
  have hB := B279_ge279
  have hBj : (B279 : ℝ) ≤ (Ns' j : ℝ) := by exact_mod_cast hside j
  rw [delta269_two279]
  have h2048 : (2048 : ℝ)
        * Erdos787Analytic.Sub338PrimeStrong.T271Strong273 2
      ≤ (Ns' j : ℝ) := le_trans hB hBj
  linarith [hTX, h2048]

/-! ## §2. Strict prime supply: `(pᵢ+1) ≤ δ·Nᵢ` at sides `≥ B279`

Sub338 gives ≥ `r'+1 = 3` primes in `(x/2, x]` for `x ≥ X0S273 2`;
at most one of them (the integer `⌊x⌋₊`) can violate `(p+1) ≤ x`,
so ≥ 2 primes satisfy the strict upper bound, and Hall (as in
Sub338) gives an injective choice. This is the prime the smoothing
premise `(pᵢ+1) ≤ δNᵢ` can actually consume. -/

/-- Primes in the half-interval satisfying the strict `(p+1) ≤ x`. -/
noncomputable def strictHalfPrimes279 (x : ℝ) : Finset ℕ :=
  (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267 x).filter
    (fun p => (p : ℝ) + 1 ≤ x)

theorem mem_strictHalfPrimes279 {x : ℝ} {p : ℕ} :
    p ∈ strictHalfPrimes279 x
      ↔ p ∈ Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267 x
        ∧ (p : ℝ) + 1 ≤ x :=
  Finset.mem_filter

theorem card_strictHalfPrimes279_ge_two {x : ℝ}
    (hx : Erdos787Analytic.Sub338PrimeStrong.X0S273 2 ≤ x) :
    2 ≤ (strictHalfPrimes279 x).card := by
  have hx128 : (128 : ℝ) ≤ x :=
    le_trans (by
      have h := Erdos787Analytic.Sub338PrimeStrong.X0S273_ge_16384273 2
      linarith) hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hcard3 :
      3 ≤ (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
        x).card := by
    apply Erdos787Analytic.Sub309PrimeSupply.card_halfIntervalPrimes267_ge
      (r := 3)
      (X₀ := Erdos787Analytic.Sub338PrimeStrong.X0S273 2)
    · have h := Erdos787Analytic.Sub338PrimeStrong.X0S273_ge_16384273 2
      linarith
    · intro y hy
      have h := Erdos787Analytic.Sub338PrimeStrong.primeCounting_real_sub_ge_X0S273
        (r := 2) hy
      push_cast
      push_cast at h
      linarith
    · exact hx
  have hnotcard :
      ((Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267 x).filter
        (fun p : ℕ => ¬ ((p : ℝ) + 1 ≤ x))).card ≤ 1 := by
    have hsub : (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267 x).filter
          (fun p : ℕ => ¬ ((p : ℝ) + 1 ≤ x))
        ⊆ {⌊x⌋₊} := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hphalf, hpnot⟩ := hp
      have hspec := Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267_spec
        hx128 hphalf
      have hpnot' : ¬ ((p : ℝ) + 1 ≤ x) := hpnot
      have hple : p ≤ ⌊x⌋₊ := Nat.le_floor hspec.2.2.2
      rw [Finset.mem_singleton]
      by_contra hne
      have hplt : p < ⌊x⌋₊ := lt_of_le_of_ne hple hne
      have hp1 : (p : ℝ) + 1 ≤ x := by
        calc (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hplt
          _ ≤ x := Nat.floor_le hx0
      exact hpnot' hp1
    refine le_trans (Finset.card_le_card hsub) ?_
    have hcard1 := Finset.card_singleton ⌊x⌋₊
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267 x)
    (fun p : ℕ => (p : ℝ) + 1 ≤ x)
  unfold strictHalfPrimes279
  omega

/-- **Strict prime supply at sides `≥ B279`** (injective odd primes
with `(pᵢ+1) ≤ δ·Nᵢ`, `δ = delta269 2`). -/
theorem primeSupply_strict279 {Ns' : Fin 2 → ℕ}
    (hside : ∀ j, B279 ≤ Ns' j) :
    ∃ p : Fin 2 → ℕ, Function.Injective p ∧ ∀ i,
      Nat.Prime (p i) ∧ p i ≠ 2
        ∧ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) / 2
            ≤ (p i : ℝ)
        ∧ (p i : ℝ) + 1
            ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ)
        ∧ (p i : ℝ)
            ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) := by
  have hxge : ∀ i, Erdos787Analytic.Sub338PrimeStrong.X0S273 2
      ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) :=
    fun i => X0S273_two_le_delta_mul279 hside i
  have hcardt : ∀ i, 2 ≤ (strictHalfPrimes279
      (Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ))).card :=
    fun i => card_strictHalfPrimes279_ge_two (hxge i)
  have hhall : ∀ s : Finset (Fin 2),
      s.card ≤ (s.biUnion (fun i => strictHalfPrimes279
        (Erdos787Analytic.Sub324PrimeSmall.delta269 2
          * (Ns' i : ℝ)))).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      calc s.card ≤ 2 := by
            have h := Finset.card_le_univ s
            simpa [Fintype.card_fin] using h
        _ ≤ (strictHalfPrimes279
              (Erdos787Analytic.Sub324PrimeSmall.delta269 2
                * (Ns' i₀ : ℝ))).card := hcardt i₀
        _ ≤ (s.biUnion (fun i => strictHalfPrimes279
              (Erdos787Analytic.Sub324PrimeSmall.delta269 2
                * (Ns' i : ℝ)))).card :=
            Finset.card_le_card
              (Finset.subset_biUnion_of_mem
                (fun i => strictHalfPrimes279
                  (Erdos787Analytic.Sub324PrimeSmall.delta269 2
                    * (Ns' i : ℝ))) hi₀)
  obtain ⟨p, hpinj, hpmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => strictHalfPrimes279
        (Erdos787Analytic.Sub324PrimeSmall.delta269 2
          * (Ns' i : ℝ)))).mp hhall
  refine ⟨p, hpinj, fun i => ?_⟩
  have hmem := mem_strictHalfPrimes279.mp (hpmem i)
  have hx128 : (128 : ℝ)
      ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) :=
    le_trans (by
      have h := Erdos787Analytic.Sub338PrimeStrong.X0S273_ge_16384273 2
      linarith) (hxge i)
  have hspec := Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267_spec
    hx128 hmem.1
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hmem.2, hspec.2.2.2⟩

/-! ## §3. Constants at `(R, r') = (2, 2)`, `ManyProps279`, exponent audit -/

theorem Cp272_512_two_two279 :
    Erdos787Analytic.Sub347Red810.Cp272_512 2 2 = 28 := by
  rw [Erdos787Analytic.Sub347Red810.Cp272_512_eq]
  norm_num

theorem Cs272_512_two_two279 :
    Erdos787Analytic.Sub347Red810.Cs272_512 2 2
      = 33 + Real.logb 2 24 := by
  rw [Erdos787Analytic.Sub347Red810.Cs272_512_eq]
  norm_num

theorem two_rpow_neg56_le_one279 : (2 : ℝ) ^ (-(56 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)

theorem two_rpow_neg6_eq279 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
  rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

/-- The actual many-transfer coefficient `2^(-60)` is `< 1/64`:
a bare rank-1 `κ = 1/64` predicate does not follow from the
`Outcome270` many branch (see header). -/
theorem transfer_coeff_lt_kappa64_279 :
    (2 : ℝ) ^ (-(60 : ℝ)) < 1 / 64 := by
  have h : (2 : ℝ) ^ (-(60 : ℝ)) < (2 : ℝ) ^ (-(6 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rwa [two_rpow_neg6_eq279] at h

theorem many279_coeff_eq279 :
    (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ)) = (2 : ℝ) ^ (-(62 : ℝ)) := by
  have h64 : (1 / 64 : ℝ) = (2 : ℝ) ^ (-(6 : ℝ)) :=
    two_rpow_neg6_eq279.symm
  rw [h64, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (-(6 : ℝ)) + -(56 : ℝ) = -(62 : ℝ) by norm_num]

/-- **Amended terminal many predicate at nominal `κ = 1/64`**,
with the rank-2 `Cp`-factor `2^(-56)` retained explicitly:
coeff `(1/64)·2^(-56) = 2^(-62)` at rank 1. -/
def ManyProps279 {Cprog : ℝ}
    (c : Erdos787Analytic.Sub302KmAssembly.Cfg265) : Prop :=
  (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
    * (c.1 : ℝ) ^ (-(Cprog * (c.1 : ℝ)))
    * Erdos787Analytic.Sub302KmAssembly.density265 c
    * (c.2.2.card : ℝ) ^ 2
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ)

theorem many279_rank1_iff279 {Cprog : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} :
    ManyProps279 (Cprog := Cprog) ⟨1, Ns, A⟩
      ↔ (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
          * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          ≤ ((midCount261 A : ℕ) : ℝ) := by
  simp [ManyProps279, Erdos787Analytic.Sub302KmAssembly.density265]

/-- `ManyPropsWeak (1/4)` (rank 1) implies `ManyProps279`:
coefficient weakening `2^(-62) ≤ 1/4`. -/
theorem many279_of_manyWeak279 {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (h : Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    ManyProps279 (Cprog := 28) ⟨1, Ns, A⟩ := by
  rw [many279_rank1_iff279]
  have hcoeff : (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ)) ≤ 1 / 4 := by
    have hle1 := two_rpow_neg56_le_one279
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(56 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    linarith [hle1, hnn]
  have hprodnn : (0 : ℝ)
      ≤ density261 A (box261 Ns) * (A.card : ℝ) ^ 2 :=
    mul_nonneg (density261_nonneg _ _) (sq_nonneg _)
  unfold Erdos787Analytic.Sub313B2.ManyPropsWeak at h
  calc (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
        * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      = ((1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ)))
          * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ)
          * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hprodnn
    _ = (1 / 4 : ℝ) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := h

/-- `D + 6 ≤ 2·D^12` for `D ≥ 2` — the exponent arithmetic for a
hypothetical bare `κ = 1/64` (insufficient for the actual transfer,
see `transfer_coeff_lt_kappa64_279`). -/
theorem D_add_six_le279 {D : ℝ} (hD : 2 ≤ D) : D + 6 ≤ 2 * D ^ 12 := by
  have h1 : D ≤ D ^ 12 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (6 : ℝ) ≤ D ^ 12 := by
    calc (6 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ D ^ 12 := pow_le_pow_left₀ (by norm_num) hD 12
  linarith

/-- `D + 62 ≤ 2·D^12` for `D ≥ 2` — the exponent shift actually
needed for `ManyProps279` (coeff `2^(-62)`), against the same `+2`
coefficient in `C0total` as in Sub329/Sub340. -/
theorem D_add_sixtytwo_le279 {D : ℝ} (hD : 2 ≤ D) :
    D + 62 ≤ 2 * D ^ 12 := by
  have h1 : D ≤ D ^ 12 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (62 : ℝ) ≤ D ^ 12 := by
    calc (62 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ D ^ 12 := pow_le_pow_left₀ (by norm_num) hD 12
  linarith

/-! ## §4. Size/rank domination for the successor branch; Step269→270 -/

/-- Rank step for a rank-2 successor of a rank-1 config:
`2 ≤ 1 + K63·(d0+2)^8` from `1 ≤ K63`, `d0 ≥ 0`. (`StepProps270`'s
rank field is `c'.1 ≤ c.1 + K63·(d0+2)^8`, not `c'.1 ≤ c.1`.) -/
theorem rankStep279_of_K63ge {K63 : ℕ} {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hK : 1 ≤ K63) :
    (2 : ℝ) ≤ 1 + (K63 : ℝ) * (d0 + 2) ^ 8 := by
  have hK1 : (1 : ℝ) ≤ (K63 : ℝ) := by exact_mod_cast hK
  have hD8 : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 8
  have hprod : (256 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = 1 * 256 := by ring
      _ ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
          mul_le_mul hK1 hD8 (by norm_num) (by linarith)
  linarith

theorem step270_rank2_field279 {K63 : ℕ} {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hK : 1 ≤ K63) :
    ((2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
  simpa using rankStep279_of_K63ge hd0 hK

/-- Loss domination at rank 1 from `1 ≤ C10` alone:
`2 + 2·Cs272_512 2 2 ≤ loss270 … 1`, since
`loss270 … 1 ≥ C10·(d0+2)^10 + 1 ≥ 1025` and
`2 + 2·(33 + log₂24) ≤ 78` (`log₂24 ≤ 5`, Sub347). -/
theorem lossDom279_of_C10ge {Csize C10 Cd2 Cr d0 : ℝ}
    (hd0 : 0 ≤ d0) (hC10 : 1 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) :
    2 + 2 * Erdos787Analytic.Sub347Red810.Cs272_512 2 2
      ≤ Erdos787Analytic.Sub342Capstone2.loss270
          Csize C10 Cd2 Cr d0 1 := by
  rw [Cs272_512_two_two279]
  have hlog := Erdos787Analytic.Sub347Red810.logb2_24_le5
  have hD10 : (1024 : ℝ) ≤ (d0 + 2) ^ 10 := by
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (d0 + 2) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have hC10term : (1024 : ℝ) ≤ C10 * (d0 + 2) ^ 10 := by
    calc (1024 : ℝ) = 1 * 1024 := by ring
      _ ≤ C10 * (d0 + 2) ^ 10 :=
          mul_le_mul hC10 hD10 (by norm_num) (by linarith)
  have hCd2term : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * ((1 : ℝ) + 1) :=
    mul_nonneg (mul_nonneg hCd2 (pow_nonneg (by linarith) 2))
      (by norm_num)
  have hCrterm : (0 : ℝ)
      ≤ Cr * ((1 : ℝ) + 1) * Real.logb 2 ((1 : ℝ) + 1) :=
    mul_nonneg (mul_nonneg hCr (by norm_num))
      (Real.logb_nonneg (by norm_num) (by norm_num))
  unfold Erdos787Analytic.Sub342Capstone2.loss270
  simp only [Nat.cast_one, Real.logb_one, mul_zero, zero_add]
  linarith [hlog, hC10term, hCd2term, hCrterm]

/-- `StepProps269` (Sub322) converts to `StepProps270` (Sub342):
identical fields, `loss269 = loss270` definitionally. -/
theorem step270_of_step269279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ}
    {c c' : Erdos787Analytic.Sub302KmAssembly.Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 c c') :
    Erdos787Analytic.Sub342Capstone2.StepProps270
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) d0 c c' :=
  h

/-! ## §5. Exact consumption forms -/

/-- Nice intermediate (third disjunct of the large outcome):
split data + `Outcome270` nice-branch data at `delta269 2`,
verbatim. This is the input Sub342 `step270`'s nice-branch
machinery consumes; it is not by itself a `StepProps270`
successor. -/
def NiceInterm279 (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : Prop :=
  ∃ (Ns' : Fin 2 → ℕ) (A' : Finset (Fin 1 → ℤ))
      (φ : (Fin 1 → ℤ) → (Fin 2 → ℤ)),
    (∀ j, B279 ≤ Ns' j) ∧ A' ⊆ A ∧ (∀ a ∈ A', φ a ∈ box261 Ns')
      ∧ Freiman2Hom261 A' φ ∧ (A'.image φ).card = A'.card
      ∧ A.card ≤ 4 * A'.card
      ∧ density261 A (box261 Ns)
          ≤ density261 (A'.image φ) (box261 Ns')
      ∧ midCount261 (A'.image φ) ≤ midCount261 A
      ∧ ∃ (r'' : ℕ) (Ns'' : Fin r'' → ℕ) (A'' : Finset (Fin 2 → ℤ))
          (ψ : (Fin 2 → ℤ) → (Fin r'' → ℤ)),
        A'' ⊆ A'.image φ ∧ (∀ a ∈ A'', ψ a ∈ box261 Ns'')
          ∧ Freiman2Hom261 A'' ψ ∧ r'' ≤ 2
          ∧ (((2 : ℕ) : ℝ)
              ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 2 2
                  * ((2 : ℕ) : ℝ)))
            * ((A'.image φ).card : ℝ) ≤ (A''.card : ℝ))
          ∧ ((1 - 5 * (1 / 512 : ℝ))
              * density261 (A'.image φ) (box261 Ns')
              ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ))
          ∧ Erdos787Analytic.Sub294Km810.IsNice810
              (Erdos787Analytic.Sub324PrimeSmall.delta269 2) Ns''
              (A''.image ψ)
          ∧ midCount261 (A''.image ψ) ≤ midCount261 A

/-- Large-case outcome at a rank-1 config: amended many bound,
genuine `StepProps270` successor (increment branch), or the nice
intermediate. -/
def LargeOutcome279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ}
    (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : Prop :=
  ManyProps279 (Cprog := 28) ⟨1, Ns, A⟩
    ∨ (∃ c', Erdos787Analytic.Sub342Capstone2.StepProps270
        (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
        (Cr := Cr) d0 ⟨1, Ns, A⟩ c')
    ∨ NiceInterm279 Ns A

/-- **Rank-1 form via rank 2 (two cases).** Large `N` handled by
the rank-2 split unconditionally (given the explicit successor
size/rank domination hypotheses); small `N` is the
`Rank1Needed271` form modulo `RothInput271` (Sub329), converted
to `ManyProps279 ∨ StepProps270`. -/
def Rank1Form279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} : Prop :=
  Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) →
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      2 + 2 * Erdos787Analytic.Sub347Red810.Cs272_512 2 2
        ≤ Erdos787Analytic.Sub342Capstone2.loss270
            Csize C10 Cd2 Cr d0 1 →
      (2 : ℝ) ≤ 1 + (K63 : ℝ) * (d0 + 2) ^ 8 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
        A ⊆ box261 Ns →
        (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
        density261 A (box261 Ns) ≤ 1 / 2 →
        (4 * B279 * (B279 + 1) ≤ Ns 0 →
          LargeOutcome279 (K63 := K63) (Csize := Csize) (C10 := C10)
            (Cd2 := Cd2) (Cr := Cr) (d0 := d0) Ns A) ∧
        (Ns 0 < 4 * B279 * (B279 + 1) →
          ManyProps279 (Cprog := 28) ⟨1, Ns, A⟩
            ∨ ∃ c', Erdos787Analytic.Sub342Capstone2.StepProps270
                (K63 := K63) (Csize := Csize) (C10 := C10)
                (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c')

/-! ## §6. Large case: split + `Reduced810Form273` at `(2,2)` -/

theorem large279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} {d0 : ℝ}
    (_hd0 : 0 ≤ d0)
    (hLossDom : 2 + 2 * Erdos787Analytic.Sub347Red810.Cs272_512 2 2
      ≤ Erdos787Analytic.Sub342Capstone2.loss270
          Csize C10 Cd2 Cr d0 1)
    (hRankStep : (2 : ℝ) ≤ 1 + (K63 : ℝ) * (d0 + 2) ^ 8)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hlarge : 4 * B279 * (B279 + 1) ≤ Ns 0) :
    LargeOutcome279 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) (d0 := d0) Ns A := by
  classical
  have hBpos := B279_pos279
  have hlift := Erdos787Analytic.Sub368RankSplit.rank_one_split
    hBpos hlarge hsub
  unfold Erdos787Analytic.Sub368RankSplit.Lift at hlift
  obtain ⟨Ns', A', φ, hside, hA'sub, hφbox, hφfree, hcardIm, hcardle,
    hdenle, hmidle⟩ := hlift
  have hAimgSub : A'.image φ ⊆ box261 Ns' :=
    Finset.image_subset_iff.mpr hφbox
  have hNs'pos : ∀ i, 0 < Ns' i := fun i => by
    have h1 := hBpos
    have h2 := hside i
    omega
  -- δ facts at R = 2
  have hδeq := delta269_two279
  have hδ0 : (0 : ℝ)
      ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2 := by
    rw [hδeq]; norm_num
  have hδle : Erdos787Analytic.Sub324PrimeSmall.delta269 2 ≤ 1 / 40 := by
    rw [hδeq]; norm_num
  have hεrel : ((2 : ℕ) : ℝ)
        * Erdos787Analytic.Sub324PrimeSmall.delta269 2
      = (1 / 512) / 2 := by
    rw [hδeq]; norm_num
  -- prime supply (Sub338 at r' = 2, sides ≥ B279)
  have hprime := Erdos787Analytic.Sub338PrimeStrong.exists_primeSupply810_threshold_strong273
    2 (Erdos787Analytic.Sub324PrimeSmall.delta269 2) Ns'
    (fun i => X0S273_two_le_delta_mul279 hside i)
  -- bounded-p smoothing (Sub315) and alignment (Sub315)
  have hsmooth : ∀ p : Fin 2 → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) / 2
            ≤ (p i : ℝ)
          ∧ (p i : ℝ)
            ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2
              * (Ns' i : ℝ)) →
      (∀ i, (p i : ℝ) + 1
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2
            * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.SmoothingInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 2) (1 / 512) Ns'
        (A'.image φ) p := by
    intro p _hbnds hp1 hp3
    exact (Erdos787Analytic.Sub315SmoothAlign.smoothing810_268
      hAimgSub hNs'pos hδ0 hδle hp3 hp1 hεrel).1
  have halign : ∀ p : Fin 2 → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 2 * (Ns' i : ℝ) / 2
            ≤ (p i : ℝ)
          ∧ (p i : ℝ)
            ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 2
              * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.AlignmentInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 2) p := by
    intro p _hbnds hp3
    exact Erdos787Analytic.Sub315SmoothAlign.alignment810_268
      hδ0 hδle hp3
  -- reduced outcome at (r', R) = (2, 2), Cp = 28
  have hvar := Erdos787Analytic.Sub348Red273.hRed273_of_variant
    (r' := 2) (R := 2) (Ns' := Ns') (A' := A'.image φ)
    (by norm_num) (le_refl 2) hAimgSub hprime hsmooth halign
  unfold Erdos787Analytic.Sub331Prop810V3.Outcome270 at hvar
  rcases hvar with hm | hrest
  · -- many branch: 2^(-56) · μ' · |A'|², transfer factor 16
    refine Or.inl ?_
    rw [many279_rank1_iff279]
    rw [Cp272_512_two_two279] at hm
    push_cast at hm
    rw [show (28 : ℝ) * 2 = 56 by norm_num, hcardIm] at hm
    have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) :=
      density261_nonneg _ _
    have hμ'nn : (0 : ℝ)
        ≤ density261 (A'.image φ) (box261 Ns') := density261_nonneg _ _
    have hcardSq : (A.card : ℝ) ^ 2 ≤ 16 * (A'.card : ℝ) ^ 2 := by
      have hleR : (A.card : ℝ) ≤ 4 * (A'.card : ℝ) := by
        exact_mod_cast hcardle
      calc (A.card : ℝ) ^ 2 ≤ (4 * (A'.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2
        _ = 16 * (A'.card : ℝ) ^ 2 := by ring
    have hprodge : density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
        ≤ density261 (A'.image φ) (box261 Ns') * (A'.card : ℝ) ^ 2 := by
      have h1 : density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          ≤ density261 (A'.image φ) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2) :=
        mul_le_mul hdenle hcardSq (by positivity) hμ'nn
      have hnn : (0 : ℝ) ≤ density261 (A'.image φ) (box261 Ns')
          * (A'.card : ℝ) ^ 2 :=
        mul_nonneg hμ'nn (sq_nonneg _)
      calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
          ≤ (density261 (A'.image φ) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2)) / 64 := by linarith [h1]
        _ = (density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2) / 4 := by ring
        _ ≤ density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by linarith [hnn]
    have hfactor : (0 : ℝ) ≤ (2 : ℝ) ^ (-(56 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    calc (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
          * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
        = (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64) := by ring
      _ ≤ (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 (A'.image φ) (box261 Ns')
              * (A'.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprodge hfactor
      _ = (2 : ℝ) ^ (-(56 : ℝ))
            * density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by ring
      _ ≤ ((midCount261 (A'.image φ) : ℕ) : ℝ) := hm
      _ ≤ ((midCount261 A : ℕ) : ℝ) := by exact_mod_cast hmidle
  · obtain ⟨r'', Ns'', A'', ψ, hA''sub, hψbox, hψfree, hr''le,
      hsizeOut, hbranch⟩ := hrest
    have hmidψ : midCount261 (A''.image ψ) ≤ midCount261 A :=
      le_trans (midCount_image_le261 hψfree)
        (le_trans (midCount261_mono hA''sub) hmidle)
    rcases hbranch with ⟨hdenNice, hNice⟩ | hinc
    · -- nice branch: verbatim intermediate (not a StepProps successor)
      refine Or.inr (Or.inr ⟨Ns', A', φ, hside, hA'sub, hφbox, hφfree,
        hcardIm, hcardle, hdenle, hmidle, r'', Ns'', A'', ψ, hA''sub,
        hψbox, hψfree, hr''le, hsizeOut, hdenNice, hNice, hmidψ⟩)
    · -- increment branch: genuine StepProps270 successor
      refine Or.inr (Or.inl ⟨⟨r'', Ns'', A''.image ψ⟩, ?_⟩)
      have hcardψ : (A''.image ψ).card = A''.card :=
        Finset.card_image_of_injOn
          (fun x hx y hy hxy => hψfree.injOn261 x hx y hy hxy)
      rw [show (1 + (1 / 512 : ℝ) / 2) = 1 + 1 / 1024 by norm_num]
        at hinc
      have hinc' : (1 + 1 / 1024) * density261 A (box261 Ns)
          ≤ (A''.card : ℝ) / ((box261 Ns'').card : ℝ) :=
        le_trans
          (mul_le_mul_of_nonneg_left hdenle (by norm_num)) hinc
      have hsizeOut' : (2 : ℝ)
            ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 2 2 * 2))
            * ((A'.image φ).card : ℝ) ≤ (A''.card : ℝ) := by
        push_cast at hsizeOut
        exact hsizeOut
      have hfactorLe : (2 : ℝ)
            ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                Csize C10 Cd2 Cr d0 1)) * 4
          ≤ (2 : ℝ)
            ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 2 2 * 2)) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          norm_num
        calc (2 : ℝ)
              ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                  Csize C10 Cd2 Cr d0 1)) * 4
            = (2 : ℝ)
                ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                    Csize C10 Cd2 Cr d0 1)) * (2 : ℝ) ^ ((2 : ℝ)) := by
              rw [h4]
          _ = (2 : ℝ)
                ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                    Csize C10 Cd2 Cr d0 1) + 2) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (2 : ℝ)
                ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 2 2 * 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [hLossDom])
      unfold Erdos787Analytic.Sub342Capstone2.StepProps270
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.image_subset_iff.mpr hψbox
      · show (1 + 1 / 1024) * density261 A (box261 Ns)
            ≤ density261 (A''.image ψ) (box261 Ns'')
        unfold density261
        rw [hcardψ]
        exact hinc'
      · have hrR : (r'' : ℝ) ≤ 2 := by exact_mod_cast hr''le
        simp only [Nat.cast_one]
        linarith [hrR, hRankStep]
      · show (2 : ℝ)
            ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
            ≤ ((A''.image ψ).card : ℝ)
        rw [hcardψ]
        have hAle : (A.card : ℝ)
            ≤ 4 * ((A'.image φ).card : ℝ) := by
          have hcast : ((A'.image φ).card : ℝ) = (A'.card : ℝ) := by
            exact_mod_cast hcardIm
          rw [hcast]
          exact_mod_cast hcardle
        calc (2 : ℝ)
              ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                  Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
            ≤ (2 : ℝ)
                ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                    Csize C10 Cd2 Cr d0 1))
                * (4 * ((A'.image φ).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hAle
                (Real.rpow_nonneg (by norm_num) _)
          _ = ((2 : ℝ)
                ^ (-(Erdos787Analytic.Sub342Capstone2.loss270
                    Csize C10 Cd2 Cr d0 1)) * 4)
                * ((A'.image φ).card : ℝ) := by ring
          _ ≤ (2 : ℝ)
                ^ (-(Erdos787Analytic.Sub347Red810.Cs272_512 2 2 * 2))
                * ((A'.image φ).card : ℝ) :=
              mul_le_mul_of_nonneg_right hfactorLe (Nat.cast_nonneg _)
          _ ≤ (A''.card : ℝ) := hsizeOut'
      · show ((midCount261 (A''.image ψ) : ℕ) : ℝ)
            ≤ ((midCount261 A : ℕ) : ℝ)
        exact_mod_cast hmidψ

/-! ## §7. Small case (modulo `RothInput271`) and the main theorem -/

/-- Small-case outcome modulo `RothInput271`: diagonal
`μ|A| ≤ 2` unconditional (Sub329), else `RothInput271` at
`κ = 1/4` converted to `ManyProps279 ∨ StepProps270`. The
hypothesis `Ns 0 < 4·B279·(B279+1)` is the case selector (the
Roth route itself does not need smallness). -/
theorem small279_of_roth279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr))
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (_hsmallN : Ns 0 < 4 * B279 * (B279 + 1)) :
    ManyProps279 (Cprog := 28) ⟨1, Ns, A⟩
      ∨ ∃ c', Erdos787Analytic.Sub342Capstone2.StepProps270
          (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
          (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
  · exact Or.inl (many279_of_manyWeak279
      (Erdos787Analytic.Sub329Rank1Fix.many14_of_small271 hdiag))
  · rcases hroth hd0 hsub hdens hμle (not_le.mp hdiag) with hm | hstep
    · exact Or.inl (many279_of_manyWeak279 hm)
    · obtain ⟨c', hc'⟩ := hstep
      exact Or.inr ⟨c', step270_of_step269279 hc'⟩

/-- **Main theorem (`rank1_via_rank2_279`)**: `Rank1Form279` —
large `N` via the rank-2 split unconditionally, small `N` via
`Rank1Needed271` modulo `RothInput271`. -/
theorem rank1_via_rank2_279 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} :
    Rank1Form279 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) := by
  intro hroth d0 hd0 hLossDom hRankStep Ns A hsub hdens hμle
  constructor
  · intro hlarge
    exact large279 hd0 hLossDom hRankStep hsub hlarge
  · intro hsmallN
    exact small279_of_roth279 hd0 hroth hsub hdens hμle hsmallN

/-- Record-bound corollary: `1 ≤ C10`, `0 ≤ Cd2`, `0 ≤ Cr`,
`1 ≤ K63` discharge the successor size/rank domination
hypotheses of `Rank1Form279` (§4). -/
theorem rank1_via_rank2_279_of_recordBounds {K63 : ℕ}
    {Csize C10 Cd2 Cr : ℝ}
    (hroth : Erdos787Analytic.Sub329Rank1Fix.RothInput271
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr))
    (hC10 : 1 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr) (hK63 : 1 ≤ K63) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
        A ⊆ box261 Ns →
        (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
        density261 A (box261 Ns) ≤ 1 / 2 →
        (4 * B279 * (B279 + 1) ≤ Ns 0 →
          LargeOutcome279 (K63 := K63) (Csize := Csize) (C10 := C10)
            (Cd2 := Cd2) (Cr := Cr) (d0 := d0) Ns A) ∧
        (Ns 0 < 4 * B279 * (B279 + 1) →
          ManyProps279 (Cprog := 28) ⟨1, Ns, A⟩
            ∨ ∃ c', Erdos787Analytic.Sub342Capstone2.StepProps270
                (K63 := K63) (Csize := Csize) (C10 := C10)
                (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c') := by
  intro d0 hd0 Ns A hsub hdens hμle
  exact rank1_via_rank2_279 hroth hd0
    (lossDom279_of_C10ge hd0 hC10 hCd2 hCr)
    (rankStep279_of_K63ge hd0 hK63) hsub hdens hμle

end Erdos787Analytic.Sub369Rank2Red

#print axioms Erdos787Analytic.Sub369Rank2Red.primeSupply_strict279
#print axioms Erdos787Analytic.Sub369Rank2Red.large279
#print axioms Erdos787Analytic.Sub369Rank2Red.small279_of_roth279
#print axioms Erdos787Analytic.Sub369Rank2Red.rank1_via_rank2_279
#print axioms Erdos787Analytic.Sub369Rank2Red.rank1_via_rank2_279_of_recordBounds
#print axioms Erdos787Analytic.Sub369Rank2Red.transfer_coeff_lt_kappa64_279
#print axioms Erdos787Analytic.Sub369Rank2Red.D_add_sixtytwo_le279
#print axioms Erdos787Analytic.Sub369Rank2Red.lossDom279_of_C10ge
