import Mathlib
import Erdos787Analytic.Sub514Freiman

/-!
# Sub489 scratch: `FreimanDimLemma488` (Sub514) is **false** as stated —
a powers-of-two counterexample, proved in Lean. No `sorry`.

Scratch only: `C:\Temp\opencode\sub489_freiman.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub489_freiman.lean` (retry once).

## Verdict

The exact Sub514 statement (`Sub514Freiman.FreimanDimLemma488`,
`Sub514Freiman.lean:470-476`): for every nonempty `X ⊆ ℤ` and real
`K ≥ 2` with `|X+X| ≤ K|X|`, there is a **proper** GAP
`gapSet488 a c L` (all `L i ≥ 1`) containing `X` with
`(d:ℝ) ≤ 20·Real.log K` and `|P| ≤ K^50·|X|`, is **false**.
Theorem `not_freimanDimLemma488_489` below proves its negation.

Counterexample: `X = {2^i : i < k}` with `k = 16384`, `K = k`.
`|X| = k` and `|X+X| ≤ k² = K|X|` trivially, so the hypothesis holds.
If a proper GAP of dimension `d ≤ 20·log K ≤ 280` and size
`|P| ≤ K^50·|X| = k^51` contained `X`, write each `2^i` with
coefficients `c_i ∈ ∏ⱼ [0, Lⱼ)`. The `2^k` subset sums
`(∑_{i∈S} c_i, |S|)` land in a box of cardinality
`≤ (k+1)^{d+1}·|P| ≤ 2^{15·281}·2^{14·51} = 2^4929 < 2^k`,
so two distinct subsets `S ≠ T` have equal coefficient sums and
`|S| = |T|`, whence `∑_{i∈S} 2^i = ∑_{i∈T} 2^i` in `ℤ`.
But subset sums of powers of two are unique (§1, proved via
`ZMod (2^{m+1})` at the least exponent `m` where `S,T` differ).
Contradiction. ∎

This matches the literature: in the single-GAP formulation over `ℤ`
the optimal bounds are `d = Θ(K)` and `|P|/|X| = exp(Θ(K))`
(Chang 2002: `d ≤ K-1`, `log(|P|/|X|) ≪ K²(log K)³`;
Schoen 2011 near-optimal; Zhao, *Graph Theory and Additive
Combinatorics*, Remark 7.1.11). The polynomial bounds
`d = O(log K)`, loss `K^{O(1)}` belong to the *covering* formulation
(Polynomial Freiman–Ruzsa), not to a single containing GAP.
Consequently the conditional results in Sub514 that assume
`FreimanDimLemma488` are vacuous, and the route "single-translate
GAP with `(2^d)·|P|/|X| ≤ (Dd·kf)^198`" cannot be repaired by
enlarging the constants to `(20,50) ↦ (10000,150)`: no bound
`d ≤ C·log K`, `|P| ≤ K^{C'}|X|` holds for any `C,C'`.

Also false is the range bound suggested in the task brief,
`max X - min X ≤ |X-X| - 1`: for `X = {0,N}`, `X-X = {-N,0,N}`
has cardinality `3` while the span is `N`, arbitrary. (Prose only;
the disproof above does not use any span bound.)
-/

open Erdos787Analytic
open Erdos787Analytic.Sub514Freiman
open scoped Pointwise

namespace Erdos787Analytic.Sub522Freiman2

/-! ## §1. Subset sums of powers are unique

Cast formula modulo `R^{m+1}`, then injectivity of
`U ↦ ∑_{i∈U} R^i` for `R ≥ 2`. -/

theorem cast_sum_pow489 {R : ℕ} (m : ℕ) (U : Finset ℕ) :
    ((∑ i ∈ U, R ^ i : ℕ) : ZMod (R ^ (m + 1))) =
      (∑ i ∈ U.filter (· < m), (R : ZMod (R ^ (m + 1))) ^ i) +
        (if m ∈ U then (R : ZMod (R ^ (m + 1))) ^ m else 0) := by
  have hcastsum : ((∑ i ∈ U, R ^ i : ℕ) : ZMod (R ^ (m + 1)))
      = ∑ i ∈ U, (R : ZMod (R ^ (m + 1))) ^ i := by
    push_cast
    rfl
  rw [hcastsum]
  have hle : (∑ i ∈ U.filter (· ≤ m), (R : ZMod (R ^ (m + 1))) ^ i)
      = ∑ i ∈ U, (R : ZMod (R ^ (m + 1))) ^ i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiU hi_not
    have hmi : m < i := by
      by_contra hc
      apply hi_not
      exact Finset.mem_filter.mpr ⟨hiU, by omega⟩
    have hdvd : R ^ (m + 1) ∣ R ^ i := pow_dvd_pow R (by omega)
    have hz : ((R ^ i : ℕ) : ZMod (R ^ (m + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : ((R ^ i : ℕ) : ZMod (R ^ (m + 1)))
        = (R : ZMod (R ^ (m + 1))) ^ i := by
      push_cast
      rfl
    rw [hcast] at hz
    exact hz
  by_cases hm : m ∈ U
  · have hfilter : U.filter (· ≤ m) = insert m (U.filter (· < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hle_i⟩
        by_cases hEq : i = m
        · exact Or.inl hEq
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hm, le_rfl⟩
        · exact ⟨hi, by omega⟩
    rw [← hle, hfilter, if_pos hm,
      Finset.sum_insert (by simp)]
    exact add_comm _ _
  · have hfilter : U.filter (· ≤ m) = U.filter (· < m) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hle_i⟩
        refine ⟨hi, ?_⟩
        by_contra hnot
        apply hm
        have hEq : i = m := by omega
        rw [← hEq]
        exact hi
      · rintro ⟨hi, hlt⟩
        exact ⟨hi, by omega⟩
    rw [← hle, hfilter, if_neg hm, add_zero]

theorem pow_subset_sum_inj489 {R : ℕ} (hR : 2 ≤ R) {S T : Finset ℕ}
    (h : ∑ i ∈ S, R ^ i = ∑ i ∈ T, R ^ i) : S = T := by
  by_contra hne
  set D : Finset ℕ := (S \ T) ∪ (T \ S) with hDdef
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hDempty
    apply hne
    ext i
    have hiD : i ∉ D := by simp [hDempty]
    constructor <;> intro hiS
    · by_contra hiT
      exact hiD (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩))
    · by_contra hiS'
      exact hiD (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiS, hiS'⟩))
  set m : ℕ := D.min' hDne with hmdef
  have hmD : m ∈ D := Finset.min'_mem D hDne
  have hmle : ∀ j ∈ D, m ≤ j := fun j hj => Finset.min'_le D j hj
  have hmcase : (m ∈ S ∧ m ∉ T) ∨ (m ∈ T ∧ m ∉ S) := by
    have h1 : m ∈ (S \ T) ∪ (T \ S) := hmD
    simpa only [Finset.mem_union, Finset.mem_sdiff] using h1
  have hfilter_eq : S.filter (· < m) = T.filter (· < m) := by
    ext i
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hi, hilt⟩
    · refine ⟨?_, hilt⟩
      by_contra hiT
      have hiD : i ∈ D :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
      have := hmle i hiD
      omega
    · refine ⟨?_, hilt⟩
      by_contra hiS
      have hiD : i ∈ D :=
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
      have := hmle i hiD
      omega
  have hcastS := cast_sum_pow489 (R := R) m S
  have hcastT := cast_sum_pow489 (R := R) m T
  rw [hfilter_eq] at hcastS
  have hZ : ((∑ i ∈ S, R ^ i : ℕ) : ZMod (R ^ (m + 1)))
      = ((∑ i ∈ T, R ^ i : ℕ) : ZMod (R ^ (m + 1))) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod (R ^ (m + 1)))) h
  rw [hcastS, hcastT] at hZ
  have hRm_ne : (((R ^ m : ℕ)) : ZMod (R ^ (m + 1))) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hpos : 0 < R ^ m := pow_pos (by omega) _
    have hle1 : R ^ (m + 1) ≤ R ^ m := Nat.le_of_dvd hpos hdvd
    rw [pow_succ] at hle1
    have hle2 : R ^ m * 2 ≤ R ^ m * R := Nat.mul_le_mul_left _ hR
    omega
  have hRm_ne' : (R : ZMod (R ^ (m + 1))) ^ m ≠ 0 := by
    have h1 : ((R ^ m : ℕ) : ZMod (R ^ (m + 1)))
        = (R : ZMod (R ^ (m + 1))) ^ m := by
      push_cast
      rfl
    rw [← h1]
    exact hRm_ne
  rcases hmcase with ⟨hmS, hmnotT⟩ | ⟨hmT, hmnotS⟩
  · rw [if_pos hmS, if_neg hmnotT, add_zero] at hZ
    exact hRm_ne' (add_eq_left.mp hZ)
  · rw [if_neg hmnotS, if_pos hmT, add_zero] at hZ
    exact hRm_ne' (add_eq_left.mp hZ.symm)

/-! ## §2. The counterexample: `X = {2^i : i < 16384}`, `K = 16384`

`|X| = k`, and `|X+X| ≤ |X|² = K|X|` by `Finset.card_add_le`. -/

theorem not_freimanDimLemma488_489 : ¬ FreimanDimLemma488 := by
  intro hDim
  set k : ℕ := 16384 with hkdef
  have hk2 : 2 ≤ k := by norm_num [hkdef]
  have hkpos : 0 < k := by omega
  have hinj2 : Function.Injective (fun i : ℕ => (2 : ℤ) ^ i) := by
    intro i j hij
    have hnat : (2 : ℕ) ^ i = (2 : ℕ) ^ j := by
      have hcast : (((2 : ℕ) ^ i : ℕ) : ℤ) = (((2 : ℕ) ^ j : ℕ) : ℤ) := by
        push_cast
        exact hij
      exact_mod_cast hcast
    exact (pow_right_strictMono₀ (show (1 : ℕ) < 2 by norm_num)).injective hnat
  set X : Finset ℤ := (Finset.range k).image (fun i => (2 : ℤ) ^ i) with hXdef
  have hXcard : X.card = k := by
    rw [hXdef, Finset.card_image_of_injOn hinj2.injOn, Finset.card_range]
  have hXne : X.Nonempty := by
    refine ⟨(2 : ℤ) ^ 0, ?_⟩
    rw [hXdef]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩
  have hdouble : ((X + X).card : ℝ) ≤ (k : ℝ) * (X.card : ℝ) := by
    have hcardle : (X + X).card ≤ k * k := by
      calc (X + X).card ≤ X.card * X.card := Finset.card_add_le
        _ = k * k := by rw [hXcard]
    have hcast : ((X + X).card : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
      exact_mod_cast hcardle
    rw [hXcard]
    exact hcast
  obtain ⟨d, a, w, L, hprop, hLpos, hsub, hdim, hsize⟩ :=
    hDim hXne (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2) hdouble
  have hcardP : (gapSet488 a w L).card = ∏ i, L i := card_gapSet488 hprop
  -- Dimension bound: `log 16384 = 14·log 2 ≤ 14`, so `d ≤ 280`.
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogk : Real.log (k : ℝ) ≤ 14 := by
    have hkcast : (k : ℝ) = (2 : ℝ) ^ 14 := by norm_num [hkdef]
    rw [hkcast, Real.log_pow]
    push_cast
    have hnn : (0 : ℝ) ≤ Real.log 2 :=
      Real.log_nonneg (by norm_num)
    linarith [hlog2le, hnn]
  have hd280 : d ≤ 280 := by
    have hle : (d : ℝ) ≤ 280 := by linarith [hdim, hlogk]
    exact_mod_cast hle
  -- Size bound in ℕ: `|P| ≤ k^51`.
  have hPle_nat : (gapSet488 a w L).card ≤ k ^ 51 := by
    have h1 : ((gapSet488 a w L).card : ℝ) ≤ (k : ℝ) ^ 51 := by
      have h2 := hsize
      rw [hXcard] at h2
      have hkeq : (k : ℝ) ^ 50 * (k : ℝ) = (k : ℝ) ^ 51 := by
        rw [← pow_succ]
      push_cast at h2
      rwa [hkeq] at h2
    have h3 : ((gapSet488 a w L).card : ℝ) ≤ ((k ^ 51 : ℕ) : ℝ) := by
      push_cast
      exact h1
    exact_mod_cast h3
  have hprod_le : (∏ i, L i) ≤ k ^ 51 := hcardP ▸ hPle_nat
  -- One coefficient vector per element `2^i ∈ X ⊆ P`.
  have hrep : ∀ i : Fin k, ∃ v : Fin d → ℕ,
      (∀ j, v j < L j) ∧ a + gapEval488 w v = (2 : ℤ) ^ (i.val) := by
    intro i
    have hmemX : (2 : ℤ) ^ (i.val) ∈ X := by
      rw [hXdef]
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    exact mem_gapSet488.mp (hsub hmemX)
  choose coeff hcoeff using hrep
  have hcoeffL : ∀ i j, coeff i j < L j := fun i j => (hcoeff i).1 j
  have hcoeffeq : ∀ i, a + gapEval488 w (coeff i) = (2 : ℤ) ^ (i.val) :=
    fun i => (hcoeff i).2
  -- The pigeonhole box and the subset-sum map.
  set box : Finset ((Fin d → ℕ) × ℕ) :=
    (Fintype.piFinset fun j => Finset.range (k * L j + 1)) ×ˢ
      Finset.range (k + 1) with hboxdef
  set ϕ : Finset (Fin k) → (Fin d → ℕ) × ℕ :=
    fun S => (fun j => ∑ i ∈ S, coeff i j, S.card) with hϕdef
  have hboxcard_eq : box.card = (∏ j, (k * L j + 1)) * (k + 1) := by
    simp [hboxdef, Finset.card_product, Fintype.card_piFinset]
  have hprod_le2 : (∏ j, (k * L j + 1)) ≤ (k + 1) ^ d * ∏ j, L j := by
    calc (∏ j, (k * L j + 1)) ≤ ∏ j, ((k + 1) * L j) := by
          apply Finset.prod_le_prod
          intro j _
          have hj : 0 < L j := hLpos j
          calc k * L j + 1 ≤ k * L j + L j := by omega
            _ = (k + 1) * L j := by ring
      _ = (k + 1) ^ d * ∏ j, L j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
  have hboxle : box.card ≤ (k + 1) ^ (d + 1) * (gapSet488 a w L).card := by
    rw [hboxcard_eq, hcardP]
    calc (∏ j, (k * L j + 1)) * (k + 1)
        ≤ ((k + 1) ^ d * ∏ j, L j) * (k + 1) :=
          Nat.mul_le_mul_right _ hprod_le2
      _ = (k + 1) ^ (d + 1) * ∏ j, L j := by
          rw [pow_succ]
          ring
  have hlt : box.card < (Finset.powerset (Finset.univ : Finset (Fin k))).card := by
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have hstep1 : (k + 1) ^ (d + 1) * (gapSet488 a w L).card
        ≤ (k + 1) ^ 281 * k ^ 51 :=
      Nat.mul_le_mul (pow_le_pow_right₀ (by omega) (by omega)) hPle_nat
    have hstep2 : (k + 1) ^ 281 * k ^ 51 ≤ (2 : ℕ) ^ 4929 := by
      have hk1 : k + 1 ≤ 2 ^ 15 := by norm_num [hkdef]
      have hk2' : k = 2 ^ 14 := by norm_num [hkdef]
      calc (k + 1) ^ 281 * k ^ 51
          ≤ (2 ^ 15) ^ 281 * (2 ^ 14) ^ 51 := by
            rw [hk2']
            exact Nat.mul_le_mul (pow_le_pow_left₀ (Nat.zero_le _) hk1 281) le_rfl
        _ = (2 : ℕ) ^ 4929 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
    have hstep3 : (2 : ℕ) ^ 4929 < 2 ^ k := by
      apply pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2)
      norm_num [hkdef]
    exact lt_of_le_of_lt (le_trans hboxle hstep1) (lt_of_le_of_lt hstep2 hstep3)
  have hmaps : ∀ S ∈ Finset.powerset (Finset.univ : Finset (Fin k)), ϕ S ∈ box := by
    intro S _
    have hcardS : S.card ≤ k := by
      have h1 := Finset.card_le_univ S
      rwa [Fintype.card_fin] at h1
    simp only [hboxdef, hϕdef, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range]
    constructor
    · intro j
      have hle : (∑ i ∈ S, coeff i j) ≤ k * L j := by
        calc (∑ i ∈ S, coeff i j) ≤ ∑ _i ∈ S, (L j - 1) := by
              apply Finset.sum_le_sum
              intro i _
              have := hcoeffL i j
              omega
          _ = S.card * (L j - 1) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ k * L j :=
              Nat.mul_le_mul hcardS (Nat.sub_le _ _)
      omega
    · omega
  obtain ⟨S, _hS, T, _hT, hSTne, hϕeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := ϕ) hlt hmaps
  have hcard_eq : S.card = T.card := congrArg Prod.snd hϕeq
  have hcoeffsum : ∀ j, (∑ i ∈ S, coeff i j) = ∑ i ∈ T, coeff i j :=
    fun j => congrFun (congrArg Prod.fst hϕeq) j
  -- Equal coefficient sums + equal cardinalities ⇒ equal subset sums in ℤ.
  have hSsum : (∑ i ∈ S, (2 : ℤ) ^ (i.val))
      = (S.card : ℤ) * a + ∑ j, ((∑ i ∈ S, coeff i j : ℕ) : ℤ) * (w j) := by
    have e1 : ∀ i ∈ S, (2 : ℤ) ^ (i.val)
        = a + ∑ j, (((coeff i j : ℕ)) : ℤ) * (w j) := by
      intro i _
      have h := (hcoeffeq i).symm
      simpa only [gapEval488, nsmul_eq_mul] using h
    have ha_sum : (∑ _i ∈ S, a) = (S.card : ℤ) * a := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hterm_sum : (∑ j, ∑ i ∈ S, ((coeff i j : ℕ) : ℤ) * (w j))
        = ∑ j, ((∑ i ∈ S, coeff i j : ℕ) : ℤ) * (w j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Finset.sum_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm,
      ha_sum, hterm_sum]
  have hTsum : (∑ i ∈ T, (2 : ℤ) ^ (i.val))
      = (T.card : ℤ) * a + ∑ j, ((∑ i ∈ T, coeff i j : ℕ) : ℤ) * (w j) := by
    have e1 : ∀ i ∈ T, (2 : ℤ) ^ (i.val)
        = a + ∑ j, (((coeff i j : ℕ)) : ℤ) * (w j) := by
      intro i _
      have h := (hcoeffeq i).symm
      simpa only [gapEval488, nsmul_eq_mul] using h
    have ha_sum : (∑ _i ∈ T, a) = (T.card : ℤ) * a := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hterm_sum : (∑ j, ∑ i ∈ T, ((coeff i j : ℕ) : ℤ) * (w j))
        = ∑ j, ((∑ i ∈ T, coeff i j : ℕ) : ℤ) * (w j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Finset.sum_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm,
      ha_sum, hterm_sum]
  have hsumZ : (∑ i ∈ S, (2 : ℤ) ^ (i.val))
      = ∑ i ∈ T, (2 : ℤ) ^ (i.val) := by
    rw [hSsum, hTsum]
    have hcc : ∀ j, ((∑ i ∈ S, coeff i j : ℕ) : ℤ)
        = ((∑ i ∈ T, coeff i j : ℕ) : ℤ) :=
      fun j => by exact_mod_cast hcoeffsum j
    simp only [hcard_eq, hcc]
  have hsumN : (∑ i ∈ S, (2 : ℕ) ^ (i.val)) = ∑ i ∈ T, (2 : ℕ) ^ (i.val) := by
    have hcast : ((∑ i ∈ S, (2 : ℕ) ^ (i.val) : ℕ) : ℤ)
        = ((∑ i ∈ T, (2 : ℕ) ^ (i.val) : ℕ) : ℤ) := by
      push_cast
      exact hsumZ
    exact_mod_cast hcast
  have himage_eq : S.image Fin.val = T.image Fin.val := by
    apply pow_subset_sum_inj489 (R := 2) (by norm_num)
    rw [Finset.sum_image (fun x _ y _ h => Fin.ext h),
      Finset.sum_image (fun x _ y _ h => Fin.ext h)]
    exact hsumN
  have hST : S = T := by
    ext i
    constructor
    · intro hi
      have hmem : i.val ∈ T.image Fin.val :=
        himage_eq ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hmem
      have hxi : x = i := Fin.ext hxv
      rwa [hxi] at hx
    · intro hi
      have hmem : i.val ∈ S.image Fin.val :=
        himage_eq ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hmem
      have hxi : x = i := Fin.ext hxv
      rwa [hxi] at hx
  exact hSTne hST

end Erdos787Analytic.Sub522Freiman2

#print axioms Erdos787Analytic.Sub522Freiman2.pow_subset_sum_inj489
#print axioms Erdos787Analytic.Sub522Freiman2.not_freimanDimLemma488_489
