import Erdos787Analytic.Sub309PrimeSupply
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Combinatorics.Hall.Basic

/-!
# Sub272: explicit-effective threshold `X₀(r)` for `PrimeSupply810`

Scratch only: `C:\Temp\opencode\sub272_primes_eff.lean`. No edits to `proofs/`.

Goal: replace the nonconstructive `X₀(r)` from
`Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold`
(Mathlib PNT asymptotic, no error term) by an explicit real/nat threshold
`X0exp272 r` / `X0nat272 r = ⌈X0exp272 r⌉₊` with

`log X0nat272 r ≤ 2000 * (r+2) * log (r+2)`,

and `π(x) - π(x/2) ≥ r+1` for all `x ≥ X0nat272 r`, whence the
`PrimeSupply810` discharge (Hall, as in Sub309) at this explicit threshold,
and an explicit `T271272 r = ∑_{k≤r} (X0nat272 k + 1)` with
`log₂ T271272 r = O((r+2) log (r+2))` with explicit constant.

## Mathlib inventory (see report for details)

* `Mathlib/NumberTheory/PrimeCounting.lean`: `Nat.primeCounting`,
  `Nat.primesLE`, monotonicity, and `Nat.primeCounting_add_le` (totient
  sieve bound). No Rosser--Schoenfeld bound.
* `Mathlib/NumberTheory/Chebyshev.lean`: `Chebyshev.theta_le_log4_mul_x`
  (`θ x ≤ (log 4) x`), `Chebyshev.theta_ge`
  (`n log 2 - log(n+1) - 2√n log n ≤ θ n`), `Chebyshev.psi_ge`,
  `Chebyshev.pi_ge_of_four_le` (`π n ≥ n log 2 / log n`, `n ≥ 4`),
  `Chebyshev.pi_le_log4_mul_div`. These are explicit, but the crude
  constants cancel on `(x/2, x]`: `θ(x/2) ≤ (log 4)(x/2) = (log 2) x`
  matches the `θ(x) ≥ (log 2) x - errors` lower bound, so no positive
  interval bound follows from them alone.
* `Mathlib/NumberTheory/LSeries/WeakPNT.lean`:
  `Nat.isEquivalent_primeCounting` (PNT, non-effective; used by Sub309).
* `Mathlib/NumberTheory/Bertrand.lean` + `Primorial.lean` +
  `Data/Nat/Choose/Factorization.lean`: Erdős's central-binomial proof of
  Bertrand's postulate, in particular
  `Nat.four_pow_lt_mul_centralBinom`, `primorial_le_four_pow`,
  `Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul`
  (primes in `(2n/3, n]` do not divide `centralBinom n`),
  `Nat.factorization_choose_le_one`, `Nat.pow_factorization_choose_le`.
  The quantitative version of this argument (keeping the primes in
  `(n, 2n]`) gives the explicit interval bound proved below.
* No `Nat.chebyshevTheta`, no `primeCounting_le`/`primeCounting_gt`, and no
  Rosser--Schoenfeld explicit `π` bounds were found in Mathlib/Archive
  (searched `.lake/packages/mathlib`).
-/

open Finset

namespace Erdos787Analytic.Sub337PrimeEff

/-! ## §1. Central binomial upper bound, keeping primes in `(n, 2n]`

For `2 < n`, Erdős's split of `centralBinom n = ∏ p ≤ 2n, p^(a_p)`:
small primes (`p ≤ √(2n)`) contribute `≤ 2n` each; primes
`√(2n) < p ≤ 2n/3` contribute `≤ p`, in total `≤ primorial (2n/3) ≤ 4^(2n/3)`;
primes `2n/3 < p ≤ n` contribute `1` (they do not divide the central
binomial); primes `n < p ≤ 2n` contribute `≤ p`. -/

theorem centralBinom_le272 (n : ℕ) (hn : 2 < n) :
    Nat.centralBinom n
      ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3)
        * ∏ p ∈ (Nat.primesLE (2 * n) \ Nat.primesLE n), p := by
  classical
  set f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom n).factorization p with hf
  set S1 : Finset ℕ := Nat.primesLE (2 * n / 3) with hS1
  set S2 : Finset ℕ := Nat.primesLE (2 * n) \ Nat.primesLE n with hS2
  have hn2 : 0 < 2 * n := by omega
  -- The support of the factorization product is contained in `S1 ∪ S2`.
  have hprodS : ∏ p ∈ (S1 ∪ S2), f p = ∏ p ∈ Finset.range (2 * n + 1), f p := by
    apply Finset.prod_subset
    · intro p hp
      simp only [Finset.mem_union, hS1, hS2, Nat.mem_primesLE, Finset.mem_sdiff] at hp
      rw [Finset.mem_range]
      rcases hp with ⟨h1, -⟩ | ⟨⟨h2, -⟩, -⟩ <;> omega
    · intro p hpRange hpNot
      rw [Finset.mem_range] at hpRange
      by_cases hprime : p.Prime
      · have hp_le : p ≤ 2 * n := by omega
        have hpnot1 : p ∉ S1 := by
          intro h; exact hpNot (Finset.mem_union_left _ h)
        have hpnot2 : p ∉ S2 := by
          intro h; exact hpNot (Finset.mem_union_right _ h)
        have hgt : 2 * n / 3 < p := by
          by_contra hle
          have hle2 : p ≤ 2 * n / 3 := Nat.le_of_not_gt hle
          exact hpnot1 (Nat.mem_primesLE.mpr ⟨hle2, hprime⟩)
        have hple : p ≤ n := by
          by_contra hgt2
          have hgt2' : n < p := Nat.lt_of_not_ge hgt2
          exact hpnot2 (Finset.mem_sdiff.mpr
            ⟨Nat.mem_primesLE.mpr ⟨hp_le, hprime⟩,
             fun h => by
               have := (Nat.mem_primesLE.mp h).1
               omega⟩)
        have hfact : (Nat.centralBinom n).factorization p = 0 :=
          Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hple (by omega)
        simp [hf, hfact]
      · have hfact : (Nat.centralBinom n).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_prime _ hprime
        simp [hf, hfact]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p ≤ 2 * n / 3 := (Nat.mem_primesLE.mp hp1).1
    have h2 : n < p := by
      have hnot := (Finset.mem_sdiff.mp hp2).2
      by_contra hle
      have hle2 : p ≤ n := Nat.le_of_not_gt hle
      exact hnot (Nat.mem_primesLE.mpr ⟨hle2, (Nat.mem_primesLE.mp hp1).2⟩)
    omega
  have hsplit : (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p)
      = ∏ p ∈ Finset.range (2 * n + 1), f p := by
    rw [← Finset.prod_union hdisj]
    exact hprodS
  -- Bound on `S1`: split at `√(2n)`.
  have hS1le : ∏ p ∈ S1, f p ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) := by
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not S1
      (fun p => p ≤ Nat.sqrt (2 * n)) f
    have hsmall : ∏ p ∈ S1.filter (fun p => p ≤ Nat.sqrt (2 * n)), f p
        ≤ (2 * n) ^ (Nat.sqrt (2 * n)) := by
      have hle : ∀ p ∈ S1.filter (fun p => p ≤ Nat.sqrt (2 * n)), f p ≤ 2 * n := by
        intro p _
        have h := Nat.pow_factorization_choose_le (p := p) (n := 2 * n) (k := n) hn2
        exact h
      refine (Finset.prod_le_prod (fun p hp => hle p hp)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right hn2 ?_
      have hcardsub : S1.filter (fun p => p ≤ Nat.sqrt (2 * n))
          ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hprime : p.Prime := (Nat.mem_primesLE.mp hp.1).2
        exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hp.2⟩
      refine (Finset.card_le_card hcardsub).trans ?_
      rw [Nat.card_Icc]
      omega
    have hlarge : ∏ p ∈ S1.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p
        ≤ 4 ^ (2 * n / 3) := by
      have hle : ∀ p ∈ S1.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p ≤ p := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hprime : p.Prime := (Nat.mem_primesLE.mp hp.1).2
        have hgt : Nat.sqrt (2 * n) < p := Nat.lt_of_not_ge hp.2
        have hexp : (Nat.centralBinom n).factorization p ≤ 1 := by
          have h := Nat.factorization_choose_le_one (p := p) (n := 2 * n) (k := n)
            (Nat.sqrt_lt'.mp hgt)
          exact h
        calc f p = p ^ (Nat.centralBinom n).factorization p := rfl
          _ ≤ p ^ 1 := Nat.pow_le_pow_right hprime.one_lt.le hexp
          _ = p := pow_one p
      refine (Finset.prod_le_prod (fun p hp => hle p hp)).trans ?_
      refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le)).trans ?_
      rw [← primorial_eq_prod_primesLE]
      exact primorial_le_four_pow _
    rw [← hsplit1]
    exact Nat.mul_le_mul hsmall hlarge
  -- Bound on `S2`: each factor `≤ p`.
  have hS2le : ∏ p ∈ S2, f p ≤ ∏ p ∈ S2, p := by
    apply Finset.prod_le_prod
    intro p hp
    have hpmem := Finset.mem_sdiff.mp hp
    have hprime : p.Prime := (Nat.mem_primesLE.mp hpmem.1).2
    have hgt : n < p := by
      by_contra hle
      have hle2 : p ≤ n := Nat.le_of_not_gt hle
      exact hpmem.2 (Nat.mem_primesLE.mpr ⟨hle2, hprime⟩)
    have hsq : 2 * n < p ^ 2 := by
      have h1 : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 2 * n < (n + 1) ^ 2 := by
        have hexp : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
        omega
      exact h2.trans_le h1
    have hexp : (Nat.centralBinom n).factorization p ≤ 1 :=
      Nat.factorization_choose_le_one hsq
    calc f p = p ^ (Nat.centralBinom n).factorization p := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_right hprime.one_lt.le hexp
      _ = p := pow_one p
  calc Nat.centralBinom n = ∏ p ∈ Finset.range (2 * n + 1), f p :=
        (Nat.prod_pow_factorization_centralBinom n).symm
    _ = (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) := hsplit.symm
    _ ≤ ((2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3)) * ∏ p ∈ S2, p :=
        Nat.mul_le_mul hS1le hS2le
    _ = (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * ∏ p ∈ S2, p := by ring

/-! ## §2. Explicit error bound (concavity, as in Mathlib's Bertrand proof)

For `x ≥ 8192`, `log x + √(2x) log (2x) ≤ (log 4 / 6) x`. This is the
`1/6`-margin version of `Bertrand.real_main_inequality` (which has margin
`1/3` and threshold `512`, enough for one prime but not a quantitative
count). The smaller threshold point `8192` and the check at `18` are
verified directly with powers of two. -/

theorem errors_le272 {x : ℝ} (hx : 8192 ≤ x) :
    Real.log x + Real.sqrt (2 * x) * Real.log (2 * x) ≤ Real.log 4 / 6 * x := by
  let f : ℝ → ℝ := fun x =>
    Real.log x + Real.sqrt (2 * x) * Real.log (2 * x) - Real.log 4 / 6 * x
  have hf_def : ∀ y : ℝ, f y
      = Real.log y + Real.sqrt (2 * y) * Real.log (2 * y) - Real.log 4 / 6 * y :=
    fun y => rfl
  have hconc : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact strictConcaveOn_log_Ioi.concaveOn.subset
          (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi (0.5 : ℝ))
      · convert!
          ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
            ((2 : ℝ) • LinearMap.id)))
          using 1
        ext y
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ (two_pos)]
        norm_num1
        rfl
    · apply ConvexOn.smul
      · refine div_nonneg (Real.log_nonneg (by norm_num1))
          (by show (0 : ℝ) ≤ 6; norm_num1)
      · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hf18 : 0 ≤ f 18 := by
    have hsqrt : Real.sqrt (2 * (18 : ℝ)) = 6 := by
      rw [show (2 * (18 : ℝ)) = (6 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h18 : (4 : ℝ) * Real.log 2 ≤ Real.log 18 := by
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        have h : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h, Real.log_pow]; norm_num
      rw [← h16]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have h36 : (5 : ℝ) * Real.log 2 ≤ Real.log (2 * 18) := by
      have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
        have h : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
        rw [h, Real.log_pow]; norm_num
      have hle : Real.log (32 : ℝ) ≤ Real.log (2 * 18) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [h32] at hle
      exact hle
    have hkey : (4 : ℝ) * Real.log 2 + 6 * ((5 : ℝ) * Real.log 2)
        ≤ Real.log 18 + 6 * Real.log (2 * 18) :=
      add_le_add h18 (mul_le_mul_of_nonneg_left h36 (by norm_num1))
    have hcoeff : 2 * Real.log 2 / 6 * 18 = 6 * Real.log 2 := by ring
    rw [hf_def, hsqrt, hlog4, hcoeff]
    linarith [hkey, hlog2]
  have hf8192 : f 8192 ≤ 0 := by
    have hsqrt : Real.sqrt (2 * (8192 : ℝ)) = 128 := by
      rw [show (2 * (8192 : ℝ)) = (128 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hlog8192 : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
      have h : (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    have hlog16384 : Real.log (2 * (8192 : ℝ)) = 14 * Real.log 2 := by
      have h : (2 * (8192 : ℝ)) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    rw [hf_def, hsqrt, hlog8192, hlog16384, hlog4]
    linarith [hlog2]
  have hfx : f x ≤ 0 := by
    have hx1 : (18 : ℝ) ∈ Set.Ioi (0.5 : ℝ) := by norm_num
    have hxmem : x ∈ Set.Ioi (0.5 : ℝ) := by
      simp only [Set.mem_Ioi]
      linarith
    exact (hconc.right_le_of_le_left'' hx1 hxmem (by norm_num : (18 : ℝ) < 8192)
      hx (by linarith [hf8192, hf18])).trans hf8192
  rw [hf_def] at hfx
  linarith

/-! ## §3. Quantitative prime interval bound for even arguments

For `m ≥ 8192`,
`m ≤ 6 * (π(2m) - π(m)) * log (2m)`. -/

theorem log_four_ge_one272 : (1 : ℝ) ≤ Real.log 4 := by
  have hexp : Real.exp 1 ≤ 4 :=
    le_trans Real.exp_one_lt_three.le (by norm_num)
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp

theorem m_le_six_mul_primeCounting_sub_mul_log272 {m : ℕ} (hm : 8192 ≤ m) :
    (m : ℝ) ≤ 6 * ((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ)
      * Real.log (2 * m) := by
  have hm4 : 4 ≤ m := by omega
  have hn : 2 < m := by omega
  set D : ℕ := Nat.primeCounting (2 * m) - Nat.primeCounting m with hD
  set S2 : Finset ℕ := Nat.primesLE (2 * m) \ Nat.primesLE m with hS2
  have hsub : Nat.primesLE m ⊆ Nat.primesLE (2 * m) :=
    Nat.primesLE_mono (by omega)
  have hcard : S2.card = D := by
    rw [hS2, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hprod_le : ∏ p ∈ S2, p ≤ (2 * m) ^ D := by
    calc ∏ p ∈ S2, p ≤ ∏ _p ∈ S2, (2 * m) := by
          apply Finset.prod_le_prod
          intro p hp
          exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
      _ = (2 * m) ^ S2.card := Finset.prod_const _
      _ = (2 * m) ^ D := by rw [hcard]
  have hup2 : Nat.centralBinom m
      ≤ (2 * m) ^ (Nat.sqrt (2 * m)) * 4 ^ (2 * m / 3) * (2 * m) ^ D :=
    (centralBinom_le272 m hn).trans (Nat.mul_le_mul_left _ hprod_le)
  have hnat : 4 ^ m < m * ((2 * m) ^ (Nat.sqrt (2 * m)) * 4 ^ (2 * m / 3) * (2 * m) ^ D) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom m hm4)
      (Nat.mul_le_mul_left m hup2)
  have hreal : (4 : ℝ) ^ m
      < (m : ℝ) * (2 * m) ^ (Nat.sqrt (2 * m)) * 4 ^ (2 * m / 3) * (2 * m) ^ D := by
    have hgrouped : (4 : ℝ) ^ m
        < (m : ℝ) * ((2 * (m : ℝ)) ^ (Nat.sqrt (2 * m)) * (4 : ℝ) ^ (2 * m / 3)
            * (2 * (m : ℝ)) ^ D) := by
      exact_mod_cast hnat
    rw [show (m : ℝ) * ((2 * (m : ℝ)) ^ (Nat.sqrt (2 * m)) * (4 : ℝ) ^ (2 * m / 3)
            * (2 * (m : ℝ)) ^ D)
        = (m : ℝ) * (2 * (m : ℝ)) ^ (Nat.sqrt (2 * m)) * (4 : ℝ) ^ (2 * m / 3)
            * (2 * (m : ℝ)) ^ D from by ring] at hgrouped
    exact hgrouped
  have hloglt : Real.log ((4 : ℝ) ^ m)
      < Real.log ((m : ℝ) * (2 * m) ^ (Nat.sqrt (2 * m)) * 4 ^ (2 * m / 3)
          * (2 * m) ^ D) :=
    Real.log_lt_log (by positivity) hreal
  have hloglhs : Real.log ((4 : ℝ) ^ m) = (m : ℝ) * Real.log 4 := by
    rw [Real.log_pow]
  have hlogrhs : Real.log ((m : ℝ) * (2 * m) ^ (Nat.sqrt (2 * m)) * 4 ^ (2 * m / 3)
        * (2 * m) ^ D)
      = Real.log (m : ℝ) + (Nat.sqrt (2 * m) : ℝ) * Real.log (2 * m)
        + ((2 * m / 3 : ℕ) : ℝ) * Real.log 4 + (D : ℝ) * Real.log (2 * m) := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2mpos : (0 : ℝ) < 2 * m := by positivity
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hmpos.ne' (by positivity)]
    simp only [Real.log_pow]
  rw [hloglhs, hlogrhs] at hloglt
  have hsqrt_real : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ Real.sqrt (2 * m) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := 2 * m)
    push_cast at h ⊢
    exact h
  have hq_real : ((2 * m / 3 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) / 3 := by
    have h := Nat.cast_div_le (α := ℝ) (m := 2 * m) (n := 3)
    push_cast at h ⊢
    linarith [h]
  have hlog2m_nonneg : (0 : ℝ) ≤ Real.log (2 * m) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 * m := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    exact this
  have hsqrt_term : ((Nat.sqrt (2 * m) : ℕ) : ℝ) * Real.log (2 * m)
      ≤ Real.sqrt (2 * m) * Real.log (2 * m) :=
    mul_le_mul_of_nonneg_right hsqrt_real hlog2m_nonneg
  have hq_term : ((2 * m / 3 : ℕ) : ℝ) * Real.log 4
      ≤ (2 * (m : ℝ)) / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hq_real (by linarith [log_four_ge_one272])
  have herr := errors_le272 (x := (m : ℝ)) (by exact_mod_cast hm)
  have hm_nonneg : (0 : ℝ) ≤ m := by positivity
  have hm_le : (m : ℝ) ≤ (m : ℝ) * Real.log 4 :=
    le_mul_of_one_le_right hm_nonneg log_four_ge_one272
  have hkey : (m : ℝ) * Real.log 4 / 6 < (D : ℝ) * Real.log (2 * m) := by
    linarith [hloglt, hsqrt_term, hq_term, herr]
  have hDcast : ((D : ℕ) : ℝ)
      = ((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ) := rfl
  rw [← hDcast]
  linarith [hkey, hm_le]

/-! ## §4. Real-variable form: `π(x) - π(x/2) ≥ x / (20 log x)` for `x ≥ 16384` -/

theorem primeCounting_half_sub_ge272 {x : ℝ} (hx : 16384 ≤ x) :
    x / (20 * Real.log x)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
  set m : ℕ := ⌊x / 2⌋₊ with hm_def
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hm_ge : 8192 ≤ m := by
    rw [hm_def]
    apply Nat.le_floor
    push_cast
    linarith
  have hmain_m := m_le_six_mul_primeCounting_sub_mul_log272 hm_ge
  have hmfloor : (m : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
  have h2m_le_x : ((2 * m : ℕ) : ℝ) ≤ x := by
    push_cast
    linarith
  have h2m_le_floor : 2 * m ≤ ⌊x⌋₊ := Nat.le_floor h2m_le_x
  have hDmono_nat : Nat.primeCounting (2 * m) - Nat.primeCounting m
      ≤ Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ :=
    Nat.sub_le_sub_right (Nat.monotone_primeCounting h2m_le_floor) _
  have hDmono_real : ((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hDmono_nat
  have hmpos_nat : 0 < m := by omega
  have hDpos_nat : 0 < Nat.primeCounting (2 * m) - Nat.primeCounting m := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero] at hmain_m
    simp at hmain_m
    have hmpos_real : (0 : ℝ) < m := by exact_mod_cast hmpos_nat
    linarith
  have hDm_ge_one : (1 : ℝ)
      ≤ ((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ) := by
    exact_mod_cast hDpos_nat
  have hDx_ge_one : (1 : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) :=
    le_trans hDm_ge_one hDmono_real
  have hlog2m_le_logx : Real.log (2 * (m : ℝ)) ≤ Real.log x := by
    apply Real.log_le_log (by
      have : (0 : ℝ) < m := by exact_mod_cast hmpos_nat
      positivity)
    push_cast at h2m_le_x ⊢
    exact h2m_le_x
  have hlog2m_nonneg : (0 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    apply Real.log_nonneg
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hlogx_ge_one : (1 : ℝ) ≤ Real.log x :=
    le_trans log_four_ge_one272 (Real.log_le_log (by norm_num) (by linarith))
  have hprod1 : (1 : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) * Real.log x := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
          * Real.log x :=
          mul_le_mul hDx_ge_one hlogx_ge_one (by norm_num) (by linarith [hDx_ge_one])
  have hm_lb : x / 2 - 1 < (m : ℝ) := by
    have h := Nat.lt_floor_add_one (x / 2)
    rw [← hm_def] at h
    linarith
  have hmain_bound : (m : ℝ)
      ≤ 6 * ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
        * Real.log x := by
    have hp := mul_le_mul hDmono_real hlog2m_le_logx hlog2m_nonneg
      (by linarith [hDmono_real, hDm_ge_one])
    have hp6 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 6 by norm_num)
    calc (m : ℝ) ≤ 6 * ((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ)
          * Real.log (2 * m) := hmain_m
      _ = 6 * (((Nat.primeCounting (2 * m) - Nat.primeCounting m : ℕ) : ℝ)
          * Real.log (2 * m)) := by ring
      _ ≤ 6 * (((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
          * Real.log x) := hp6
      _ = 6 * ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
          * Real.log x := by ring
  have hxle : x ≤ 20 * (((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      * Real.log x) := by linarith [hm_lb, hmain_bound, hprod1]
  have hlogx_pos : (0 : ℝ) < Real.log x := by linarith [hlogx_ge_one]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 20 * Real.log x)]
  have heq : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
        * (20 * Real.log x)
      = 20 * (((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
        * Real.log x) := by ring
  rw [heq]
  exact hxle

/-- Real-subtraction form of `primeCounting_half_sub_ge272`. -/
theorem primeCounting_half_sub_ge_real272 {x : ℝ} (hx : 16384 ≤ x) :
    x / (20 * Real.log x)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  have hmono : Nat.primeCounting ⌊x / 2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  have hcast : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    Nat.cast_sub hmono
  rw [← hcast]
  exact primeCounting_half_sub_ge272 hx

/-! ## §5. Explicit threshold `X₀(r)`

Define `L(r) = 1000 (r+2) log (r+2)`, `X0exp272 r = exp (L r)` and
`X0nat272 r = ⌈X0exp272 r⌉₊`. The constant `1000` is deliberately
lossy; it absorbs every constant above (`20`, `40`, `log 2 ≥ 1/2`, …). -/

noncomputable def L272 (r : ℕ) : ℝ :=
  1000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)

noncomputable def X0exp272 (r : ℕ) : ℝ := Real.exp (L272 r)

noncomputable def X0nat272 (r : ℕ) : ℕ := ⌈X0exp272 r⌉₊

theorem log_two_ge_half272 : (1 / 2 : ℝ) ≤ Real.log 2 :=
  le_trans (by norm_num) Real.log_two_gt_d9.le

theorem log_two_le_one272 : Real.log 2 ≤ 1 :=
  le_trans Real.log_two_lt_d9.le (by norm_num)

theorem two_le_T272 (r : ℕ) : (2 : ℝ) ≤ (r : ℝ) + 2 := by
  have hr : (0 : ℝ) ≤ r := by positivity
  linarith

theorem half_le_log_T272 (r : ℕ) : (1 / 2 : ℝ) ≤ Real.log ((r : ℝ) + 2) :=
  le_trans log_two_ge_half272
    (Real.log_le_log (by norm_num) (two_le_T272 r))

theorem one_le_T_mul_log272 (r : ℕ) :
    (1 : ℝ) ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
  calc (1 : ℝ) = 2 * (1 / 2) := by ring
    _ ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) :=
        mul_le_mul (two_le_T272 r) (half_le_log_T272 r) (by norm_num)
          (by
            have hr : (0 : ℝ) ≤ r := by positivity
            linarith)

theorem L272_eq272 (r : ℕ) :
    L272 r = 1000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by
  rw [L272]; ring

theorem thousand_le_L272 (r : ℕ) : (1000 : ℝ) ≤ L272 r := by
  rw [L272_eq272]
  have h := one_le_T_mul_log272 r
  linarith

theorem L272_mono272 {k r : ℕ} (hkr : k ≤ r) : L272 k ≤ L272 r := by
  rw [L272_eq272, L272_eq272]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1000)
  have hT : ((k : ℝ) + 2) ≤ ((r : ℝ) + 2) := by
    have h : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    linarith
  have hlog : Real.log ((k : ℝ) + 2) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_le_log (by
      have hk := two_le_T272 k
      linarith) hT
  exact mul_le_mul hT hlog
    (Real.log_nonneg (by
      have hk := two_le_T272 k
      linarith)) (by
      have hr := two_le_T272 r
      linarith)

theorem log_X0exp272 (r : ℕ) : Real.log (X0exp272 r) = L272 r := by
  rw [X0exp272, Real.log_exp]

theorem X0exp272_ge_16384272 (r : ℕ) : (16384 : ℝ) ≤ X0exp272 r := by
  have hlog16384 : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
    have h : (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hle : Real.log (16384 : ℝ) ≤ L272 r := by
    rw [hlog16384]
    have h1 := log_two_le_one272
    have h2 := thousand_le_L272 r
    linarith
  calc (16384 : ℝ) = Real.exp (Real.log 16384) :=
        (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (L272 r) := Real.exp_le_exp.mpr hle
    _ = X0exp272 r := rfl

theorem X0exp272_ge_one272 (r : ℕ) : (1 : ℝ) ≤ X0exp272 r := by
  have h := Real.add_one_le_exp (L272 r)
  have hL := thousand_le_L272 r
  rw [X0exp272]
  linarith

theorem X0exp272_le_X0nat272 (r : ℕ) : X0exp272 r ≤ (X0nat272 r : ℝ) := by
  rw [X0nat272]
  exact Nat.le_ceil _

theorem X0nat272_mono272 : Monotone X0nat272 := by
  intro k r hkr
  rw [X0nat272, X0nat272]
  apply Nat.ceil_mono
  rw [X0exp272, X0exp272]
  exact Real.exp_le_exp.mpr (L272_mono272 hkr)

theorem log_X0nat272_le272 (r : ℕ) :
    Real.log (X0nat272 r : ℝ)
      ≤ 2000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
  have hceil : (X0nat272 r : ℝ) ≤ 2 * X0exp272 r := by
    have hlt : (X0nat272 r : ℝ) < X0exp272 r + 1 := by
      rw [X0nat272]
      exact Nat.ceil_lt_add_one (by
        have h := X0exp272_ge_one272 r
        linarith)
    have h1 := X0exp272_ge_one272 r
    linarith
  have hpos : (0 : ℝ) < (X0nat272 r : ℝ) := by
    have h1 := X0exp272_le_X0nat272 r
    have h2 := X0exp272_ge_one272 r
    linarith
  have hlogle : Real.log (X0nat272 r : ℝ)
      ≤ Real.log 2 + L272 r := by
    calc Real.log (X0nat272 r : ℝ) ≤ Real.log (2 * X0exp272 r) :=
          Real.log_le_log hpos hceil
      _ = Real.log 2 + L272 r := by
          rw [Real.log_mul (by norm_num) (by
            have h := X0exp272_ge_one272 r
            positivity), log_X0exp272]
  rw [L272_eq272] at hlogle
  have hTlog := one_le_T_mul_log272 r
  have hlog2le := log_two_le_one272
  have hrhs : 2000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 2000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [hrhs]
  linarith [hlogle, hTlog, hlog2le]

theorem log_le_two_sqrt272 {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div (x := x) (ε := (1 / 2 : ℝ)) hx (by norm_num)
  rw [← Real.sqrt_eq_rpow x] at h
  linarith [h]

theorem forty_mul_add_one_le_sqrt_X0exp272 {r : ℕ} {x : ℝ}
    (hx : X0exp272 r ≤ x) :
    40 * ((r : ℝ) + 1) ≤ Real.sqrt x := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hT0 : (0 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  have hprodhalf : ((r : ℝ) + 2) / 2
      ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left (half_le_log_T272 r) hT0
    linarith [h]
  have hsqrtExp : Real.sqrt (X0exp272 r) = Real.exp (L272 r / 2) := by
    rw [X0exp272]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
    rw [← Real.exp_add]
    congr 1
    ring
  calc 40 * ((r : ℝ) + 1) ≤ L272 r / 2 + 1 := by
        rw [L272_eq272]
        linarith [hprodhalf, hr0]
    _ ≤ Real.exp (L272 r / 2) := Real.add_one_le_exp _
    _ = Real.sqrt (X0exp272 r) := hsqrtExp.symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-- **Explicit prime supply count**: for `x ≥ X0nat272 r`,
`π(⌊x⌋₊) - π(⌊x/2⌋₊) ≥ r + 1` (natural subtraction). -/
theorem primeCounting_nat_sub_ge_X0nat272 {r : ℕ} {x : ℝ}
    (hx : (X0nat272 r : ℝ) ≤ x) :
    r + 1 ≤ Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ := by
  have hxexp : X0exp272 r ≤ x := le_trans (X0exp272_le_X0nat272 r) hx
  have hx16384 : (16384 : ℝ) ≤ x :=
    le_trans (X0exp272_ge_16384272 r) hxexp
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hmain := primeCounting_half_sub_ge_real272 hx16384
  have hsqrt40 := forty_mul_add_one_le_sqrt_X0exp272 hxexp
  have hlogle := log_le_two_sqrt272 hx0
  have hlogx_ge_one : (1 : ℝ) ≤ Real.log x :=
    le_trans log_four_ge_one272
      (Real.log_le_log (by norm_num) (by linarith))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by
    have hr : (0 : ℝ) ≤ r := by positivity
    linarith
  have hrplus_le_div : ((r : ℝ) + 1) ≤ x / (20 * Real.log x) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * Real.log x)]
    calc ((r : ℝ) + 1) * (20 * Real.log x)
        ≤ ((r : ℝ) + 1) * (20 * (2 * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogle (by norm_num)) hr0
      _ = (40 * ((r : ℝ) + 1)) * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hsqrt40 (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx0
  have hreal_diff : ((r : ℝ) + 1)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    le_trans hrplus_le_div hmain
  have hmono : Nat.primeCounting ⌊x / 2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  have hcast : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    Nat.cast_sub hmono
  rw [← hcast] at hreal_diff
  exact_mod_cast hreal_diff

/-- Real-subtraction form of the explicit count. -/
theorem primeCounting_real_sub_ge_X0nat272 {r : ℕ} {x : ℝ}
    (hx : (X0nat272 r : ℝ) ≤ x) :
    ((r : ℝ) + 1)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  have hnat := primeCounting_nat_sub_ge_X0nat272 hx
  have hmono : Nat.primeCounting ⌊x / 2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by
      have h : (0 : ℝ) ≤ x := by
        have h1 := X0exp272_le_X0nat272 r
        have h2 := X0exp272_ge_16384272 r
        linarith
      linarith))
  have hcast : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    Nat.cast_sub hmono
  rw [← hcast]
  have hreal : (((r + 1 : ℕ)) : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith [hreal]

/-- The assignment's existential form, with explicit constant `2000` and
explicit threshold family `X0 r = (X0nat272 r : ℝ)` (the nat-ceil of
`exp (1000 (r+2) log (r+2))`). -/
theorem exists_explicit_threshold272 :
    ∃ (C : ℝ) (X0 : ℕ → ℝ),
      (∀ r : ℕ, Real.log (X0 r) ≤ C * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) ∧
      (∀ (r : ℕ) (x : ℝ), X0 r ≤ x →
        ((r : ℝ) + 1)
          ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)) ∧
      (∀ k r : ℕ, k ≤ r → X0 k ≤ X0 r) := by
  refine ⟨2000, fun r => (X0nat272 r : ℝ), ?_, ?_, ?_⟩
  · intro r
    exact log_X0nat272_le272 r
  · intro r x hx
    exact primeCounting_real_sub_ge_X0nat272 hx
  · intro k r hkr
    show ((X0nat272 k : ℕ) : ℝ) ≤ ((X0nat272 r : ℕ) : ℝ)
    exact_mod_cast X0nat272_mono272 hkr

/-! ## §6. Explicit `PrimeSupply810` at the explicit threshold

Same Hall argument as Sub309 (`hall`), with Sub309's cardinality lemma fed
by the explicit prime count of §5 instead of the PNT threshold. -/

theorem primeSupply810_of_X0nat272 (r : ℕ) (δ : ℝ) (Ns : Fin r → ℕ)
    (hlarge : ∀ i, (X0nat272 r : ℝ) ≤ δ * (Ns i : ℝ)) :
    Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns := by
  have hX128 : (128 : ℝ) ≤ (X0nat272 r : ℝ) := by
    have h1 := X0exp272_ge_16384272 r
    have h2 := X0exp272_le_X0nat272 r
    linarith
  have hthr : ∀ y : ℝ, (X0nat272 r : ℝ) ≤ y →
      (r : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ)
        - (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) := by
    intro y hy
    have h := primeCounting_real_sub_ge_X0nat272 hy
    have hr0 : (0 : ℝ) ≤ r := by positivity
    linarith
  have hcardt : ∀ i, r ≤ (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
      (δ * (Ns i : ℝ))).card := by
    intro i
    exact Erdos787Analytic.Sub309PrimeSupply.card_halfIntervalPrimes267_ge
      hX128 hthr (hlarge i)
  have hhall : ∀ s : Finset (Fin r),
      s.card ≤ (s.biUnion (fun i =>
        Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
          (δ * (Ns i : ℝ)))).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      calc s.card ≤ r := by
            have h := Finset.card_le_univ s
            simpa [Fintype.card_fin] using h
        _ ≤ (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
              (δ * (Ns i₀ : ℝ))).card := hcardt i₀
        _ ≤ (s.biUnion (fun i =>
              Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
                (δ * (Ns i : ℝ)))).card :=
            Finset.card_le_card
              (Finset.subset_biUnion_of_mem
                (fun i => Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
                  (δ * (Ns i : ℝ))) hi₀)
  obtain ⟨p, hpinj, hpmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
        (δ * (Ns i : ℝ)))).mp hhall
  unfold Erdos787Analytic.Sub307Prop810.PrimeSupply810
  refine ⟨p, hpinj, fun i => ?_⟩
  have hspec := Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267_spec
    (x := δ * (Ns i : ℝ)) (le_trans hX128 (hlarge i)) (hpmem i)
  exact hspec

/-- Explicit-threshold form of Sub309's
`exists_primeSupply810_threshold`. -/
theorem exists_primeSupply810_threshold_explicit272 (r : ℕ) :
    ∃ X₀ : ℝ, X₀ = (X0nat272 r : ℝ) ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X₀ ≤ δ * (Ns i : ℝ)) →
        Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns := by
  exact ⟨(X0nat272 r : ℝ), rfl,
    fun δ Ns hlarge => primeSupply810_of_X0nat272 r δ Ns hlarge⟩

/-! ## §7. Explicit `T271` and its `log₂` growth

`T271272 r = ∑_{k ≤ r} (X0nat272 k + 1) ≤ (r+1) (X0nat272 r + 1)`, and
`log T271272 r ≤ 4000 (r+2) log (r+2)`,
`log₂ T271272 r ≤ 8000 (r+2) log (r+2)`. -/

noncomputable def T271272 (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), ((X0nat272 k : ℝ) + 1)

theorem T271272_le272 (r : ℕ) :
    T271272 r ≤ ((r : ℝ) + 1) * ((X0nat272 r : ℝ) + 1) := by
  calc T271272 r
      ≤ ∑ _k ∈ Finset.range (r + 1), ((X0nat272 r : ℝ) + 1) := by
        rw [T271272]
        apply Finset.sum_le_sum
        intro k hk
        have hkr : k ≤ r := by
          have h := Finset.mem_range.mp hk
          omega
        have hmono : (X0nat272 k : ℝ) ≤ (X0nat272 r : ℝ) := by
          exact_mod_cast X0nat272_mono272 hkr
        linarith
    _ = ((r : ℝ) + 1) * ((X0nat272 r : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]
        ring

theorem T271272_pos272 (r : ℕ) : (0 : ℝ) < T271272 r := by
  rw [T271272]
  apply Finset.sum_pos
  · intro k _
    have hk : (0 : ℝ) ≤ (X0nat272 k : ℝ) := by positivity
    linarith
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩

theorem log_T271272_le272 (r : ℕ) :
    Real.log (T271272 r)
      ≤ 4000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hTlog := one_le_T_mul_log272 r
  have hlogT_nonneg : (0 : ℝ) ≤ Real.log ((r : ℝ) + 2) := by
    linarith [half_le_log_T272 r]
  have hlogT_le_prod : Real.log ((r : ℝ) + 2)
      ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
    calc Real.log ((r : ℝ) + 2) = 1 * Real.log ((r : ℝ) + 2) := by ring
      _ ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (by
            have h := two_le_T272 r
            linarith) hlogT_nonneg
  have hXnat_ge_one : (1 : ℝ) ≤ (X0nat272 r : ℝ) := by
    have h1 := X0exp272_ge_one272 r
    have h2 := X0exp272_le_X0nat272 r
    linarith
  have hlogX1 : Real.log ((X0nat272 r : ℝ) + 1)
      ≤ 1 + 2000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by
    have hle1 : (X0nat272 r : ℝ) + 1 ≤ 2 * (X0nat272 r : ℝ) := by linarith
    have hpos1 : (0 : ℝ) < (X0nat272 r : ℝ) + 1 := by linarith
    have hlogXnat := log_X0nat272_le272 r
    have e2000 : 2000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
        = 2000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
    rw [e2000] at hlogXnat
    calc Real.log ((X0nat272 r : ℝ) + 1)
        ≤ Real.log (2 * (X0nat272 r : ℝ)) := Real.log_le_log hpos1 hle1
      _ = Real.log 2 + Real.log (X0nat272 r : ℝ) := by
          rw [Real.log_mul (by norm_num) (by
            have h : (0 : ℝ) < (X0nat272 r : ℝ) := by linarith
            exact h.ne')]
      _ ≤ 1 + 2000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by
          linarith [log_two_le_one272, hlogXnat]
  have hlog_rplus1 : Real.log ((r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogle : Real.log (T271272 r)
      ≤ Real.log ((r : ℝ) + 1) + Real.log ((X0nat272 r : ℝ) + 1) := by
    calc Real.log (T271272 r)
        ≤ Real.log (((r : ℝ) + 1) * ((X0nat272 r : ℝ) + 1)) :=
          Real.log_le_log (T271272_pos272 r) (T271272_le272 r)
      _ = Real.log ((r : ℝ) + 1) + Real.log ((X0nat272 r : ℝ) + 1) := by
          rw [Real.log_mul (by linarith) (by linarith [hXnat_ge_one])]
  have e4000 : 4000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 4000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [e4000]
  linarith [hlogle, hlog_rplus1, hlogX1, hlogT_le_prod, hTlog]

theorem logb2_T271272_le272 (r : ℕ) :
    Real.logb 2 (T271272 r)
      ≤ 8000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
  have hTlog := one_le_T_mul_log272 r
  have hlogT_nonneg : (0 : ℝ) ≤ Real.log ((r : ℝ) + 2) := by
    linarith [half_le_log_T272 r]
  have hprod_nonneg : (0 : ℝ)
      ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by linarith [hTlog]
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [log_two_ge_half272]
  rw [Real.logb, div_le_iff₀ hlog2pos]
  have hlogle := log_T271272_le272 r
  have e4000 : 4000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 4000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [e4000] at hlogle
  have e8000 : 8000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 8000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [e8000]
  have hge : 4000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))
      ≤ (8000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left log_two_ge_half272
      (show (0 : ℝ) ≤ 8000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) by
        positivity)
    linarith [h]
  linarith [hlogle, hge]

/-! ## §8. The Sub331-shaped quantity `1024 * r * T271`

For `0 < r`, `log₂ (1024 * r * T271272 r) ≤ 10000 (r+2) log (r+2)`.
This is the growth needed when `T271272` replaces the nonconstructive
`T271` in Sub331's enlarged constants `Cp271 r T`, `Cs271 r T`. -/

theorem logb2_1024_mul_T271272_le272 {r : ℕ} (hr : 0 < r) :
    Real.logb 2 (1024 * (r : ℝ) * T271272 r)
      ≤ 10000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hTpos := T271272_pos272 r
  have hlogT_nonneg : (0 : ℝ) ≤ Real.log ((r : ℝ) + 2) := by
    linarith [half_le_log_T272 r]
  have hlogT_le_prod : Real.log ((r : ℝ) + 2)
      ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) := by
    calc Real.log ((r : ℝ) + 2) = 1 * Real.log ((r : ℝ) + 2) := by ring
      _ ≤ ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (by
            have h := two_le_T272 r
            linarith) hlogT_nonneg
  have hprod_ge_one := one_le_T_mul_log272 r
  have h1024 : Real.logb 2 (1024 : ℝ) = 10 := by
    have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlogb_r : Real.logb 2 (r : ℝ) ≤ 2 * Real.log ((r : ℝ) + 2) := by
    have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [log_two_ge_half272]
    rw [Real.logb, div_le_iff₀ hlog2pos]
    have hlogr : Real.log (r : ℝ) ≤ Real.log ((r : ℝ) + 2) :=
      Real.log_le_log hr0 (by linarith)
    have hge : Real.log ((r : ℝ) + 2)
        ≤ (2 * Real.log ((r : ℝ) + 2)) * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_left log_two_ge_half272
        (show (0 : ℝ) ≤ 2 * Real.log ((r : ℝ) + 2) by linarith [hlogT_nonneg])
      linarith [h]
    linarith [hlogr, hge]
  have hlogbT := logb2_T271272_le272 r
  have e8000 : 8000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 8000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [e8000] at hlogbT
  have e10000 : 10000 * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      = 10000 * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
  rw [e10000]
  have hsplit : Real.logb 2 (1024 * (r : ℝ) * T271272 r)
      = Real.logb 2 (1024 : ℝ) + Real.logb 2 (r : ℝ)
        + Real.logb 2 (T271272 r) := by
    rw [Real.logb_mul (by positivity : (1024 : ℝ) * (r : ℝ) ≠ 0) hTpos.ne',
      Real.logb_mul (by norm_num) hr0.ne']
  rw [hsplit, h1024]
  linarith [hlogb_r, hlogbT, hlogT_le_prod, hprod_ge_one, hlogT_nonneg]

end Erdos787Analytic.Sub337PrimeEff

-- Inventory checks (exact Mathlib names relied on above / in the report).
#check @Chebyshev.theta_le_log4_mul_x
#check @Chebyshev.theta_ge
#check @Chebyshev.psi_ge
#check @Chebyshev.pi_ge_of_four_le
#check @Chebyshev.pi_le_log4_mul_div
#check @Nat.isEquivalent_primeCounting
#check @Nat.four_pow_lt_mul_centralBinom
#check @Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
#check @primorial_le_four_pow
#check @Bertrand.real_main_inequality
#check @Erdos787Analytic.Sub337PrimeEff.exists_explicit_threshold272
#check @Erdos787Analytic.Sub337PrimeEff.exists_primeSupply810_threshold_explicit272
#check @Erdos787Analytic.Sub337PrimeEff.logb2_T271272_le272
#check @Erdos787Analytic.Sub337PrimeEff.logb2_1024_mul_T271272_le272

#print axioms Erdos787Analytic.Sub337PrimeEff.exists_explicit_threshold272
#print axioms Erdos787Analytic.Sub337PrimeEff.exists_primeSupply810_threshold_explicit272
#print axioms Erdos787Analytic.Sub337PrimeEff.logb2_1024_mul_T271272_le272
