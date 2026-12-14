import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub160AlignedIteration

/-!
# Sub166: assembly scale correction

Scratch file only: `C:\Temp\opencode\sub166_assembly_scale.lean`.

## The scale error being fixed

In-tree definitions (read directly):

* `Sub63QDChoice.D63 k = ⌈oneThirteenthThreshold (1/1024) k⌉₊`, with
  `oneThirteenthThreshold (1/1024) k = exp((1/1024)·k^13·(log(2k)+1)^9)`
  (Sub164Hmlog: `log_D63_ge_164`, `two_mul_pow13_le_log_D63_164`).
* `Sub69MdblBound.Dd k = 2^30 · (C2 k)^6 · (3k/2)^13` and
  `Mdbl k = 2 * Dd k` — a *polynomial* in `k` (degree `28·6+13 = 181`).

So `Dd ≠ D63`, and `log (Mdbl k)` is `Θ(log k)`, not `Ω(k^13)`:
in-tree `pow181_lt_Mdbl` gives `181·log k < log (Mdbl k)` and
`log_Mdbl_le_sharp` gives `log (Mdbl k) ≤ 250·log k + 700`.

Consequences proved below:

1. `log_Mdbl_ge_166`: `181·log k ≤ log (Mdbl k)` (the true lower bound).
2. The claimed `2·k^13 ≤ log (Mdbl k)` is **false** (counterexample
   `k = 2^88`); in fact `Mdbl (2^88) < D63 (2^88)`.
3. The claimed `hK0152` (`64·exp(363k) ≤ (Mdbl k)^2`) is **false**
   (same counterexample).  Both sides are on the `exp(363k)` scale in
   Sub87's budget (`log (2·Mdbl^2) ≤ 363k`), but `Mdbl^2` is only
   polynomial, so `Mdbl^2 ≥ 64·exp(363k)` cannot hold.
4. Corrected denominator: iteration160's first disjunct converts with
   denominator `8·exp(363k)` (not `Mdbl^2`), using `E160 ≤ 363k`
   (`budget160`).  The second disjunct converts only in the small-card
   regime `|T| ≤ 8·exp(363k)` (diagonal `P40 ≥ |T|`); this is the named
   hypothesis `hSecSmall166` (replacing Sub152's `hFirstOrSmall149`,
   whose threshold `64` and `Mdbl^2` denominator are at the wrong scale;
   cf. Sub152's own `second_disjunct_insufficient152`).
5. Prime transfer: for a bounded integer set `X`, `midRepSum44` of the
   cast image in `ZMod m` (`4B < m`) equals the integer triple count;
   for a Freiman-order-2 image it also equals the integer triple count.
   Hence `midRepSum44 (X.image f) = midRepSum44 (X.image cast_p)`.
   Primes in `(4N, 8N]` exist by Bertrand
   (`Nat.exists_prime_lt_and_le_two_mul` at `4N`).
6. Modified assembly: `final_interval_bound166` is Sub87's
   `final_interval_bound` proof with the denominator `Mdbl^2` replaced
   by `K166 := 8·exp(363·kf)` in both `hP1` and `hRep`.  The collision
   step is reproved with `log (2·K166) ≤ 363k + 3` (the `+3` is absorbed
   by the `k^13 ≤ log N` slack: `log D ≤ 1000·k^3 < k^13` still holds).
   `final_conditional166` is the corresponding conditional assembly
   with `hK0152`/`hFirstOrSmall149` removed.

Remaining named inputs (flagged, not proved here): `hSecSmall166`
(second-disjunct smallness in the prime iteration), the transfer-range
bound `4B < p` together with the prime density floor for `budget160`,
and `hRep166` (the extension-set midpoint bound at denominator `K166`,
weaker than Sub87's `Mdbl^2` version since `K166 ≫ Mdbl^2`).
-/

namespace Erdos787Analytic

namespace Sub166AssemblyScale

open scoped Pointwise
open Erdos787Analytic.Sub87IntervalFinal

/-! ## Part 1: true log bounds for `Mdbl`, and refutation of the `k^13` scale -/

theorem log_two_le_one166 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `(2^88 : ℝ)` has log at most `88`. -/
theorem log_two_pow88_le : Real.log (((2 ^ 88 : ℕ) : ℝ)) ≤ 88 := by
  have heq : (((2 ^ 88 : ℕ) : ℝ)) = (2 : ℝ) ^ 88 := by push_cast; ring
  rw [heq, Real.log_pow]
  have h := log_two_le_one166
  push_cast
  linarith

/-- `2 ≤ 2^88` in `ℕ`. -/
theorem two_le_two_pow88 : 2 ≤ 2 ^ 88 :=
  Nat.le_self_pow (by norm_num) 2

/-- `4 ≤ (2^88 : ℝ)` and `1000 ≤ (2^88 : ℝ)`. -/
theorem four_le_two_pow88R : (4 : ℝ) ≤ ((2 ^ 88 : ℕ) : ℝ) := by
  have h2 : (((2 ^ 88 : ℕ) : ℝ)) = (2 : ℝ) ^ 88 := by push_cast; ring
  rw [h2]
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem thousand_le_two_pow88R : (1000 : ℝ) ≤ ((2 ^ 88 : ℕ) : ℝ) := by
  have h2 : (((2 ^ 88 : ℕ) : ℝ)) = (2 : ℝ) ^ 88 := by push_cast; ring
  rw [h2]
  calc (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)

set_option maxRecDepth 10000 in
/-- **Deliverable (1), corrected:** the true lower bound
`181·log k ≤ log (Mdbl k)` for `1 ≤ k`, from in-tree
`pow181_lt_Mdbl` (`k^181 < Mdbl k`).  No bound of the form
`C·k^13 ≤ log (Mdbl k)` with `C > 0` can hold for large `k`
(see `not_two_mul_pow13_le_log_Mdbl166` below). -/
theorem log_Mdbl_ge_166 {kf : ℕ} (hk : 1 ≤ kf) :
    181 * Real.log (kf : ℝ) ≤ Real.log (Sub69MdblBound.Mdbl kf) := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hpow := Sub69MdblBound.pow181_lt_Mdbl hk
  have hlog := Real.log_le_log (pow_pos hkpos 181) hpow.le
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- Upper bound restated (`log_Mdbl_le_sharp`, in-tree). -/
theorem log_Mdbl_le_166 (kf : ℕ) (hk : 2 ≤ kf) :
    Real.log (Sub69MdblBound.Mdbl kf) ≤ 250 * Real.log (kf : ℝ) + 700 :=
  log_Mdbl_le_sharp kf hk

/-- At `kf = 2^88`: `log (Mdbl kf) ≤ 22700`. -/
theorem log_Mdbl_two_pow88_le :
    Real.log (Sub69MdblBound.Mdbl (2 ^ 88)) ≤ 22700 := by
  have h := log_Mdbl_le_sharp (2 ^ 88) two_le_two_pow88
  have hlog := log_two_pow88_le
  linarith

/-- `22700 < 2·((2^88:ℕ):ℝ)^13`. -/
theorem pow13_two_pow88_gt :
    (22700 : ℝ) < 2 * (((2 ^ 88 : ℕ) : ℝ)) ^ 13 := by
  have h4 := four_le_two_pow88R
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) h4 13
  have heq : (4 : ℝ) ^ 13 = 67108864 := by norm_num
  rw [heq] at h
  linarith

/-- **Refutation of the brief's claimed bound:** it is false that
`2·k^13 ≤ log (Mdbl k)` for all `k ≥ 2` (counterexample `k = 2^88`):
`Dd` is polynomial while `D63` is exponential in `k^13`, so the
Sub164 lower bound on `D63` does not transfer to `Mdbl`. -/
theorem not_two_mul_pow13_le_log_Mdbl166 :
    ¬ ∀ kf : ℕ, 2 ≤ kf → 2 * (kf : ℝ) ^ 13
      ≤ Real.log (Sub69MdblBound.Mdbl kf) := by
  intro h
  have h1 := h (2 ^ 88) two_le_two_pow88
  have h2 := log_Mdbl_two_pow88_le
  have h3 := pow13_two_pow88_gt
  linarith

/-- At `kf = 2^88`, `Mdbl kf < D63 kf` (as reals): the exponential
threshold `D63` dwarfs the polynomial `Mdbl`. -/
theorem Mdbl_lt_D63_two_pow88_166 :
    Sub69MdblBound.Mdbl (2 ^ 88)
      < (Sub63QDChoice.D63 (2 ^ 88) : ℝ) := by
  have hk2 : 2 ≤ 2 ^ 88 := two_le_two_pow88
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl (2 ^ 88) :=
    lt_of_lt_of_le zero_lt_one
      (Sub69MdblBound.one_le_Mdbl (by omega : 1 ≤ 2 ^ 88))
  have hDpos : (0 : ℝ) < (Sub63QDChoice.D63 (2 ^ 88) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Sub63QDChoice.D63 (2 ^ 88) : ℝ) := by
      exact_mod_cast Sub63QDChoice.one_le_D63 (2 ^ 88)
    linarith
  have hlogM := log_Mdbl_two_pow88_le
  have hlogD := Sub164Hmlog.two_mul_pow13_le_log_D63_164 hk2
  have h3 := pow13_two_pow88_gt
  have hlt : Real.log (Sub69MdblBound.Mdbl (2 ^ 88))
      < Real.log (Sub63QDChoice.D63 (2 ^ 88) : ℝ) := by linarith
  exact (Real.log_lt_log_iff hMdblpos hDpos).mp hlt

/-- **Refutation of `hK0152` at the correct scale:** at `kf = 2^88`,
`64·exp(363·kf) ≤ (Mdbl kf)^2` is false.  Hence Sub152's `hK0152`
cannot be discharged for `Mdbl` at large `kf`; the denominator in
`hP1` must be changed to the `exp(363k)` scale (Part 2). -/
theorem not_hK0152_two_pow88_166 :
    ¬ (64 * Real.exp (363 * (((2 ^ 88 : ℕ) : ℝ)))
      ≤ (Sub69MdblBound.Mdbl (2 ^ 88)) ^ 2) := by
  intro h
  have hk2 : 2 ≤ 2 ^ 88 := two_le_two_pow88
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl (2 ^ 88) :=
    lt_of_lt_of_le zero_lt_one
      (Sub69MdblBound.one_le_Mdbl (by omega : 1 ≤ 2 ^ 88))
  have hlogM := log_Mdbl_two_pow88_le
  have heq : (Sub69MdblBound.Mdbl (2 ^ 88)) ^ 2
      = Real.exp (2 * Real.log (Sub69MdblBound.Mdbl (2 ^ 88))) := by
    have e : (2 : ℝ) * Real.log (Sub69MdblBound.Mdbl (2 ^ 88))
        = ((2 : ℕ) : ℝ) * Real.log (Sub69MdblBound.Mdbl (2 ^ 88)) := by
      norm_num
    rw [e, Real.exp_nat_mul, Real.exp_log hMdblpos]
  have hM2le : (Sub69MdblBound.Mdbl (2 ^ 88)) ^ 2 ≤ Real.exp 45400 := by
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hk1000 := thousand_le_two_pow88R
  have hexp363 : Real.exp (45400 : ℝ)
      ≤ Real.exp (363 * (((2 ^ 88 : ℕ) : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexppos := Real.exp_pos (363 * (((2 ^ 88 : ℕ) : ℝ)))
  linarith

/-! ## Part 2: corrected conversions at denominator `8·exp(363k)` -/

/-- First-disjunct conversion at the correct scale: from
`t²·exp(−E)/8 ≤ P` and `E ≤ 363k`, conclude
`t²/(8·exp(363k)) ≤ P`.  (Sub152's version has denominator
`K0 ≥ 64·exp(L)`; with `K0 = (Mdbl kf)^2` that hypothesis is false
by `not_hK0152_two_pow88_166`.) -/
theorem hp1_first_363k_166 {t P E k : ℝ}
    (hfirst : t ^ 2 * Real.exp (-E) / 8 ≤ P) (hE : E ≤ 363 * k) :
    t ^ 2 / (8 * Real.exp (363 * k)) ≤ P := by
  have hpos1 : (0 : ℝ) < 8 * Real.exp (363 * k) := by positivity
  have hpos2 : (0 : ℝ) < 8 * Real.exp E := by positivity
  have hle : t ^ 2 / (8 * Real.exp (363 * k)) ≤ t ^ 2 / (8 * Real.exp E) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hpos2
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num))
  have heq : t ^ 2 / (8 * Real.exp E) = t ^ 2 * Real.exp (-E) / 8 := by
    rw [Real.exp_neg]; field_simp
  rw [heq] at hle
  exact le_trans hle hfirst

/-- Diagonal conversion: if `|S| ≤ K` then `|S|²/K ≤ P40 S = midRepSum44 S`. -/
theorem hp1_diag_166 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {K : ℝ}
    (hK : 0 < K) (hcard : (S.card : ℝ) ≤ K) :
    (S.card : ℝ) ^ 2 / K ≤ Sub44Propagation.midRepSum44 S := by
  have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 S
  have hP : (S.card : ℝ) ≤ ((Sub40Midpoint.P40 S : ℕ) : ℝ) := by
    exact_mod_cast Sub40Midpoint.card_le_P40 S
  rw [← hcast]
  calc (S.card : ℝ) ^ 2 / K = (S.card : ℝ) * ((S.card : ℝ) / K) := by
        rw [pow_two, mul_div_assoc]
    _ ≤ (S.card : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hK).mpr hcard)
          (Nat.cast_nonneg _)
    _ = (S.card : ℝ) := mul_one _
    _ ≤ ((Sub40Midpoint.P40 S : ℕ) : ℝ) := hP

/-- Budget wrapper at `Mdbl kf`: `E160 (log(2/α0)) ≤ 363·kf` under the
sub117 inputs with `Mdbl := Mdbl kf` (from `budget160` + sharp log bound). -/
theorem budget160_166 {kf : ℕ} {α0 : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hαpos : 0 < α0)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) ≤ α0)
    (hαle : α0 ≤ 1 / 2) :
    Sub160AlignedIteration.E160 (Real.log (2 / α0)) ≤ 363 * (kf : ℝ) := by
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl (by omega)
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    log_Mdbl_le_sharp kf hk2
  exact Sub160AlignedIteration.budget160 hk88 hk2R hMdbl1 hlogMdbl
    hαpos hαfloor hαle

/-- **Deliverable (3), prime form (`hp1_prime166`):** from
`iteration160`'s conclusion (disjunction), the budget `E ≤ 363·kf`,
and the named smallness hypothesis `hSecSmall166` (in the
second-disjunct case, `|T0| ≤ 8·exp(363·kf)`), conclude the
corrected-scale `hP1` form
`|T0|²/(8·exp(363·kf)) ≤ midRepSum44 T0`.
Note the denominator is `8·exp(363·kf)`, **not** `(Mdbl kf)^2`:
the latter conversion would require `64·exp(E) ≤ (Mdbl kf)^2`
(Sub152's `hK0152`), refuted above. -/
theorem hp1_prime166 {p : ℕ} [Fact p.Prime] [NeZero p]
    {T0 : Finset (ZMod p)} {kf : ℕ}
    (hiter :
      ((T0.card : ℝ) ^ 2
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
      ∨ ((T0.card : ℝ)
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0)))
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ)))
    (hE : Sub160AlignedIteration.E160 (Sub160AlignedIteration.ℓ160 T0)
      ≤ 363 * (kf : ℝ))
    (hSecSmall166 :
      ((T0.card : ℝ)
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0)))
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
      → (T0.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ))) :
    (T0.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 T0 := by
  have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T0
  rcases hiter with hfirst | hsecond
  · rw [← hcast]
    exact hp1_first_363k_166 hfirst hE
  · exact hp1_diag_166 (by positivity) (hSecSmall166 hsecond)

/-- `hp1_prime166` with the budget hypothesis discharged by
`budget160_166` from the density floor `α0 ≥ 1/(34·(Mdbl kf)^4)`. -/
theorem hp1_prime166_of_budget {p : ℕ} [Fact p.Prime] [NeZero p]
    {T0 : Finset (ZMod p)} {kf : ℕ}
    (hT0ne : T0.Nonempty) (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hαle : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T0.card : ℝ) / (p : ℝ))
    (hiter :
      ((T0.card : ℝ) ^ 2
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0))) / 8
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
      ∨ ((T0.card : ℝ)
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0)))
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ)))
    (hSecSmall166 :
      ((T0.card : ℝ)
          * Real.exp (-(Sub160AlignedIteration.E160
              (Sub160AlignedIteration.ℓ160 T0)))
        ≤ ((Sub40Midpoint.P40 T0 : ℕ) : ℝ))
      → (T0.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ))) :
    (T0.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 T0 := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos hT0posR hpposR
  have hE := budget160_166 hk88 hk2 hαpos hαfloor hαle
  exact hp1_prime166 hiter hE hSecSmall166

/-! ## Part 3: prime transfer for `midRepSum44` under casts -/

/-- Cast equality in `ZMod m` from a difference bound `< m`. -/
theorem intCast_eq_iff_of_abs_lt_166 {m : ℕ} {a b : ℤ}
    (h : |a - b| < (m : ℤ)) : ((a : ZMod m) = (b : ZMod m)) ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    have hdvd : (m : ℤ) ∣ b - a :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp heq
    have hne2 : b - a ≠ 0 := sub_ne_zero.mpr (fun hb => hne hb.symm)
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hne2
    have habs : ((a - b).natAbs : ℤ) = |a - b| := by
      rw [Int.natCast_natAbs]
    have hba : (b - a).natAbs = (a - b).natAbs := by
      have : b - a = -(a - b) := by ring
      rw [this, Int.natAbs_neg]
    have hm : ((m : ℤ)).natAbs = m := Int.natAbs_natCast m
    rw [hm, hba] at hle
    have hlt : (a - b).natAbs < m := by
      have h' : ((a - b).natAbs : ℤ) < ((m : ℕ) : ℤ) := by
        rw [habs]; exact h
      exact_mod_cast h'
    omega
  · rintro rfl
    rfl

/-- Bounds helper: elements of `X` bounded by `B` in absolute value
have pairwise differences `< 4B` when `0 ≤ B`... (stated as ≤). -/
theorem abs_sub_le_of_abs_le {a b B : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a - b| ≤ 2 * B := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem abs_add_sub_le_of_abs_le {x y z B : ℤ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
    |(x + y) - (z + z)| ≤ 4 * B := by
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith

/-- `rep44` of a cast image equals the integer representation count,
when `4B < m`. -/
theorem rep44_cast_image_166 {m : ℕ} [NeZero m] {X : Finset ℤ} {B : ℤ}
    (hB : ∀ x ∈ X, |x| ≤ B) (hm : 4 * B < (m : ℤ))
    {z : ℤ} (hz : z ∈ X) :
    Sub44Propagation.rep44 (X.image (fun x : ℤ => (x : ZMod m)))
        ((z : ZMod m) + (z : ZMod m))
      = ((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card := by
  have hBnn : 0 ≤ B := le_trans (abs_nonneg z) (hB z hz)
  unfold Sub44Propagation.rep44
  symm
  apply Finset.card_bij (fun p _ => ((p.1 : ZMod m), (p.2 : ZMod m)))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpXX, hpsum⟩ := hp
    rw [Finset.mem_product] at hpXX
    constructor
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_image.mpr ⟨p.1, hpXX.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hpXX.2, rfl⟩⟩
    · calc ((p.1 : ZMod m)) + ((p.2 : ZMod m))
          = (((p.1 + p.2 : ℤ)) : ZMod m) := by push_cast; ring
        _ = (((z + z : ℤ)) : ZMod m) := by rw [hpsum]
        _ = ((z : ZMod m)) + ((z : ZMod m)) := by push_cast; ring
  · intro p hp q hq heq
    rw [Finset.mem_filter] at hp hq
    rw [Finset.mem_product] at hp hq
    simp only [Prod.mk.injEq] at heq
    have hb1 : |p.1 - q.1| < (m : ℤ) := by
      have hle := abs_sub_le_of_abs_le (hB p.1 hp.1.1) (hB q.1 hq.1.1)
      linarith
    have h1 : p.1 = q.1 := (intCast_eq_iff_of_abs_lt_166 hb1).mp heq.1
    have hb2 : |p.2 - q.2| < (m : ℤ) := by
      have hle := abs_sub_le_of_abs_le (hB p.2 hp.1.2) (hB q.2 hq.1.2)
      linarith
    have h2 : p.2 = q.2 := (intCast_eq_iff_of_abs_lt_166 hb2).mp heq.2
    exact Prod.ext h1 h2
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwXX, hwsum⟩ := hw
    rw [Finset.mem_product] at hwXX
    obtain ⟨x, hxX, hxeq⟩ := Finset.mem_image.mp hwXX.1
    obtain ⟨y, hyX, hyeq⟩ := Finset.mem_image.mp hwXX.2
    refine ⟨(x, y), ?_, Prod.ext hxeq hyeq⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hxX, hyX⟩, ?_⟩
    have hbnd : |(x + y) - (z + z)| < (m : ℤ) := by
      have hle := abs_add_sub_le_of_abs_le (hB x hxX) (hB y hyX) (hB z hz)
      linarith
    apply (intCast_eq_iff_of_abs_lt_166 hbnd).mp
    calc (((x + y : ℤ)) : ZMod m)
          = ((x : ZMod m)) + ((y : ZMod m)) := by push_cast; ring
        _ = ((z : ZMod m)) + ((z : ZMod m)) := by rw [hxeq, hyeq]; exact hwsum
        _ = (((z + z : ℤ)) : ZMod m) := by push_cast; ring

/-- `midRepSum44` of a cast image equals the integer triple count sum. -/
theorem midRepSum44_cast_image_166 {m : ℕ} [NeZero m] {X : Finset ℤ} {B : ℤ}
    (hB : ∀ x ∈ X, |x| ≤ B) (hm : 4 * B < (m : ℤ)) :
    Sub44Propagation.midRepSum44 (X.image (fun x : ℤ => (x : ZMod m)))
      = ∑ z ∈ X, (((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  have hBnn : ∀ x ∈ X, 0 ≤ B := fun x hx =>
    le_trans (abs_nonneg x) (hB x hx)
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [rep44_cast_image_166 hB hm hz]
  · intro x hx y hy hxy
    have hbnd : |x - y| < (m : ℤ) := by
      have hle := abs_sub_le_of_abs_le (hB x hx) (hB y hy)
      have hB0 := hBnn x hx
      linarith
    exact (intCast_eq_iff_of_abs_lt_166 hbnd).mp hxy

/-- Cardinal of a cast image under the `4B < m` bound. -/
theorem card_image_cast_166 {m : ℕ} {X : Finset ℤ} {B : ℤ}
    (hB : ∀ x ∈ X, |x| ≤ B) (hm : 4 * B < (m : ℤ)) :
    (X.image (fun x : ℤ => (x : ZMod m))).card = X.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  have hbnd : |x - y| < (m : ℤ) := by
    have hle := abs_sub_le_of_abs_le (hB x hx) (hB y hy)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg x) (hB x hx)
    linarith
  exact (intCast_eq_iff_of_abs_lt_166 hbnd).mp hxy

/-- `midRepSum44` of a Freiman-order-2 image equals the integer triple
count sum (via `Sub13Freiman.freimanIso_map_add_iff`). -/
theorem midRepSum44_image_freiman_166 {N : ℕ} [NeZero N] {X : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X : Set ℤ) (↑(X.image f) : Set (ZMod N)) f) :
    Sub44Propagation.midRepSum44 (X.image f)
      = ∑ z ∈ X, (((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  have hinj : Set.InjOn f (↑X : Set ℤ) :=
    Set.InjOn.mono (Set.Subset.refl _) hf.bijOn.injOn
  have hrep : ∀ z ∈ X, Sub44Propagation.rep44 (X.image f) (f z + f z)
      = ((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card := by
    intro z hz
    unfold Sub44Propagation.rep44
    symm
    apply Finset.card_bij (fun p _ => (f p.1, f p.2))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpXX, hpsum⟩ := hp
      rw [Finset.mem_product] at hpXX
      constructor
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_image.mpr ⟨p.1, hpXX.1, rfl⟩,
          Finset.mem_image.mpr ⟨p.2, hpXX.2, rfl⟩⟩
      · exact (Sub13Freiman.freimanIso_map_add_iff hf
          (Finset.mem_coe.mpr hpXX.1) (Finset.mem_coe.mpr hpXX.2)
          (Finset.mem_coe.mpr hz)).mpr hpsum
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      rw [Finset.mem_product] at hp hq
      simp only [Prod.mk.injEq] at heq
      have h1 : p.1 = q.1 := hinj (Finset.mem_coe.mpr hp.1.1)
        (Finset.mem_coe.mpr hq.1.1) heq.1
      have h2 : p.2 = q.2 := hinj (Finset.mem_coe.mpr hp.1.2)
        (Finset.mem_coe.mpr hq.1.2) heq.2
      exact Prod.ext h1 h2
    · intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwXX, hwsum⟩ := hw
      rw [Finset.mem_product] at hwXX
      obtain ⟨x, hxX, hxeq⟩ := Finset.mem_image.mp hwXX.1
      obtain ⟨y, hyX, hyeq⟩ := Finset.mem_image.mp hwXX.2
      refine ⟨(x, y), ?_, Prod.ext hxeq hyeq⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hxX, hyX⟩, ?_⟩
      exact (Sub13Freiman.freimanIso_map_add_iff hf
        (Finset.mem_coe.mpr hxX) (Finset.mem_coe.mpr hyX)
        (Finset.mem_coe.mpr hz)).mp (by rw [hxeq, hyeq]; exact hwsum)
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [hrep z hz]
  · intro x hx y hy hxy
    exact hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy

/-- **Transfer:** under `4B < p`, `midRepSum44` of the Freiman image in
`ZMod N` equals `midRepSum44` of the cast image in `ZMod p`, and the
cardinals agree. -/
theorem midRepSum44_transfer_prime_166 {N p : ℕ} [NeZero N] [NeZero p]
    {X : Finset ℤ} {B : ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X : Set ℤ) (↑(X.image f) : Set (ZMod N)) f)
    (hB : ∀ x ∈ X, |x| ≤ B) (hp : 4 * B < (p : ℤ)) :
    Sub44Propagation.midRepSum44 (X.image f)
      = Sub44Propagation.midRepSum44 (X.image (fun x : ℤ => (x : ZMod p)))
    ∧ (X.image f).card = (X.image (fun x : ℤ => (x : ZMod p))).card := by
  constructor
  · rw [midRepSum44_image_freiman_166 hf, midRepSum44_cast_image_166 hB hp]
  · rw [Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _),
      card_image_cast_166 hB hp]

/-- Prime in `(4N, 8N]` by Bertrand at `4N`. -/
theorem prime_exists_166 (N : ℕ) (hN : 0 < N) :
    ∃ p : ℕ, p.Prime ∧ 4 * N < p ∧ p ≤ 8 * N := by
  obtain ⟨p, hpprime, hp1, hp2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4 * N) (by omega)
  exact ⟨p, hpprime, hp1, by omega⟩

/-- **Deliverable (3), tuple form (`hp1_166`):** for a Sub87 tuple
`(X'', f)` in `ZMod N` (Freiman iso, bounded by `B`) and a prime
`p > 4B` receiving the cast image `T0`, the corrected-scale bound
`|X''.image f|²/(8·exp(363·kf)) ≤ midRepSum44 (X''.image f)`
follows from the prime bound `hp1_prime166` at `T0` by transfer. -/
theorem hp1_166_of_prime {N p : ℕ} [NeZero N] [Fact p.Prime] [NeZero p]
    {X'' : Finset ℤ} {B : ℤ} {f : ℤ → ZMod N} {kf : ℕ}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hB : ∀ x ∈ X'', |x| ≤ B) (hpB : 4 * B < (p : ℤ))
    (hprime166 :
      ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) ^ 2
        / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44
          (X''.image (fun x : ℤ => (x : ZMod p)))) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨hmid, hcard⟩ := midRepSum44_transfer_prime_166 hf hB hpB
  rw [hmid, hcard]
  exact hprime166

/-! ## Part 4: collision step at `log (2K) ≤ 363k + 3` -/

/-- **Generalized collision bound** (copy of in-tree
`Sub69MdblBound.collision_reserve_product_lt_gen_of_logM` with
`log C0 ≤ 363k+3`, `log B ≤ 1+363k+3`; the final estimate
`log D ≤ 1000·k^3 < k^13 ≤ log N` is unchanged since
`363k^3 + 1091k^2 + 21k ≤ 1000k^3` for `k ≥ 2`). -/
theorem collision166 {k : ℕ} {N M δ C0 B : ℝ}
    {sig : ℕ → ℝ}
    (hk : 2 ≤ k) (hNpos : 0 < N) (hM1 : 1 ≤ M)
    (hlogM : Real.log M ≤ 181 * (k : ℝ))
    (hδ : 1 / (17 * M ^ 4) ≤ δ)
    (hlogN : (k : ℝ) ^ 13 ≤ Real.log N)
    (hC0pos : 0 < C0) (hBpos : 0 < B) (hBge1 : 1 ≤ B)
    (hlogC0 : Real.log C0 ≤ 363 * (k : ℝ) + 3)
    (hlogB : Real.log B ≤ 1 + 363 * (k : ℝ) + 3)
    (hsig : ∀ r : ℕ, r < k → δ / (C0 * B ^ r) ≤ sig r) :
    (k : ℝ) ^ 2 * N ^ (k - 1) < (∏ r ∈ Finset.range k, sig r) * N ^ k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have h17M4pos : (0 : ℝ) < 17 * M ^ 4 :=
    mul_pos (by norm_num) (pow_pos hMpos 4)
  have hδpos : 0 < δ :=
    lt_of_lt_of_le (div_pos zero_lt_one h17M4pos) hδ
  set ε : ℝ := δ / (C0 * B ^ k) with hεdef
  have hεpos : 0 < ε :=
    div_pos hδpos (mul_pos hC0pos (pow_pos hBpos k))
  have hεle : ∀ r ∈ Finset.range k, ε ≤ sig r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hpowle : B ^ r ≤ B ^ k :=
      pow_le_pow_right₀ hBge1 hr.le
    have hdenpos : (0 : ℝ) < C0 * B ^ r :=
      mul_pos hC0pos (pow_pos hBpos r)
    have hdenle : C0 * B ^ r ≤ C0 * B ^ k :=
      mul_le_mul_of_nonneg_left hpowle hC0pos.le
    have hfrac : δ / (C0 * B ^ k) ≤ δ / (C0 * B ^ r) :=
      div_le_div_of_nonneg_left hδpos.le hdenpos hdenle
    exact le_trans hfrac (hsig r hr)
  have hprod : ε ^ k ≤ ∏ r ∈ Finset.range k, sig r := by
    have h := Finset.prod_le_prod₀ (s := Finset.range k) (f := fun _ => ε)
      (g := sig) (fun _ _ => hεpos.le) hεle
    simpa [Finset.prod_const, Finset.card_range] using h
  have hδinv : δ⁻¹ ≤ 17 * M ^ 4 := by
    have h := (inv_le_inv₀ hδpos (div_pos zero_lt_one h17M4pos)).mpr hδ
    simpa using h
  set D : ℝ := (k : ℝ) ^ 2 * (C0 * B ^ k * (17 * M ^ 4)) ^ k with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    positivity
  have hεinvle : ε⁻¹ ≤ C0 * B ^ k * (17 * M ^ 4) := by
    have hεinv : ε⁻¹ = (C0 * B ^ k) * δ⁻¹ := by
      rw [hεdef, inv_div]
      rw [div_eq_mul_inv]
    rw [hεinv]
    exact mul_le_mul_of_nonneg_left hδinv
      (mul_nonneg hC0pos.le (pow_nonneg hBpos.le k))
  have hquotle : (k : ℝ) ^ 2 / ε ^ k ≤ D := by
    have heq : (k : ℝ) ^ 2 / ε ^ k = (k : ℝ) ^ 2 * (ε⁻¹) ^ k := by
      rw [div_eq_mul_inv, inv_pow]
    rw [heq, hDdef]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hεpos.le) hεinvle k)
      (pow_nonneg hkpos.le 2)
  have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hkpos) (by linarith)
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1R
  have hlogM_le : Real.log M ≤ 181 * (k : ℝ) := hlogM
  have hlog17_le : Real.log 17 ≤ 16 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 by norm_num)
    linarith
  have hlog17M4_le : Real.log (17 * M ^ 4) ≤ 16 + 724 * (k : ℝ) := by
    have heq : Real.log (17 * M ^ 4) = Real.log 17 + 4 * Real.log M := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hMpos.ne'), Real.log_pow]
      norm_num
    rw [heq]
    linarith
  have hlogInner_le :
      Real.log (C0 * B ^ k * (17 * M ^ 4))
        ≤ (363 * (k : ℝ) + 3) + (k : ℝ) * (1 + 363 * (k : ℝ) + 3)
          + (16 + 724 * (k : ℝ)) := by
    have hneC0 : C0 ≠ 0 := hC0pos.ne'
    have hneBk : (B ^ k : ℝ) ≠ 0 := pow_ne_zero k hBpos.ne'
    have hne17 : (17 * M ^ 4 : ℝ) ≠ 0 := h17M4pos.ne'
    have heq : Real.log (C0 * B ^ k * (17 * M ^ 4))
        = Real.log C0 + (k : ℝ) * Real.log B
          + Real.log (17 * M ^ 4) := by
      rw [Real.log_mul (mul_ne_zero hneC0 hneBk) hne17,
        Real.log_mul hneC0 hneBk, Real.log_pow]
    rw [heq]
    have hBk_le : (k : ℝ) * Real.log B
        ≤ (k : ℝ) * (1 + 363 * (k : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hlogB hkpos.le
    linarith
  have hlogD_le : Real.log D ≤ 1000 * (k : ℝ) ^ 3 := by
    have hneK : ((k : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hkpos.ne'
    have hneInner : (C0 * B ^ k * (17 * M ^ 4) : ℝ) ≠ 0 := by
      positivity
    have heq : Real.log D
        = 2 * Real.log (k : ℝ)
          + (k : ℝ) * Real.log (C0 * B ^ k * (17 * M ^ 4)) := by
      rw [hDdef, Real.log_mul hneK (pow_ne_zero k hneInner),
        Real.log_pow (k : ℝ) 2,
        Real.log_pow (C0 * B ^ k * (17 * M ^ 4)) k]
      norm_num
    have hstep : Real.log D
        ≤ 2 * (k : ℝ)
          + (k : ℝ) * ((363 * (k : ℝ) + 3)
              + (k : ℝ) * (1 + 363 * (k : ℝ) + 3) + (16 + 724 * (k : ℝ))) := by
      rw [heq]
      have h1 : (2 : ℝ) * Real.log (k : ℝ) ≤ 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hlogk_le (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hlogInner_le hkpos.le
      linarith
    have hexp : 2 * (k : ℝ)
          + (k : ℝ) * ((363 * (k : ℝ) + 3)
              + (k : ℝ) * (1 + 363 * (k : ℝ) + 3) + (16 + 724 * (k : ℝ)))
        = 363 * (k : ℝ) ^ 3 + 1091 * (k : ℝ) ^ 2 + 21 * (k : ℝ) := by ring
    have hkk2 : 1091 * (k : ℝ) ^ 2 ≤ 546 * (k : ℝ) ^ 3 := by
      have hprod : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (546 * (k : ℝ) - 1091) :=
        mul_nonneg (pow_nonneg hkpos.le 2) (by linarith)
      have e : (k : ℝ) ^ 2 * (546 * (k : ℝ) - 1091)
          = 546 * (k : ℝ) ^ 3 - 1091 * (k : ℝ) ^ 2 := by ring
      rw [e] at hprod
      linarith
    have hkk1 : 21 * (k : ℝ) ≤ 6 * (k : ℝ) ^ 3 := by
      have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hkR 2
        norm_num at h
        exact h
      have hprod : (0 : ℝ) ≤ (k : ℝ) * (6 * (k : ℝ) ^ 2 - 21) :=
        mul_nonneg hkpos.le (by linarith)
      have e : (k : ℝ) * (6 * (k : ℝ) ^ 2 - 21)
          = 6 * (k : ℝ) ^ 3 - 21 * (k : ℝ) := by ring
      rw [e] at hprod
      linarith
    rw [hexp] at hstep
    linarith
  have hlogD_lt : Real.log D < (k : ℝ) ^ 13 := by
    have hk10 : (1024 : ℝ) ≤ (k : ℝ) ^ 10 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hkR 10
      norm_num at h
      exact h
    have hk3pos : (0 : ℝ) < (k : ℝ) ^ 3 := pow_pos hkpos 3
    have hlt : 1000 * (k : ℝ) ^ 3 < (k : ℝ) ^ 13 := by
      calc 1000 * (k : ℝ) ^ 3 < 1024 * (k : ℝ) ^ 3 :=
            mul_lt_mul_of_pos_right (by norm_num) hk3pos
        _ ≤ (k : ℝ) ^ 10 * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hk10 hk3pos.le
        _ = (k : ℝ) ^ 13 := by rw [← pow_add]
    linarith
  have hDltN : D < N := by
    calc D = Real.exp (Real.log D) := (Real.exp_log hDpos).symm
      _ < Real.exp ((k : ℝ) ^ 13) := Real.exp_lt_exp.mpr hlogD_lt
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hlogN
      _ = N := Real.exp_log hNpos
  have hkey : (k : ℝ) ^ 2 < ε ^ k * N := by
    have hquotlt : (k : ℝ) ^ 2 / ε ^ k < N := lt_of_le_of_lt hquotle hDltN
    have h := (div_lt_iff₀ (pow_pos hεpos k)).mp hquotlt
    rwa [mul_comm] at h
  have hNpow : N ^ (k - 1) * N = N ^ k := by
    rw [← pow_succ]
    congr 1
    omega
  calc (k : ℝ) ^ 2 * N ^ (k - 1)
      < (ε ^ k * N) * N ^ (k - 1) :=
        mul_lt_mul_of_pos_right hkey (pow_pos hNpos _)
    _ = ε ^ k * N ^ k := by
        rw [show (ε ^ k * N) * N ^ (k - 1) = ε ^ k * (N ^ (k - 1) * N) by ring,
          hNpow]
    _ ≤ (∏ r ∈ Finset.range k, sig r) * N ^ k :=
        mul_le_mul_of_nonneg_right hprod (pow_nonneg hNpos.le k)

/-- Generic `tau1Canon` bound at arbitrary denominator `K`
(copy of in-tree `sub81_tau1Canon_ge_card_div_of_level1` with `M^2 := K`). -/
theorem tau1Canon_ge_of_level1_166 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {K : ℝ} (hS : 0 < S.card) (hK : 0 < K)
    (hLevel1 : ((S.card : ℝ) ^ 2 / K)
      ≤ Sub44Propagation.midRepSum44 S) :
    (S.card : ℝ) / (2 * K) ≤ Sub57FinalAssembly.tau1Canon S := by
  have hcardpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hAge : (S.card : ℝ) ^ 2
      ≤ Sub44Propagation.midRepSum44 S * K :=
    (div_le_iff₀ hK).mp hLevel1
  show (S.card : ℝ) / (2 * K)
    ≤ Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ))
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hK)
    (mul_pos (by norm_num) hcardpos)]
  nlinarith [hAge]

/-- Generalized `sigma44_collision_of_logN` at base `K` with
`log (2K) ≤ 363k + 3` (copy of in-tree proof with `M^2 := K`,
`collision166` in place of the in-tree collision lemma). -/
theorem sigma44_collision166 {k Nnat : ℕ} {M K δ τ₁ : ℝ}
    (hk : 2 ≤ k) (hM1 : 1 ≤ M) (hK1 : 1 ≤ K)
    (hlogM : Real.log M ≤ 181 * (k : ℝ))
    (hδ : 1 / (17 * M ^ 4) ≤ δ)
    (hτ₁ : δ * (Nnat : ℝ) / (2 * K) ≤ τ₁)
    (hlogN : (k : ℝ) ^ 13 ≤ Real.log (Nnat : ℝ))
    (hNposR : 0 < (Nnat : ℝ))
    (hlog2K : Real.log (2 * K) ≤ 363 * (k : ℝ) + 3) :
    (k : ℝ) ^ 2 * (Nnat : ℝ) ^ (k - 1)
      < (∏ r ∈ Finset.range k, Sub44Propagation.sigma44 τ₁ K Nnat r)
        * (Nnat : ℝ) ^ k := by
  have hKpos : (0 : ℝ) < K := by linarith
  have hBpos : (0 : ℝ) < 2 * K := by linarith
  have hBge1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hlogC0 : Real.log (2 * K) ≤ 363 * (k : ℝ) + 3 := hlog2K
  have hlogB : Real.log (2 * K) ≤ 1 + 363 * (k : ℝ) + 3 := by linarith
  have hτdiv : δ / (2 * K) ≤ τ₁ / (Nnat : ℝ) := by
    rw [div_le_div_iff₀ hBpos hNposR]
    exact (div_le_iff₀ hBpos).mp hτ₁
  have hsig : ∀ r : ℕ, r < k →
      δ / ((2 * K) * (2 * K) ^ r)
        ≤ Sub44Propagation.sigma44 τ₁ K Nnat r := by
    intro r _
    have hσeq : Sub44Propagation.sigma44 τ₁ K Nnat r
        = (τ₁ / (Nnat : ℝ)) / (2 * K) ^ r := by
      unfold Sub44Propagation.sigma44 Sub44Propagation.tau44
      rw [show r + 1 - 1 = r from rfl, div_div, div_div,
        mul_comm ((2 * K) ^ r) (Nnat : ℝ)]
    rw [hσeq, ← div_div]
    exact (div_le_div_iff_of_pos_right (pow_pos hBpos r)).mpr hτdiv
  exact collision166 hk hNposR hM1 hlogM hδ hlogN hBpos hBpos hBge1
    hlogC0 hlogB hsig

/-- `log (2·(8·exp(363t))) ≤ 363t + 3`: since `log 16 = 4·log 2 ≤ 3`. -/
theorem log_two_mul_eight_exp_le {t : ℝ} :
    Real.log (2 * (8 * Real.exp (363 * t))) ≤ 363 * t + 3 := by
  have hlog16 : Real.log (16 : ℝ) ≤ 3 := by
    have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      norm_num
    rw [heq]
    linarith [Real.log_two_lt_d9]
  have heq : (2 : ℝ) * (8 * Real.exp (363 * t)) = 16 * Real.exp (363 * t) := by
    ring
  rw [heq, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  linarith

/-! ## Part 5: modified Sub87 assembly at denominator `8·exp(363k)` -/

/-- **Deliverable (4), core (`final_interval_bound166`):** exactly
Sub87's `final_interval_bound` statement and proof, with the
denominator `(Mdbl kf)^2` in `hP1` replaced by `8·exp(363·kf)` and
`hRep`'s base `1·(Mdbl kf)^2` replaced by `(8·exp(363·kf))·1^0`
(i.e. `C := 8·exp(363·kf)`, `M := 1`, `a := 0` in
`MidAvgExtRep44`).  The `τ₁` and threshold steps use
`tau1Canon_ge_of_level1_166` and `sigma44_collision166` instead of
the in-tree `Mdbl^2` versions. -/
theorem final_interval_bound166 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1exp166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, hMbound, hA1, hA2, hkbig60, hDthr, hk2,
    _htle, _htgt, _hZcard, _hZstep⟩ :=
    sub80_hhost_discharge_interval hx hx61 hc0 hc hMboundReal
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) :=
    hkbig60
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one hMdbl1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hxbig : 2 ≤ oneThirteenthScale x := hx61.2.1
  have hfloor : c * ((kf : ℝ) * (x / Real.log x)) ≤ Mr := by
    by_contra hlt
    simp only [not_le] at hlt
    obtain ⟨X, Y, d, hdata, hthrX⟩ :=
      exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled
        hApos hZpref hMbound hA1 hA2 hkbig60 hDthr hlt
    have hdata2 := hdata
    obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
      _hrawX, _hkbigX⟩ := hdata2
    obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
      hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
    have havoid : ∀ y ∈ Y0 ∩ X, y + y ∉ Y :=
      fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
    obtain ⟨N, X'', f, hNodd, _hNgt, hNle, hX''sub, hX''card, hf⟩ :=
      exists_odd_N_and_embedding hXpne
    have hNposNat : 0 < N := by
      obtain ⟨m, hm⟩ := hNodd
      omega
    haveI : NeZero N := ⟨hNposNat.ne'⟩
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
    have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
    have hNbound : (N : ℝ)
        ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
        exact_mod_cast hNle
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hplun
        (show (0 : ℝ) ≤ 8 by norm_num)
      have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
          = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
      rw [heq] at h2
      linarith
    have hP1S := hP1exp166 Xp (Sub69MdblBound.Dd kf) N X'' f hXpne hXpdouble
      hX''sub hX''card hf hNbound hNodd
    have hRepS := hRep166 Xp (Sub69MdblBound.Dd kf) N X'' f hXpne hXpdouble
      hX''sub hX''card hf hNbound hNodd
    obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
      hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
      _hAlePkg, _hAeqsumPkg⟩ :=
      Sub51EmbeddingPackage.embedding_package_of_Nle_real
        hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
        hX''sub hX''card hf
    have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
      have h1 := Sub69MdblBound.one_le_Dd hk1
      have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
      rw [heq]
      linarith
    have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ) :=
      sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
        hDdLeMdbl hdensityDd
    have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
    have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.one_le_exp (by positivity)
      linarith
    have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
          / (2 * (8 * Real.exp (363 * (kf : ℝ))))
        ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
      le_trans ((div_le_div_iff_of_pos_right
          (mul_pos (by norm_num) hKpos166)).mpr hdensity)
        (tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
    have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
      sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
        hX''card hf hthrXp
    have hthresh_raw := sigma44_collision166 (k := kf) (Nnat := N)
      (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
      (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
      (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
      hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
      (log_two_mul_eight_exp_le (t := (kf : ℝ)))
    have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
        < (∏ r ∈ Finset.range kf,
            Sub44Propagation.sigma44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) N r)
          * (N : ℝ) ^ kf := by
      simpa [pow_two] using hthresh_raw
    have hKpos : (0 : ℝ) < (8 * Real.exp (363 * (kf : ℝ))) * 1 ^ 0 := by
      simp only [pow_zero, mul_one]
      positivity
    obtain ⟨τ, σ, _hτeq, _hσeq, hσnn, hpos, htauavg, hsigmaavg, hthresh2,
      _hτ1, _hclosed⟩ :=
      Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44
        (S := X''.image f) (k := kf)
        hNodd hSpos hKpos (Sub57FinalAssembly.tau1Canon_pos hSpos)
        (Sub57FinalAssembly.midRepSum44_eq_sum_midpointExt1 hNodd _).le
        rfl hRepS (by simpa only [pow_zero, mul_one] using hthresh)
    classical
    have hStep : ∀ r, r < kf → ∀ y ∈ goodPrefixes (X''.image f) τ r,
        σ r * (N : ℝ) ≤
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f) τ (r + 1))).card
            : ℝ)) :=
      fun r hr y hy =>
        Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
          (fun y' hy' => hpos r hr y' hy')
          (fun y' hy' => htauavg r hr y' hy')
          (fun y' hy' => hsigmaavg r hr y' hy') y hy
    obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
      exists_injective_midpoint_config_of_good_prefixes
        (S := X''.image f) (τ := τ) (σ := σ) (k := kf)
        hσnn hStep hthresh2
    refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
      ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
      (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
    obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
    exact ⟨c0, hc0mem, hcEq⟩
  exact sub3_scaled_lower_bound_of_at_floor (c := c) (x := x) (M := Mr)
    (C := 1 / 1024) hc0 hxpos hy hxbig (by norm_num) le_rfl hfloor

/-- **Deliverable (4) (`final_conditional166`):** Sub152's
`final_conditional152` with `hK0152` and `hFirstOrSmall149` removed.
Conclusion is exactly Sub87's
`(c/4)·x^(14/13)·(log x)^(−(22/13)) ≤ Mr`.
The per-tuple `hP1` input is now `hP1exp166` at denominator
`8·exp(363·kf)` (to be supplied by `hp1_166_of_prime` +
`hp1_prime166_of_budget` + transfer at each tuple), and `hRep` is
`hRep166` with `C := 8·exp(363·kf)`, `M := 1`, `a := 0`, so the base
`C·M^a` equals `8·exp(363·kf)`, matching `hP1exp166`.
No `hK0152`-type hypothesis (which is false, see
`not_hK0152_two_pow88_166`) and no `hFirstOrSmall149` appear. -/
theorem final_conditional166 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1exp166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
  final_interval_bound166 hx hx61 hc0 hc800 hMboundReal hP1exp166 hRep166

end Sub166AssemblyScale

end Erdos787Analytic
