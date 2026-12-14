import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub405Local403
import Erdos787Analytic.Sub404Adjusted403
import Erdos787Analytic.Sub399Capstone13
import Erdos787Analytic.Sub331Prop810V3
import Erdos787Analytic.Sub343D12Uncond
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub348Red273
import Erdos787Analytic.Sub324PrimeSmall

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub343D12Uncond
open Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub348Red273
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403

namespace Erdos787Analytic.Sub411ArbitraryBox

/-- Uniform coefficient.  With `a = Acoef272 K63_278`,
`b = Lb272 K63_278`, `Lc = localCoeff = 5b+324`, `K = K63_278`:
`B407 = 2a(50+41b) + a(38+2b)b + Lc(K+a+1) + 140`. -/
noncomputable def B407 : ℝ :=
  2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
    + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
    + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140

theorem coeff_sq_le407 {P E L H : ℝ} (hP : 0 < P) (hlog : Real.logb 2 P ≤ L)
    (hEL : E + 2 * L ≤ H) :
    (2 : ℝ) ^ (-H) * P ^ 2 ≤ (2 : ℝ) ^ (-E) := by
  have hP2 : P ^ (2 : ℕ) = (2 : ℝ) ^ (2 * Real.logb 2 P) := by
    rw [show (2 : ℝ) * Real.logb 2 P = Real.logb 2 P * ((2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hP,
      Real.rpow_natCast]
  rw [hP2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith [hlog, hEL]

theorem coeff_one_le407 {P E L H : ℝ} (hP : 0 < P) (hlog : Real.logb 2 P ≤ L)
    (hEL : E + L ≤ H) :
    (2 : ℝ) ^ (-H) * P ≤ (2 : ℝ) ^ (-E) := by
  have hPeq : P = (2 : ℝ) ^ (Real.logb 2 P) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hP).symm
  rw [hPeq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith [hlog, hEL]

theorem terminal_transfer407 {X Y P μ μr n nr mr m : ℝ}
    (hX0 : 0 ≤ X) (hcoeff : X * P ^ 2 ≤ Y) (hμr0 : 0 ≤ μr) (hμ : μ ≤ μr)
    (hn0 : 0 ≤ n) (hnr0 : 0 ≤ nr) (hn : n ≤ P * nr)
    (hred : Y * μr * nr ^ 2 ≤ mr) (hmid : mr ≤ m) :
    X * μ * n ^ 2 ≤ m := by
  have hsq : n ^ 2 ≤ (P * nr) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have hprod : μ * n ^ 2 ≤ μr * (P * nr) ^ 2 :=
    mul_le_mul hμ hsq (pow_nonneg hn0 2) hμr0
  calc X * μ * n ^ 2 = X * (μ * n ^ 2) := by ring
    _ ≤ X * (μr * (P * nr) ^ 2) := mul_le_mul_of_nonneg_left hprod hX0
    _ = (X * P ^ 2) * (μr * nr ^ 2) := by ring
    _ ≤ Y * (μr * nr ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hμr0 (pow_nonneg hnr0 2))
    _ = Y * μr * nr ^ 2 := by ring
    _ ≤ mr := hred
    _ ≤ m := hmid

theorem successor_transfer407 {X Y P n nr t : ℝ}
    (hX0 : 0 ≤ X) (hcoeff : X * P ≤ Y) (hnr0 : 0 ≤ nr) (hn : n ≤ P * nr)
    (hsize : Y * nr ≤ t) :
    X * n ≤ t := by
  calc X * n ≤ X * (P * nr) := mul_le_mul_of_nonneg_left hn hX0
    _ = (X * P) * nr := by ring
    _ ≤ Y * nr := mul_le_mul_of_nonneg_right hcoeff hnr0
    _ ≤ t := hsize

theorem diag_le407 {X μ n m P : ℝ}
    (hX0 : 0 ≤ X) (_hμ0 : 0 ≤ μ) (hXP : X * P ≤ 1) (hμ1 : μ ≤ 1)
    (hn0 : 0 ≤ n) (hnP : n ≤ P) (hdiag : n ≤ m) :
    X * μ * n ^ 2 ≤ m := by
  have hμn : μ * n ≤ P := by
    calc μ * n ≤ 1 * P := mul_le_mul hμ1 hnP hn0 (by norm_num)
      _ = P := one_mul P
  calc X * μ * n ^ 2 = (X * (μ * n)) * n := by ring
    _ ≤ (X * P) * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμn hX0) hn0
    _ ≤ 1 * n := mul_le_mul_of_nonneg_right hXP hn0
    _ = n := one_mul n
    _ ≤ m := hdiag

theorem loss_le407 {d0 : ℝ} (hd0 : 0 ≤ d0) {q : ℕ}
    (hqle : (q : ℝ) ≤ Acoef272 K63_278 * (d0 + 2) ^ 9) :
    loss d0 q
      ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * (d0 + 2) ^ 11 := by
  have ha1 : (1 : ℝ) ≤ Acoef272 K63_278 := Acoef272_ge_one _
  have hb0 : (0 : ℝ) ≤ Lb272 K63_278 := Lb272_nonneg _
  have hLc0 : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]; linarith [hb0]
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hD0 : (0 : ℝ) ≤ d0 + 2 := by linarith
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hterm1 :
      localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 10
        ≤ localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 11 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num : 10 ≤ 11))
      (mul_nonneg hLc0 hKnn)
  have hq1le : (q : ℝ) + 1 ≤ (Acoef272 K63_278 + 1) * (d0 + 2) ^ 9 := by
    have h1le9 : (1 : ℝ) ≤ (d0 + 2) ^ 9 := one_le_pow₀ hD1
    calc (q : ℝ) + 1 ≤ Acoef272 K63_278 * (d0 + 2) ^ 9 + 1 := by linarith [hqle]
      _ ≤ Acoef272 K63_278 * (d0 + 2) ^ 9 + (d0 + 2) ^ 9 := by linarith [h1le9]
      _ = (Acoef272 K63_278 + 1) * (d0 + 2) ^ 9 := by ring
  have hterm2 :
      localCoeff * (d0 + 2) ^ 2 * ((q : ℝ) + 1)
        ≤ localCoeff * (Acoef272 K63_278 + 1) * (d0 + 2) ^ 11 := by
    calc localCoeff * (d0 + 2) ^ 2 * ((q : ℝ) + 1)
        = (localCoeff * (d0 + 2) ^ 2) * ((q : ℝ) + 1) := by ring
      _ ≤ (localCoeff * (d0 + 2) ^ 2)
            * ((Acoef272 K63_278 + 1) * (d0 + 2) ^ 9) :=
          mul_le_mul_of_nonneg_left hq1le (mul_nonneg hLc0 (pow_nonneg hD0 2))
      _ = localCoeff * (Acoef272 K63_278 + 1) * (d0 + 2) ^ 11 := by ring
  unfold loss
  calc localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 10
        + localCoeff * (d0 + 2) ^ 2 * ((q : ℝ) + 1)
      ≤ localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 11
        + localCoeff * (Acoef272 K63_278 + 1) * (d0 + 2) ^ 11 :=
        add_le_add hterm1 hterm2
    _ = localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1)
        * (d0 + 2) ^ 11 := by ring

set_option maxHeartbeats 600000 in
theorem CpCs_le407 {R q : ℕ} {bD : ℝ} (hq1 : 1 ≤ q) (hqR : q ≤ R)
    (hlogR : Real.logb 2 (R : ℝ) ≤ bD) :
    Cp272_512 R q ≤ 38 + 2 * bD ∧ Cs272_512 R q ≤ 38 + 2 * bD := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hdiv_le : (R : ℝ) / (q : ℝ) ≤ (R : ℝ) := by
    rw [div_le_iff₀ hqpos]
    calc (R : ℝ) = (R : ℝ) * 1 := by ring
      _ ≤ (R : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hq1) hRpos.le
  have hlogdiv : Real.logb 2 ((R : ℝ) / (q : ℝ)) ≤ bD :=
    (Real.logb_le_logb_of_le (by norm_num) (div_pos hRpos hqpos) hdiv_le).trans hlogR
  constructor
  · rw [Cp272_512_eq]; linarith [hlogdiv]
  · rw [Cs272_512_eq]
    have h24 := logb2_24_le5
    linarith [hlogdiv, h24]

set_option maxHeartbeats 800000 in
theorem exp_le407 {C a b D : ℝ} {q : ℕ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hD1 : 1 ≤ D) (hD0 : 0 ≤ D) (hq2 : 2 ≤ q)
    (hqle : (q : ℝ) ≤ a * D ^ 9) (hlogq : Real.logb 2 (q : ℝ) ≤ b * D)
    (hC : C ≤ 38 + 2 * b * D) :
    C * (q : ℝ) * Real.logb 2 (q : ℝ) ≤ a * (38 + 2 * b) * b * D ^ 11 := by
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hlognn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) hq1R
  have hCnn : (0 : ℝ) ≤ 38 + 2 * b * D := by
    have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb0) hD0
    linarith [h]
  have hprod1 : (q : ℝ) * Real.logb 2 (q : ℝ) ≤ (a * D ^ 9) * (b * D) :=
    mul_le_mul hqle hlogq hlognn (mul_nonneg ha0 (pow_nonneg hD0 9))
  have hprod2 : C * ((q : ℝ) * Real.logb 2 (q : ℝ))
      ≤ (38 + 2 * b * D) * ((a * D ^ 9) * (b * D)) :=
    mul_le_mul hC hprod1 (mul_nonneg (Nat.cast_nonneg q) hlognn) hCnn
  have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
  have h38nn : (0 : ℝ) ≤ a * b * 38 := by positivity
  calc C * (q : ℝ) * Real.logb 2 (q : ℝ) = C * ((q : ℝ) * Real.logb 2 (q : ℝ)) := by ring
    _ ≤ (38 + 2 * b * D) * ((a * D ^ 9) * (b * D)) := hprod2
    _ = (a * b * 38) * D ^ 10 + (a * (2 * b) * b) * D ^ 11 := by ring
    _ ≤ (a * b * 38) * D ^ 11 + (a * (2 * b) * b) * D ^ 11 := by
        have h := mul_le_mul_of_nonneg_left hD10le11 h38nn
        linarith [h]
    _ = a * (38 + 2 * b) * b * D ^ 11 := by ring

theorem log1024_le407 {R : ℕ} {b D : ℝ} (hR : 0 < R) (hR2 : 2 ≤ R)
    (hlogR : Real.logb 2 (R : ℝ) ≤ b * D) :
    Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) ≤ 50 + 41 * (b * D) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsplit := logb2_1024_mul_T271Strong273 (R := R) hR
  have hlogTnat := log_T271Strong273_le273 R
  have hlogT : Real.logb 2 (T271Strong273 R)
      ≤ 40 * Real.logb 2 ((R : ℝ) + 2) := by
    unfold Real.logb
    calc Real.log (T271Strong273 R) / Real.log 2
        ≤ (40 * Real.log ((R : ℝ) + 2)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogTnat
            (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
      _ = 40 * (Real.log ((R : ℝ) + 2) / Real.log 2) := by ring
  have hlogR2 : Real.logb 2 ((R : ℝ) + 2) ≤ 1 + Real.logb 2 (R : ℝ) := by
    have hle2R : (R : ℝ) + 2 ≤ 2 * (R : ℝ) := by
      have h2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      linarith
    calc Real.logb 2 ((R : ℝ) + 2) ≤ Real.logb 2 (2 * (R : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith [hRpos]) hle2R
      _ = 1 + Real.logb 2 (R : ℝ) := by
          rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hRpos.ne',
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rw [hsplit]
  linarith [hlogR, hlogT, hlogR2]

theorem rank_one_step_of_eq_one407 {q : ℕ} (hq : q = 1)
    {Ns : Fin q → ℕ} {A : Finset (Fin q → ℤ)} {d0 : ℝ}
    (hsub : A ⊆ box261 Ns) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    (2 : ℝ) ^ (-(62 : ℝ)) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
      T ⊆ box261 M ∧ (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ density261 T (box261 M) ∧
      (s : ℝ) ≤ 2 + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-(loss d0 2 + 78)) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      midCount261 T ≤ midCount261 A := by
  subst hq
  exact rank_one_step hsub hd0 hdens

theorem box_card_eq_one_of_rank_zero407 {n : ℕ} (hn : n = 0) (M : Fin n → ℕ) :
    (box261 M).card = 1 := by
  subst hn
  simp [card_box261]

set_option maxHeartbeats 1600000 in
theorem arbitrary_box_step407 {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hRmax : ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2)) :
    (2 : ℝ) ^ (-(B407 * (d0 + 2) ^ 11)) * density261 A (box261 Ns)
        * (A.card : ℝ) ^ 2 ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
      T ⊆ box261 M ∧ (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ density261 T (box261 M) ∧
      ((max 2 s : ℕ) : ℝ)
        ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-(B407 * (d0 + 2) ^ 11)) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      midCount261 T ≤ midCount261 A := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith [hd0]
  have hD1 : (1 : ℝ) ≤ D := by linarith [hD2]
  have hD0 : (0 : ℝ) ≤ D := by linarith [hD2]
  have ha1 : (1 : ℝ) ≤ Acoef272 K63_278 := Acoef272_ge_one _
  have ha0 : (0 : ℝ) ≤ Acoef272 K63_278 := le_trans (by norm_num) ha1
  have hb0 : (0 : ℝ) ≤ Lb272 K63_278 := Lb272_nonneg _
  have hLc0 : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]; linarith [hb0]
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hD11ge1 : (1 : ℝ) ≤ D ^ 11 := one_le_pow₀ hD1
  have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD9le10 : D ^ 9 ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
  have h2le_aD9 : (2 : ℝ) ≤ Acoef272 K63_278 * D ^ 9 := by
    calc (2 : ℝ) ≤ D ^ 9 := by
          calc (2 : ℝ) ≤ (512 : ℝ) := by norm_num
            _ = (2 : ℝ) ^ 9 := by norm_num
            _ ≤ D ^ 9 := pow_le_pow_left₀ (by norm_num) hD2 9
      _ ≤ Acoef272 K63_278 * D ^ 9 :=
          le_mul_of_one_le_left (pow_nonneg hD0 9) ha1
  have ht1nn : (0 : ℝ)
      ≤ 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) :=
    mul_nonneg (mul_nonneg (by norm_num) ha0)
      (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 41) hb0; linarith [h])
  have ht2nn : (0 : ℝ)
      ≤ Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg ha0
      (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb0; linarith [h])) hb0
  have ht3nn : (0 : ℝ)
      ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) :=
    mul_nonneg hLc0 (by linarith [hKnn, ha0])
  have hBdef : B407
      = 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
        + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
        + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140 := rfl
  have hB1 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB2 : Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB3 : localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB140le : (140 : ℝ) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB12 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB123 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB1_140 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB3_140 : localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB13_140 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hBnn : (0 : ℝ) ≤ B407 := le_trans (by norm_num) hB140le
  have hHnn : (0 : ℝ) ≤ B407 * D ^ 11 := mul_nonneg hBnn (pow_nonneg hD0 11)
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B407 * D ^ 11)) :=
    Real.rpow_nonneg (by norm_num) _
  have hXle1 : (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hHnn)
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg _ _
  have hμ1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
  have hcoeff_mono : ∀ {E : ℝ}, E ≤ B407 * D ^ 11
      → (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ (2 : ℝ) ^ (-E) :=
    fun hE => Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hE)
  have hmaxcast : ∀ n : ℕ, ((max 2 n : ℕ) : ℝ) = max (2 : ℝ) (n : ℝ) := by
    intro n; simp [Nat.cast_max]
  have h62le140 : (62 : ℝ) ≤ 140 * D ^ 11 := by
    calc (62 : ℝ) ≤ 140 * 1 := by norm_num
      _ ≤ 140 * D ^ 11 := mul_le_mul_of_nonneg_left hD11ge1 (by norm_num)
  have h78le140 : (78 : ℝ) ≤ 140 * D ^ 11 := by
    calc (78 : ℝ) ≤ 140 * 1 := by norm_num
      _ ≤ 140 * D ^ 11 := mul_le_mul_of_nonneg_left hD11ge1 (by norm_num)
  have h62_le_H : (62 : ℝ) ≤ B407 * D ^ 11 :=
    le_trans h62le140 (mul_le_mul_of_nonneg_right hB140le (pow_nonneg hD0 11))
  have hloss2 : loss d0 2
      ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11 :=
    loss_le407 hd0 (q := 2) (by
      have h := h2le_aD9
      rw [hDdef] at h
      exact_mod_cast h)
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with hr0 | hr1 | hr2
  · -- r = 0: diagonal, |A| ≤ 1.
    subst hr0
    left
    have hcard1 : A.card ≤ 1 := by
      have h := Finset.card_le_card hsub
      rw [card_box261] at h
      simpa using h
    exact diag_le407 (P := (1 : ℝ)) hX0 hμnn (by simpa using hXle1) hμ1
      (Nat.cast_nonneg _) (by exact_mod_cast hcard1)
      (by exact_mod_cast card_le_midCount271 A)
  · -- r = 1: rank_one_step directly.
    subst hr1
    rcases rank_one_step hsub hd0 hdens with hterm
      | ⟨s, M, T, hT, hgain, hrank, hsize, hmid⟩
    · left
      have hcoeff62 : (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ (2 : ℝ) ^ (-(62 : ℝ)) :=
        hcoeff_mono h62_le_H
      calc (2 : ℝ) ^ (-(B407 * D ^ 11)) * density261 A (box261 Ns)
            * (A.card : ℝ) ^ 2
          = (2 : ℝ) ^ (-(B407 * D ^ 11))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (-(62 : ℝ))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff62
              (mul_nonneg hμnn (pow_nonneg (Nat.cast_nonneg _) 2))
        _ = (2 : ℝ) ^ (-(62 : ℝ)) * density261 A (box261 Ns)
            * (A.card : ℝ) ^ 2 := by ring
        _ ≤ (midCount261 A : ℝ) := hterm
    · right
      refine ⟨s, M, T, hT, hgain, ?_, ?_, hmid⟩
      · rw [hmaxcast s, show ((max 2 1 : ℕ) : ℝ) = (2 : ℝ) from by norm_num]
        apply max_le
        · have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          linarith [hKD8]
        · exact hrank
      · have hEle : loss d0 2 + 78 ≤ B407 * D ^ 11 := by
          calc loss d0 2 + 78
              ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                + 140 * D ^ 11 := add_le_add hloss2 h78le140
            _ = (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB3_140 (pow_nonneg hD0 11)
        calc (2 : ℝ) ^ (-(B407 * D ^ 11)) * (A.card : ℝ)
            ≤ (2 : ℝ) ^ (-(loss d0 2 + 78)) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right (hcoeff_mono hEle) (Nat.cast_nonneg _)
          _ ≤ (T.card : ℝ) := hsize
  · -- r ≥ 2: slicing at the original rank r (= max 2 r).
    have hmaxr : max 2 r = r := max_eq_right hr2
    have hRmax_r : (r : ℝ) ≤ Rmax272 K63_278 D := by
      have h := hRmax
      rw [hmaxr] at h
      exact h
    have hRle_a : (r : ℝ) ≤ Acoef272 K63_278 * D ^ 9 := by
      have h := hRmax_r
      unfold Rmax272 at h
      exact h
    have hrpos : 0 < r := by omega
    have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hAne : A.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [density261, hne] at hdens
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
        Real.rpow_pos_of_pos (by norm_num) _
      linarith [hdens, hpos]
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hsub
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hsub hNpos
        (smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    set q : ℕ := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} with hqdef
    set Ared : Finset (Fin q → ℤ) :=
      slice.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) with hAreddef
    set P : ℝ := ∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      then (Ns i : ℝ) else 1 with hPdef
    have hfreeDrop : Freiman2Hom261 slice
        (dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn
        (dropCoord271 (delta269 r) (T271Strong273 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    have hcardAredR : (Ared.card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared
        ⊆ box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hsub (hslice_sub ha)
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
          then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < P := Finset.prod_pos (fun i _ => hfacpos i)
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r :=
      one_le_1024_mul_T271Strong274 hrpos
    have ha0log : (0 : ℝ)
        ≤ Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP_raw : Real.logb 2 P
        ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
      rw [hPdef, logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2
              (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0log
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlargepos : (0 : ℝ)
        < ∏ j, ((Nsred271 (delta269 r) (T271Strong273 r) Ns) j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns)
        ≤ density261 Ared
          (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns,
        box_card_cast271 (Nsred271 (delta269 r) (T271Strong273 r) Ns),
        prod_split271 (delta269 r) (T271Strong273 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤ P * (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
      exact_mod_cast midCount_image_eq271 hfreeDrop
        (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
    have hmidRedLeReal : (midCount261 Ared : ℝ) ≤ (midCount261 A : ℝ) := by
      rw [hmidEq]
      exact_mod_cast midCount261_mono hslice_sub
    have hmidRedLeNat : midCount261 Ared ≤ midCount261 A := by
      exact_mod_cast hmidRedLeReal
    have hdensRed : (2 : ℝ) ^ (-d0)
        ≤ density261 Ared
          (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
      hdens.trans hμred
    have hq_le_r : q ≤ r := by
      rw [hqdef]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le
          (fun i => i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    have hlogR_le : Real.logb 2 (r : ℝ) ≤ Lb272 K63_278 * D := by
      calc Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Rmax272 K63_278 D) :=
            Real.logb_le_logb_of_le (by norm_num) hrposR hRmax_r
        _ ≤ Lb272 K63_278 * D := logb2_Rmax272_le K63_278 hD1
    have hlog1024_le : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)
        ≤ 50 + 41 * (Lb272 K63_278 * D) :=
      log1024_le407 hrpos hr2 hlogR_le
    have hlogP_le_L : Real.logb 2 P
        ≤ Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 := by
      have hfactor_nn : (0 : ℝ) ≤ 50 + 41 * (Lb272 K63_278 * D) := by
        have h := mul_nonneg hb0 hD0
        linarith [h]
      calc Real.logb 2 P
          ≤ (r : ℝ) * (50 + 41 * (Lb272 K63_278 * D)) :=
            hlogP_raw.trans (mul_le_mul_of_nonneg_left hlog1024_le hrposR.le)
        _ ≤ (Acoef272 K63_278 * D ^ 9) * (50 + 41 * (Lb272 K63_278 * D)) :=
            mul_le_mul hRle_a (le_refl _) hfactor_nn
              (mul_nonneg ha0 (pow_nonneg hD0 9))
        _ = 50 * Acoef272 K63_278 * D ^ 9
            + 41 * Acoef272 K63_278 * Lb272 K63_278 * D ^ 10 := by ring
        _ ≤ 50 * Acoef272 K63_278 * D ^ 10
            + 41 * Acoef272 K63_278 * Lb272 K63_278 * D ^ 10 := by
            have h := mul_le_mul_of_nonneg_left hD9le10
              (show (0 : ℝ) ≤ 50 * Acoef272 K63_278 from
                mul_nonneg (by norm_num) ha0)
            linarith [h]
        _ = Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 := by ring
    have hLnn : (0 : ℝ)
        ≤ Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 :=
      mul_nonneg (mul_nonneg ha0
        (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 41) hb0; linarith [h]))
        (pow_nonneg hD0 10)
    have h2L_le_term1D : 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
        ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 := by
      calc 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
          = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 10 := by ring
        _ ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
            mul_le_mul_of_nonneg_left hD10le11 ht1nn
    have hL_le_term1D : Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
        ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 := by
      linarith [h2L_le_term1D, hLnn]
    have hL_le_H : Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
        ≤ B407 * D ^ 11 :=
      le_trans hL_le_term1D (mul_le_mul_of_nonneg_right hB1 (pow_nonneg hD0 11))
    have hμrednn : (0 : ℝ) ≤ density261 Ared
        (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
      density261_nonneg _ _
    rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq0 | hq1 | hq2
    · -- q = 0: |Ared| ≤ 1, |A| ≤ P, diagonal.
      left
      have hAredcard1 : Ared.card ≤ 1 := by
        have h := Finset.card_le_card hAredsub
        rw [box_card_eq_one_of_rank_zero407 hq0
          (Nsred271 (delta269 r) (T271Strong273 r) Ns)] at h
        exact h
      have hnP : (A.card : ℝ) ≤ P := by
        calc (A.card : ℝ) ≤ P * (Ared.card : ℝ) := hAleP
          _ ≤ P * 1 :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hAredcard1) hPpos.le
          _ = P := mul_one P
      have hXP : (2 : ℝ) ^ (-(B407 * D ^ 11)) * P ≤ 1 := by
        have h := coeff_one_le407 (P := P) (E := (0 : ℝ))
          (L := Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
          (H := B407 * D ^ 11) hPpos hlogP_le_L (by linarith [hL_le_H, hLnn])
        simpa using h
      exact diag_le407 (P := P) hX0 hμnn hXP hμ1 (Nat.cast_nonneg _) hnP
        (by exact_mod_cast card_le_midCount271 A)
    · -- q = 1: rank_one_step on Ared.
      rcases rank_one_step_of_eq_one407 hq1 hAredsub hd0 hdensRed with hterm
        | ⟨s, M, T, hT, hgainr, hrankr, hsize, hmidr⟩
      · left
        have hE62 : (62 : ℝ)
            + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
            ≤ B407 * D ^ 11 := by
          calc (62 : ℝ)
                + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
              ≤ 140 * D ^ 11
                + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
              add_le_add h62le140 h2L_le_term1D
            _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) + 140)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB1_140 (pow_nonneg hD0 11)
        have hcoeff := coeff_sq_le407 hPpos hlogP_le_L hE62
        exact terminal_transfer407 hX0 hcoeff hμrednn hμred
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAleP hterm hmidRedLeReal
      · right
        refine ⟨s, M, T, hT,
          (mul_le_mul_of_nonneg_left hμred (by norm_num)).trans hgainr, ?_, ?_,
          hmidr.trans hmidRedLeNat⟩
        · rw [hmaxcast s, hmaxcast r]
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          apply max_le
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            linarith [hmax2r, hKD8]
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            have hsr : (s : ℝ) ≤ 2 + (K63_278 : ℝ) * D ^ 8 := hrankr
            linarith [hsr, hmax2r, hKD8]
        · have hE : (loss d0 2 + 78)
              + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
              ≤ B407 * D ^ 11 := by
            calc (loss d0 2 + 78)
                  + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
                ≤ (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                  + 140 * D ^ 11)
                  + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
                add_le_add (add_le_add hloss2 h78le140) hL_le_term1D
              _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                  + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140)
                  * D ^ 11 := by ring
              _ ≤ B407 * D ^ 11 :=
                  mul_le_mul_of_nonneg_right hB13_140 (pow_nonneg hD0 11)
          have hcoeff := coeff_one_le407 hPpos hlogP_le_L hE
          exact successor_transfer407 hX0 hcoeff (Nat.cast_nonneg _) hAleP hsize
    · -- q ≥ 2: reduced_step on Ared with the original R = r.
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hq_le_a : (q : ℝ) ≤ Acoef272 K63_278 * D ^ 9 :=
        le_trans (by exact_mod_cast hq_le_r) hRle_a
      have hlogq_le : Real.logb 2 (q : ℝ) ≤ Lb272 K63_278 * D :=
        (Real.logb_le_logb_of_le (by norm_num) hqposR
          (by exact_mod_cast hq_le_r)).trans hlogR_le
      have hCpCs := CpCs_le407 (show 1 ≤ q by omega) hq_le_r hlogR_le
      have hlarge_red : ∀ j, T271Strong273 r
          ≤ delta269 r
            * ((Nsred271 (delta269 r) (T271Strong273 r) Ns) j : ℝ) := by
        intro j
        have hiS := (largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact hTle
      have hlossq : loss d0 q
          ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11 :=
        loss_le407 hd0 hq_le_a
      rcases reduced_step (R := r) hq2 hq_le_r hAredsub hd0 hRmax_r hdensRed
        hlarge_red with hterm
        | ⟨s, M, T, hT, hgainr, hrankr, hsize, hmidr⟩
      · left
        have hcoeff_eq : (q : ℝ) ^ (-(Cp272_512 r q * (q : ℝ)))
            = (2 : ℝ) ^ (-(Cp272_512 r q * (q : ℝ)
              * Real.logb 2 (q : ℝ))) := by
          rw [rpow_eq265 hqposR]
        have hexpCp : Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
            ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
              * D ^ 11 :=
          exp_le407 ha0 hb0 hD1 hD0 hq2 hq_le_a hlogq_le (by linarith [hCpCs.1])
        have hE : Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
            + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
            ≤ B407 * D ^ 11 := by
          calc Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
                + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
              ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                  * D ^ 11
                + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
              add_le_add hexpCp h2L_le_term1D
            _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB12 (pow_nonneg hD0 11)
        have hcoeff : (2 : ℝ) ^ (-(B407 * D ^ 11)) * P ^ 2
            ≤ (q : ℝ) ^ (-(Cp272_512 r q * (q : ℝ))) := by
          rw [hcoeff_eq]
          exact coeff_sq_le407 hPpos hlogP_le_L hE
        exact terminal_transfer407 hX0 hcoeff hμrednn hμred
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAleP hterm hmidRedLeReal
      · right
        refine ⟨s, M, T, hT,
          (mul_le_mul_of_nonneg_left hμred (by norm_num)).trans hgainr, ?_, ?_,
          hmidr.trans hmidRedLeNat⟩
        · rw [hmaxcast s, hmaxcast r]
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq_le_r
          have hsqr : (s : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * D ^ 8 := by
            have hs1 : (s : ℝ) ≤ (q : ℝ) + (K63_278 : ℝ) * D ^ 8 := hrankr
            linarith [hs1, hqrR]
          apply max_le
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            linarith [hmax2r, hKD8]
          · have hmaxrR : (r : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_right _ _
            linarith [hsqr, hmaxrR]
        · have hexpCs : Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
              ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                * D ^ 11 :=
            exp_le407 ha0 hb0 hD1 hD0 hq2 hq_le_a hlogq_le (by linarith [hCpCs.2])
          have hYeq : (2 : ℝ) ^ (-loss d0 q)
                * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ))))
              = (2 : ℝ) ^ (-(loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))) := by
            have hqeq : (q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))
                = (2 : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)
                  * Real.logb 2 (q : ℝ))) := by
              rw [rpow_eq265 hqposR]
            rw [hqeq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (-loss d0 q)
                  + (-(Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
                = -(loss d0 q
                  + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)) by ring]
          have hsizeY : (2 : ℝ) ^ (-(loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
              * (Ared.card : ℝ) ≤ (T.card : ℝ) := by
            calc (2 : ℝ) ^ (-(loss d0 q
                    + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
                  * (Ared.card : ℝ)
                = ((2 : ℝ) ^ (-loss d0 q)
                  * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))))
                  * (Ared.card : ℝ) := by rw [← hYeq]
              _ = (2 : ℝ) ^ (-loss d0 q)
                  * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))
                    * (Ared.card : ℝ)) := by ring
              _ ≤ (T.card : ℝ) := hsize
          have hEtotal : (loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))
              + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
              ≤ B407 * D ^ 11 := by
            calc (loss d0 q
                    + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))
                  + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
                ≤ (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                  + (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278)
                    * Lb272 K63_278) * D ^ 11)
                  + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
                add_le_add (add_le_add hlossq hexpCs) hL_le_term1D
              _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                  + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
                  + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1))
                  * D ^ 11 := by ring
              _ ≤ B407 * D ^ 11 :=
                  mul_le_mul_of_nonneg_right hB123 (pow_nonneg hD0 11)
          have hcoeff := coeff_one_le407 hPpos hlogP_le_L hEtotal
          exact successor_transfer407 hX0 hcoeff (Nat.cast_nonneg _) hAleP hsizeY

#print axioms arbitrary_box_step407

end Erdos787Analytic.Sub411ArbitraryBox
