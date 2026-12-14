import Erdos787Analytic.Sub414WeightedRge2
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub418TripleTau
import Erdos787Analytic.Sub366Bridge

/- A spectral-free KM test for WeightedAt. The prefix population in the
   mean hypothesis is all pairwise-good tuples, NOT just the filtered ones. -/
open Erdos787Analytic
open Erdos787Analytic.Sub31ZModConfig Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation Erdos787Analytic.Sub57FinalAssembly
open Erdos787Analytic.Sub233Assembly Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub418TripleTau
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub426Window425
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {r : ℕ} {C h F : ℝ}

def q (S : Finset (ZMod N)) (r : ℕ) : ℝ :=
  (goodTuples (midpointGoodPred S) r).card

def e (S : Finset (ZMod N)) {r : ℕ} (y : Fin r → ZMod N) : ℝ :=
  (extSet38 S r y).card

def p (S : Finset (ZMod N)) {r : ℕ} (y : Fin r → ZMod N) : ℝ :=
  pairEnergy38 S r y

def Level (S : Finset (ZMod N)) (F : ℝ) (r : ℕ) : Prop :=
  (2 * tau44 (tau1Canon S) F (r+1)) *
      ((goodPrefixes S (tau44 (tau1Canon S) F) r).card : ℝ) ≤
    ∑ y ∈ goodPrefixes S (tau44 (tau1Canon S) F) r, p S y / e S y

def b (N : ℕ) (h : ℝ) := 2 * (N:ℝ) * Real.exp (-h)
def L (C h : ℝ) := Real.exp (-(C * h^12))
def step (C h : ℝ) := h + C * h^12 + 2
def Mean (S : Finset (ZMod N)) (r : ℕ) (h : ℝ) : Prop :=
  2 * b N h * q S r ≤ q S (r+1)

theorem bpos (N : ℕ) [NeZero N] (h : ℝ) : 0 < b N h := by
  have hn := NeZero.pos N
  unfold b; positivity

theorem Lpos (C h : ℝ) : 0 < L C h := Real.exp_pos _

theorem qnn (S : Finset (ZMod N)) (r : ℕ) : 0 ≤ q S r := by
  unfold q; positivity

theorem sum_e (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ goodTuples (midpointGoodPred S) r, e S y) = q S (r+1) := by
  unfold q e
  rw [card_goodTuples_succ, Nat.cast_sum]
  rfl

theorem sum_p (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ goodTuples (midpointGoodPred S) r, p S y) = q S (r+2) := by
  unfold q p
  rw [← sum_pair_goodTuples416_eq_card, Nat.cast_sum]

theorem q_zero (S : Finset (ZMod N)) : q S 0 = 1 := by
  simp [q, goodTuples]

theorem q_one (S : Finset (ZMod N)) : q S 1 = S.card := by
  have hh : ∀ y : Fin 0 → ZMod N, extSet38 S 0 y = S := by
    intro y
    ext x; simp [extSet38, midpointGoodPred]
  rw [← sum_e]
  simp [e, hh, goodTuples]

/-- Corrected KM on every nonempty modular subset. -/
theorem km_mod (hKM : KMInput230le265 C) {T : Finset (ZMod N)} (ht : 0 < T.card) :
    (T.card : ℝ)^2 * L C (Real.log (2 * (N : ℝ) / T.card)) ≤ midRepSum44 T := by
  let U := T.image (fun z => (z.val : ℤ))
  have hc : U.card = T.card := card_reps233 T
  have hle : T.card ≤ N := by simpa only [ZMod.card] using Finset.card_le_univ T
  have hs := hKM N U (reps_subset_Icc233 T) (hc.symm ▸ ht) (hc.symm ▸ hle)
  rw [hc] at hs
  exact hs.trans (midRepInt233_reps_le_midRepSum44 T)

/-- A big fibre is charged at its own density, not at the threshold τ(r). -/
theorem km_p (hC : 0 ≤ C) (hKM : KMInput230le265 C) (ho : Odd N)
    {y : Fin r → ZMod N} (he : b N h ≤ e S y) :
    e S y ^ 2 * L C h ≤ p S y := by
  have hepos := (bpos N h).trans_le he
  let T := extSet38 S r y
  have ht : 0 < T.card := by
    have h' : (0:ℝ) < T.card := hepos
    exact_mod_cast h'
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hq : (T.card:ℝ) ≤ N := by
    exact_mod_cast (show T.card ≤ N by simpa only [ZMod.card] using Finset.card_le_univ T)
  have he' : (0:ℝ) < T.card := hepos
  have h0 : 0 ≤ Real.log (2 * (N:ℝ) / T.card) :=
    Real.log_nonneg ((le_div_iff₀ he').mpr (by linarith))
  have hh : Real.log (2 * (N:ℝ) / T.card) ≤ h := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    apply (div_le_iff₀ he').mpr
    have ha : 2 * (N:ℝ) * Real.exp (-h) ≤ (T.card:ℝ) := he
    rw [Real.exp_neg, ← div_eq_mul_inv] at ha
    rw [mul_comm (Real.exp h)]
    exact (div_le_iff₀ (Real.exp_pos h)).mp ha
  have hl : L C h ≤ L C (Real.log (2 * (N:ℝ) / T.card)) := by
    unfold L
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 hh 12) hC))
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
    ((km_mod hKM ht).trans (midRepSum44_le_pairEnergy38 (S := S) ho r y))

theorem km_ratio (hC : 0 ≤ C) (hKM : KMInput230le265 C) (ho : Odd N)
    {y : Fin r → ZMod N} (he : b N h ≤ e S y) :
    L C h * e S y ≤ p S y / e S y := by
  rw [le_div_iff₀ ((bpos N h).trans_le he)]
  convert km_p hC hKM ho he using 1
  ring

theorem mean_pairs (hC : 0 ≤ C) (hKM : KMInput230le265 C) (ho : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (h : ℝ) :
    b N h * L C h * (q S (r+1) - b N h * q S r) ≤ q S (r+2) := by
  have hb := bpos N h
  have hl := Lpos C h
  have hc : b N h * q S r = ∑ _y ∈ goodTuples (midpointGoodPred S) r, b N h := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [← sum_e, hc, ← Finset.sum_sub_distrib, Finset.mul_sum, ← sum_p]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : b N h ≤ e S y
  · have hn := hb.le.trans hy
    calc
      _ ≤ b N h * L C h * e S y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ e S y * L C h * e S y := by gcongr
      _ = e S y ^ 2 * L C h := by ring
      _ ≤ _ := km_p hC hKM ho hy
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (not_le.mp hy).le)).trans (by unfold p; positivity)

theorem b_step (N : ℕ) [NeZero N] (C h : ℝ) :
    4 * b N (step C h) ≤ b N h * L C h := by
  have hex : (4:ℝ) ≤ Real.exp 2 := by
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith
  unfold b L step
  rw [show -(h+C*h^12+2) = -h+(-(C*h^12))+(-2) by ring, Real.exp_add,
      Real.exp_add, Real.exp_neg 2, ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [show 4*(2*(N:ℝ)*(Real.exp (-h)*Real.exp (-(C*h^12)))) =
    2*(N:ℝ)*Real.exp (-h)*Real.exp (-(C*h^12))*4 by ring]
  exact mul_le_mul_of_nonneg_left hex (by positivity)

theorem mean_step (hC : 0 ≤ C) (hKM : KMInput230le265 C) (ho : Odd N)
    (hm : Mean S r h) : Mean S (r+1) (step C h) := by
  unfold Mean at *
  have hh := b_step N C h
  have hb := bpos N h
  have hl := Lpos C h
  have hq := qnn S (r+1)
  calc
    _ ≤ b N h * L C h * (q S (r+1)/2) := by
      linarith only [mul_le_mul_of_nonneg_right hh hq]
    _ ≤ b N h * L C h * (q S (r+1) - b N h * q S r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)
    _ ≤ _ := mean_pairs hC hKM ho S r h

theorem level_of_mean (hC : 0 ≤ C) (hKM : KMInput230le265 C) (ho : Odd N)
    (hr : 1 ≤ r) (hm : Mean S r h)
    (hpay : 2 * tau44 (tau1Canon S) F (r+1) ≤ L C h * b N h) :
    Level S F r := by
  let τ := tau44 (tau1Canon S) F
  have hb := bpos N h
  have hl := Lpos C h
  unfold Level
  by_cases ht : τ r ≤ b N h
  · have H : L C h * (q S (r+1) - b N h * q S r) ≤
        ∑ y ∈ goodPrefixes S τ r, p S y / e S y := by
      have hc : b N h * q S r = ∑ _y ∈ goodTuples (midpointGoodPred S) r, b N h := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      rw [← sum_e, hc, ← Finset.sum_sub_distrib, Finset.mul_sum,
          goodPrefixes_succ, Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      have heq : (midpointExtCount S (j+1) y:ℝ) = e S y := by
        rw [midpointExtCount_eq_card_extSet38]; rfl
      rw [heq]
      by_cases hy : b N h ≤ e S y
      · rw [ite_eq_left (ht.trans hy)]
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) hl.le).trans (km_ratio hC hKM ho hy)
      · have hh := mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr (not_le.mp hy).le)
        refine hh.trans ?_
        split
        · unfold p e; positivity
        · exact le_rfl
    have hg : ((goodPrefixes S τ r).card:ℝ) ≤ q S r := by
      unfold q
      exact_mod_cast Finset.card_le_card (goodPrefixes_subset_goodTuples S τ r)
    unfold Mean at hm
    exact (mul_le_mul hpay hg (by positivity) (by positivity)).trans
      ((show L C h * b N h * q S r ≤ L C h * (q S (r+1) - b N h * q S r) by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [hm]) hl.le).trans H)
  · rw [mul_comm _ ((goodPrefixes _ _ _).card:ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro y hy
    have he : b N h ≤ e S y := (not_le.mp ht).le.trans
      (tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
    exact (hpay.trans (mul_le_mul_of_nonneg_left he hl.le)).trans (km_ratio hC hKM ho he)

def Fk (k : ℕ) := 8 * Real.exp (363 * (k:ℝ))

theorem tau_pay (k : ℕ) (hcost : h + C * h^12 ≤ 363 * (k:ℝ) * (r:ℝ)) :
    2 * tau44 (tau1Canon S) (Fk k) (r+1) ≤ L C h * b N h := by
  have hl : (S.card:ℝ) ≤ N := by
    exact_mod_cast (show S.card ≤ N by simpa only [ZMod.card] using Finset.card_le_univ S)
  have ht : tau1Canon S ≤ (N:ℝ) := tau1Canon_le_card.trans hl
  have he : Real.exp (363 * (k:ℝ) * (r:ℝ)) ≤ (2 * Fk k)^r := by
    rw [mul_comm _ (r:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by unfold Fk; linarith [Real.exp_pos (363*(k:ℝ))]) _
  have hn := NeZero.pos N
  unfold tau44
  rw [Nat.add_sub_cancel]
  calc
    _ ≤ 2 * ((N:ℝ) / Real.exp (363 * (k:ℝ) * (r:ℝ))) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ht (by positivity) he) (by norm_num)
    _ = 2 * (N:ℝ) * Real.exp (-(363 * (k:ℝ) * (r:ℝ))) := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_assoc 2 (N:ℝ)]
    _ ≤ 2 * (N:ℝ) * Real.exp (-(h+C*h^12)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcost)) (by positivity)
    _ = _ := by unfold L b; rw [neg_add, Real.exp_add]; ring

def H (C : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1000 * Real.log (k:ℝ) + 3002
  | j+1 => step C (H C k j)

variable {k d : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {f : ℤ → ZMod N}

theorem init (C : ℝ)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    Mean (X''.image f) 0 (H C k 0) := by
  have hs : (0:ℝ) < (X''.image f).card := by
    exact_mod_cast Sub414WeightedRge2.prod_S_pos413 ht
  obtain ⟨hd,_,_,_,_,_,_,hx,_,_,hh,hf,_,_,hn,_⟩ := ht
  have hk := (Sub215FourierPair.hk88_of_threshold215 hd).2
  have hl := (Sub230KMHp1.log_two_mul_div_le230 hk
    (Sub230KMHp1.density34_min230 hk hx hh hf hn)).2
  have hnp : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hbase := (Real.log_le_iff_le_exp (by positivity : 0 < 2*(N:ℝ) / (X''.image f).card)).mp hl
  have he : (2:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  unfold Mean b
  rw [q_zero, q_one, mul_one, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [H, show (1000:ℝ)*Real.log k + 3002 = 1000*Real.log k + 3000 + 2 by ring, Real.exp_add]
  have hprod := mul_le_mul he ((div_le_iff₀ hs).mp hbase) (by positivity) (Real.exp_pos _).le
  linarith only [hprod]

theorem mean_all (hC : 0 ≤ C) (hKM : KMInput230le265 C)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) (j : ℕ) :
    Mean (X''.image f) j (H C k j) := by
  induction j with
  | zero => exact init C ht
  | succ j ih =>
    have ho : Odd N := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := ht
      exact ha
    exact mean_step hC hKM ho ih

theorem level_of_budget (hC : 0 ≤ C) (hKM : KMInput230le265 C)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hr : 1 ≤ r) (hcost : H C k (r+1) ≤ 363 * (k:ℝ) * (r:ℝ)) :
    Level (X''.image f) (Fk k) r := by
  have ho : Odd N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := ht
    exact ha
  have hm := mean_all hC hKM ht r
  rw [H, step] at hcost
  exact level_of_mean hC hKM ho hr hm (tau_pay k (by linarith))

theorem H_one (hC : 0 ≤ C) (hk : 3 ≤ Real.log (k:ℝ)) (j : ℕ) : 1 ≤ H C k j := by
  induction j with
  | zero => rw [H]; linarith
  | succ j ih =>
    rw [H, step]
    linarith [mul_nonneg hC (show 0 ≤ H C k j ^ 12 by positivity)]

theorem H_mono (hC : 0 ≤ C) (k : ℕ) : Monotone (H C k) := by
  apply monotone_nat_of_le_succ
  intro i
  change H C k i ≤ step C (H C k i)
  unfold step
  linarith [mul_nonneg hC (show 0 ≤ H C k i ^ 12 by positivity)]

theorem H_upper (hC : 0 ≤ C) (hk : 3 ≤ Real.log (k:ℝ)) (j : ℕ) :
    (C+3) * H C k j ≤ ((C+3) * 2001 * Real.log (k:ℝ)) ^ (12^j : ℕ) := by
  induction j with
  | zero =>
    rw [H, pow_zero, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  | succ j ih =>
    have ha : 1 ≤ C+3 := by linarith
    have hu := H_one hC hk j
    have hh := le_self_pow₀ hu (show (12:ℕ) ≠ 0 by decide)
    have h1 : 1 ≤ H C k j ^ 12 := hu.trans hh
    have h2 : (C+3)^2 ≤ (C+3)^12 := pow_le_pow_right₀ ha (by decide)
    rw [pow_succ, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih 12)
    rw [mul_pow, H]
    calc
      _ ≤ (C+3) * ((C+3) * H C k j ^ 12) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        unfold step
        linarith only [hh,h1]
      _ = (C+3)^2 * H C k j ^ 12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Explicit window: r is allowed to grow, subject only to this displayed
    numerical budget. No restriction on an individual fibre is assumed. -/
theorem level_of_window (hC : 0 ≤ C) (hKM : KMInput230le265 C)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hr : 1 ≤ r) (hk : 3 ≤ Real.log (k:ℝ))
    (hcost : ((C+3) * 2001 * Real.log (k:ℝ)) ^ (12^(r+1) : ℕ) ≤ 363 * (k:ℝ) * (r:ℝ)) :
    Level (X''.image f) (Fk k) r := by
  apply level_of_budget hC hKM ht hr
  have hh := H_one hC hk (r+1)
  exact (le_mul_of_one_le_left (by linarith : 0 ≤ H C k (r+1))
    (by linarith : 1 ≤ C+3)).trans ((H_upper hC hk (r+1)).trans hcost)

theorem eventual_budget (hC : 0 ≤ C) (R : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, H C k (R+1) ≤ (k:ℝ) := by
  let m := (12^(R+1) : ℕ)
  let A := ((C+3) * 2001)^m
  have hp : (0:ℝ) < A := by unfold A; positivity
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 m one_ne_zero
  have hb : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x)^m / x < 1 / A := by
    have hu := hlim.eventually (Iio_mem_nhds (one_div_pos.mpr hp))
    exact hu.mono fun x hx => by simpa using hx
  have he : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ Real.log x ∧ 1 ≤ x ∧ (Real.log x)^m/x < 1/A :=
    (Real.tendsto_log_atTop.eventually_ge_atTop 3).and ((Filter.eventually_ge_atTop 1).and hb)
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp he
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge x₀
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hl, hk1, hh⟩ := hx₀ (k:ℝ) (hk₀.trans (by exact_mod_cast hk))
  have hh' := (div_lt_div_iff₀ (by linarith : (0:ℝ) < k) hp).mp hh
  have hi := H_upper hC hl (R+1)
  rw [mul_pow] at hi
  have hcost : ((C+3)*2001)^m * (Real.log (k:ℝ))^m ≤ (k:ℝ) := by
    change A * _ ≤ _
    linarith only [hh']
  exact (le_mul_of_one_le_left (zero_le_one.trans (H_one hC hl (R+1)))
    (by linarith : 1 ≤ C+3)).trans (hi.trans hcost)

/-- For every fixed cutoff the entire initial segment is unconditional.
    The cutoff is quantified BEFORE the eventual threshold. -/
theorem fixed_window (R : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, 1 ≤ r → r ≤ R → Level (X''.image f) (Fk k) r := by
  obtain ⟨C,hC,hKM⟩ := Sub412KMFinal.exists_KMInput412
  obtain ⟨k₀, h₀⟩ := eventual_budget hC.le R
  refine ⟨k₀, ?_⟩
  intro k hk N _ X Y Y0 Xp X'' d f ht r hr hrR
  apply level_of_budget hC.le hKM ht hr
  refine ((H_mono hC.le k (Nat.succ_le_succ hrR)).trans (h₀ k hk)).trans ?_
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact le_trans (show (k:ℝ) ≤ 363*(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])
    (le_mul_of_one_le_right (by positivity) hrr)

/-- A replacement input: only levels outside the budget, and there only
    the unfiltered first moment. This is a sufficient condition, not a proof
    that the condition holds. -/
def Residual (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
    ∀ r : ℕ, 1 ≤ r → r < k → 363 * (k:ℝ) * (r:ℝ) < H C k (r+1) →
      ∃ h : ℝ, h + C * h^12 ≤ 363 * (k:ℝ) * (r:ℝ) ∧ Mean (X''.image f) r h

theorem weighted_of_residual (hC : 0 ≤ C) (hKM : KMInput230le265 C)
    (hres : Residual C k) : Sub366Bridge.WeightedAt k := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr hrk
  have ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
     hXsub,hhalf,hf,hNgt,hNle,hNbound,hNodd⟩
  change Level (X''.image f) (Fk k) r
  by_cases h : H C k (r+1) ≤ 363 * (k:ℝ) * (r:ℝ)
  · exact level_of_budget hC hKM ht hr h
  obtain ⟨z,hz,hm⟩ := hres ht r hr hrk (not_le.mp h)
  exact level_of_mean hC hKM hNodd hr hm (tau_pay k hz)

#print axioms fixed_window
#print axioms level_of_window
#print axioms weighted_of_residual
end
end Erdos787Analytic.Sub426Window425
