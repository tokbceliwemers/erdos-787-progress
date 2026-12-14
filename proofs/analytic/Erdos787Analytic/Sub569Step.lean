import Erdos787Analytic.Sub569Num
import Erdos787Analytic.Sub569Carrier
import Erdos787Analytic.Sub569Iter
import Erdos787Analytic.Sub569Select

/- One-step successor assembly for the Erdős #787 569 route.
   Geometry/Fourier pieces adapted from Ali Uyar (aliuyar1234), Open Math
   Agents PR 67851, Apache-2.0 (source and modifications: HANDOFF.md).
   This file only assembles previously checked pieces; it does not modify
   the original 569 files or the main proof tree. -/
namespace RootStep569
open Finset Erdos787Beker
open Erdos787Analytic Erdos787Analytic.Sub562Rowcarrier Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub445G2k Erdos787Analytic.Sub446Cor
open RootNum569
open scoped NNReal Pointwise
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/- Shared definitions H569/L569/d0569/p569/DeltaMax569 are RootNum569's
   (opened above). Bridges to the Iter569/Carrier569 copies are `rfl`
   (identical bodies). -/
lemma H569_eq_iter (k : ℕ) : H569 k = RootIter569.H569 k := rfl
lemma L569_eq_iter (k : ℕ) : L569 k = RootIter569.L569 k := rfl
lemma d0569_eq_iter (k : ℕ) : d0569 k = RootIter569.d0569 k := rfl
lemma DeltaMax569_eq_iter (k : ℕ) : DeltaMax569 k = RootIter569.DeltaMax569 k := rfl
lemma H569_eq_carrier (k : ℕ) : H569 k = RootCarrier569.H569 k := rfl
lemma L569_eq_carrier (k : ℕ) : L569 k = RootCarrier569.L569 k := rfl
lemma d0569_eq_carrier (k : ℕ) : d0569 k = RootCarrier569.d0569 k := rfl

noncomputable def lam569 {N : ℕ} [NeZero N] (hOdd : Odd N)
    (s : LocalConfigurationSet (ZMod N)) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (s.density / (10 ^ 9 * d0569 k *
    ((max (pairedBohr s (BohrSet.doublingEquiv N hOdd)).rank 1 : ℕ) : ℝ)))

lemma d0569_eq_d497 (k : ℕ) : d0569 k = d497 k := rfl

lemma mono569 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) : x ^ a * y ^ c ≤ x ^ b * y ^ d :=
  mul_le_mul (pow_le_pow_right₀ hx hab) (pow_le_pow_right₀ hy hcd)
    (pow_nonneg (zero_le_one.trans hy) c)
    (pow_nonneg (zero_le_one.trans hx) b)

lemma div_const_le_half {a d0 : ℝ} (h1 : (1 : ℝ) ≤ d0) (ha : a ≤ 50000) :
    a / (100000 * d0) ≤ 1 / 2 := by
  rw [div_le_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one h1))]
  calc a ≤ 50000 := ha
    _ = 50000 * 1 := (mul_one _).symm
    _ ≤ 50000 * d0 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (1 / 2) * (100000 * d0) := by ring

lemma eq_dens_div_20000 {dens d0 K D : ℝ} (h2 : d0 ≠ 0) (h3 : K ≠ 0) :
    dens * D / (20000 * d0 * K) = (1 / (10000 * d0 * K)) * ((dens / 2) * D) := by
  field_simp
  ring

lemma eq_mul_ratio_40000 {dens d0 K D : ℝ} (h1 : dens ≠ 0) (h2 : d0 ≠ 0) (h3 : K ≠ 0) :
    (40000 * d0 * K / dens) * (dens * D / (20000 * d0 * K)) = 2 * D := by
  field_simp
  ring

lemma eq_32_div {d0 : ℝ} (h : d0 ≠ 0) : (32 : ℝ) / ((1 / d0) / 16) = 512 * d0 := by
  field_simp
  ring

lemma eq_inv_div16 {d0 : ℝ} (h : d0 ≠ 0) : ((1 / d0) / 16)⁻¹ = 16 * d0 := by
  field_simp

lemma eq_one_sub_eps8 {d0 dens : ℝ} (h : d0 ≠ 0) :
    (1 - ((1 / d0) / 16) / 8) * dens = dens * (1 - 1 / (128 * d0)) := by
  field_simp
  ring

lemma eq_one_div16_div4 {d0 : ℝ} (h : d0 ≠ 0) : (1 / (16 * d0)) / 4 = 1 / (64 * d0) := by
  field_simp
  norm_num

lemma eq_epsRow_mul {d0 dens : ℝ} (h : d0 ≠ 0) :
    (1 / (16 * d0)) * (dens / 2) / 64 = dens / (2048 * d0) := by
  field_simp
  ring

lemma eq_one_add_inv_mul {dens d0 : ℝ} (h : d0 ≠ 0) :
    (1 + 1 / (100000 * d0)) * dens = dens + dens / (100000 * d0) := by
  field_simp

lemma log_le_pow2 {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ n) :
    Real.log x ≤ n * (7 / 10 : ℝ) := by
  have hlog2 : Real.log 2 ≤ 7 / 10 :=
    le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
  calc Real.log x ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hx h
    _ = n * Real.log 2 := by rw [Real.log_pow]
    _ ≤ n * (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)

lemma neg_log_le_of_mul_div_le {ρ ν D t : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hD : 0 < D) (ht : 0 < t) (h : ρ * ν / D ≤ t) :
    -Real.log t ≤ -Real.log ρ - Real.log ν + Real.log D := by
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ρ * ν / D) h
  rw [Real.log_div (mul_pos hρ hν).ne' hD.ne', Real.log_mul hρ.ne' hν.ne'] at h1
  linarith

lemma sqrt_ge_self {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ Real.sqrt x := by
  rw [Real.le_sqrt hx hx]
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]

lemma Dd_pos569 {k : ℕ} (hk : 0 < k) :
    0 < Erdos787Analytic.Sub69MdblBound.Dd k := by
  have hC1 : (1 : ℝ) ≤ Erdos787Analytic.Sub69MdblBound.C1 :=
    Erdos787Analytic.Sub69MdblBound.C1_ge_one
  have hK : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC2pos : 0 < Erdos787Analytic.Sub69MdblBound.C2 k := by
    unfold Erdos787Analytic.Sub69MdblBound.C2
    apply Nat.ceil_pos.mpr
    positivity
  unfold Erdos787Analytic.Sub69MdblBound.Dd
  positivity

lemma paired_frequencies569 {N : ℕ} [NeZero N] (hOdd : Odd N)
    (s : LocalConfigurationSet (ZMod N)) :
    (pairedBohr s (BohrSet.doublingEquiv N hOdd)).frequencies =
      s.ambient.frequencies ∪
        s.ambient.frequencies.image (frequencyPerm (BohrSet.doublingEquiv N hOdd)) := rfl

lemma paired_width569 {G : Type*} [AddCommGroup G] [Fintype G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) (γ : AddCharacter G) :
    (pairedBohr s e).width γ = s.radius := rfl

theorem one_step569 {N : ℕ} [NeZero N] {hOdd : Odd N} {k : ℕ} (hk : 9216 ≤ k)
    (s : LocalConfigurationSet (ZMod N)) (t : ℕ)
    (seeds : Finset (AddCharacter (ZMod N)))
    (hc : RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) t seeds
      s.ambient.frequencies)
    (hαlow : 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) ≤ s.density)
    (htb : (t : ℝ) ≤ 10 ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    (hseedb : (seeds.card : ℝ) ≤ 10 ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
    (hrad : -Real.log (s.radius : ℝ) ≤ 10 ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2)
    (hN : Erdos787Analytic.oneThirteenthThreshold (10 ^ 110) k ≤ (N : ℝ)) :
    RootTerminal569.Found k s.points ∨
      ∃ t' : LocalConfigurationSet (ZMod N), ∃ a,
        (∀ z ∈ t'.points, z + a ∈ s.points) ∧
        (1 + 1 / (100000 * d0569 k)) * s.density ≤ t'.density ∧
        (-Real.log (t'.radius : ℝ) ≤ -Real.log (s.radius : ℝ) +
          10 ^ 6 * (k : ℝ) * H569 k) ∧
        ∃ seeds', seeds'.card ≤ seeds.card + Nat.ceil (DeltaMax569 k) ∧
          RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) (t + 1)
            seeds' t'.ambient.frequencies := by
  classical
  set K : ℝ := (k : ℝ) with hKdef
  set H : ℝ := H569 k with hHdef
  set L : ℝ := L569 k with hLdef
  set d0 : ℝ := d0569 k with hd0def
  set e : ZMod N ≃+ ZMod N := BohrSet.doublingEquiv N hOdd with hedef
  set P : Equiv.Perm (AddCharacter (ZMod N)) := frequencyPerm e with hPdef
  set dens : ℝ := s.density with hdensdef
  set η : ℝ := dens / (100000 * d0) with hηdef
  have hkpos : 0 < k := by omega
  have hK9216 : (9216 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hHval : H = 1 + Real.log (2 * K) := rfl
  have hH1 : (1 : ℝ) ≤ H := by
    rw [hHval]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * K by linarith); linarith
  have hHpos : 0 < H := by linarith
  have hlogKleH : Real.log K ≤ H := by
    rw [hHval, Real.log_mul (by norm_num) hKpos.ne']
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hlogHleH : Real.log H ≤ H :=
    le_trans (Real.log_le_sub_one_of_pos hHpos) (by linarith)
  have hLval : L = 4000 * H := rfl
  have hL1 : (1 : ℝ) ≤ L := by rw [hLval]; linarith
  have hLpos : 0 < L := by linarith
  have hd0val : d0 = 9216 * K ^ 2 := rfl
  have hd0pos : 0 < d0 := by rw [hd0val]; positivity
  have hd0ge1 : (1 : ℝ) ≤ d0 := by rw [hd0val]; nlinarith only [one_le_pow₀ hK1 (n := 2)]
  have hlog9216 : Real.log 9216 ≤ 10 := by
    have := log_le_pow2 (show (0 : ℝ) < 9216 by norm_num) (show (9216 : ℝ) ≤ 2 ^ 14 by norm_num)
    linarith
  have hlogd0 : Real.log d0 ≤ 12 * H := by
    rw [hd0val, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [hlog9216, hlogKleH, hH1]
  have hlog1e9 : Real.log (10 ^ 9 : ℝ) ≤ 21 := by
    have h := log_le_pow2 (by positivity) (show (10 ^ 9 : ℝ) ≤ 2 ^ 30 by norm_num)
    push_cast at h; exact le_trans h (by norm_num)
  have hlog17 : Real.log 17 ≤ 4 := by
    have := log_le_pow2 (by norm_num) (show (17 : ℝ) ≤ 2 ^ 5 by norm_num)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have := log_le_pow2 (by norm_num) (show (4 : ℝ) ≤ 2 ^ 2 by norm_num)
    linarith
  have hlog400 : Real.log (400 : ℝ) ≤ 7 := by
    have := log_le_pow2 (by norm_num) (show (400 : ℝ) ≤ 2 ^ 9 by norm_num)
    linarith
  have hlog1024 : Real.log (1024 : ℝ) ≤ 7 := by
    have := log_le_pow2 (by norm_num) (show (1024 : ℝ) ≤ 2 ^ 10 by norm_num)
    linarith
  have hlog16e8 : Real.log (160000000 : ℝ) ≤ 20 := by
    have := log_le_pow2 (by norm_num) (show (160000000 : ℝ) ≤ 2 ^ 28 by norm_num)
    linarith
  have hlog40000 : Real.log (40000 : ℝ) ≤ 12 := by
    have := log_le_pow2 (by norm_num) (show (40000 : ℝ) ≤ 2 ^ 16 by norm_num)
    linarith
  have hdenspos : 0 < dens := s.density_pos
  have hdensle1 : dens ≤ 1 := s.density_le_one
  have hDdpos : 0 < Erdos787Analytic.Sub69MdblBound.Dd k := Dd_pos569 hkpos
  have hlogDd := Erdos787Analytic.Sub565Weighteddef.log_Dd_le181_498 (k := k) (by omega)
  have hlogαinv : Real.log dens⁻¹ ≤ 3568 * H := by
    have hpos17 : (0 : ℝ) < 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) :=
      div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))
    have h1 : dens⁻¹ ≤ 17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4 := by
      have h := (inv_le_inv₀ hdenspos hpos17).mpr hαlow
      simpa using h
    calc Real.log dens⁻¹ ≤ Real.log (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4) :=
          Real.log_le_log (inv_pos.mpr hdenspos) h1
      _ = Real.log 17 + 4 * Real.log (Erdos787Analytic.Sub69MdblBound.Dd k) := by
          rw [Real.log_mul (by norm_num) (pow_pos hDdpos 4).ne', Real.log_pow]; push_cast; ring
      _ ≤ 3568 * H := by linarith [hlog17, hlogDd, hlogKleH, hH1]
  have hlogαinvL : Real.log dens⁻¹ ≤ L := by rw [hLval]; linarith [hlogαinv]
  have hαexp : Real.exp (-L) ≤ dens := by
    have h1 : dens⁻¹ ≤ Real.exp L :=
      (Real.log_le_iff_le_exp (inv_pos.mpr hdenspos)).mp hlogαinvL
    have h2 := (inv_le_inv₀ (Real.exp_pos L) (inv_pos.mpr hdenspos)).mpr h1
    simpa [Real.exp_neg] using h2
  have hαexpL : (1 : ℝ) ≤ dens * Real.exp L := by
    calc (1 : ℝ) = Real.exp (-L) * Real.exp L := by
          rw [← Real.exp_add]; simp
      _ ≤ dens * Real.exp L :=
          mul_le_mul_of_nonneg_right hαexp (Real.exp_pos L).le
  have hinvlog : -Real.log dens = Real.log dens⁻¹ := (Real.log_inv dens).symm
  have h2αlog : Real.log (2 / dens) ≤ L := by
    rw [Real.log_div (by norm_num) hdenspos.ne']
    rw [hLval]; linarith [hlogαinv, hinvlog, Real.log_two_lt_d9, hH1]
  have h2αexp : 2 / dens ≤ Real.exp L :=
    (Real.log_le_iff_le_exp (by positivity)).mp h2αlog
  have h4αlog : Real.log (4 / dens) ≤ L := by
    rw [Real.log_div (by norm_num) hdenspos.ne']
    rw [hLval]; linarith [hlogαinv, hinvlog, hlog4, hH1]
  -- Paired rank facts.
  set RpN : ℕ := max (pairedBohr s e).rank 1 with hRpNdef
  set Rp : ℝ := (RpN : ℝ) with hRpdef
  have hRp1 : (1 : ℝ) ≤ Rp := by
    rw [hRpdef]; exact_mod_cast le_max_right _ _
  have hRpos : 0 < Rp := by linarith
  have hpaired_rank_ge : s.ambient.rank ≤ (pairedBohr s e).rank := by
    show s.ambient.frequencies.card ≤ (pairedBohr s e).frequencies.card
    rw [paired_frequencies569 hOdd s]
    exact Finset.card_le_card Finset.subset_union_left
  have hRAleRp : ((max s.ambient.rank 1 : ℕ) : ℝ) ≤ Rp := by
    rw [hRpdef]; exact_mod_cast max_le_max hpaired_rank_ge le_rfl
  have h2t1 : (2 * (t : ℝ) + 1) ≤ 3 * 10 ^ 13 * K ^ 2 * H := by
    have hK2H : (1 : ℝ) ≤ K ^ 2 * H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hH1
    nlinarith only [htb, hK2H]
  have hambR : ((s.ambient.rank : ℕ) : ℝ) ≤ 3 * 10 ^ 93 * K ^ 12 * H ^ 8 := by
    have hexp := RootOrbit569.expanded_rank hc
    have hcast : ((s.ambient.frequencies.card : ℕ) : ℝ) ≤
        (seeds.card : ℝ) * (2 * (t : ℝ) + 1) := by
      have h2 : ((s.ambient.frequencies.card : ℕ) : ℝ) ≤
          ((seeds.card * (2 * t + 1) : ℕ) : ℝ) := by exact_mod_cast hexp
      rw [show ((seeds.card * (2 * t + 1) : ℕ) : ℝ) =
        (seeds.card : ℝ) * (2 * (t : ℝ) + 1) by push_cast; ring] at h2
      exact h2
    have hprod := mul_le_mul hseedb h2t1 (by positivity)
      (by positivity : (0 : ℝ) ≤ 10 ^ 80 * K ^ 10 * H ^ 7)
    refine le_trans hcast (le_trans hprod ?_)
    have : (10 ^ 80 * K ^ 10 * H ^ 7) * (3 * 10 ^ 13 * K ^ 2 * H) =
        3 * 10 ^ 93 * K ^ 12 * H ^ 8 := by ring
    rw [this]
  have hRp_bound : Rp ≤ 10 ^ 94 * K ^ 12 * H ^ 8 := by
    have hpr : (pairedBohr s e).rank ≤ 2 * s.ambient.rank := pairedBohr_rank s e
    have hmax : Rp ≤ 2 * ((s.ambient.rank : ℕ) : ℝ) + 1 := by
      rw [hRpdef]
      have h1 : RpN ≤ 2 * s.ambient.rank + 1 := by
        rw [hRpNdef]; omega
      have h2 : ((RpN : ℕ) : ℝ) ≤ ((2 * s.ambient.rank + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hM1 : (1 : ℝ) ≤ K ^ 12 * H ^ 8 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hH1)
    calc Rp ≤ 2 * ((s.ambient.rank : ℕ) : ℝ) + 1 := hmax
      _ ≤ 2 * (3 * 10 ^ 93 * K ^ 12 * H ^ 8) + 1 := by linarith [hambR]
      _ ≤ 10 ^ 94 * K ^ 12 * H ^ 8 := by nlinarith only [hM1]
  have hlog1e94 : Real.log (10 ^ 94 : ℝ) ≤ 264 := by
    have hle : (10 ^ 94 : ℝ) ≤ 2 ^ 376 := by
      calc (10 ^ 94 : ℝ) ≤ (16 : ℝ) ^ 94 :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) 94
        _ = (2 : ℝ) ^ 376 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    have h := log_le_pow2 (by positivity) hle
    push_cast at h; exact le_trans h (by norm_num)
  have hlogRp : Real.log Rp ≤ 284 * H := by
    calc Real.log Rp ≤ Real.log (10 ^ 94 * K ^ 12 * H ^ 8) :=
          Real.log_le_log hRpos hRp_bound
      _ = Real.log (10 ^ 94 : ℝ) + 12 * Real.log K + 8 * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ 284 * H := by linarith [hlog1e94, hlogKleH, hlogHleH, hH1]
  have hlogRpnn : 0 ≤ Real.log Rp := Real.log_nonneg hRp1
  have hlogΔ : Real.log (DeltaMax569 k) ≤ 188 * H := by
    have hle : (10 ^ 62 : ℝ) ≤ 2 ^ 248 := by
      calc (10 ^ 62 : ℝ) ≤ (16 : ℝ) ^ 62 :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) 62
        _ = (2 : ℝ) ^ 248 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    have h62 := log_le_pow2 (by positivity : (0 : ℝ) < 10 ^ 62) hle
    have hΔpos : (0 : ℝ) < DeltaMax569 k := by
      rw [DeltaMax569]; positivity
    calc Real.log (DeltaMax569 k) = Real.log (10 ^ 62 : ℝ) + 8 * Real.log K + 6 * Real.log H := by
          rw [DeltaMax569, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow, hKdef, hHdef]
          push_cast; ring
      _ ≤ 174 + 8 * H + 6 * H := by
          have h62' : Real.log (10 ^ 62 : ℝ) ≤ 174 := le_trans h62 (by norm_num)
          have s1 : Real.log (10 ^ 62 : ℝ) + 8 * Real.log K ≤ 174 + 8 * H :=
            add_le_add h62' (mul_le_mul_of_nonneg_left hlogKleH (by norm_num : (0 : ℝ) ≤ 8))
          exact add_le_add s1
            (mul_le_mul_of_nonneg_left hlogHleH (by norm_num : (0 : ℝ) ≤ 6))
      _ ≤ 188 * H := by linarith [hH1]
  have hΔge1 : (1 : ℝ) ≤ DeltaMax569 k := by
    rw [DeltaMax569]
    have h1 : (1 : ℝ) ≤ K ^ 8 * H ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hH1)
    nlinarith only [h1]
  -- The scale λ.
  set lamr : ℝ := dens / (10 ^ 9 * d0 * Rp) with hlamrdef
  have hlamrpos : 0 < lamr := by
    rw [hlamrdef]; positivity
  have hdenge : (1 : ℝ) ≤ 10 ^ 9 * d0 * Rp :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd0ge1) hRp1
  have hlamrle1 : lamr ≤ 1 := by
    rw [hlamrdef, div_le_one (by positivity)]; linarith [hdensle1, hdenge]
  have hcoe_lam : ((lam569 hOdd s k : ℝ≥0) : ℝ) = lamr := by
    have hdef : lam569 hOdd s k = Real.toNNReal lamr := rfl
    rw [hdef, Real.coe_toNNReal _ hlamrpos.le]
  have hlampos : 0 < lam569 hOdd s k := by
    rw [← NNReal.coe_lt_coe, hcoe_lam]; simpa using hlamrpos
  have hlamle1 : lam569 hOdd s k ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe_lam]; simpa using hlamrle1
  have hlog2lam : Real.log (2 / lamr) ≤ 3900 * H := by
    have heq : 2 / lamr = (2 * 10 ^ 9 * d0 * Rp) / dens := by
      rw [hlamrdef]; field_simp
    rw [heq, Real.log_div (by positivity) hdenspos.ne']
    have hnum : Real.log (2 * 10 ^ 9 * d0 * Rp) ≤
        Real.log 2 + Real.log (10 ^ 9 : ℝ) + Real.log d0 + Real.log Rp := by
      rw [Real.log_mul (by positivity) hRpos.ne', Real.log_mul (by positivity) hd0pos.ne',
        Real.log_mul (by norm_num) (by norm_num)]
    linarith [hnum, hlogαinv, hinvlog, hlog1e9, hlogd0, hlogRp, Real.log_two_lt_d9, hH1]
  obtain ⟨r, hrspec, hrmono⟩ := Erdos787Beker.graph_scale_family (pairedBohr s e) (2 * k)
    (lam := lam569 hOdd s k) hlamle1
  have hlogri : ∀ i, -Real.log ((r i : ℝ≥0) : ℝ) ≤ 9000 * K * H := by
    intro i
    have hripos : (0 : ℝ) < ((r i : ℝ≥0) : ℝ) := by
      have h := (hrspec i).1
      have hpos : (0 : ℝ≥0) < (lam569 hOdd s k / 2) ^ (2 * k) :=
        pow_pos (half_pos hlampos) _
      exact_mod_cast hpos.trans_le h
    have hcast : ((lamr / 2) ^ (2 * k) : ℝ) ≤ ((r i : ℝ≥0) : ℝ) := by
      have h := (hrspec i).1
      have h2 : (((lam569 hOdd s k / 2) ^ (2 * k) : ℝ≥0) : ℝ) ≤ ((r i : ℝ≥0) : ℝ) := by
        exact_mod_cast h
      simpa [hcoe_lam] using h2
    have hpowpos : (0 : ℝ) < (lamr / 2) ^ (2 * k) := by positivity
    calc -Real.log ((r i : ℝ≥0) : ℝ) ≤ -Real.log ((lamr / 2) ^ (2 * k)) :=
          neg_le_neg (Real.log_le_log hpowpos hcast)
      _ = 2 * K * Real.log (2 / lamr) := by
          have h1 : Real.log (lamr / 2) = Real.log lamr - Real.log 2 :=
            Real.log_div hlamrpos.ne' (by norm_num)
          have h2 : Real.log (2 / lamr) = Real.log 2 - Real.log lamr :=
            Real.log_div (by norm_num) hlamrpos.ne'
          rw [Real.log_pow, h1, h2]
          push_cast; ring
      _ ≤ 9000 * K * H := by
          have := mul_le_mul_of_nonneg_left hlog2lam (by positivity : (0 : ℝ) ≤ 2 * K)
          nlinarith only [this, mul_nonneg hKpos.le hHpos.le]
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hτNN : lam569 hOdd s k ≤
      1 / (100 * ((max s.ambient.rank 1 : ℕ) : ℝ≥0)) := by
    rw [← NNReal.coe_le_coe, hcoe_lam]
    push_cast
    have hRAleRp' : max ((s.ambient.rank : ℕ) : ℝ) 1 ≤ Rp := by
      have h := hRAleRp
      rw [Nat.cast_max, Nat.cast_one] at h
      exact h
    calc lamr ≤ 1 / (100 * Rp) := by
          rw [hlamrdef]
          have hcoeff : (100 : ℝ) ≤ 10 ^ 9 * d0 := by nlinarith only [hd0ge1]
          have key : dens * (100 * Rp) ≤ (10 ^ 9 * d0) * Rp := by
            calc dens * (100 * Rp) ≤ 1 * (100 * Rp) :=
                  mul_le_mul_of_nonneg_right hdensle1 (by positivity)
              _ ≤ (10 ^ 9 * d0) * Rp := by
                  simpa using mul_le_mul_of_nonneg_right hcoeff hRpos.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [key]
      _ ≤ 1 / (100 * max ((s.ambient.rank : ℕ) : ℝ) 1) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hRAleRp' (by norm_num))
  have hηsel : 200 * ((max s.ambient.rank 1 : ℕ) : ℝ) * ((lam569 hOdd s k : ℝ≥0) : ℝ) ≤ η := by
    rw [hcoe_lam, hηdef, hlamrdef]
    calc 200 * ((max s.ambient.rank 1 : ℕ) : ℝ) * (dens / (10 ^ 9 * d0 * Rp))
        ≤ 200 * Rp * (dens / (10 ^ 9 * d0 * Rp)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hRAleRp (by norm_num)
      _ = dens / (5000000 * d0) := by field_simp; ring
      _ ≤ dens / (100000 * d0) :=
          div_le_div_of_nonneg_left hdenspos.le (by positivity) (by nlinarith only [hd0pos])
  have he_dbl : ∀ y, e y = y + y := fun y => BohrSet.doublingEquiv_apply N hOdd y
  have hsel := RootSelect569.select_windows s e he_dbl r (τ := lam569 hOdd s k)
    (fun i => (hrspec i).2.1) hτNN hηpos hηsel
  rcases hsel with hwin | himm
  · obtain ⟨x, a, V, Q, hVQ⟩ := hwin
    have h8ηle : 8 * η ≤ dens / 2 := by
      have hfac : (8 : ℝ) / (100000 * d0) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hd0ge1]
      have heq : 8 * η = dens * (8 / (100000 * d0)) := by rw [hηdef]; ring
      rw [heq]
      calc dens * (8 / (100000 * d0)) ≤ dens * (1 / 2) :=
            mul_le_mul_of_nonneg_left hfac hdenspos.le
        _ = dens / 2 := by ring
    have hratioV : ∀ i, dens / 2 ≤ ((V i).card : ℝ) /
        (((pairedBohr s e).dilate (r (a i))).carrier.card : ℝ) := by
      intro i
      have h := (abs_le.mp (hVQ i).2.2.2.2.1).1
      dsimp only at h
      linarith [h, h8ηle]
    have hratioQ : ∀ i, dens / 2 ≤ ((Q i).card : ℝ) /
        (((pairedBohr s e).dilate (r (a i))).carrier.card : ℝ) := by
      intro i
      have h := (abs_le.mp (hVQ i).2.2.2.2.2).1
      dsimp only at h
      linarith [h, h8ηle]
    have hVsub : ∀ i, V i ⊆ (((pairedBohr s e).dilate (r (a i))).carrier) :=
      fun i => (hVQ i).1
    have hQsub : ∀ i, Q i ⊆ (((pairedBohr s e).dilate (r (a i))).carrier) :=
      fun i => (hVQ i).2.1
    have hVemb : ∀ i, ∀ y ∈ V i, x + y ∈ s.points := fun i => (hVQ i).2.2.1
    have hQemb : ∀ i, ∀ z ∈ Q i, ∃ y, x + y ∈ s.points ∧ z = y + y :=
      fun i => (hVQ i).2.2.2.1
    have hcardpos : ∀ (W : Finset (ZMod N)) (B : BohrSet (ZMod N)),
        dens / 2 ≤ (W.card : ℝ) / (B.carrier.card : ℝ) → W.Nonempty := by
      intro W B hW
      rw [← Finset.card_pos]
      have hD : (0 : ℝ) < (B.carrier.card : ℝ) :=
        Nat.cast_pos.mpr B.carrier_nonempty.card_pos
      have hpos : (0 : ℝ) < (W.card : ℝ) :=
        (div_pos_iff_of_pos_right hD).mp (lt_of_lt_of_le (half_pos hdenspos) hW)
      exact_mod_cast hpos
    have hVne : ∀ i, (V i).Nonempty := fun i => hcardpos _ _ (hratioV i)
    have hQne : ∀ i, (Q i).Nonempty := fun i => hcardpos _ _ (hratioQ i)
    have hQsymm : ∀ i, ∀ y ∈ Q i, e.symm y + x ∈ s.points := by
      intro i y hy
      obtain ⟨w, hw, hwy⟩ := hQemb i y hy
      have hsymm : e.symm y = w := by
        rw [hwy, ← he_dbl w]; simp
      rw [hsymm, add_comm]; exact hw
    have hri_a_pos : ∀ i, 0 < r (a i) :=
      fun i => (pow_pos (half_pos hlampos) _).trans_le (hrspec (a i)).1
    have hri_a_le1 : ∀ i, r (a i) ≤ 1 := fun i => (hrspec (a i)).2.1.trans hlamle1
    have hfac_half : (1 : ℝ) / 2 ≤ 1 - 1 / (10000 * d497 k) := by
      have hd497 : d497 k = d0 := rfl
      rw [hd497, le_sub_iff_add_le]
      have hle : (1 : ℝ) / (10000 * d0) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hd0ge1]
      linarith
    have hcarrier : ∀ i, Real.exp (6 * K ^ 2 * L) ≤
        ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ) := by
      intro i
      have hr1R : ((r (a i) : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hri_a_le1 i
      have hcast : (lamr / 2) ^ (2 * k) ≤ ((r (a i) : ℝ≥0) : ℝ) := by
        have h2 : (((lam569 hOdd s k / 2) ^ (2 * k) : ℝ≥0) : ℝ) ≤
            ((r (a i) : ℝ≥0) : ℝ) := by exact_mod_cast (hrspec (a i)).1
        simpa [hcoe_lam] using h2
      have hr_exp : Real.exp (-(10 ^ 6 * K * H)) ≤ ((r (a i) : ℝ≥0) : ℝ) := by
        have h1 : Real.log (lamr / 2) = Real.log lamr - Real.log 2 :=
          Real.log_div hlamrpos.ne' (by norm_num)
        have h2 : Real.log (2 / lamr) = Real.log 2 - Real.log lamr :=
          Real.log_div (by norm_num) hlamrpos.ne'
        have hstep : Real.exp (-(10 ^ 6 * K * H)) ≤ (lamr / 2) ^ (2 * k) := by
          have heq : (2 * K) * Real.log (lamr / 2) = -(2 * K) * Real.log (2 / lamr) := by
            rw [h1, h2]; ring
          have hlogeq : (2 * K) * Real.log (lamr / 2) =
              Real.log ((lamr / 2) ^ (2 * k)) := by
            rw [Real.log_pow, hKdef]; push_cast; ring
          calc Real.exp (-(10 ^ 6 * K * H)) ≤
                Real.exp ((2 * K) * Real.log (lamr / 2)) := by
                apply Real.exp_le_exp.mpr
                rw [heq]
                have hmul := mul_le_mul_of_nonneg_left hlog2lam
                  (show (0 : ℝ) ≤ 2 * K by positivity)
                nlinarith only [hmul, mul_nonneg hKpos.le hHpos.le]
            _ = (lamr / 2) ^ (2 * k) := by
                rw [hlogeq, Real.exp_log (by positivity)]
        exact le_trans hstep hcast
      have h := RootCarrier569.carrier_large569 hOdd hk s hc htb hseedb hrad hN
        (r (a i)) hr_exp hr1R
      rw [← L569_eq_carrier] at h
      exact h
    set Bf : Fin k → Finset (ZMod N) :=
      fun i => ((pairedBohr s e).dilate (r (a i))).carrier with hBfdef
    set Lterm : ℝ := Real.exp L with hLtermdef
    have hk1 : 1 ≤ k := by omega
    have hLterm1 : 1 ≤ Lterm := by
      rw [hLtermdef]
      have h := Real.add_one_le_exp L
      linarith [hL1]
    set mmin : ℕ := Nat.ceil (Real.exp (4 * K ^ 2 * L)) with hmmindef
    have hmminpos : 0 < mmin := Nat.ceil_pos.mpr (Real.exp_pos _)
    have hmmin_ub : (mmin : ℝ) ≤ 2 * Real.exp (4 * K ^ 2 * L) := by
      have h1 := Nat.ceil_lt_add_one (Real.exp_pos (4 * K ^ 2 * L)).le
      have h2 : (1 : ℝ) ≤ Real.exp (4 * K ^ 2 * L) := by
        have h := Real.add_one_le_exp (4 * K ^ 2 * L)
        have hnn : (0 : ℝ) ≤ 4 * K ^ 2 * L := by positivity
        linarith
      rw [hmmindef]
      linarith [h1.le, h2]
    have hsize_term : ∀ i Y, RootTrim569.Kept k (V i) Y → mmin ≤ Y.card := by
      intro i Y hY
      have hYcard := hY.2.2
      have hDpos : (0 : ℝ) < ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr
          ((pairedBohr s e).dilate (r (a i))).carrier_nonempty.card_pos
      have hVcard_lb : dens / 2 * ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ) ≤
          ((V i).card : ℝ) := (le_div_iff₀ hDpos).mp (hratioV i)
      have hY_lb : (dens / 4) * Real.exp (6 * K ^ 2 * L) ≤ (Y.card : ℝ) := by
        calc (dens / 4) * Real.exp (6 * K ^ 2 * L)
            = (1 / 2) * ((dens / 2) * Real.exp (6 * K ^ 2 * L)) := by ring
          _ ≤ (1 / 2) * ((dens / 2) *
              ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hcarrier i) (by linarith [hdenspos]))
                (by norm_num)
          _ ≤ (1 / 2) * ((V i).card : ℝ) := by
              have h := mul_le_mul_of_nonneg_left hVcard_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have heq1 : (1 / 2 : ℝ) * ((dens / 2) *
                  ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ)) =
                  (1 / 2) * (dens / 2 *
                  ((((pairedBohr s e).dilate (r (a i))).carrier.card : ℕ) : ℝ)) := by ring
              rw [heq1]; exact h
          _ ≤ (1 - 1 / (10000 * d497 k)) * ((V i).card : ℝ) :=
              mul_le_mul_of_nonneg_right hfac_half (Nat.cast_nonneg _)
          _ ≤ (Y.card : ℝ) := hYcard
      have key : (8 : ℝ) ≤ dens * Real.exp (2 * K ^ 2 * L) := by
        have hK2 : (9216 : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK9216 2
        have hKL : K ^ 2 ≤ K ^ 2 * L := le_mul_of_one_le_right (by positivity) hL1
        have hz : (7 : ℝ) ≤ (2 * K ^ 2 - 1) * L := by nlinarith only [hK2, hKL, hL1]
        calc (8 : ℝ) ≤ Real.exp ((2 * K ^ 2 - 1) * L) :=
              le_trans (by linarith [hz]) (Real.add_one_le_exp _)
          _ = Real.exp (-L) * Real.exp (2 * K ^ 2 * L) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ dens * Real.exp (2 * K ^ 2 * L) :=
              mul_le_mul_of_nonneg_right hαexp (Real.exp_pos _).le
      have h2exp : 2 * Real.exp (4 * K ^ 2 * L) ≤ (Y.card : ℝ) := by
        have hexp6 : Real.exp (6 * K ^ 2 * L) =
            Real.exp (2 * K ^ 2 * L) * Real.exp (4 * K ^ 2 * L) := by
          rw [← Real.exp_add]; congr 1; ring
        have hge : 2 * Real.exp (4 * K ^ 2 * L) ≤
            (dens / 4) * Real.exp (6 * K ^ 2 * L) := by
          rw [hexp6]
          have hmul := mul_le_mul_of_nonneg_right key (Real.exp_pos (4 * K ^ 2 * L)).le
          have heq2 : (dens / 4) * (Real.exp (2 * K ^ 2 * L) *
              Real.exp (4 * K ^ 2 * L)) =
              (dens * Real.exp (2 * K ^ 2 * L)) * Real.exp (4 * K ^ 2 * L) / 4 := by ring
          rw [heq2]; linarith [hmul]
        exact le_trans hge hY_lb
      exact_mod_cast le_trans hmmin_ub h2exp
    have hγterm : ∀ j, 0 < gamma497 (Q j) (Bf j) := by
      intro j
      show (0 : ℝ) < ((Q j).card : ℝ) /
        ((((pairedBohr s e).dilate (r (a j))).carrier.card : ℕ) : ℝ)
      exact div_pos (Nat.cast_pos.mpr (hQne j).card_pos)
        (Nat.cast_pos.mpr
          ((pairedBohr s e).dilate (r (a j))).carrier_nonempty.card_pos)
    have hγLterm : ∀ j, (gamma497 (Q j) (Bf j))⁻¹ ≤ Lterm := by
      intro j
      have hγlb : dens / 2 ≤ gamma497 (Q j) (Bf j) := hratioQ j
      calc (gamma497 (Q j) (Bf j))⁻¹ ≤ (dens / 2)⁻¹ :=
            (inv_le_inv₀ (hγterm j) (half_pos hdenspos)).mpr hγlb
        _ = 2 / dens := inv_div _ _
        _ ≤ Real.exp L := h2αexp
        _ = Lterm := rfl
    have hpow_term : ((4 * Lterm) ^ k) ^ 3 ≤ (2 : ℝ) ^ (p569 k) :=
      RootNum569.hpow569 hk1
    have hpaircard_nat : Fintype.card (CollisionPair k) ≤ k * k := by
      calc Fintype.card (CollisionPair k) ≤ Fintype.card (Fin k × Fin k) :=
            Fintype.card_le_of_injective (fun p => (p.i, p.j)) (by
              intro p q h
              obtain ⟨pi, pj, ph⟩ := p; obtain ⟨qi, qj, qh⟩ := q
              simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)
        _ = k * k := by rw [Fintype.card_prod, Fintype.card_fin]
    have hγprod_lb : Real.exp (-2 * L * K ^ 2) ≤
        gammaProd438 (fun j => gamma497 (Q j) (Bf j)) := by
      have hγlb : ∀ j, Real.exp (-2 * L) ≤ gamma497 (Q j) (Bf j) := by
        intro j
        have hexpneg_le : Real.exp (-L) ≤ 1 / 2 := by
          have h2le : (2 : ℝ) ≤ Real.exp L :=
            le_trans (by linarith [hL1]) (Real.add_one_le_exp L)
          have h := (inv_le_inv₀ (Real.exp_pos L) (by norm_num : (0 : ℝ) < 2)).mpr h2le
          rw [Real.exp_neg]
          simpa using h
        calc Real.exp (-2 * L) = Real.exp (-L) * Real.exp (-L) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-L) / 2 := by
              have h := mul_le_mul_of_nonneg_left hexpneg_le (Real.exp_pos (-L)).le
              linarith [h]
          _ ≤ dens / 2 := by linarith [hαexp]
          _ ≤ gamma497 (Q j) (Bf j) := hratioQ j
      have hprod : ∏ _p : CollisionPair k, Real.exp (-2 * L) ≤
          ∏ p : CollisionPair k, gamma497 (Q p.j) (Bf p.j) :=
        Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p _ => hγlb p.j)
      rw [Finset.prod_const, Finset.card_univ] at hprod
      have hpow_ge : (Real.exp (-2 * L)) ^ (k ^ 2) ≤
          (Real.exp (-2 * L)) ^ (Fintype.card (CollisionPair k)) :=
        pow_le_pow_of_le_one (Real.exp_pos _).le
          (by rw [Real.exp_le_one_iff]; linarith [hL1])
          (by simpa [pow_two] using hpaircard_nat)
      calc Real.exp (-2 * L * K ^ 2) = (Real.exp (-2 * L)) ^ (k ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast [hKdef]; ring
        _ ≤ (Real.exp (-2 * L)) ^ (Fintype.card (CollisionPair k)) := hpow_ge
        _ ≤ gammaProd438 (fun j => gamma497 (Q j) (Bf j)) := hprod
    have hdom_term : ((Fintype.card (CollisionPair k) : ℕ) : ℝ) / (mmin : ℝ) <
        (1 / (2 : ℝ) ^ k) * gammaProd438 (fun j => gamma497 (Q j) (Bf j)) := by
      have hcastpair : ((Fintype.card (CollisionPair k) : ℕ) : ℝ) ≤ K ^ 2 := by
        calc ((Fintype.card (CollisionPair k) : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ) := by
              exact_mod_cast hpaircard_nat
          _ = K ^ 2 := by rw [hKdef]; push_cast; ring
      have hmminposR : (0 : ℝ) < (mmin : ℝ) := by exact_mod_cast hmminpos
      have hLHSle : ((Fintype.card (CollisionPair k) : ℕ) : ℝ) / (mmin : ℝ) ≤
          K ^ 2 / Real.exp (4 * K ^ 2 * L) := by
        rw [div_le_div_iff₀ hmminposR (Real.exp_pos _)]
        have hmmin_lb : Real.exp (4 * K ^ 2 * L) ≤ (mmin : ℝ) := Nat.le_ceil _
        exact mul_le_mul hcastpair hmmin_lb (Real.exp_pos _).le (by positivity)
      have hRHSge : Real.exp (-2 * L * K ^ 2) / (2 : ℝ) ^ k ≤
          (1 / (2 : ℝ) ^ k) * gammaProd438 (fun j => gamma497 (Q j) (Bf j)) := by
        rw [div_eq_inv_mul, one_div]
        exact mul_le_mul_of_nonneg_left hγprod_lb (by positivity)
      have hlt : K ^ 2 / Real.exp (4 * K ^ 2 * L) <
          Real.exp (-2 * L * K ^ 2) / (2 : ℝ) ^ k := by
        rw [div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hK2le : K ^ 2 ≤ Real.exp (2 * K) := by
          apply (Real.log_le_iff_le_exp (pow_pos hKpos 2)).mp
          rw [Real.log_pow]; push_cast
          have h := Real.log_le_sub_one_of_pos hKpos
          rw [hKdef] at h ⊢; linarith [h]
        have h2kle : (2 : ℝ) ^ k ≤ Real.exp K := by
          apply (Real.log_le_iff_le_exp (by positivity)).mp
          rw [Real.log_pow]
          have hlog2le : Real.log 2 ≤ 1 :=
            le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
          have h := mul_le_mul_of_nonneg_left hlog2le (Nat.cast_nonneg (α := ℝ) k)
          rw [hKdef]; push_cast; push_cast at h; linarith [h]
        have hprodle : K ^ 2 * (2 : ℝ) ^ k ≤ Real.exp (2 * K) * Real.exp K :=
          mul_le_mul hK2le h2kle (by positivity) (Real.exp_pos _).le
        have hexpadd : Real.exp (2 * K) * Real.exp K = Real.exp (3 * K) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3lt : (3 : ℝ) * K < 2 * L * K ^ 2 := by
          have h1 : K ^ 2 ≤ L * K ^ 2 := le_mul_of_one_le_left (by positivity) hL1
          have h2 : (9216 : ℝ) * K ≤ K ^ 2 := by
            calc (9216 : ℝ) * K ≤ K * K :=
                  mul_le_mul_of_nonneg_right hK9216 hKpos.le
              _ = K ^ 2 := by ring
          nlinarith only [h1, h2, hKpos]
        have heq : Real.exp (-2 * L * K ^ 2) * Real.exp (4 * K ^ 2 * L) =
            Real.exp (2 * L * K ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        calc K ^ 2 * (2 : ℝ) ^ k ≤ Real.exp (2 * K) * Real.exp K := hprodle
          _ = Real.exp (3 * K) := hexpadd
          _ < Real.exp (2 * L * K ^ 2) := Real.exp_lt_exp.mpr h3lt
      exact lt_of_le_of_lt hLHSle (lt_of_lt_of_le hlt hRHSge)
    have finish_lift : ∀ (t' : LocalConfigurationSet (ZMod N)) (a : ZMod N),
        (∀ z ∈ t'.points, z + a ∈ s.points) →
        (1 + 1 / (100000 * d0)) * dens ≤ t'.density →
        (-Real.log (t'.radius : ℝ) ≤ -Real.log (s.radius : ℝ) + 10 ^ 6 * K * H) →
        ∀ Δ : Finset (AddCharacter (ZMod N)), Δ.card ≤ Nat.ceil (DeltaMax569 k) →
        (∀ f ∈ t'.ambient.frequencies, f ∈ Δ ∨
          ∃ z ∈ s.ambient.frequencies, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧
            f = ((frequencyPerm e) ^ j) z) →
        (∃ t' : LocalConfigurationSet (ZMod N), ∃ a,
          (∀ z ∈ t'.points, z + a ∈ s.points) ∧
          (1 + 1 / (100000 * d0)) * s.density ≤ t'.density ∧
          (-Real.log (t'.radius : ℝ) ≤ -Real.log (s.radius : ℝ) +
            10 ^ 6 * (k : ℝ) * H569 k) ∧
          ∃ seeds', seeds'.card ≤ seeds.card + Nat.ceil (DeltaMax569 k) ∧
            RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) (t + 1)
              seeds' t'.ambient.frequencies) := by
      intro t' a hemb hden hrad Δ hΔcard hfreq
      obtain ⟨seeds', hcard', hcov'⟩ := RootOrbit569.advance hc hfreq
      exact ⟨t', a, hemb, hden, hrad, seeds',
        le_trans hcard' (Nat.add_le_add_left hΔcard _), hcov'⟩
    obtain hterm := RootTerminal569.terminal569 (k := k) (by omega) V Q Bf hVne
      s.points x (fun i => hVemb i) (fun i => hQemb i) hmminpos hsize_term
      hLterm1 (RootNum569.p569_ge_two hk1) (RootNum569.p569_even k) hpow_term
      hγterm hγLterm hdom_term
    rcases hterm with hFound | hBad | hGrid
    · exact Or.inl hFound
    · obtain ⟨i, j, hij, Y, C, hYKept, hCsub, hCne, hCcard, hCdisc⟩ := hBad
      set Dsrc : BohrSet (ZMod N) := (pairedBohr s e).dilate (r (a i)) with hDsrcdef
      set Btgt : BohrSet (ZMod N) := (pairedBohr s e).dilate (r (a j)) with hBtgtdef
      obtain ⟨Umix, Vmix, hUmixreg, hVmixreg, hUmixfreq, hVmixfreq, hδ4, hUmixsub,
        hVmixsub, hδσ, hVmixU, hmixw⟩ :=
        BohrSet.mixing_windows Dsrc
      set δm : ℝ≥0 := 1 / (400 * ((max (pairedBohr s e).rank 1 : ℕ) : ℝ≥0)) with hδmdef
      have hδmpos : 0 < δm := by
        rw [hδmdef]; positivity
      have hδR : (δm : ℝ) = 1 / (400 * Rp) := by
        rw [hδmdef]; push_cast
        rw [hRpdef, hRpNdef, Nat.cast_max, Nat.cast_one]
      have hδmle1 : δm ≤ 1 := by
        rw [← NNReal.coe_le_coe, hδR]
        simp only [NNReal.coe_one]
        rw [div_le_one (by positivity : (0 : ℝ) < 400 * Rp)]
        nlinarith only [hRp1]
      set ρnn : ℝ≥0 := (δm / 2) ^ 2 * (r (a i) * s.radius) with hρdef
      have hρpos : 0 < ρnn := by
        rw [hρdef]
        exact mul_pos (pow_pos (half_pos hδmpos) _) (mul_pos (hri_a_pos i) s.radius_pos)
      have hρle1 : ρnn ≤ 1 := by
        rw [hρdef]
        have hδhalf : δm / 2 ≤ 1 := by
          rw [div_le_one (by norm_num : (0 : ℝ≥0) < 2)]; linarith [hδmle1]
        exact mul_le_one₀ (pow_le_one₀ zero_le hδhalf) zero_le
          (mul_le_one₀ (hri_a_le1 i) zero_le s.radius_le_one)
      have hwidthρ : ∀ γ ∈ Vmix.frequencies, ρnn ≤ Vmix.width γ := by
        intro γ hγ
        have h := hmixw γ
        have hδeq : (1 / (400 * ((max Dsrc.rank 1 : ℕ) : ℝ≥0))) = δm := rfl
        rw [hδeq] at h
        have hw : Dsrc.width γ = r (a i) * s.radius := rfl
        rw [hw] at h
        exact h
      have hVfreq' : Vmix.frequencies = (pairedBohr s e).frequencies := by
        rw [hVmixfreq]; simp [hDsrcdef]
      have hVmixrank : Vmix.rank = (pairedBohr s e).rank := by
        unfold BohrSet.rank; rw [hVfreq']
      have hBtgtcardpos : (0 : ℝ) < ((Btgt.carrier.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr Btgt.carrier_nonempty.card_pos
      have hfac0 : (1 : ℝ) / 2 ≤ 1 - 1 / (10000 * d0) := hfac_half
      have hYcard_ge : (1 - 1 / (10000 * d0)) * (dens - 8 * η) *
          ((Btgt.carrier.card : ℕ) : ℝ) ≤ (Y.card : ℝ) := by
        have hVlb : (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ) ≤ ((V j).card : ℝ) := by
          have h := (abs_le.mp (hVQ j).2.2.2.2.1).1; dsimp only at h
          have hratio : dens - 8 * η ≤ ((V j).card : ℝ) /
              ((((pairedBohr s e).dilate (r (a j))).carrier.card : ℕ) : ℝ) := by linarith [h]
          exact (le_div_iff₀ hBtgtcardpos).mp hratio
        calc (1 - 1 / (10000 * d0)) * (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ)
            = (1 - 1 / (10000 * d0)) * ((dens - 8 * η) *
                ((Btgt.carrier.card : ℕ) : ℝ)) := by ring
          _ ≤ (1 - 1 / (10000 * d0)) * ((V j).card : ℝ) :=
              mul_le_mul_of_nonneg_left hVlb (by linarith [hfac0])
          _ ≤ (Y.card : ℝ) := hYKept.2.2
      have hprod_ge : dens * (1 - 18 / (100000 * d0)) ≤
          (1 - 1 / (10000 * d0)) * (dens - 8 * η) := by
        have heq : dens - 8 * η = dens * (1 - 8 / (100000 * d0)) := by
          rw [hηdef]; ring
        have hab : (0 : ℝ) ≤ (1 / (10000 * d0)) * (8 / (100000 * d0)) := by positivity
        have h10 : (1 : ℝ) / (10000 * d0) = 10 / (100000 * d0) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring
        have heq2 : (1 - 1 / (10000 * d0)) * (dens * (1 - 8 / (100000 * d0))) =
            dens * (1 - 18 / (100000 * d0)) +
              dens * ((1 / (10000 * d0)) * (8 / (100000 * d0))) := by
          rw [h10]; ring
        rw [heq, heq2]; linarith [mul_nonneg hdenspos.le hab]
      have hYratio_sharp : dens * (1 - 18 / (100000 * d0)) ≤
          (Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hBtgtcardpos]
        calc dens * (1 - 18 / (100000 * d0)) * ((Btgt.carrier.card : ℕ) : ℝ)
            ≤ ((1 - 1 / (10000 * d0)) * (dens - 8 * η)) *
                ((Btgt.carrier.card : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hprod_ge hBtgtcardpos.le
          _ = (1 - 1 / (10000 * d0)) * (dens - 8 * η) *
                ((Btgt.carrier.card : ℕ) : ℝ) := by ring
          _ ≤ (Y.card : ℝ) := hYcard_ge
      have hQratio_sharp : dens * (1 - 8 / (100000 * d0)) ≤
          ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
        have h := (abs_le.mp (hVQ j).2.2.2.2.2).1; dsimp only at h
        have heq : dens - 8 * η = dens * (1 - 8 / (100000 * d0)) := by
          rw [hηdef]; ring
        rw [← div_eq_mul_inv, le_div_iff₀ hBtgtcardpos]
        calc dens * (1 - 8 / (100000 * d0)) * ((Btgt.carrier.card : ℕ) : ℝ)
            = (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ) := by rw [← heq]
          _ ≤ ((Q j).card : ℝ) :=
              (le_div_iff₀ hBtgtcardpos).mp (by linarith [h] :
                dens - 8 * η ≤ ((Q j).card : ℝ) /
                  ((((pairedBohr s e).dilate (r (a j))).carrier.card : ℕ) : ℝ))
      have hτ_row : lam569 hOdd s k ≤ 1 / (100 * ((max Btgt.rank 1 : ℕ) : ℝ≥0)) := by
        have hmaxB : ((max Btgt.rank 1 : ℕ) : ℝ) = Rp := rfl
        rw [← NNReal.coe_le_coe, hcoe_lam]
        simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
          NNReal.coe_natCast, hmaxB]
        rw [hlamrdef]
        have hcoeff : (100 : ℝ) ≤ 10 ^ 9 * d0 := by nlinarith only [hd0ge1]
        have key : dens * (100 * Rp) ≤ (10 ^ 9 * d0) * Rp := by
          calc dens * (100 * Rp) ≤ 1 * (100 * Rp) :=
                mul_le_mul_of_nonneg_right hdensle1 (by positivity)
            _ ≤ (10 ^ 9 * d0) * Rp := by
                simpa using mul_le_mul_of_nonneg_right hcoeff hRpos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [key]
      have hDB : Dsrc.carrier ⊆ (Btgt.dilate (lam569 hOdd s k)).carrier := by
        have hle : r (a i) ≤ lam569 hOdd s k * r (a j) :=
          hrmono (a i) (a j) (a.lt_iff_lt.mpr hij)
        have heq : Btgt.dilate (lam569 hOdd s k) =
            (pairedBohr s e).dilate (lam569 hOdd s k * r (a j)) :=
          BohrSet.dilate_dilate _ _ _
        rw [heq]
        exact BohrSet.carrier_mono hle
      have hδ_row : 4 * δm ≤ 1 / (100 * ((max Dsrc.rank 1 : ℕ) : ℝ≥0)) := hδ4
      have hdens_row : ∀ E ∈ [Q j, Y], (dens / 2) * ((Btgt.carrier.card : ℕ) : ℝ) ≤
          (E.card : ℝ) := by
        intro E hE
        obtain rfl | rfl : E = Q j ∨ E = Y := by simpa using hE
        · exact (le_div_iff₀ hBtgtcardpos).mp (hratioQ j)
        · have hge : dens / 2 ≤ dens * (1 - 18 / (100000 * d0)) := by
            have hfac18 : (18 : ℝ) / (100000 * d0) ≤ 1 / 2 :=
              div_const_le_half hd0ge1 (by norm_num)
            calc dens / 2 = dens * (1 / 2) := by ring
              _ ≤ dens * (1 - 18 / (100000 * d0)) :=
                  mul_le_mul_of_nonneg_left (by linarith [hfac18]) hdenspos.le
          have h := le_trans hge hYratio_sharp
          rw [← div_eq_mul_inv] at h
          exact (le_div_iff₀ hBtgtcardpos).mp h
      have hsmall_row : 200 * ((max Btgt.rank 1 : ℕ) : ℝ) *
            ((lam569 hOdd s k : ℝ≥0) : ℝ) ≤ eps497 k * (dens / 2) / 100 := by
        have hmaxB : ((max Btgt.rank 1 : ℕ) : ℝ) = Rp := rfl
        have heps : eps497 k = 1 / d0 := rfl
        rw [hcoe_lam, hmaxB, heps, hlamrdef]
        have heq200 : 200 * Rp * (dens / (10 ^ 9 * d0 * Rp)) =
            dens / (5000000 * d0) := by
          field_simp [hRpos.ne', hd0pos.ne']
          norm_num
        rw [heq200]
        have heqR : (1 / d0) * (dens / 2) / 100 = dens / (200 * d0) := by
          field_simp [hd0pos.ne']
          norm_num
        rw [heqR]
        exact div_le_div_of_nonneg_left hdenspos.le (by positivity)
          (by nlinarith only [hd0pos])
      obtain ⟨E, hEmem, p', hp'bound, hGain⟩ :=
        RootRow569.row_gain569 Btgt Dsrc Umix Vmix
        (hrspec (a j)).2.2 (hrspec (a i)).2.2 hUmixreg hVmixreg (Q j) Y C
        (hQne j) hYKept.2.1 hCne (hQsub j)
        (hYKept.1.trans (hVsub j)) (hCsub.trans (hVsub i))
        (lam569 hOdd s k) δm δm hτ_row hDB hδ_row hUmixsub hVmixsub hδσ hVmixU
        (Erdos787Analytic.Sub562Rowcarrier.eps497_pos497 hkpos)
        (Erdos787Analytic.Sub562Rowcarrier.eps497_lt_one497 hk1).le
        (half_pos hdenspos) (by linarith [hdensle1] : dens / 2 ≤ 1)
        hdens_row hsmall_row ρnn hρle1 hwidthρ (fun x hx => hCdisc x hx)
      have hEcases : E = Q j ∨ E = Y := by simpa using hEmem
      set aE : ℝ := (E.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ with haEdef
      set νnn : ℝ≥0 := ((eps497 k / 16) * ((Btgt.carrier.card : ℝ))⁻¹ *
        Real.sqrt ((E.card : ℝ) * (E.card : ℝ)) / 64).toNNReal with hνdef
      set dnn : ℕ := momentRankBudget aE aE (eps497 k / 16) p'
        (smoothingLength (νnn : ℝ)) with hdnndef
      have hGain' : RootIncrement569.Gain E Vmix (eps497 k / 16)
          ((Btgt.carrier.card : ℝ))⁻¹ ρnn νnn dnn 1 := hGain
      have hp'bound' : (p' : ℝ) ≤ 8 * Real.log (32 / (eps497 k / 16)) / (eps497 k / 16) +
          8 * (2 + Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) /
            ((C.card : ℕ) : ℝ)) / Real.log (5 / 4)) / eps497 k := hp'bound
      have he1 : eps497 k = 1 / d0 := rfl
      have hepsRowval : epsRow569 k = 1 / (16 * d0) := rfl
      have hepsRow : eps497 k / 16 = epsRow569 k := by
        rw [he1, hepsRowval]; field_simp [hd0pos.ne']
      have haE_lb : dens / 2 ≤ aE := by
        rcases hEcases with rfl | rfl
        · rw [haEdef, ← div_eq_mul_inv]; exact hratioQ j
        · rw [haEdef]
          have hge : dens / 2 ≤ dens * (1 - 18 / (100000 * d0)) := by
            have hfac18 : (18 : ℝ) / (100000 * d0) ≤ 1 / 2 :=
              div_const_le_half hd0ge1 (by norm_num)
            calc dens / 2 = dens * (1 / 2) := by ring
              _ ≤ dens * (1 - 18 / (100000 * d0)) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hfac18]) hdenspos.le
          exact le_trans hge hYratio_sharp
      have haE_ub : aE ≤ 1 := by
        rw [haEdef, ← div_eq_mul_inv, div_le_one hBtgtcardpos]
        rcases hEcases with rfl | rfl
        · exact_mod_cast Finset.card_le_card (hQsub j)
        · exact_mod_cast Finset.card_le_card (hYKept.1.trans (hVsub j))
      have haEpos : 0 < aE := lt_of_lt_of_le (half_pos hdenspos) haE_lb
      have hlogaE : Real.log aE⁻¹ ≤ L := by
        calc Real.log aE⁻¹ ≤ Real.log (2 / dens) := by
              apply Real.log_le_log (inv_pos.mpr haEpos)
              calc aE⁻¹ ≤ (dens / 2)⁻¹ :=
                    (inv_le_inv₀ haEpos (half_pos hdenspos)).mpr haE_lb
                _ = 2 / dens := inv_div _ _
          _ ≤ L := h2αlog
      have hνR : (νnn : ℝ) = epsRow569 k * aE / 64 := by
        have hnn : (0 : ℝ) ≤ (eps497 k / 16) * ((Btgt.carrier.card : ℝ))⁻¹ *
            Real.sqrt ((E.card : ℝ) * (E.card : ℝ)) / 64 :=
          div_nonneg (mul_nonneg (mul_nonneg
            (div_nonneg (Erdos787Analytic.Sub562Rowcarrier.eps497_pos497 hkpos).le
              (by norm_num)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (Real.sqrt_nonneg _)) (by norm_num)
        rw [hνdef, Real.coe_toNNReal _ hnn, hepsRow,
          Real.sqrt_mul_self (Nat.cast_nonneg _), haEdef]; ring
      have hνposR : (0 : ℝ) < (νnn : ℝ) := by
        rw [hνR]; exact div_pos (mul_pos (epsRow569_pos hk1) haEpos) (by norm_num)
      have hνpos : 0 < νnn := by exact_mod_cast hνposR
      have hνle1 : (νnn : ℝ) ≤ 1 := by
        rw [hνR]
        have h := mul_le_one₀ (epsRow569_le_one hk1) haEpos.le haE_ub
        linarith only [h]
      have hrRpos : 0 < smoothingLength (νnn : ℝ) :=
        Nat.pos_of_ne_zero (smoothingLength_spec hνposR hνle1).1
      have hrRle : (smoothingLength (νnn : ℝ) : ℝ) ≤ 10 ^ 5 * H := by
        have hνeq2 : νnn = ((epsRow569 k) * Real.sqrt (aE * aE) / 64).toNNReal := by
          rw [hνdef]; congr 1
          rw [hepsRow, Real.sqrt_mul_self (Nat.cast_nonneg _),
            Real.sqrt_mul_self haEpos.le, haEdef]; ring
        rw [hνeq2]
        exact RootNum569.smooth_Row hk1 haEpos haE_ub haEpos haE_ub hlogaE hlogaE
      have hlog32e : Real.log (32 / (eps497 k / 16)) ≤ 30 * H := by
        have heq : 32 / (eps497 k / 16) = 512 * d0 := by
          rw [he1]; exact eq_32_div hd0pos.ne'
        rw [heq, Real.log_mul (by norm_num) hd0pos.ne']
        have h512 : Real.log 512 ≤ 7 := by
          have h := log_le_pow2 (by norm_num) (show (512 : ℝ) ≤ 2 ^ 9 by norm_num)
          push_cast at h; linarith only [h]
        linarith only [h512, hlogd0, hH1]
      have hDsrcpos : (0 : ℝ) < ((Dsrc.carrier.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr Dsrc.carrier_nonempty.card_pos
      have hlogratio : Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) /
          ((C.card : ℕ) : ℝ)) ≤ 4100 * H := by
        have hVge : (dens / 2) * ((Dsrc.carrier.card : ℕ) : ℝ) ≤ ((V i).card : ℝ) :=
          (le_div_iff₀ hDsrcpos).mp (hratioV i)
        have hCge2 : dens * ((Dsrc.carrier.card : ℕ) : ℝ) / (20000 * d0 * K) ≤
            ((C.card : ℕ) : ℝ) := by
          calc dens * ((Dsrc.carrier.card : ℕ) : ℝ) / (20000 * d0 * K)
              = (1 / (10000 * d0 * K)) * ((dens / 2) *
                  ((Dsrc.carrier.card : ℕ) : ℝ)) :=
                eq_dens_div_20000 hd0pos.ne' hKpos.ne'
            _ ≤ (1 / (10000 * d0 * K)) * ((V i).card : ℝ) :=
                mul_le_mul_of_nonneg_left hVge (by positivity)
            _ ≤ ((C.card : ℕ) : ℝ) := hCcard
        have hratio_le : 2 * ((Dsrc.carrier.card : ℕ) : ℝ) / ((C.card : ℕ) : ℝ) ≤
            40000 * d0 * K / dens := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hCne.card_pos)]
          have hmul := mul_le_mul_of_nonneg_left hCge2
            (show (0 : ℝ) ≤ 40000 * d0 * K / dens by positivity)
          have heq : (40000 * d0 * K / dens) *
              (dens * ((Dsrc.carrier.card : ℕ) : ℝ) / (20000 * d0 * K)) =
              2 * ((Dsrc.carrier.card : ℕ) : ℝ) :=
            eq_mul_ratio_40000 hdenspos.ne' hd0pos.ne' hKpos.ne'
          rw [heq] at hmul; exact hmul
        calc Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) / ((C.card : ℕ) : ℝ))
            ≤ Real.log (40000 * d0 * K / dens) :=
              Real.log_le_log
                (div_pos (mul_pos (by norm_num) hDsrcpos)
                  (Nat.cast_pos.mpr hCne.card_pos)) hratio_le
          _ = Real.log 40000 + Real.log d0 + Real.log K + Real.log dens⁻¹ := by
              rw [Real.log_div (mul_pos (mul_pos (by norm_num) hd0pos) hKpos).ne'
                  hdenspos.ne',
                Real.log_mul (mul_pos (by norm_num) hd0pos).ne' hKpos.ne',
                Real.log_mul (by norm_num) hd0pos.ne']
              linarith only [hinvlog]
          _ ≤ 4100 * H := by linarith only [hlog40000, hlogd0, hlogKleH, hlogαinv, hH1]
      have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        by_contra hlt; push_neg at hlt
        have hpow : (5 / 4 : ℝ) ^ 5 < (Real.exp (1 / 5)) ^ 5 :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        have h5 : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
        rw [h5] at hpow
        have h54 : (3125 / 1024 : ℝ) ≤ (5 / 4 : ℝ) ^ 5 := by norm_num
        have hexp1 : Real.exp 1 ≤ 28 / 10 :=
          le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))
        have h28 : (28 : ℝ) / 10 < 3125 / 1024 := by norm_num
        linarith only [hpow, h54, hexp1, h28]
      have ht1 : 8 * Real.log (32 / (eps497 k / 16)) / (eps497 k / 16) ≤
          10 ^ 8 * K ^ 2 * H := by
        have heinv : (eps497 k / 16)⁻¹ = 16 * d0 := by
          rw [he1]; exact eq_inv_div16 hd0pos.ne'
        rw [div_eq_mul_inv, heinv]
        calc 8 * Real.log (32 / (eps497 k / 16)) * (16 * d0)
            ≤ 8 * (30 * H) * (16 * d0) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hlog32e (by norm_num)
          _ = 3840 * 9216 * (K ^ 2 * H) := by rw [hd0val]; ring
          _ ≤ 10 ^ 8 * (K ^ 2 * H) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 10 ^ 8 * K ^ 2 * H := by ring
      have ht2 : 8 * (2 + Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) /
            ((C.card : ℕ) : ℝ)) / Real.log (5 / 4)) / eps497 k ≤
          19 * 10 ^ 8 * K ^ 2 * H := by
        have heinv2 : (eps497 k)⁻¹ = d0 := by
          rw [he1, inv_div, div_one]
        have hlog54pos : (0 : ℝ) < Real.log (5 / 4) :=
          lt_of_lt_of_le (by norm_num) hlog54
        have hdivle : Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) /
            ((C.card : ℕ) : ℝ)) / Real.log (5 / 4) ≤ 20500 * H := by
          rw [div_le_iff₀ hlog54pos]
          calc Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) / ((C.card : ℕ) : ℝ))
              ≤ 4100 * H := hlogratio
            _ ≤ 20500 * H * Real.log (5 / 4) := by
                have h := mul_le_mul_of_nonneg_left hlog54
                  (show (0 : ℝ) ≤ 20500 * H by positivity)
                have heq : (20500 * H) * (1 / 5 : ℝ) = 4100 * H := by ring
                linarith only [h, heq]
        rw [div_eq_mul_inv, heinv2]
        calc 8 * (2 + Real.log (2 * ((Dsrc.carrier.card : ℕ) : ℝ) /
                ((C.card : ℕ) : ℝ)) / Real.log (5 / 4)) * d0
            ≤ 8 * (2 + 20500 * H) * d0 := by
              apply mul_le_mul_of_nonneg_right _ hd0pos.le
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              linarith only [hdivle]
          _ ≤ 8 * (20502 * H) * d0 := by
              apply mul_le_mul_of_nonneg_right _ hd0pos.le
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              linarith only [hH1]
          _ = 8 * 20502 * 9216 * (K ^ 2 * H) := by rw [hd0val]; ring
          _ ≤ 19 * 10 ^ 8 * (K ^ 2 * H) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 19 * 10 ^ 8 * K ^ 2 * H := by ring
      have hp'le2 : (p' : ℝ) ≤ 2 * 10 ^ 9 * K ^ 2 * H := by
        have h := le_trans hp'bound' (add_le_add ht1 ht2)
        linarith only [h]
      have hratio_le : (smoothingLength (νnn : ℝ) : ℝ) / epsRow569 k ≤
          2 * 10 ^ 10 * K ^ 2 * H := by
        have hd0569val : d0569 k = 9216 * K ^ 2 := rfl
        rw [div_eq_mul_inv, RootNum569.epsRow569_inv]
        calc (smoothingLength (νnn : ℝ) : ℝ) * (16 * d0569 k)
            ≤ (10 ^ 5 * H) * (16 * d0569 k) :=
              mul_le_mul_of_nonneg_right hrRle (by positivity)
          _ = 10 ^ 5 * 16 * 9216 * (K ^ 2 * H) := by rw [hd0569val]; ring
          _ ≤ 2 * 10 ^ 10 * (K ^ 2 * H) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2 * 10 ^ 10 * K ^ 2 * H := by ring
      have hdnn_le : (dnn : ℝ) ≤ DeltaMax569 k := by
        have hΔeq : (10 : ℝ) ^ 62 * (K ^ 8 * H ^ 6) = DeltaMax569 k := by
          rw [RootNum569.DeltaMax569_eq, hKdef, hHdef]
        by_cases hp0 : p' = 0
        · have h := Erdos787Beker.momentRankBudget_le (a := 1) (b := 1)
            (ε := epsRow569 k) (L₁ := 1) (L₂ := 1) zero_lt_one le_rfl zero_lt_one le_rfl
            (epsRow569_pos hk1) (epsRow569_le_one hk1) le_rfl le_rfl (by simp) (by simp)
            (p := 1) (r := smoothingLength (νnn : ℝ)) one_pos hrRpos
          rw [hdnndef, hepsRow, hp0, RootNum569.momentRankBudget_zero_eq]
          calc (momentRankBudget 1 1 (epsRow569 k) 1 (smoothingLength (νnn : ℝ)) : ℝ)
              ≤ 10 ^ 9 * ((smoothingLength (νnn : ℝ) : ℝ) / epsRow569 k) ^ 2 *
                  ((1 : ℕ) : ℝ) ^ 2 * 1 * 1 := h
            _ ≤ 10 ^ 9 * (2 * 10 ^ 10 * K ^ 2 * H) ^ 2 * 1 * 1 * 1 := by
                have hpow2 := pow_le_pow_left₀
                  (div_nonneg (Nat.cast_nonneg _) (epsRow569_pos hk1).le) hratio_le 2
                have hmul2 := mul_le_mul_of_nonneg_left hpow2
                  (show (0 : ℝ) ≤ 10 ^ 9 by norm_num)
                simpa only [Nat.cast_one, one_pow, mul_one] using hmul2
            _ = 4 * 10 ^ 29 * (K ^ 4 * H ^ 2) := by ring
            _ ≤ 10 ^ 62 * (K ^ 8 * H ^ 6) :=
                mul_le_mul (by norm_num) (mono569 hK1 hH1 (by norm_num) (by norm_num))
                  (by positivity) (by norm_num)
            _ = DeltaMax569 k := hΔeq
        · have h := Erdos787Beker.momentRankBudget_le (a := aE) (b := aE)
            (ε := epsRow569 k) (L₁ := L) (L₂ := L) haEpos haE_ub haEpos haE_ub
            (epsRow569_pos hk1) (epsRow569_le_one hk1) hL1 hL1 hlogaE hlogaE
            (Nat.pos_of_ne_zero hp0) hrRpos (p := p') (r := smoothingLength (νnn : ℝ))
          rw [hdnndef, hepsRow]
          calc (momentRankBudget aE aE (epsRow569 k) p' (smoothingLength (νnn : ℝ)) : ℝ)
              ≤ 10 ^ 9 * ((smoothingLength (νnn : ℝ) : ℝ) / epsRow569 k) ^ 2 *
                  (p' : ℝ) ^ 2 * L * L := h
            _ ≤ 10 ^ 9 * (2 * 10 ^ 10 * K ^ 2 * H) ^ 2 * (2 * 10 ^ 9 * K ^ 2 * H) ^ 2 *
                  (4000 * H) * (4000 * H) := by
                have hrr : ((smoothingLength (νnn : ℝ) : ℝ) / epsRow569 k) ^ 2 ≤
                    (2 * 10 ^ 10 * K ^ 2 * H) ^ 2 :=
                  pow_le_pow_left₀
                    (div_nonneg (Nat.cast_nonneg _) (epsRow569_pos hk1).le) hratio_le 2
                have hpp : (p' : ℝ) ^ 2 ≤ (2 * 10 ^ 9 * K ^ 2 * H) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hp'le2 2
                have hLL : L ≤ 4000 * H := le_of_eq hLval
                have ha1 := mul_le_mul_of_nonneg_left hrr
                  (show (0 : ℝ) ≤ 10 ^ 9 by norm_num)
                have ha2 := mul_le_mul ha1 hpp (sq_nonneg _)
                  (mul_nonneg (by norm_num) (sq_nonneg _))
                have ha3 := mul_le_mul ha2 hLL hLpos.le
                  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
                exact mul_le_mul ha3 hLL hLpos.le
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
                    (sq_nonneg _)) (mul_nonneg (by norm_num) hHpos.le))
            _ = 256 * 10 ^ 53 * (K ^ 8 * H ^ 6) := by ring
            _ ≤ 10 ^ 62 * (K ^ 8 * H ^ 6) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = DeltaMax569 k := hΔeq
      have hdnncard : dnn ≤ Nat.ceil (DeltaMax569 k) := by
        exact_mod_cast le_trans hdnn_le (Nat.le_ceil (DeltaMax569 k))
      have hEne : E.Nonempty := by
        rcases hEcases with rfl | rfl
        · exact hQne j
        · exact hYKept.2.1
      have hAemb : (∀ y ∈ E, y + x ∈ s.points) ∨
          (∀ y ∈ E, e.symm y + x ∈ s.points) := by
        rcases hEcases with rfl | rfl
        · exact Or.inr (fun y hy => hQsymm j y hy)
        · exact Or.inl (fun y hy => by
            rw [add_comm]; exact hVemb j y (hYKept.1 hy))
      have hd_lift : (1 - (eps497 k / 16) / 8) * dens ≤
          (E.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
        have hsharp : dens * (1 - 18 / (100000 * d0)) ≤
            (E.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
          rcases hEcases with rfl | rfl
          · have hle8 : (8 : ℝ) / (100000 * d0) ≤ 18 / (100000 * d0) :=
              (div_le_div_iff_of_pos_right (by positivity)).mpr (by norm_num)
            exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hle8]) hdenspos.le)
              hQratio_sharp
          · exact hYratio_sharp
        calc (1 - (eps497 k / 16) / 8) * dens = dens * (1 - 1 / (128 * d0)) := by
              rw [he1]; exact eq_one_sub_eps8 hd0pos.ne'
          _ ≤ dens * (1 - 18 / (100000 * d0)) := by
              apply mul_le_mul_of_nonneg_left _ hdenspos.le
              have hfac18 : (18 : ℝ) / (100000 * d0) ≤ 1 / (128 * d0) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                calc (18 : ℝ) * (128 * d0) = 2304 * d0 := by ring
                  _ ≤ 100000 * d0 :=
                      mul_le_mul_of_nonneg_right (by norm_num) hd0pos.le
                  _ = 1 * (100000 * d0) := (one_mul _).symm
              linarith only [hfac18]
          _ ≤ (E.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := hsharp
      obtain ⟨t', hemb, hdensgain, hradgain, Δfresh, hΔcard, hfreqfresh⟩ :=
        RootRow569.lift569 s e Btgt Vmix hVfreq' E hEne x hAemb
          (div_pos (Erdos787Analytic.Sub562Rowcarrier.eps497_pos497 hkpos) (by norm_num))
          (by have h := (Erdos787Analytic.Sub562Rowcarrier.eps497_lt_one497 hk1).le
              linarith only [h])
          hd_lift hρpos hνpos (by norm_num) hGain'
      obtain ⟨a_lift, hemb'⟩ := hemb
      have hdens_goal : (1 + 1 / (100000 * d0)) * dens ≤ t'.density := by
        have hfactor : (1 : ℝ) + 1 / (100000 * d0) ≤ 1 + (eps497 k / 16) / 4 := by
          have he2 : (epsRow569 k) / 4 = 1 / (64 * d0) := by
            rw [hepsRowval]; exact eq_one_div16_div4 hd0pos.ne'
          have hdiv : (1 : ℝ) / (100000 * d0) ≤ (epsRow569 k) / 4 := by
            rw [he2]
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 100000) hd0pos.le)
          rw [hepsRow]; linarith only [hdiv]
        exact le_trans (mul_le_mul_of_nonneg_right hfactor hdenspos.le) hdensgain
      have hρlog : -Real.log (ρnn : ℝ) ≤ -Real.log (s.radius : ℝ) + 9600 * K * H := by
        have hρR : (ρnn : ℝ) = ((δm : ℝ) / 2) ^ 2 * ((r (a i) : ℝ≥0) : ℝ) *
            ((s.radius : ℝ≥0) : ℝ) := by
          rw [hρdef]; push_cast; ring
        have hδposR : (0 : ℝ) < (δm : ℝ) := by rw [hδR]; positivity
        have hlogδ : -Real.log (δm : ℝ) = Real.log (400 * Rp) := by
          rw [hδR, Real.log_div one_ne_zero (mul_pos (by norm_num) hRpos).ne',
            Real.log_one, zero_sub, neg_neg]
        have hlog400Rp : Real.log (400 * Rp) ≤ 7 + 284 * H := by
          rw [Real.log_mul (by norm_num) hRpos.ne']; linarith only [hlog400, hlogRp]
        have hlog2le1 : Real.log 2 ≤ 1 :=
          le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
        have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
        have hriR : (0 : ℝ) < ((r (a i) : ℝ≥0) : ℝ) := by exact_mod_cast hri_a_pos i
        have hsradR : (0 : ℝ) < ((s.radius : ℝ≥0) : ℝ) := by exact_mod_cast s.radius_pos
        rw [hρR, Real.log_mul (mul_pos (pow_pos (half_pos hδposR) 2) hriR).ne'
          hsradR.ne', Real.log_mul (pow_pos (half_pos hδposR) 2).ne' hriR.ne',
          Real.log_pow, Real.log_div hδposR.ne' (by norm_num)]
        push_cast
        linarith only [hlogδ, hlog400Rp, hlogri (a i), hlog2le1, hKHle,
            one_le_mul_of_one_le_of_one_le hK1 hH1]
      have hνlog : -Real.log (νnn : ℝ) ≤ 4100 * H := by
        have hνlb : dens / (2048 * d0) ≤ (νnn : ℝ) := by
          rw [hνR]
          have h1 : epsRow569 k * (dens / 2) / 64 ≤ epsRow569 k * aE / 64 :=
            (div_le_div_iff_of_pos_right (by norm_num)).mpr
              (mul_le_mul_of_nonneg_left haE_lb (epsRow569_pos hk1).le)
          have heq : epsRow569 k * (dens / 2) / 64 = dens / (2048 * d0) := by
            rw [hepsRowval]; exact eq_epsRow_mul hd0pos.ne'
          rw [heq] at h1; exact h1
        calc -Real.log (νnn : ℝ) ≤ -Real.log (dens / (2048 * d0)) :=
              neg_le_neg (Real.log_le_log
                (div_pos hdenspos (mul_pos (by norm_num) hd0pos)) hνlb)
          _ = Real.log 2048 + Real.log d0 + Real.log dens⁻¹ := by
              rw [Real.log_div hdenspos.ne' (mul_pos (by norm_num) hd0pos).ne',
                Real.log_mul (by norm_num) hd0pos.ne']
              linarith only [hinvlog]
          _ ≤ 4100 * H := by
              have h2048 : Real.log 2048 ≤ 8 := by
                have h := log_le_pow2 (by norm_num) (show (2048 : ℝ) ≤ 2 ^ 11 by norm_num)
                push_cast at h; linarith only [h]
              linarith only [h2048, hlogd0, hlogαinv, hH1]
      have hlogd2 : Real.log (2 * (dnn : ℝ) + 1) ≤ 200 * H := by
        have hΔpos : (0 : ℝ) < DeltaMax569 k := lt_of_lt_of_le zero_lt_one hΔge1
        have hlog3le : Real.log 3 ≤ 2 := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith only [h]
        calc Real.log (2 * (dnn : ℝ) + 1) ≤ Real.log (3 * DeltaMax569 k) :=
              Real.log_le_log (by positivity) (by linarith only [hdnn_le, hΔge1])
          _ = Real.log 3 + Real.log (DeltaMax569 k) :=
              Real.log_mul (by norm_num) hΔpos.ne'
          _ ≤ 200 * H := by linarith only [hlog3le, hlogΔ, hH1]
      have hcast_rad : (ρnn : ℝ) * (νnn : ℝ) /
            (160000000 * (1 : ℝ) * Rp ^ 3 * (2 * (dnn : ℝ) + 1)) ≤
          ((t'.radius : ℝ≥0) : ℝ) := by
        have hfr : Vmix.frequencies = (pairedBohr s e).frequencies := by
          rw [hVmixfreq, hDsrcdef, BohrSet.dilate_frequencies]
        have hrank : Vmix.rank = (pairedBohr s e).rank := congrArg Finset.card hfr
        have hRpEq : Rp = ((max Vmix.rank 1 : ℕ) : ℝ) := by
          rw [hRpdef, hRpNdef, hrank]
        have h := NNReal.coe_le_coe.mpr hradgain
        rw [hRpEq]
        push_cast
        push_cast at h
        exact h
      have hlogDen : Real.log (160000000 * (1 : ℝ) * Rp ^ 3 *
          (2 * (dnn : ℝ) + 1)) ≤ 20 + 852 * H + 200 * H := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_one]
        push_cast
        linarith only [hlog16e8, hlogRp, hlogd2]
      have hrad_goal : -Real.log ((t'.radius : ℝ≥0) : ℝ) ≤
          -Real.log (s.radius : ℝ) + 10 ^ 6 * K * H := by
        have htposR : (0 : ℝ) < ((t'.radius : ℝ≥0) : ℝ) := by
          exact_mod_cast t'.radius_pos
        have hKHge1 : (1 : ℝ) ≤ K * H := one_le_mul_of_one_le_of_one_le hK1 hH1
        have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
        calc -Real.log ((t'.radius : ℝ≥0) : ℝ)
            ≤ -Real.log (ρnn : ℝ) - Real.log (νnn : ℝ) +
                Real.log (160000000 * (1 : ℝ) * Rp ^ 3 * (2 * (dnn : ℝ) + 1)) :=
              neg_log_le_of_mul_div_le (by exact_mod_cast hρpos)
                (by exact_mod_cast hνpos) (by positivity) htposR hcast_rad
          _ ≤ (-Real.log (s.radius : ℝ) + 9600 * K * H) + 4100 * H +
                (20 + 852 * H + 200 * H) :=
              add_le_add (add_le_add hρlog hνlog) hlogDen
          _ ≤ -Real.log (s.radius : ℝ) + 10 ^ 6 * K * H := by
              linarith only [hKHle, hKHge1]
      exact Or.inr (finish_lift t' a_lift hemb' hdens_goal hrad_goal Δfresh
        (le_trans hΔcard hdnncard) hfreqfresh)
    · obtain ⟨i, j, hij, X, Y, hXKept, hYKept, R, ss, hcase0, hthresh⟩ := hGrid
      set Dsrc : BohrSet (ZMod N) := (pairedBohr s e).dilate (r (a i)) with hDsrcdef
      set Btgt : BohrSet (ZMod N) := (pairedBohr s e).dilate (r (a j)) with hBtgtdef
      obtain ⟨Umix, Vmix, hUmixreg, hVmixreg, hUmixfreq, hVmixfreq, hδ4, hUmixsub,
        hVmixsub, hδσ, hVmixU, hmixw⟩ :=
        BohrSet.mixing_windows Dsrc
      set δm : ℝ≥0 := 1 / (400 * ((max (pairedBohr s e).rank 1 : ℕ) : ℝ≥0)) with hδmdef
      have hδmpos : 0 < δm := by
        rw [hδmdef]; positivity
      have hδR : (δm : ℝ) = 1 / (400 * Rp) := by
        rw [hδmdef]; push_cast
        rw [hRpdef, hRpNdef, Nat.cast_max, Nat.cast_one]
      have hδmle1 : δm ≤ 1 := by
        rw [← NNReal.coe_le_coe, hδR]
        simp only [NNReal.coe_one]
        rw [div_le_one (by positivity : (0 : ℝ) < 400 * Rp)]
        nlinarith only [hRp1]
      set ρnn : ℝ≥0 := (δm / 2) ^ 2 * (r (a i) * s.radius) with hρdef
      have hρpos : 0 < ρnn := by
        rw [hρdef]
        exact mul_pos (pow_pos (half_pos hδmpos) _) (mul_pos (hri_a_pos i) s.radius_pos)
      have hρle1 : ρnn ≤ 1 := by
        rw [hρdef]
        have hδhalf : δm / 2 ≤ 1 := by
          rw [div_le_one (by norm_num : (0 : ℝ≥0) < 2)]; linarith only [hδmle1]
        exact mul_le_one₀ (pow_le_one₀ zero_le hδhalf) zero_le
          (mul_le_one₀ (hri_a_le1 i) zero_le s.radius_le_one)
      have hwidthρ : ∀ γ ∈ Vmix.frequencies, ρnn ≤ Vmix.width γ := by
        intro γ hγ
        have h := hmixw γ
        have hδeq : (1 / (400 * ((max Dsrc.rank 1 : ℕ) : ℝ≥0))) = δm := rfl
        rw [hδeq] at h
        have hw : Dsrc.width γ = r (a i) * s.radius := rfl
        rw [hw] at h
        exact h
      have hVfreq' : Vmix.frequencies = (pairedBohr s e).frequencies := by
        rw [hVmixfreq]; simp [hDsrcdef]
      have hVmixrank : Vmix.rank = (pairedBohr s e).rank := by
        unfold BohrSet.rank; rw [hVfreq']
      have hBtgtcardpos : (0 : ℝ) < ((Btgt.carrier.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr Btgt.carrier_nonempty.card_pos
      have hDsrcpos : (0 : ℝ) < ((Dsrc.carrier.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr Dsrc.carrier_nonempty.card_pos
      have hfac0 : (1 : ℝ) / 2 ≤ 1 - 1 / (10000 * d0) := hfac_half
      have hYcard_ge : (1 - 1 / (10000 * d0)) * (dens - 8 * η) *
          ((Btgt.carrier.card : ℕ) : ℝ) ≤ (Y.card : ℝ) := by
        have hVlb : (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ) ≤ ((V j).card : ℝ) := by
          have h := (abs_le.mp (hVQ j).2.2.2.2.1).1; dsimp only at h
          have hratio : dens - 8 * η ≤ ((V j).card : ℝ) /
              ((((pairedBohr s e).dilate (r (a j))).carrier.card : ℕ) : ℝ) := by linarith only [h]
          exact (le_div_iff₀ hBtgtcardpos).mp hratio
        calc (1 - 1 / (10000 * d0)) * (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ)
            = (1 - 1 / (10000 * d0)) * ((dens - 8 * η) *
                ((Btgt.carrier.card : ℕ) : ℝ)) := by ring
          _ ≤ (1 - 1 / (10000 * d0)) * ((V j).card : ℝ) :=
              mul_le_mul_of_nonneg_left hVlb (by linarith only [hfac0])
          _ ≤ (Y.card : ℝ) := hYKept.2.2
      have hprod_ge : dens * (1 - 18 / (100000 * d0)) ≤
          (1 - 1 / (10000 * d0)) * (dens - 8 * η) := by
        have heq : dens - 8 * η = dens * (1 - 8 / (100000 * d0)) := by
          rw [hηdef]; ring
        have hab : (0 : ℝ) ≤ (1 / (10000 * d0)) * (8 / (100000 * d0)) := by positivity
        have h10 : (1 : ℝ) / (10000 * d0) = 10 / (100000 * d0) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring
        have heq2 : (1 - 1 / (10000 * d0)) * (dens * (1 - 8 / (100000 * d0))) =
            dens * (1 - 18 / (100000 * d0)) +
              dens * ((1 / (10000 * d0)) * (8 / (100000 * d0))) := by
          rw [h10]; ring
        rw [heq, heq2]; linarith only [mul_nonneg hdenspos.le hab]
      have hYratio_sharp : dens * (1 - 18 / (100000 * d0)) ≤
          (Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hBtgtcardpos]
        calc dens * (1 - 18 / (100000 * d0)) * ((Btgt.carrier.card : ℕ) : ℝ)
            ≤ ((1 - 1 / (10000 * d0)) * (dens - 8 * η)) *
                ((Btgt.carrier.card : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hprod_ge hBtgtcardpos.le
          _ = (1 - 1 / (10000 * d0)) * (dens - 8 * η) *
                ((Btgt.carrier.card : ℕ) : ℝ) := by ring
          _ ≤ (Y.card : ℝ) := hYcard_ge
      have hQratio_sharp : dens * (1 - 8 / (100000 * d0)) ≤
          ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
        have h := (abs_le.mp (hVQ j).2.2.2.2.2).1; dsimp only at h
        have heq : dens - 8 * η = dens * (1 - 8 / (100000 * d0)) := by
          rw [hηdef]; ring
        rw [← div_eq_mul_inv, le_div_iff₀ hBtgtcardpos]
        calc dens * (1 - 8 / (100000 * d0)) * ((Btgt.carrier.card : ℕ) : ℝ)
            = (dens - 8 * η) * ((Btgt.carrier.card : ℕ) : ℝ) := by rw [← heq]
          _ ≤ ((Q j).card : ℝ) :=
              (le_div_iff₀ hBtgtcardpos).mp (by linarith only [h] :
                dens - 8 * η ≤ ((Q j).card : ℝ) /
                  ((((pairedBohr s e).dilate (r (a j))).carrier.card : ℕ) : ℝ))
      have hXratio : dens / 4 * ((Dsrc.carrier.card : ℕ) : ℝ) ≤ (X.card : ℝ) := by
        calc dens / 4 * ((Dsrc.carrier.card : ℕ) : ℝ)
            = (1 / 2) * ((dens / 2) * ((Dsrc.carrier.card : ℕ) : ℝ)) := by ring
          _ ≤ (1 / 2) * ((V i).card : ℝ) :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ hDsrcpos).mp (hratioV i))
                (by norm_num)
          _ ≤ (1 - 1 / (10000 * d0)) * ((V i).card : ℝ) :=
              mul_le_mul_of_nonneg_right hfac0 (Nat.cast_nonneg _)
          _ ≤ (X.card : ℝ) := hXKept.2.2
      have grid_finish : ∀ (R ss : ℕ) (εg : ℝ),
          ((R = 2 ∧ ss = sC569 k ∧ εg = epsC569 k) ∨
            (R = 2 * k ∧ ss = sG569 k ∧ εg = epsG569 k)) →
          (8 * Real.log (32 / εg) ≤ (ss : ℝ) * εg) →
          ((ss : ℝ) * εg ≤ (p569 k : ℝ) / 16) →
          0 < εg → εg ≤ 1 →
          ((1 + ((2 : ℝ) ^ ((p569 k : ℝ) / 2) - 1)) ^ R <
            uniformGridRawMoment R ss (Erdos787Analytic.Sub436Prefix435.normalized
              (Edge442 (Q j) X Y)
              (((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹)⁻¹)) →
          (∃ t' : LocalConfigurationSet (ZMod N), ∃ a,
            (∀ z ∈ t'.points, z + a ∈ s.points) ∧
            (1 + 1 / (100000 * d0)) * s.density ≤ t'.density ∧
            (-Real.log (t'.radius : ℝ) ≤ -Real.log (s.radius : ℝ) +
              10 ^ 6 * (k : ℝ) * H569 k) ∧
            ∃ seeds', seeds'.card ≤ seeds.card + Nat.ceil (DeltaMax569 k) ∧
              RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) (t + 1)
                seeds' t'.ambient.frequencies) := by
        intro R ss εg hcase hs' hsεle hεpos hεle1 hgrid
        have hε8 : 8 / (100000 * d0) ≤ εg / 8 := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have he : epsC569 k = 1 / (32 * d0) := rfl
            have he2 : (1 / (32 * d0)) / 8 = 1 / (256 * d0) := by
              rw [div_div]; congr 1; ring
            rw [he, he2, div_le_div_iff₀ (by positivity) (by positivity)]
            calc (8 : ℝ) * (256 * d0) = 2048 * d0 := by ring
              _ ≤ 100000 * d0 :=
                  mul_le_mul_of_nonneg_right (by norm_num) hd0pos.le
              _ = 1 * (100000 * d0) := (one_mul _).symm
          · have he : epsG569 k = 1 / (32 * K) := rfl
            have he2 : (1 / (32 * K)) / 8 = 1 / (256 * K) := by
              rw [div_div]; congr 1; ring
            have hKK : K ≤ K ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hKpos.le hK1
            rw [he, he2, div_le_div_iff₀ (by positivity) (by positivity), hd0val]
            calc (8 : ℝ) * (256 * K) = 2048 * K := by ring
              _ ≤ (100000 * 9216) * K :=
                  mul_le_mul_of_nonneg_right (by norm_num) hKpos.le
              _ ≤ (100000 * 9216) * (K ^ 2) :=
                  mul_le_mul_of_nonneg_left hKK (by norm_num)
              _ = 1 * (100000 * (9216 * K ^ 2)) := by ring
        have hεgain : 1 / (100000 * d0) ≤ εg / 4 := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have he : epsC569 k = 1 / (32 * d0) := rfl
            have he2 : (1 / (32 * d0)) / 4 = 1 / (128 * d0) := by
              rw [div_div]; congr 1; ring
            rw [he, he2]
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 100000) hd0pos.le)
          · have he : epsG569 k = 1 / (32 * K) := rfl
            have he2 : (1 / (32 * K)) / 4 = 1 / (128 * K) := by
              rw [div_div]; congr 1; ring
            have hKK : K ≤ K ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hKpos.le hK1
            rw [he, he2, div_le_div_iff₀ (by positivity) (by positivity), hd0val]
            calc (1 : ℝ) * (128 * K) = 128 * K := one_mul _
              _ ≤ (100000 * 9216) * K :=
                  mul_le_mul_of_nonneg_right (by norm_num) hKpos.le
              _ ≤ (100000 * 9216) * (K ^ 2) :=
                  mul_le_mul_of_nonneg_left hKK (by norm_num)
              _ = 1 * (100000 * (9216 * K ^ 2)) := by ring
        have hRle : R ≤ 2 * k := by
          rcases hcase with ⟨rfl, _, _⟩ | ⟨hR, _, _⟩
          · omega
          · omega
        have hlog_epsinv : Real.log εg⁻¹ ≤ 20 * H := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact RootNum569.log_epsC_inv_le hk1
          · exact RootNum569.log_epsG_inv_le hk1
        set aA : ℝ := ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ with haAdef
        set aY : ℝ := (Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ with haYdef
        have haA_lb : dens / 2 ≤ aA := by
          rw [haAdef, ← div_eq_mul_inv]; exact hratioQ j
        have haY_lb : dens / 2 ≤ aY := by
          rw [haYdef]
          have hge : dens / 2 ≤ dens * (1 - 18 / (100000 * d0)) := by
            have hfac18 : (18 : ℝ) / (100000 * d0) ≤ 1 / 2 :=
              div_const_le_half hd0ge1 (by norm_num)
            calc dens / 2 = dens * (1 / 2) := by ring
              _ ≤ dens * (1 - 18 / (100000 * d0)) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hfac18]) hdenspos.le
          exact le_trans hge hYratio_sharp
        have haA_ub : aA ≤ 1 := by
          rw [haAdef, ← div_eq_mul_inv, div_le_one hBtgtcardpos]
          exact_mod_cast Finset.card_le_card (hQsub j)
        have haY_ub : aY ≤ 1 := by
          rw [haYdef, ← div_eq_mul_inv, div_le_one hBtgtcardpos]
          exact_mod_cast Finset.card_le_card (hYKept.1.trans (hVsub j))
        have haApos : 0 < aA := lt_of_lt_of_le (half_pos hdenspos) haA_lb
        have haYpos : 0 < aY := lt_of_lt_of_le (half_pos hdenspos) haY_lb
        have hlogaA : Real.log aA⁻¹ ≤ L := by
          calc Real.log aA⁻¹ ≤ Real.log (2 / dens) := by
                apply Real.log_le_log (inv_pos.mpr haApos)
                calc aA⁻¹ ≤ (dens / 2)⁻¹ :=
                      (inv_le_inv₀ haApos (half_pos hdenspos)).mpr haA_lb
                  _ = 2 / dens := inv_div _ _
            _ ≤ L := h2αlog
        have hlogaY : Real.log aY⁻¹ ≤ L := by
          calc Real.log aY⁻¹ ≤ Real.log (2 / dens) := by
                apply Real.log_le_log (inv_pos.mpr haYpos)
                calc aY⁻¹ ≤ (dens / 2)⁻¹ :=
                      (inv_le_inv₀ haYpos (half_pos hdenspos)).mpr haY_lb
                  _ = 2 / dens := inv_div _ _
            _ ≤ L := h2αlog
        have hδ2 : 2 * δm ≤ 1 / (100 * ((max Dsrc.rank 1 : ℕ) : ℝ≥0)) :=
          le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ≥0) ≤ 4) zero_le) hδ4
        have hmpos : (0 : ℝ) < ((Btgt.carrier.card : ℝ))⁻¹ := inv_pos.mpr hBtgtcardpos
        have ha1 : ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ ≤ 1 := haA_ub
        have hy1 : (Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ ≤ 1 := haY_ub
        have hla : Real.log (((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹)⁻¹ ≤ L :=
          hlogaA
        have hly : Real.log ((Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹)⁻¹ ≤ L :=
          hlogaY
        have hs1 : 1 ≤ ss := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · unfold sC569
            exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega)))
              (Nat.succ_pos _)
          · unfold sG569
            exact Nat.mul_pos (by omega) (RootNum569.p569_pos hk1)
        have hcost : 2 * ((Dsrc.carrier.card : ℕ) : ℝ) * (1 + εg) ^ ss ≤
            (X.card : ℝ) * ((2 : ℝ) ^ ((p569 k : ℝ) / 2) - 1) := by
          have hp2 : (2 : ℝ) ≤ (p569 k : ℝ) := by
            exact_mod_cast RootNum569.p569_ge_two hk1
          have h1 : (1 + εg) ^ ss ≤ Real.exp ((p569 k : ℝ) / 16) := by
            calc (1 + εg) ^ ss ≤ (Real.exp εg) ^ ss :=
                  pow_le_pow_left₀ (by linarith only [hεpos])
                      (by rw [add_comm (1 : ℝ) εg]; exact Real.add_one_le_exp εg) ss
              _ = Real.exp ((ss : ℝ) * εg) := (Real.exp_nat_mul εg ss).symm
              _ ≤ Real.exp ((p569 k : ℝ) / 16) := Real.exp_le_exp.mpr hsεle
          have hDX : 2 * ((Dsrc.carrier.card : ℕ) : ℝ) ≤
              8 * (X.card : ℝ) * Real.exp L := by
            have hstep1 : 8 * (dens / 4 * ((Dsrc.carrier.card : ℕ) : ℝ)) * Real.exp L ≤
                8 * (X.card : ℝ) * Real.exp L :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXratio (by norm_num)) (Real.exp_pos _).le
            have hstep2 : 2 * ((Dsrc.carrier.card : ℕ) : ℝ) ≤
                8 * (dens / 4 * ((Dsrc.carrier.card : ℕ) : ℝ)) * Real.exp L := by
              have h := mul_le_mul_of_nonneg_right hαexpL hDsrcpos.le
              have heq : 8 * (dens / 4 * ((Dsrc.carrier.card : ℕ) : ℝ)) * Real.exp L =
                  2 * ((dens * Real.exp L) * ((Dsrc.carrier.card : ℕ) : ℝ)) := by ring
              rw [heq]; linarith only [h]
            exact le_trans hstep2 hstep1
          have hstep : 2 * ((Dsrc.carrier.card : ℕ) : ℝ) *
                Real.exp ((p569 k : ℝ) / 16) ≤
              (X.card : ℝ) * 8 * Real.exp (L + (p569 k : ℝ) / 16) := by
            have h := mul_le_mul_of_nonneg_right hDX
              (Real.exp_pos ((p569 k : ℝ) / 16)).le
            rw [Real.exp_add]
            have heq : (8 * (X.card : ℝ) * Real.exp L) *
                Real.exp ((p569 k : ℝ) / 16) =
                (X.card : ℝ) * 8 * (Real.exp L * Real.exp ((p569 k : ℝ) / 16)) := by ring
            rw [← heq]; exact h
          have h3 : (8 : ℝ) * Real.exp (L + (p569 k : ℝ) / 16) ≤
              (2 : ℝ) ^ ((p569 k : ℝ) / 2) - 1 := by
            have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((p569 k : ℝ) / 2) := by
              have h1r : (1 : ℝ) ≤ (p569 k : ℝ) / 2 := by linarith only [hp2]
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                _ ≤ (2 : ℝ) ^ ((p569 k : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1r
            have hhalf : (2 : ℝ) ^ ((p569 k : ℝ) / 2) / 2 ≤
                (2 : ℝ) ^ ((p569 k : ℝ) / 2) - 1 := by linarith only [hge2]
            suffices h8 : (8 : ℝ) * Real.exp (L + (p569 k : ℝ) / 16) ≤
                (2 : ℝ) ^ ((p569 k : ℝ) / 2) / 2 by linarith only [hhalf, h8]
            apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
              Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num),
              Real.log_rpow (by norm_num)]
            have hlog8 : Real.log 8 ≤ 3 := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast
              have hlog2le1 : Real.log 2 ≤ 1 :=
                le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
              linarith only [hlog2le1]
            have hpge := RootNum569.p569_ge hk1
            rw [← hLdef, ← hKdef] at hpge
            have hlog2gt : (0.69 : ℝ) ≤ Real.log 2 := by
              linarith only [Real.log_two_gt_d9]
            have hprod := mul_le_mul hpge hlog2gt (by norm_num) (by positivity)
            have hLK : L ≤ K * L := le_mul_of_one_le_left hLpos.le hK1
            have hplog : (0.69 : ℝ) * (p569 k : ℝ) ≤ (p569 k : ℝ) * Real.log 2 := by
              rw [mul_comm ((p569 k : ℝ)) (Real.log 2)]
              exact mul_le_mul_of_nonneg_right hlog2gt (Nat.cast_nonneg _)
            linarith only [hprod, hplog, hpge, hLK, hlog8, hL1, hlog2gt,
              Real.log_two_lt_d9.le]
          calc 2 * ((Dsrc.carrier.card : ℕ) : ℝ) * (1 + εg) ^ ss
              ≤ 2 * ((Dsrc.carrier.card : ℕ) : ℝ) * Real.exp ((p569 k : ℝ) / 16) :=
                mul_le_mul_of_nonneg_left h1
                  (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            _ ≤ (X.card : ℝ) * 8 * Real.exp (L + (p569 k : ℝ) / 16) := hstep
            _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ ((p569 k : ℝ) / 2) - 1) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        obtain ⟨T, hTY, hTne, hRratio, hTlog, hGainG⟩ :=
          RootGrid569.grid_gain569 Dsrc Umix Vmix
            (hrspec (a i)).2.2 hUmixreg hVmixreg hδ2 hUmixsub hVmixsub hδσ hVmixU
            (Q j) X Y (hQne j) hXKept.2.1 hYKept.2.1
            (hXKept.1.trans (hVsub i))
            hmpos hεpos hεle1 ha1 hy1 hL1 hla hly R ss (p569 k) hs1 hs' hcost hgrid
            ρnn hρle1 hwidthρ
        set νGnn : ℝ≥0 := (εg * ((Btgt.carrier.card : ℝ))⁻¹ *
          Real.sqrt (((Q j).card : ℝ) * ((T.card : ℝ))) / 64).toNNReal with hνGdef
        set aT : ℝ := (T.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ with haTdef
        set rG : ℕ := smoothingLength (νGnn : ℝ) with hrGdef
        set dG : ℕ := RootRelative569.newRank L (L + (R : ℝ) * L) εg ss rG with hdGdef
        have hGainG' : RootIncrement569.Gain (Q j) Vmix εg
            ((Btgt.carrier.card : ℝ))⁻¹ ρnn νGnn dG rG := hGainG
        have haT_ub : aT ≤ 1 := by
          rw [haTdef, ← div_eq_mul_inv, div_le_one hBtgtcardpos]
          exact_mod_cast Finset.card_le_card (hTY.trans (hYKept.1.trans (hVsub j)))
        have haT_lb : (dens / 2) ^ (R + 1) ≤ aT := by
          have hTge : aA ^ R * ((Y.card : ℕ) : ℝ) ≤ ((T.card : ℕ) : ℝ) :=
            (le_div_iff₀ (Nat.cast_pos.mpr hYKept.2.1.card_pos)).mp hRratio
          calc (dens / 2) ^ (R + 1) = (dens / 2) ^ R * (dens / 2) := pow_succ _ _
            _ ≤ aA ^ R * aY :=
                mul_le_mul (pow_le_pow_left₀ (half_pos hdenspos).le haA_lb R) haY_lb
                  (half_pos hdenspos).le (pow_nonneg haApos.le R)
            _ ≤ aT := by
                rw [haAdef, haYdef, haTdef]
                calc (((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹) ^ R *
                      ((Y.card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹)
                    = ((((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹) ^ R *
                        ((Y.card : ℕ) : ℝ)) * ((Btgt.carrier.card : ℝ))⁻¹ := by ring
                  _ ≤ ((T.card : ℕ) : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ :=
                      mul_le_mul_of_nonneg_right hTge (inv_nonneg.mpr hBtgtcardpos.le)
        have haTpos : 0 < aT := lt_of_lt_of_le (pow_pos (half_pos hdenspos) _) haT_lb
        have hlogbT : Real.log aT⁻¹ ≤ L + (R : ℝ) * L := hTlog
        have hνGR : (νGnn : ℝ) = εg * Real.sqrt (aA * aT) / 64 := by
          have h := RootNum569.nu_eq (ε := εg) (m := ((Btgt.carrier.card : ℝ))⁻¹)
            (A := ((Q j).card : ℝ)) (T := ((T.card : ℝ)))
            (inv_nonneg.mpr hBtgtcardpos.le)
          have hnnG : (0 : ℝ) ≤ εg * ((Btgt.carrier.card : ℝ))⁻¹ *
              Real.sqrt (((Q j).card : ℝ) * ((T.card : ℝ))) / 64 :=
            div_nonneg (mul_nonneg (mul_nonneg hεpos.le
              (inv_nonneg.mpr hBtgtcardpos.le)) (Real.sqrt_nonneg _)) (by norm_num)
          rw [hνGdef, Real.coe_toNNReal _ hnnG, haAdef, haTdef]
          exact h
        have hνGposR : (0 : ℝ) < (νGnn : ℝ) := by
          rw [hνGR]
          exact div_pos (mul_pos hεpos (Real.sqrt_pos.mpr (mul_pos haApos haTpos)))
            (by norm_num)
        have hνGpos : 0 < νGnn := by exact_mod_cast hνGposR
        have hνGle1 : (νGnn : ℝ) ≤ 1 := by
          rw [hνGR]
          have hsqrt : Real.sqrt (aA * aT) ≤ 1 := by
            rw [Real.sqrt_le_one]
            exact mul_le_one₀ haA_ub haTpos.le haT_ub
          have h := mul_le_mul hεle1 hsqrt (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          linarith only [h]
        have hrGpos : 0 < rG :=
          Nat.pos_of_ne_zero (smoothingLength_spec hνGposR hνGle1).1
        have hνeqC : νGnn = ((epsC569 k) * Real.sqrt (aA * aT) / 64).toNNReal ∨
            νGnn = ((epsG569 k) * Real.sqrt (aA * aT) / 64).toNNReal := by
          have h := RootNum569.nu_eq (ε := εg) (m := ((Btgt.carrier.card : ℝ))⁻¹)
            (A := ((Q j).card : ℝ)) (T := ((T.card : ℝ)))
            (inv_nonneg.mpr hBtgtcardpos.le)
          have heq : εg * ((Btgt.carrier.card : ℝ))⁻¹ *
              Real.sqrt (((Q j).card : ℝ) * ((T.card : ℝ))) / 64 =
              εg * Real.sqrt (aA * aT) / 64 := by
            rw [haAdef, haTdef]; exact h
          rw [hνGdef, heq]
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hrGle_univ : (rG : ℝ) ≤ 10 ^ 5 * (K * H) := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hlogb3 : Real.log aT⁻¹ ≤ 3 * L := by
              have h := hlogbT; push_cast at h; linarith only [h]
            have hle := RootNum569.smooth_C2 hk1 haApos haA_ub haTpos haT_ub
              hlogaA hlogb3
            have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
            refine le_trans ?_ (mul_le_mul_of_nonneg_left hKHle (by norm_num))
            rw [hrGdef]
            rcases hνeqC with hνe | hνe
            · rw [hνe]; exact hle
            · rw [hνe]
              have hcoeW : (((epsG569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                  (νGnn : ℝ) := by rw [hνe]
              have hcoeR : (((epsC569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                  (νGnn : ℝ) := by
                rw [Real.coe_toNNReal _ (div_nonneg
                  (mul_nonneg (epsC569_pos hk1).le (Real.sqrt_nonneg _)) (by norm_num)),
                  hνGR]
              rw [hcoeW, ← hcoeR]; exact hle
          · have hlogbG : Real.log aT⁻¹ ≤ (2 * K + 1) * L := by
              have h := hlogbT
              have heq : L + ((2 * k : ℕ) : ℝ) * L = (2 * K + 1) * L := by
                push_cast; rw [hKdef]; ring
              rw [← heq]; exact h
            have hle := RootNum569.smooth_G2k hk1 haApos haA_ub haTpos haT_ub
              hlogaA hlogbG
            rw [hrGdef]
            rcases hνeqC with hνe | hνe
            · rw [hνe]
              have hcoeW : (((epsC569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                  (νGnn : ℝ) := by rw [hνe]
              have hcoeR : (((epsG569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                  (νGnn : ℝ) := by
                rw [Real.coe_toNNReal _ (div_nonneg
                  (mul_nonneg (epsG569_pos hk1).le (Real.sqrt_nonneg _)) (by norm_num)),
                  hνGR]
              rw [hcoeW, ← hcoeR]; exact hle
            · rw [hνe]; exact hle
        have hdG_le : (dG : ℝ) ≤ DeltaMax569 k := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hlogb3 : Real.log aT⁻¹ ≤ 3 * L := by
              have h := hlogbT; push_cast at h; linarith only [h]
            have hrle : (rG : ℝ) ≤ 10 ^ 5 * H := by
              have hle := RootNum569.smooth_C2 hk1 haApos haA_ub haTpos haT_ub
                hlogaA hlogb3
              rw [hrGdef]
              rcases hνeqC with hνe | hνe
              · rw [hνe]; exact hle
              · rw [hνe]
                have hcoeW : (((epsG569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                    (νGnn : ℝ) := by rw [hνe]
                have hcoeR : (((epsC569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                    (νGnn : ℝ) := by
                  rw [Real.coe_toNNReal _ (div_nonneg
                    (mul_nonneg (epsC569_pos hk1).le (Real.sqrt_nonneg _)) (by norm_num)),
                    hνGR]
                rw [hcoeW, ← hcoeR]; exact hle
            rw [hdGdef]
            refine RootNum569.newRank_C2_le_smooth hk1 ?_ ?_ hrle
            · have h := hLpos.le; push_cast; positivity
            · push_cast; linarith only [hL1]
          · have hlogbG : Real.log aT⁻¹ ≤ (2 * K + 1) * L := by
              have h := hlogbT
              have heq : L + ((2 * k : ℕ) : ℝ) * L = (2 * K + 1) * L := by
                push_cast; rw [hKdef]; ring
              rw [← heq]; exact h
            have hrle : (rG : ℝ) ≤ 10 ^ 5 * ((k : ℝ) * H569 k) := by
              have hle := RootNum569.smooth_G2k hk1 haApos haA_ub haTpos haT_ub
                hlogaA hlogbG
              rw [hrGdef]
              rcases hνeqC with hνe | hνe
              · rw [hνe]
                have hcoeW : (((epsC569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                    (νGnn : ℝ) := by rw [hνe]
                have hcoeR : (((epsG569 k) * Real.sqrt (aA * aT) / 64).toNNReal : ℝ) =
                    (νGnn : ℝ) := by
                  rw [Real.coe_toNNReal _ (div_nonneg
                    (mul_nonneg (epsG569_pos hk1).le (Real.sqrt_nonneg _)) (by norm_num)),
                    hνGR]
                rw [hcoeW, ← hcoeR]; exact hle
              · rw [hνe]; exact hle
            rw [hdGdef]
            refine RootNum569.newRank_G2k_le_smooth hk1 ?_ ?_ hrle
            · have h := hLpos.le; push_cast; positivity
            · have heq : L + ((2 * k : ℕ) : ℝ) * L = (2 * K + 1) * L := by
                push_cast; rw [hKdef]; ring
              rw [heq]
        have hdGcard : dG ≤ Nat.ceil (DeltaMax569 k) := by
          exact_mod_cast le_trans hdG_le (Nat.le_ceil (DeltaMax569 k))
        have hd_grid : (1 - εg / 8) * dens ≤
            ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := by
          calc (1 - εg / 8) * dens = dens * (1 - εg / 8) := by ring
            _ ≤ dens * (1 - 8 / (100000 * d0)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hε8]) hdenspos.le
            _ ≤ ((Q j).card : ℝ) * ((Btgt.carrier.card : ℝ))⁻¹ := hQratio_sharp
        obtain ⟨t', hemb, hdensgain, hradgain, Δfresh, hΔcard, hfreqfresh⟩ :=
          RootRow569.lift569 s e Btgt Vmix hVfreq' (Q j) (hQne j) x
            (Or.inr (fun y hy => hQsymm j y hy)) hεpos hεle1 hd_grid
            hρpos hνGpos hrGpos hGainG'
        obtain ⟨a_lift, hemb'⟩ := hemb
        have hdens_goal : (1 + 1 / (100000 * d0)) * dens ≤ t'.density := by
          have hfactor : (1 : ℝ) + 1 / (100000 * d0) ≤ 1 + εg / 4 := by
            linarith only [hεgain]
          exact le_trans (mul_le_mul_of_nonneg_right hfactor hdenspos.le) hdensgain
        have hνlog : -Real.log (νGnn : ℝ) ≤ 20000 * K * H := by
          have hνlb : εg * (dens / 2) ^ (R + 2) / 64 ≤ (νGnn : ℝ) := by
            rw [hνGR]
            have hprod_lb : (dens / 2) ^ (R + 2) ≤ aA * aT := by
              have heq : (dens / 2) ^ (R + 2) = (dens / 2) * (dens / 2) ^ (R + 1) := by
                rw [show R + 2 = (R + 1) + 1 from rfl, pow_succ']
              calc (dens / 2) ^ (R + 2) = (dens / 2) * (dens / 2) ^ (R + 1) := heq
                _ ≤ (dens / 2) * aT := mul_le_mul_of_nonneg_left haT_lb
                    (half_pos hdenspos).le
                _ ≤ aA * aT := mul_le_mul_of_nonneg_right haA_lb haTpos.le
            have hsqrt_lb : (dens / 2) ^ (R + 2) ≤ Real.sqrt (aA * aT) :=
              le_trans hprod_lb
                (sqrt_ge_self (mul_nonneg haApos.le haTpos.le)
                  (mul_le_one₀ haA_ub haTpos.le haT_ub))
            exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
              (mul_le_mul_of_nonneg_left hsqrt_lb hεpos.le)
          calc -Real.log (νGnn : ℝ) ≤ -Real.log (εg * (dens / 2) ^ (R + 2) / 64) :=
                neg_le_neg (Real.log_le_log
                (div_pos (mul_pos hεpos (pow_pos (half_pos hdenspos) _))
                  (by norm_num)) hνlb)
            _ = Real.log 64 + Real.log εg⁻¹ + ((R : ℝ) + 2) * Real.log (2 / dens) := by
                have hεlog : -Real.log εg = Real.log εg⁻¹ := (Real.log_inv εg).symm
                have hhalf : -Real.log (dens / 2) = Real.log (2 / dens) := by
                  have ha := Real.log_div hdenspos.ne' (show (2 : ℝ) ≠ 0 by norm_num)
                  have hb := Real.log_div (show (2 : ℝ) ≠ 0 by norm_num) hdenspos.ne'
                  linarith only [ha, hb]
                have hmul : ((R : ℝ) + 2) * (-Real.log (dens / 2)) =
                    ((R : ℝ) + 2) * Real.log (2 / dens) := by rw [hhalf]
                rw [Real.log_div
                  (mul_pos hεpos (pow_pos (half_pos hdenspos) _)).ne' (by norm_num),
                  Real.log_mul hεpos.ne' (pow_pos (half_pos hdenspos) _).ne',
                  Real.log_pow]
                push_cast
                linarith only [hεlog, hmul]
            _ ≤ 7 + 20 * H + (2 * K + 2) * L := by
                have h64 : Real.log 64 ≤ 7 := by
                  have h := log_le_pow2 (by norm_num) (show (64 : ℝ) ≤ 2 ^ 6 by norm_num)
                  push_cast at h; linarith only [h]
                have hR2 : (R : ℝ) + 2 ≤ 2 * K + 2 := by
                  rw [hKdef]
                  have h : ((R : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hRle
                  push_cast at h; linarith only [h]
                have hlog2αnn : 0 ≤ Real.log (2 / dens) :=
                  Real.log_nonneg (one_le_div hdenspos |>.mpr (by linarith only [hdensle1]))
                have hmul : ((R : ℝ) + 2) * Real.log (2 / dens) ≤ (2 * K + 2) * L :=
                  mul_le_mul hR2 h2αlog hlog2αnn (by linarith only [hKpos])
                linarith only [h64, hlog_epsinv, hmul]
            _ ≤ 20000 * K * H := by
                rw [hLval]
                have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
                have hKHge1 : (1 : ℝ) ≤ K * H :=
                  one_le_mul_of_one_le_of_one_le hK1 hH1
                linarith only [hKHle, hKHge1]
        have hρlog : -Real.log (ρnn : ℝ) ≤ -Real.log (s.radius : ℝ) + 9600 * K * H := by
          have hρR : (ρnn : ℝ) = ((δm : ℝ) / 2) ^ 2 * ((r (a i) : ℝ≥0) : ℝ) *
              ((s.radius : ℝ≥0) : ℝ) := by
            rw [hρdef]; push_cast; ring
          have hδposR : (0 : ℝ) < (δm : ℝ) := by rw [hδR]; positivity
          have hlogδ : -Real.log (δm : ℝ) = Real.log (400 * Rp) := by
            rw [hδR, Real.log_div one_ne_zero (mul_pos (by norm_num) hRpos).ne',
              Real.log_one, zero_sub, neg_neg]
          have hlog400Rp : Real.log (400 * Rp) ≤ 7 + 284 * H := by
            rw [Real.log_mul (by norm_num) hRpos.ne']; linarith only [hlog400, hlogRp]
          have hlog2le1 : Real.log 2 ≤ 1 :=
            le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
          have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
          have hriR : (0 : ℝ) < ((r (a i) : ℝ≥0) : ℝ) := by exact_mod_cast hri_a_pos i
          have hsradR : (0 : ℝ) < ((s.radius : ℝ≥0) : ℝ) := by exact_mod_cast s.radius_pos
          rw [hρR, Real.log_mul (mul_pos (pow_pos (half_pos hδposR) 2) hriR).ne'
            hsradR.ne', Real.log_mul (pow_pos (half_pos hδposR) 2).ne' hriR.ne',
            Real.log_pow, Real.log_div hδposR.ne' (by norm_num)]
          push_cast
          linarith only [hlogδ, hlog400Rp, hlogri (a i), hlog2le1, hKHle,
            one_le_mul_of_one_le_of_one_le hK1 hH1]
        have hlogd2 : Real.log (2 * (dG : ℝ) + 1) ≤ 200 * H := by
          have hΔpos : (0 : ℝ) < DeltaMax569 k := lt_of_lt_of_le zero_lt_one hΔge1
          have hlog3le : Real.log 3 ≤ 2 := by
            have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
            linarith only [h]
          calc Real.log (2 * (dG : ℝ) + 1) ≤ Real.log (3 * DeltaMax569 k) :=
                Real.log_le_log (by positivity) (by linarith only [hdG_le, hΔge1])
            _ = Real.log 3 + Real.log (DeltaMax569 k) :=
                Real.log_mul (by norm_num) hΔpos.ne'
            _ ≤ 200 * H := by linarith only [hlog3le, hlogΔ, hH1]
        have hcast_rad : (ρnn : ℝ) * (νGnn : ℝ) /
              (160000000 * (rG : ℝ) * Rp ^ 3 * (2 * (dG : ℝ) + 1)) ≤
            ((t'.radius : ℝ≥0) : ℝ) := by
          have hfr : Vmix.frequencies = (pairedBohr s e).frequencies := by
            rw [hVmixfreq, hDsrcdef, BohrSet.dilate_frequencies]
          have hrank : Vmix.rank = (pairedBohr s e).rank :=
            congrArg Finset.card hfr
          have hRpEq : Rp = ((max Vmix.rank 1 : ℕ) : ℝ) := by
            rw [hRpdef, hRpNdef, hrank]
          have h := NNReal.coe_le_coe.mpr hradgain
          rw [hRpEq]
          push_cast
          push_cast at h
          exact h
        have hlogDen : Real.log (160000000 * (rG : ℝ) * Rp ^ 3 *
            (2 * (dG : ℝ) + 1)) ≤ 20 + 10 ^ 5 * (K * H) + 852 * H + 200 * H := by
          have hlogrG : Real.log (rG : ℝ) ≤ 10 ^ 5 * (K * H) :=
            le_trans (Real.log_le_sub_one_of_pos (by exact_mod_cast hrGpos))
              (by linarith only [hrGle_univ])
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by exact_mod_cast hrGpos.ne'), Real.log_pow]
          push_cast
          linarith only [hlog16e8, hlogrG, hlogRp, hlogd2]
        have hrad_goal : -Real.log ((t'.radius : ℝ≥0) : ℝ) ≤
            -Real.log (s.radius : ℝ) + 10 ^ 6 * K * H := by
          have htposR : (0 : ℝ) < ((t'.radius : ℝ≥0) : ℝ) := by
            exact_mod_cast t'.radius_pos
          have hKHge1 : (1 : ℝ) ≤ K * H := one_le_mul_of_one_le_of_one_le hK1 hH1
          have hKHle : H ≤ K * H := le_mul_of_one_le_left hHpos.le hK1
          calc -Real.log ((t'.radius : ℝ≥0) : ℝ)
              ≤ -Real.log (ρnn : ℝ) - Real.log (νGnn : ℝ) +
                  Real.log (160000000 * (rG : ℝ) * Rp ^ 3 * (2 * (dG : ℝ) + 1)) :=
                neg_log_le_of_mul_div_le (by exact_mod_cast hρpos)
                  (by exact_mod_cast hνGpos) (by positivity) htposR hcast_rad
            _ ≤ (-Real.log (s.radius : ℝ) + 9600 * K * H) + 20000 * K * H +
                  (20 + 10 ^ 5 * (K * H) + 852 * H + 200 * H) :=
                add_le_add (add_le_add hρlog hνlog) hlogDen
            _ ≤ -Real.log (s.radius : ℝ) + 10 ^ 6 * K * H := by
                linarith only [hKHle, hKHge1]
        exact finish_lift t' a_lift hemb' hdens_goal hrad_goal Δfresh
          (le_trans hΔcard hdGcard) hfreqfresh
      rcases hcase0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (grid_finish 2 (sC569 k) (epsC569 k) (Or.inl ⟨rfl, rfl, rfl⟩)
          (RootNum569.eight_log_le_sC_mul_epsC hk1)
          (by rw [RootNum569.sC_mul_epsC hk1]
              have hp2 : (2 : ℝ) ≤ (p569 k : ℝ) := by
                exact_mod_cast RootNum569.p569_ge_two hk1
              linarith only [hp2])
          (epsC569_pos hk1) (epsC569_le_one hk1) hthresh)
      · exact Or.inr (grid_finish (2 * k) (sG569 k) (epsG569 k) (Or.inr ⟨rfl, rfl, rfl⟩)
          (RootNum569.eight_log_le_sG_mul_epsG hk1)
          (by rw [RootNum569.sG_mul_epsG hk1]
              have hp2 : (2 : ℝ) ≤ (p569 k : ℝ) := by
                exact_mod_cast RootNum569.p569_ge_two hk1
              linarith only [hp2])
          (epsG569_pos hk1) (epsG569_le_one hk1) hthresh)
  · obtain ⟨x, i, him⟩ := himm
    have hripos : 0 < r i := by
      have h := (hrspec i).1
      exact (pow_pos (half_pos hlampos) _).trans_le h
    have hri1 : r i ≤ 1 := (hrspec i).2.1.trans hlamle1
    obtain ⟨t', htemb, ht'dens, htrad, hfreq⟩ :=
      Erdos787Beker.immediate_window_gain s e (r i) hripos hri1 hηpos.le x
        (hrspec i).2.2 him
    refine Or.inr ⟨t', x, htemb, ?_, ?_, ?_⟩
    · have heq : (1 + 1 / (100000 * d0)) * dens = dens + η := by
        rw [hηdef]; exact eq_one_add_inv_mul hd0pos.ne'
      rw [heq]; exact ht'dens
    · rw [htrad]
      have hriR : (0 : ℝ) < ((r i : ℝ≥0) : ℝ) := by exact_mod_cast hripos
      have hsradR : (0 : ℝ) < ((s.radius : ℝ≥0) : ℝ) := by exact_mod_cast s.radius_pos
      rw [NNReal.coe_mul, Real.log_mul hriR.ne' hsradR.ne']
      have h9000 : (9000 : ℝ) * K * H ≤ 10 ^ 6 * K * H := by
        calc (9000 : ℝ) * K * H = 9000 * (K * H) := by ring
          _ ≤ 10 ^ 6 * (K * H) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (mul_nonneg hKpos.le hHpos.le)
          _ = 10 ^ 6 * K * H := by ring
      linarith only [hlogri i, h9000]
    · have hs_adv : ∀ f ∈ t'.ambient.frequencies,
          f ∈ (∅ : Finset (AddCharacter (ZMod N))) ∨
            ∃ z ∈ s.ambient.frequencies, ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧
              f = ((frequencyPerm e) ^ j) z :=
        fun f hf => Or.inr (hfreq f hf)
      obtain ⟨seeds', hcard', hcov'⟩ := RootOrbit569.advance hc hs_adv
      exact ⟨seeds', by simpa using hcard'.trans (Nat.le_add_right _ _), hcov'⟩

/-- Discharge Iter569's one-step interface (`RootIter569.StepHyp569`, whose
    H569/L569/d0569/DeltaMax569 copies are defeq to RootNum569's used here;
    bridge lemmas `H569_eq_iter` etc. above). Argument order: N, [NeZero N],
    hOdd, k, hk, s, t, seeds, Cover, density, t-bound, seeds-bound,
    radius-bound, threshold. -/
theorem stepHyp569_of_one_step569 : RootIter569.StepHyp569 := by
  intro N _ hOdd k hk s t seeds hc hα htb hsb hrb hN
  rcases one_step569 hk s t seeds hc hα htb hsb hrb hN with
    hFound | ⟨t', a, hemb, hden, hrad, seeds', hcard, hcov⟩
  · exact Or.inl hFound
  · exact Or.inr ⟨t', ⟨a, hemb⟩, hden, hrad, seeds', hcard, hcov⟩

/-- Unconditional endpoint: discharge `StepHyp569` via `one_step569` and
    the log-density bound via `RootNum569.log_alpha0_le`. Conclusion is
    exactly `RootIter569.endpoint569`'s. -/
theorem endpoint_unconditional569 :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  apply RootIter569.endpoint569 stepHyp569_of_one_step569
  intro k hk
  have hk2 : 2 ≤ k := by omega
  have h := RootNum569.log_alpha0_le hk2
  have hpos : 0 < RootNum569.alpha0569 k :=
    RootNum569.alpha0569_pos (by omega)
  have heq : (RootNum569.alpha0569 k)⁻¹ = (2 / RootNum569.alpha0569 k) / 2 := by
    field_simp [hpos.ne']
  show Real.log (RootNum569.alpha0569 k)⁻¹ ≤ RootNum569.L569 k
  rw [heq, Real.log_div (div_ne_zero (by norm_num) hpos.ne') (by norm_num)]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [h, hlog2]

#print axioms one_step569
#print axioms stepHyp569_of_one_step569
#print axioms endpoint_unconditional569
end
end RootStep569
