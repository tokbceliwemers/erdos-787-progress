import Erdos787Analytic.ConditionedGraphPair

/- A shortcut for the graph-count branch, independent of Sub432–434.
   All expectations over source and sink coordinates are uniform. -/
open Erdos787Analytic
open Classical

namespace Erdos787Analytic.Sub435Gram435
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p d k : ℕ}

theorem scalar {t w : ℝ} (he : Even p) (hw : 0 ≤ w)
    (ht : t ≤ 2 + (d:ℝ) * (w - 1)) :
    t^p + t^(p+1) ≤ 3^(p+1) * (1 + w^(d*(p+1))) := by
  have hb : t ≤ 1 + w^d := by
    have h := one_add_mul_le_pow (show -2 ≤ w - 1 by linarith) d
    rw [show 1+(w-1)=w by ring] at h
    linarith
  rw [pow_succ t]
  rw [show t^p + t^p*t = t^p*(1+t) by ring]
  by_cases hn : 1 + t ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (he.pow_nonneg _) hn).trans (by positivity)
  have hc : |t| ≤ 2 + w^d := abs_le.mpr ⟨by linarith [pow_nonneg hw d], by linarith⟩
  have h : t^p*(1+t) ≤ (2+w^d)^(p+1) := by
    rw [pow_succ,← he.pow_abs t]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hc p) (by linarith)
      (by linarith) (by positivity)
  refine h.trans ?_
  rcases le_total (w^d) 1 with h1|h1
  · exact (pow_le_pow_left₀ (by positivity) (show 2+w^d ≤ 3 by linarith) (p+1)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hw (d*(p+1))]))
  · calc
      _ ≤ (3*w^d)^(p+1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow,← pow_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [Fintype X] in
theorem gram_id [Nonempty Y] (F : X → Y → ℝ) (x x' : X) :
    uniformRowGram (fun a b => F a b - 1) x x' =
    uniformRowGram F x x' - weightedExpect uniformWeight (F x) -
      weightedExpect uniformWeight (F x') + 1 := by
  unfold uniformRowGram
  change weightedExpect uniformWeight (fun y => (F x y - 1) * (F x' y - 1)) = _
  rw [show (fun y => (F x y - 1) * (F x' y - 1)) =
    (fun y => F x y * F x' y - F x y - F x' y + 1) by funext y; ring]
  rw [weightedExpect_add,weightedExpect_sub,weightedExpect_sub,
    weightedExpect_const _ uniformWeight_sum_eq_one]

theorem raw_eq (p : ℕ) (F : X → Y → ℝ) :
    uniformRowGramMoment p F = uniformGridRawMoment 2 p F := by
  rw [uniformRowGramMoment_eq_sourcePairGridMoment,uniformGridRawMoment_eq_source_block,
      uniformSourcePairGridMoment_eq_block_average]

/-- Row trimming plus a single UNCENTRED two-row test controls F-1,
    even if its row means are nonzero. No sign split or tail layers. -/
theorem gram_shortcut [Nonempty X] [Nonempty Y] (F : X → Y → ℝ)
    (hp : 0 < p) (he : Even p) (hd : 0 < d)
    (hF : ∀ x y, 0 ≤ F x y)
    (hrow : ∀ x, 1 - 1 / (d:ℝ) ≤ weightedExpect uniformWeight (F x))
    (hraw : uniformGridRawMoment 2 (d*(p+1)) F ≤ 2^(p+1)) :
    uniformGridRawMoment 2 p (fun x y => F x y - 1) ≤ (144 / (d:ℝ))^p := by
  let J := fun x y => F x y - 1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h1 (xx : X × X) :
      (d:ℝ)^p * uniformRowGram J xx.1 xx.2 ^ p +
      (d:ℝ)^(p+1) * uniformRowGram J xx.1 xx.2 ^ (p+1) ≤
      3^(p+1) * (1 + uniformRowGram F xx.1 xx.2 ^ (d*(p+1))) := by
    rw [← mul_pow,← mul_pow]
    apply scalar he
    · change 0 ≤ weightedExpect uniformWeight (fun y => F xx.1 y * F xx.2 y)
      exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg _)
        (mul_nonneg (hF _ _) (hF _ _))
    · have ha : (d:ℝ)-1 ≤ (d:ℝ) * weightedExpect uniformWeight (F xx.1) := by
        have := mul_le_mul_of_nonneg_left (hrow xx.1) hd'.le
        rwa [mul_sub,mul_one,mul_one_div,div_self hd'.ne'] at this
      have hb : (d:ℝ)-1 ≤ (d:ℝ) * weightedExpect uniformWeight (F xx.2) := by
        have := mul_le_mul_of_nonneg_left (hrow xx.2) hd'.le
        rwa [mul_sub,mul_one,mul_one_div,div_self hd'.ne'] at this
      unfold J
      rw [gram_id]
      linarith only [ha,hb]
  have ha :
      (d:ℝ)^p * uniformRowGramMoment p J + (d:ℝ)^(p+1) * uniformRowGramMoment (p+1) J ≤
      3^(p+1) * (1 + uniformRowGramMoment (d*(p+1)) F) := by
    have hsum : ∑ xx : X × X, uniformWeight xx = 1 := uniformWeight_sum_eq_one
    unfold uniformRowGramMoment
    conv_rhs => arg 2; lhs; rw [← hsum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro xx _
    convert mul_le_mul_of_nonneg_left (h1 xx) (uniformWeight_nonneg xx) using 1 <;> ring
  have hs : (d:ℝ)^p * uniformRowGramMoment p J ≤ 144^p := by
    refine le_trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (uniformRowGramMoment_nonneg (p+1) J))) (ha.trans ?_)
    rw [raw_eq]
    calc
      _ ≤ (3:ℝ)^(p+1) * (4:ℝ)^(p+1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hpp : 1 ≤ (2:ℝ)^(p+1) := one_le_pow₀ (by norm_num)
        rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
        have h2 : (2:ℝ) ≤ 2^(p+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=p)]
        nlinarith
      _ = (12:ℝ)^(p+1) := by rw [← mul_pow]; norm_num
      _ ≤ (12:ℝ)^(2*p) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  rw [← raw_eq, div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hs

/-- With d=9216 k^2 this gives precisely U(2,p)(F-1) <= 1/(8k)
    in raw moment form. -/
theorem gram_k [Nonempty X] [Nonempty Y] (F : X → Y → ℝ)
    (hk : 0 < k) (hp : 0 < p) (he : Even p)
    (hF : ∀ x y, 0 ≤ F x y)
    (hrow : ∀ x, 1 - 1 / (9216*(k:ℝ)^2) ≤ weightedExpect uniformWeight (F x))
    (hraw : uniformGridRawMoment 2 ((9216*k^2)*(p+1)) F ≤ 2^(p+1)) :
    uniformGridRawMoment 2 p (fun x y => F x y - 1) ≤ (1 / (8*(k:ℝ)))^(2*p) := by
  have hh := gram_shortcut F hp he (show 0 < 9216*k^2 by positivity)
    hF (by push_cast; exact hrow) hraw
  push_cast at hh
  rw [pow_mul]
  convert hh using 2
  field_simp
  ring

#print axioms gram_k

theorem power_holder {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {m : ℕ} (a : Ω → ℝ) (b : Fin m → Ω → ℝ)
    {C G : ℝ} (hk : 0 < k) (hm : m ≤ k) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (ha : weightedExpect uniformWeight (fun ω => |a ω|^2) ≤ C^2)
    (hb : ∀ i, weightedExpect uniformWeight (fun ω => |b i ω|^(2*k)) ≤ G^(2*k)) :
    |weightedExpect uniformWeight (fun ω => a ω * ∏ i, b i ω)| ≤ C * G^m := by
  let V : Unit ⊕ Fin m → Ω → ℝ := Sum.elim (fun _ => a) b
  let R : Unit ⊕ Fin m → ℕ := Sum.elim (fun _ => 2) (fun _ => 2*k)
  let L : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ => C) (fun _ => G)
  have hp (i) : 0 < R i := by cases i <;> simp [R,hk]
  have hr : ∑ i, 1 / (R i:ℝ) ≤ 1 := by
    simp [Fintype.sum_sum_type,R]
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have hm' : (m:ℝ)≤k := by exact_mod_cast hm
    field_simp
    linarith
  have hh := finite_probability_holder_many_signed uniformWeight uniformWeight_nonneg
    uniformWeight_sum_eq_one V (fun i => (R i:ℝ)) (by intro i; exact_mod_cast hp i) hr
  have hL (i) : 0 ≤ L i := by cases i <;> simp [L,hc,hg]
  have hmom (i) : (∑ ω, uniformWeight ω * |V i ω| ^ (R i:ℝ)) ≤ (L i)^(R i) := by
    simp only [Real.rpow_natCast]
    cases i with
    | inl x => exact ha
    | inr i => exact hb i
  have hn (i) : 0 ≤ ∑ ω, uniformWeight ω * |V i ω| ^ (R i:ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (uniformWeight_nonneg _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hres : |∑ ω, uniformWeight ω * ∏ i, V i ω| ≤ ∏ i, L i := by
    apply hh.trans
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hn i) _) (fun i _ =>
      (Real.rpow_le_rpow (hn i) (hmom i) (by positivity : 0 ≤ 1 / (R i:ℝ))).trans_eq
        (real_rpow_nat_root (hL i) (R i) (hp i)))
  simpa [weightedExpect,Fintype.prod_sum_type,V,L] using hres

/-- The non-pivot rows may have heterogeneous finite types. For a telescoping
    term take K_i=1 on the unused rows. -/
def term {m : ℕ} (Z : Fin m → Type*) (J : X → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ) (x : X) (z : ∀ i, Z i) :=
  weightedExpect uniformWeight (fun y => J x y * ∏ i, K i (z i) y)

theorem one_pivot {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    [Nonempty Y] (J : X → Y → ℝ) (K : ∀ i, Z i → Y → ℝ)
    {C G : ℝ} (hk : 0 < k) (hm : m ≤ k) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hK : ∀ i x y, 0 ≤ K i x y)
    (ha : uniformGridRawMoment 2 p J ≤ C^(2*p))
    (hb : ∀ i, uniformGridRawMoment (2*k) (k*p) (K i) ≤ G^((2*k)*(k*p))) :
    weightedExpect uniformWeight (fun z =>
      (weightedExpect uniformWeight (fun x => (term Z J K x z)^p))^k)
      ≤ (C * G^m)^(k*p) := by
  let a := conditionedCenteredArrayFactor k p J
  let b := fun i => conditionedSharedArrayFactor k p (K i)
  have he : weightedExpect uniformWeight (fun z =>
      (weightedExpect uniformWeight (fun x => (term Z J K x z)^p))^k) =
      weightedExpect uniformWeight (fun ys => a ys * ∏ i, b i ys) := by
    have hh := conditionedPair_mixed_moment_factorized Z k p J (fun (_ : Unit) (_ : Y) => (1:ℝ)) K
    have hu (ys : Fin k → Fin p → Y) :
        conditionedCenteredArrayFactor k p (fun (_ : Unit) (_ : Y) => (1:ℝ)) ys = 1 := by
      simp [conditionedCenteredArrayFactor,centeredKernelBlock,weightedExpect,uniformWeight]
    simp only [hu,mul_one] at hh
    refine Eq.trans ?_ hh
    congr 1
    funext z
    congr 1
    unfold weightedExpect
    rw [Fintype.sum_prod_type]
    simp [conditionedPairSummand,term,uniformWeight,Fintype.card_prod]
  have h1 : weightedExpect uniformWeight (fun ys => |a ys|^2) ≤ (C^(k*p))^2 := by
    have h := conditionedCenteredArrayFactor_moment_power k p J 2
    norm_num [sq_abs] at h
    have hgrid : weightedExpect uniformWeight (fun ys : Fin p → Y =>
        (centeredKernelBlock uniformWeight J ys)^2) = uniformGridRawMoment 2 p J := by
      rw [uniformGridRawMoment_eq_source_block]; rfl
    simp only [sq_abs]
    change weightedExpect uniformWeight (fun ys => (conditionedCenteredArrayFactor k p J ys)^2) ≤ _
    rw [h,hgrid]
    refine (pow_le_pow_left₀ (by rw [← raw_eq]; exact uniformRowGramMoment_nonneg _ _) ha k).trans_eq ?_
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  have h2 (i) : weightedExpect uniformWeight (fun ys => |b i ys|^(2*k)) ≤ (G^(k*p))^(2*k) := by
    unfold b
    rw [conditionedSharedArrayFactor_abs_moment_eq_grid k p _ (K i) (hK i),← pow_mul,
      Nat.mul_comm (k*p) (2*k)]
    exact hb i
  rw [he]
  refine (le_abs_self _).trans ((power_holder a b hk hm (by positivity) (by positivity) h1 h2).trans_eq ?_)
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (k*p) m]

#print axioms one_pivot

/-- Weighted Jensen, also valid when all weights vanish. -/
theorem mass_pow {Ω : Type*} [Fintype Ω] (w t : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < p) :
    |∑ i, w i * t i|^p ≤ (∑ i, w i)^(p-1) * (∑ i, w i * |t i|^p) := by
  let M := ∑ i, w i
  have hn : 0 ≤ M := Finset.sum_nonneg fun i _ => hw i
  rcases hn.eq_or_lt with hz|hz
  · have hw0 : ∀ i, w i = 0 := by
      intro i
      exact le_antisymm ((Finset.single_le_sum (f:=w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans hz.ge) (hw i)
    simp [hw0,hp.ne']
  have hu : ∑ i, w i / M = 1 := by rw [← Finset.sum_div]; exact div_self hz.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) p).map_sum_le
    (p:=fun i => |t i|) (fun i _ => div_nonneg (hw i) hz.le)
    hu (fun i _ => Set.mem_Ici.mpr (abs_nonneg (t i)))
  simp only [smul_eq_mul,div_mul_eq_mul_div,← Finset.sum_div, div_pow] at hj
  have h : (∑ i, w i * |t i|)^p ≤ M^(p-1) * (∑ i, w i * |t i|^p) := by
    have hh := (div_le_div_iff₀ (pow_pos hz p) hz).mp hj
    apply le_of_mul_le_mul_right _ hz
    conv_rhs => rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]
    exact hh.trans_eq (mul_comm _ _)
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ _).trans h
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)])

/-- q₀ is the product over all non-pivot edges DIVIDED by the old mean.
    q₁ is the remaining edge product. Their product has mean one. -/
theorem tilt {Z : Type*} [Fintype Z] (T : X → Z → ℝ)
    (q₀ : Z → ℝ) (q₁ : X → Z → ℝ) {A B R H : ℝ}
    (hk : 0 < k) (hp : 0 < p) (he : Even p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (h0 : ∀ z, 0 ≤ q₀ z ∧ q₀ z ≤ A)
    (h1 : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ B)
    (hmean : weightedExpect uniformWeight q₀ ≤ R)
    (hnorm : weightedExpect uniformWeight (fun z =>
      q₀ z * weightedExpect uniformWeight (fun x => q₁ x z)) = 1)
    (hcost : B^k * R^(k-1) * A ≤ 2^(k*p))
    (hmix : weightedExpect uniformWeight (fun z =>
      (weightedExpect uniformWeight (fun x => (T x z)^p))^k) ≤ H^(k*p)) :
    |weightedExpect uniformWeight (fun z =>
      q₀ z * weightedExpect uniformWeight (fun x => q₁ x z * T x z))| ≤ 2 * H := by
  let a := fun z => uniformWeight z * q₀ z
  let b := fun (z : Z) (x : X) => uniformWeight x * q₁ x z
  let W := fun zx : Z × X => a zx.1 * b zx.1 zx.2
  let U := fun z => weightedExpect uniformWeight (fun x => (T x z)^p)
  have ha (z) : 0 ≤ a z := mul_nonneg (uniformWeight_nonneg _) (h0 z).1
  have hb (z x) : 0 ≤ b z x := mul_nonneg (uniformWeight_nonneg _) (h1 x z).1
  have hw (zx) : 0 ≤ W zx := mul_nonneg (ha _) (hb _ _)
  have hU (z) : 0 ≤ U z := Finset.sum_nonneg fun x _ =>
    mul_nonneg (uniformWeight_nonneg _) (he.pow_nonneg _)
  have hsum : ∑ zx, W zx = 1 := by
    rw [Fintype.sum_prod_type, ← hnorm]
    simp only [W,a,b,weightedExpect,Finset.mul_sum,mul_assoc]
  have hid : weightedExpect uniformWeight (fun z =>
      q₀ z * weightedExpect uniformWeight (fun x => q₁ x z * T x z)) =
      ∑ zx, W zx * T zx.2 zx.1 := by
    rw [Fintype.sum_prod_type]
    simp only [W,a,b,weightedExpect,Finset.mul_sum,mul_assoc]
  have hinner : |∑ zx, W zx * T zx.2 zx.1|^p ≤ B * (∑ z, a z * U z) := by
    have h := mass_pow W (fun zx => T zx.2 zx.1) hw hp
    rw [hsum, one_pow,one_mul] at h
    refine h.trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    unfold W b U weightedExpect
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [he.pow_abs]
    have hle := mul_le_mul_of_nonneg_right (h1 x z).2
      (mul_nonneg (mul_nonneg (ha z) (uniformWeight_nonneg x))
        (he.pow_nonneg (T x z)))
    convert hle using 1 <;> ring
  have houter : (∑ z, a z * U z)^k ≤ R^(k-1) * (A * H^(k*p)) := by
    have ho := mass_pow a U ha hk
    simp only [abs_of_nonneg (hU _)] at ho
    refine (pow_le_pow_left₀ (Finset.sum_nonneg (fun z _ => mul_nonneg (ha z) (hU z)))
      (le_abs_self _) k).trans (ho.trans ?_)
    apply mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => ha z) hmean _)
      _ (Finset.sum_nonneg fun z _ => mul_nonneg (ha z) (pow_nonneg (hU z) _)) (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left hmix hA)
    unfold weightedExpect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    change (uniformWeight z * q₀ z) * U z ^ k ≤ A * (uniformWeight z * U z ^ k)
    nlinarith only [mul_le_mul_of_nonneg_right (h0 z).2
      (mul_nonneg (uniformWeight_nonneg z) (pow_nonneg (hU z) k))]
  rw [hid]
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (Nat.mul_pos hp hk).ne').mp
  rw [pow_mul]
  calc
    _ ≤ (B * (∑ z, a z * U z))^k := pow_le_pow_left₀ (by positivity) hinner k
    _ ≤ B^k * (R^(k-1) * (A * H^(k*p))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (B^k * R^(k-1) * A) * H^(k*p) := by ring
    _ ≤ 2^(k*p) * H^(k*p) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← mul_pow, Nat.mul_comm k p]

/-- One tilt term in the induction. Take L >= (4/alpha)^k and L^3 <= 2^p.
    All grid tests are uncentred. G can be taken as 1+1/(2k). -/
theorem weighted_pivot {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    [Nonempty X] [Nonempty Y]
    (F : X → Y → ℝ) (K : ∀ i, Z i → Y → ℝ)
    (q₀ : (∀ i, Z i) → ℝ) (q₁ : X → (∀ i, Z i) → ℝ)
    {G L : ℝ} (hk : 0 < k) (hm : m ≤ k) (hp : 0 < p) (he : Even p)
    (hG : 1 ≤ G) (hg : G^k ≤ 2) (hL : 1 ≤ L) (hpL : L^3 ≤ 2^p)
    (hF : ∀ x y, 0 ≤ F x y) (hK : ∀ i x y, 0 ≤ K i x y)
    (hrow : ∀ x, 1 - 1 / (9216*(k:ℝ)^2) ≤ weightedExpect uniformWeight (F x))
    (hraw : uniformGridRawMoment 2 ((9216*k^2)*(p+1)) F ≤ 2^(p+1))
    (hgrid : ∀ i, uniformGridRawMoment (2*k) (k*p) (K i) ≤ G^((2*k)*(k*p)))
    (h0 : ∀ z, 0 ≤ q₀ z ∧ q₀ z ≤ L^k)
    (h1 : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ L)
    (hmean : weightedExpect uniformWeight q₀ ≤ L)
    (hnorm : weightedExpect uniformWeight (fun z =>
      q₀ z * weightedExpect uniformWeight (fun x => q₁ x z)) = 1) :
    |weightedExpect uniformWeight (fun z => q₀ z * weightedExpect uniformWeight
      (fun x => q₁ x z * term Z (fun u y => F u y - 1) K x z))| ≤ 1 / (2*(k:ℝ)) := by
  have hc : L^k * L^(k-1) * L^k ≤ 2^(k*p) := by
    calc
      _ ≤ L^k * L^k * L^k := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.sub_le _ _)) (by positivity))
          (by positivity)
      _ = (L^3)^k := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
      _ ≤ (2^p)^k := pow_le_pow_left₀ (by positivity) hpL k
      _ = _ := by rw [← pow_mul, Nat.mul_comm p k]
  have hi := one_pivot Z (fun x y => F x y - 1) K hk hm (by positivity) (by positivity) hK
    (gram_k F hk hp he hF hrow hraw) hgrid
  refine (tilt _ q₀ q₁ hk hp he (by positivity) (by positivity) (by positivity)
    (by positivity) h0 h1 hmean hnorm hc hi).trans ?_
  have hgg := (pow_le_pow_right₀ hG hm).trans hg
  calc
    _ ≤ 2 * (1 / (8*(k:ℝ)) * 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgg (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms weighted_pivot

#print axioms gram_shortcut
#print axioms tilt
end
end Erdos787Analytic.Sub435Gram435
