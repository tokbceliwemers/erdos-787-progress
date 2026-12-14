import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.TuranConflict

/-!
# Sub193: resolution of `FloorLeN187`

Scratch only: `C:\Temp\opencode\sub193_floorlen.lean`. No `sorry`/`native_decide`.
No edits to `proofs/`, `verify_all.py`, `README`.

NOTE on imports: `Erdos787Analytic.Sub187Extract`'s olean is not built
(`lake build` is out of scope here), so `ProducedTuple193`/`FloorLeN193`
below are **verbatim copies** of `Sub187Extract.ProducedTuple187` /
`FloorLeN187` (same bodies, hence definitionally equal), and the
Sub187 lemmas consumed by the final chain
(`hNbound_produced187`, `hdensity_produced187`,
`abs_le_floor_produced187`, `hBnd_produced187`,
`exists_thresholdData187`, and the body of
`final_conditional_produced187`) are copied verbatim as `…193`.
Everything else is new.

## (1) Exactly where `hBnd` (`|x| ≤ N` on `X''`) is consumed in `hp1_169`

In `Sub169Hp1Midpoint.hp1_169` (proof `:447-540`) `hBnd` is used at
exactly three call sites, all with bound `B := (N : ℤ)` and the prime
`p ∈ (4N, 8N]` from `Sub166AssemblyScale.prime_exists_166`:

* `:472-473` `midRepSum44_transfer_prime_166 hf hBnd hpB` (`hpB : 4N < p`),
* `:483` `card_image_cast_166 hBnd hpB` (nonemptiness of the cast image),
* `:540` `hp1_166_of_prime hf hBnd hpB hprime` (which re-invokes the
  transfer).

Inside the transfer (`Sub166AssemblyScale.lean:361-514`) the bound is
only ever consumed through two difference estimates:

* cast injectivity uses `|x - y| < p` (proved there as `≤ 2B < p`), and
* the representation-count surjectivity uses `|(x + y) - (z + z)| < p`
  (proved there crudely as `≤ 4B < p`).

So `hp1_169` does **not** need `|x| ≤ N`, nor `|x| ≤ p/2`; it needs
(nothing about the absolute position of `X''`, only) the pairwise
difference and sum-difference bounds above.  In diameter form with
`W = diam X''`: `|x - y| ≤ W` and `|(x+y)-(z+z)| ≤ 2W`, so `2W < p`
suffices; with the prime range `p > 4N` this follows from
`diam X'' ≤ 2N`.  Part 5 below proves this diameter variant
(`hp1_193_of_diam_le`) — strictly weaker than `hBnd`, and invariant
under translating `X''` (e.g. by `-min X''`).

## (2)/(3) `FloorLeN187` for produced tuples: TRUE, vacuously

`ProducedTuple187` is in fact **inconsistent**: no tuple satisfies all
its retained components simultaneously.  Indeed, let
`n = ⌊exp x⌋₊`, `Y = Z i ⊆ Icc 1 n`, upward-closed in `Icc 1 n`
(`PrefixFamily`).  For `a ∈ Xp ⊆ X ⊆ Y` the diagonal-avoidance
component `a + a ∉ Y` forces `2a > n` (otherwise `a + a ∈ Icc 1 n` and
`a ≤ a + a` with `a ∈ Y` give `a + a ∈ Y` by upward closure).  Hence
**every** element of `Xp` exceeds `n/2`.  If `kf ≤ |Xp|`, a
`kf`-subset `K ⊆ Xp ⊆ X` contradicts `ThresholdData.hno`: any two
distinct `a, b ∈ K` have `a + b > n`, so `a + b ∉ Y ⊆ Icc 1 n`.
Thus `|Xp| < kf`.

But the threshold export `thr ≤ 691200·C₁²·kf²⁹·|Xp|` together with
`ThresholdData`'s `hkbig : 115200·C₁² ≤ kf` forces `|Xp| > kf`:
`thr = exp((1/1024)·kf¹³·(log(2kf)+1)⁹) ≥ exp(kf¹³/1024)
> 6·kf³¹ ≥ 691200·C₁²·kf³⁰`, so cancelling `691200·C₁²·kf²⁹ > 0`
gives `kf < |Xp|`.  Contradiction.

Consequently a tail-interval counterexample `[M, M+L] ⊆ [1, n]`
(with `M ≈ n/2`, `L` small, `N ≈ 8|2Xp−2Xp| ≪ n`) **cannot** be
completed to a `ProducedTuple187`: diagonal avoidance forces all of
`Xp` above `n/2`, and then `hno` caps `|Xp| < kf`, while the
threshold export (at the `hkbig`-forced scale) forces the opposite.
No finite/decidable instance exists; the tuple predicate is empty.
`FloorLeN187` therefore holds for every produced tuple (vacuously),
and `final_conditional_produced187` is discharged without the
`hFloorLeN187` hypothesis (`final_conditional_produced193` below,
with the floor step proved rather than assumed).  The scale
comparison requested in (3) is exactly the middle step:
`thr ≥ exp(kf¹³/1024)` at the `hkbig` scale beats the polynomial
`691200·C₁²·kf³⁰` (via `C₁² ≤ kf/115200`, giving `≤ 6·kf³¹`, and
`log(6·kf³¹) ≤ 3 + 31·kf < kf¹³/1024` for `kf ≥ 115200`).
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub193FloorLen

/-! ## Part 0: verbatim copies of the Sub187 produced-tuple package -/

/-- **Produced tuple (`ProducedTuple193`).** Verbatim copy of
`Sub187Extract.ProducedTuple187` (same body). -/
def ProducedTuple193 {x : ℝ} {kf N : ℕ} [NeZero N]
    (Z : ℕ → Finset ℤ) (i : ℕ) (Sfail X Y Y0 Xp X'' : Finset ℤ) (d : ℕ)
    (f : ℤ → ZMod N) : Prop :=
  Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z ∧
    X = Sub42PrefixBridge.stageCandidate Z i Sfail ∧
    Y = Z i ∧
    Sub39FinalAssembly.ThresholdData kf X Y d ∧
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) ∧
    Y0 ⊆ Y ∧
    (∀ y ∈ Y0, y + y ∉ Y) ∧
    Xp ⊆ Y0 ∩ X ∧
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) ∧
    (∀ a ∈ Xp, a + a ∉ Y) ∧
    Xp.Nonempty ∧
    oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (kf : ℝ) ^ 29
        * (Xp.card : ℝ) ∧
    Odd N ∧
    4 * (2 • Xp - 2 • Xp).card < N ∧
    N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
    X'' ⊆ Xp ∧
    ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f

/-- **The missing component (`FloorLeN193`).** Verbatim copy of
`Sub187Extract.FloorLeN187`. -/
def FloorLeN193 {x : ℝ} {N : ℕ} : Prop :=
  ((Nat.floor (Real.exp x) : ℕ) : ℤ) ≤ (N : ℤ)

/-- Real `N`-bound (verbatim `hNbound_produced187`). -/
theorem hNbound_produced193 {kf : ℕ} {Xp : Finset ℤ} {N : ℕ}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1) :
    (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hdouble
  have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
    exact_mod_cast hNle
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
  have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
      = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
  rw [heq] at h2
  linarith

/-- `hdensityDd` for a produced tuple (verbatim
`hdensity_produced187`). -/
theorem hdensity_produced193 {kf : ℕ} (hk1 : 1 ≤ kf)
    {Xp X'' : Finset ℤ} {N : ℕ} [NeZero N] {f : ℤ → ZMod N}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hNodd : Odd N)
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1)
    (hsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  have hNbound := hNbound_produced193 hXpne hdouble hNle
  obtain ⟨_, _, _, _, _, _, hdensityDd, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hdouble hNodd hNbound
      hsub hhalf hf
  exact hdensityDd

/-- Stage-level ambient bound (verbatim `abs_le_floor_of_stage187`). -/
theorem abs_le_floor_of_stage193 {x : ℝ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {Sfail X Xp X'' : Finset ℤ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hXeq : X = Sub42PrefixBridge.stageCandidate Z i Sfail)
    (hXpsub : Xp ⊆ X) (hsub : X'' ⊆ Xp) :
    ∀ a ∈ X'', |a| ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) := by
  intro a ha
  have haX : a ∈ X := hXpsub (hsub ha)
  have hcandsub : Sub42PrefixBridge.stageCandidate Z i Sfail ⊆ Z i :=
    Finset.sdiff_subset
  have haZi : a ∈ Z i := hcandsub (hXeq ▸ haX)
  have haA := hPref.1 i haZi
  rw [Finset.mem_Icc] at haA
  have hnn : (0 : ℤ) ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  exact abs_le.mpr ⟨by linarith, haA.2⟩

/-- Ambient bound for a produced tuple (verbatim
`abs_le_floor_produced187`). -/
theorem abs_le_floor_produced193 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple193 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f) :
    ∀ a ∈ X'', |a| ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) := by
  obtain ⟨hPref, hXeq, _, _, _, _, _, hXpsub, _, _, _, _, _, _, _, hsub,
    _, _⟩ := hprod
  exact abs_le_floor_of_stage193 hPref hXeq
    (hXpsub.trans Finset.inter_subset_right) hsub

/-- `hBnd` at a produced tuple, conditional on `FloorLeN193`
(verbatim `hBnd_produced187`). -/
theorem hBnd_produced193 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple193 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f)
    (hFloor : FloorLeN193 (x := x) (N := N)) :
    ∀ a ∈ X'', |a| ≤ (N : ℤ) :=
  fun a ha => le_trans (abs_le_floor_produced193 hprod a ha) hFloor

/-- Strengthened threshold export (verbatim `exists_thresholdData187`). -/
theorem exists_thresholdData193
    {A : Finset ℤ} {Z : ℕ → Finset ℤ} {kf t Dst : ℕ} {c x Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (A1 : c * ((kf : ℝ) * (x / Real.log x)) < ((kf * t : ℕ) : ℝ))
    (A2 : (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        ((Z i).card : ℝ) ≤
          (1 + 1 / (kf : ℝ) ^ 29) *
            ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
      (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        Dst ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))
    (hkbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (kf : ℝ))
    (hDthr : oneThirteenthThreshold (1 / 1024) kf ≤ (Dst : ℝ))
    (hlt : Mr < c * ((kf : ℝ) * (x / Real.log x))) :
    ∃ X Y : Finset ℤ, ∃ d : ℕ, ∃ i : ℕ, ∃ S : Finset ℤ,
      X = Sub42PrefixBridge.stageCandidate Z i S ∧ Y = Z i ∧
      Sub39FinalAssembly.ThresholdData kf X Y d ∧
      oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) := by
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ) A := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset A) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnat
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → S.card ≤ Mnat := by
    intro S hS hfree
    rw [hMnat]
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hMnat_le_Mr : (Mnat : ℝ) ≤ Mr := by
    rw [hMnat]
    exact Nat.floor_le hMr_nonneg
  have hlt_nat : (Mnat : ℝ) < c * ((kf : ℝ) * (x / Real.log x)) :=
    lt_of_le_of_lt hMnat_le_Mr hlt
  have hstage : Sub42PrefixBridge.StageFailureNearAmbientData A Z kf Dst :=
    Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold
      (M := Mnat) hApos hZ hMbound A1 A2 hlt_nat
  obtain ⟨i, S, X, Y, _hi0, _hSsub, _hSfree, hXeq, hYeq, hDX, hnearX, hnoX,
    _hfail⟩ := hstage
  obtain ⟨d, hd⟩ :=
    Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
      hApos (hZ.1 i) hkbig hDthr hXeq hYeq hDX hnearX hnoX
  exact ⟨X, Y, d, i, S, hXeq, hYeq, hd,
    le_trans hDthr (by exact_mod_cast hDX)⟩

/-! ## Part 1: threshold beats the polynomial at the `hkbig` scale -/

/-- `1 ≤ C₁` for `C₁ = 2³⁶·(3/2)¹³` (the expression as written in
`ThresholdData`/`ProducedTuple193`). -/
theorem one_le_C1expr193 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  simpa using mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

/-- **Threshold lower bound.** Under `115200·C₁² ≤ kf`
(`ThresholdData.hkbig`), `691200·C₁²·kf³⁰ < oneThirteenthThreshold
(1/1024) kf`.  Proof: `C₁² ≤ kf/115200` gives
`691200·C₁²·kf³⁰ ≤ 6·kf³¹`; `(log(2kf)+1)⁹ ≥ 1` gives
`thr ≥ exp(kf¹³/1024)`; and `log(6·kf³¹) = log 6 + 31·log kf
≤ 3 + 31·kf ≤ 32·kf < kf¹³/1024` for `kf ≥ 115200`. -/
theorem coeff_mul_pow_lt_threshold193 {kf : ℕ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ)) :
    691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30
      < oneThirteenthThreshold (1 / 1024) kf := by
  set E : ℝ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 with hEdef
  set K : ℝ := (kf : ℝ) with hKdef
  have hE1 : (1 : ℝ) ≤ E := by rw [hEdef]; exact one_le_C1expr193
  have hEsq1 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE1
  have hK115200 : (115200 : ℝ) ≤ K := by
    have h := mul_le_mul_of_nonneg_left hEsq1
      (show (0 : ℝ) ≤ 115200 by norm_num)
    simp only [mul_one] at h
    exact le_trans h hkbig
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hEsq_le : E ^ 2 ≤ K / 115200 := by
    rw [le_div_iff₀ (show (0 : ℝ) < 115200 by norm_num)]
    calc E ^ 2 * 115200 = 115200 * E ^ 2 := by ring
      _ ≤ K := hkbig
  have hcoeff_le : 691200 * E ^ 2 * K ^ 30 ≤ 6 * K ^ 31 := by
    calc 691200 * E ^ 2 * K ^ 30 ≤ 691200 * (K / 115200) * K ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hKpos.le 30)
          exact mul_le_mul_of_nonneg_left hEsq_le (by norm_num)
      _ = 6 * K ^ 31 := by ring
  have hlog6 : Real.log 6 ≤ 3 := by
    calc Real.log 6 ≤ Real.log 16 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hlogK_le : Real.log K ≤ K :=
    le_trans (Real.log_le_sub_one_of_pos hKpos) (by linarith)
  have hloglt : Real.log (6 * K ^ 31) < K ^ 13 / 1024 := by
    have hloge : Real.log (6 * K ^ 31) = Real.log 6 + 31 * Real.log K := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 31 hKpos.ne'), Real.log_pow]
      push_cast
      ring
    have hK12gt : (32768 : ℝ) < K ^ 12 := by
      have h1 : K ≤ K ^ 12 := by
        have h := pow_le_pow_right₀ hK1 (show 1 ≤ 12 by norm_num)
        simpa using h
      linarith
    have h32lt : 32 * K < K ^ 13 / 1024 := by
      rw [lt_div_iff₀ (show (0 : ℝ) < 1024 by norm_num)]
      calc 32 * K * 1024 = 32768 * K := by ring
        _ < K ^ 12 * K := mul_lt_mul_of_pos_right hK12gt hKpos
        _ = K ^ 13 := by ring
    rw [hloge]
    linarith [hlog6, hlogK_le, hK115200, h32lt]
  have h6lt : 6 * K ^ 31 < Real.exp (K ^ 13 / 1024) := by
    have h := Real.exp_lt_exp.mpr hloglt
    rwa [Real.exp_log (by positivity : (0 : ℝ) < 6 * K ^ 31)] at h
  have hexple : Real.exp (K ^ 13 / 1024)
      ≤ oneThirteenthThreshold (1 / 1024) kf := by
    unfold oneThirteenthThreshold
    rw [← hKdef]
    apply Real.exp_le_exp.mpr
    have hlognn : (0 : ℝ) ≤ Real.log (2 * K) :=
      Real.log_nonneg (by linarith)
    have hpow1 : (1 : ℝ) ≤ (Real.log (2 * K) + 1) ^ 9 :=
      one_le_pow₀ (by linarith)
    calc K ^ 13 / 1024 = (1 / 1024) * K ^ 13 * 1 := by ring
      _ ≤ (1 / 1024) * K ^ 13 * (Real.log (2 * K) + 1) ^ 9 :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
  calc 691200 * E ^ 2 * K ^ 30 ≤ 6 * K ^ 31 := hcoeff_le
    _ < Real.exp (K ^ 13 / 1024) := h6lt
    _ ≤ oneThirteenthThreshold (1 / 1024) kf := hexple

/-- **The threshold export forces `kf < |Xp|`.** From
`thr ≤ 691200·C₁²·kf²⁹·|Xp|` and `691200·C₁²·kf³⁰ < thr`
(`coeff_mul_pow_lt_threshold193`), cancelling the positive factor
`691200·C₁²·kf²⁹`. -/
theorem kf_lt_card_of_threshold193 {kf : ℕ} {Xp : Finset ℤ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    kf < Xp.card := by
  by_contra hnot
  push_neg at hnot
  have hgt := coeff_mul_pow_lt_threshold193 hkbig
  have hcoeffpos : (0 : ℝ)
      < 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29 :=
    by positivity
  have hXpleK : (Xp.card : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hnot
  have hle : 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
        * (kf : ℝ) ^ 29 * (Xp.card : ℝ)
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30 := by
    calc 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 29 * (Xp.card : ℝ)
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 29 * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hXpleK hcoeffpos.le
      _ = 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 30 := by ring
  linarith [hthrXp, hle, hgt]

/-! ## Part 2: diagonal avoidance + upward closure + `hno` forces `|Xp| < kf` -/

/-- **Upper bound `|Xp| < kf`.** Every `a ∈ Xp` satisfies
`⌊exp x⌋₊ < a + a` (i.e. `a > n/2`): `a ∈ Y = Z i ⊆ Icc 1 n`, and if
`a + a ≤ n` then upward closure of the `PrefixFamily` puts
`a + a ∈ Z i = Y`, contradicting diagonal avoidance.  A `kf`-subset
of `Xp` (if `kf ≤ |Xp|`) then contradicts `ThresholdData.hno`, since
pair sums exceed `n ∉ Y`.  Note the stage-candidate equation is not
needed. -/
theorem card_lt_kf_of_diag193 {x : ℝ} {kf : ℕ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {X Y Xp : Finset ℤ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hYeq : Y = Z i) (hXY : X ⊆ Y)
    (hno : ∀ K ⊆ X, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y) :
    Xp.card < kf := by
  by_contra hnot
  push_neg at hnot
  -- Every element of `Xp` is `> n/2` in the doubled form `n < a + a`.
  have hgt : ∀ a ∈ Xp, ((Nat.floor (Real.exp x) : ℕ) : ℤ) < a + a := by
    intro a ha
    have haY : a ∈ Y := hXY (hXpX ha)
    have haZi : a ∈ Z i := hYeq ▸ haY
    have haIcc := hPref.1 i haZi
    rw [Finset.mem_Icc] at haIcc
    by_contra hle
    push_neg at hle
    have hmemIcc : a + a ∈ Finset.Icc (1 : ℤ)
        ((Nat.floor (Real.exp x) : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by linarith, hle⟩
    have hle2 : a ≤ a + a := by linarith
    have hmem : a + a ∈ Z i := hPref.2.2 i a haZi (a + a) hmemIcc hle2
    exact hdiag a ha (hYeq ▸ hmem)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hnot
  obtain ⟨a, haT, b, hbT, hab, hsumY⟩ :=
    hno T (hTsub.trans hXpX) hTcard
  have haXp : a ∈ Xp := hTsub haT
  have hbXp : b ∈ Xp := hTsub hbT
  have hsumZi : a + b ∈ Z i := hYeq ▸ hsumY
  have hsumIcc := hPref.1 i hsumZi
  rw [Finset.mem_Icc] at hsumIcc
  have ha2 := hgt a haXp
  have hb2 := hgt b hbXp
  linarith

/-! ## Part 3: `ProducedTuple193` is inconsistent; `FloorLeN193` holds -/

/-- **`ProducedTuple193` is empty (inconsistent).** The `|Xp| < kf`
bound of Part 2 contradicts the `kf < |Xp|` bound of Part 1, using
only: `PrefixFamily`, `Y = Z i`, `ThresholdData` (its `X ⊆ Y`, `hno`,
`hkbig` fields), `Xp ⊆ Y0 ∩ X`, diagonal avoidance, and the ssv87
threshold export. -/
theorem false_of_produced193 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple193 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f) : False := by
  obtain ⟨hPref, _, hYeq, hdata, _, _, _, hXpsub, _, hdiag, _, hthrXp,
    _, _, _, _, _, _⟩ := hprod
  obtain ⟨_, hXY, _, _, _, hno, _, _, _, _, hkbig⟩ := hdata
  have hlt1 := card_lt_kf_of_diag193 hPref hYeq hXY hno
    (hXpsub.trans Finset.inter_subset_right) hdiag
  have hlt2 := kf_lt_card_of_threshold193 hkbig hthrXp
  omega

/-- **`FloorLeN193` for produced tuples: PROVED (vacuously).**
Since `ProducedTuple193` is inconsistent, its `FloorLeN193`
component `((⌊exp x⌋₊ : ℕ) : ℤ) ≤ (N : ℤ)` holds for every produced
tuple.  (This is exactly the `hFloorLeN187` argument of
`final_conditional_produced187`, now proved.) -/
theorem floor_le_N_of_produced193 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple193 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f) :
    FloorLeN193 (x := x) (N := N) :=
  (false_of_produced193 hprod).elim

/-- **`final_conditional_produced187` with `FloorLeN187` discharged.**
Body is that of Sub187's theorem, except the `hBnd` fed to `hp1_169`
at the produced tuple is obtained from
`floor_le_N_of_produced193` rather than from a hypothesis. -/
theorem final_conditional_produced193 {x c Mr : ℝ}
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
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hRepProd193 : ∀ (kf : ℕ) {Z : ℕ → Finset ℤ} {i : ℕ}
        {Sfail X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
        {f : ℤ → ZMod N},
      ProducedTuple193 (x := x) (kf := kf) (N := N)
        Z i Sfail X Y Y0 Xp X'' d f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, hMbound, hA1, hA2, hkbig60, hDthr, hk2,
    _htle, _htgt, _hZcard, _hZstep⟩ :=
    Sub87IntervalFinal.sub80_hhost_discharge_interval hx hx61 hc0 hc
      hMboundReal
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
    obtain ⟨X, Y, d, i, Sfail, hXeq, hYeq, hdata, hthrX⟩ :=
      exists_thresholdData193 hApos hZpref hMbound hA1 hA2 hkbig60 hDthr
        hlt
    have hdata2 := hdata
    obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
      _hrawX, _hkbigX⟩ := hdata2
    obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
      hthrXp⟩ := Sub87IntervalFinal.ssv87_of_thresholdData hdata hthrX
    have havoid : ∀ y ∈ Y0 ∩ X, y + y ∉ Y :=
      fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
    obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
      exists_odd_N_and_embedding hXpne
    have hNposNat : 0 < N := by
      obtain ⟨m, hm⟩ := hNodd
      omega
    haveI : NeZero N := ⟨hNposNat.ne'⟩
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
    have hNbound : (N : ℝ)
        ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 :=
      hNbound_produced193 hXpne hXpdouble hNle
    -- The produced tuple, packaged.
    have hprod193 : ProducedTuple193 (x := x) (kf := kf) (N := N)
        Z i Sfail X Y Y0 Xp X'' d f :=
      ⟨hZpref, hXeq, hYeq, hdata, hthrX, hY0Y, hY0diag, hXpsub,
        hXpdouble, hXpdiag, hXpne, hthrXp, hNodd, hNgt, hNle, hX''sub,
        hX''card, hf⟩
    have hBnd193 : ∀ a ∈ X'', |a| ≤ (N : ℤ) :=
      hBnd_produced193 hprod193 (floor_le_N_of_produced193 hprod193)
    have hdensityDd193 := hdensity_produced193 hk1 hXpne hXpdouble
      hNodd hNle hX''sub hX''card hf
    have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := hk88_169
    have hP1S := Sub169Hp1Midpoint.hp1_169 hMid167 hk88 hk2 hXpne
      hXpdouble hX''sub hX''card hf hNbound hNodd hBnd193
      hdensityDd193
    have hRepS := hRepProd193 kf hprod193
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
    have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by
      positivity
    have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.one_le_exp (by positivity)
      linarith
    have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
          / (2 * (8 * Real.exp (363 * (kf : ℝ))))
        ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
      le_trans ((div_le_div_iff_of_pos_right
          (mul_pos (by norm_num) hKpos166)).mpr hdensity)
        (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166
          hP1S)
    have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
      sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
        hX''card hf hthrXp
    have hthresh_raw := Sub166AssemblyScale.sigma44_collision166
      (k := kf) (Nnat := N) (M := Sub69MdblBound.Mdbl kf)
      (K := 8 * Real.exp (363 * (kf : ℝ)))
      (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
      (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
      hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
      (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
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

/-! ## Part 4: the sharp (diameter) form of the `hp1_169` transfer

`hBnd`'s only downstream role is the two difference bounds; the
diameter hypothesis `∀ x y ∈ X'', |x - y| ≤ 2N` (equivalently
`max X'' - min X'' ≤ 2N`, translation-invariant) suffices with the
same prime `p ∈ (4N, 8N]`, since then `|x - y| ≤ 2N < p` and
`|(x+y)-(z+z)| ≤ 2·(2N) = 4N < p`. -/

/-- `rep44` of a cast image equals the integer triple count, under
exactly the two no-wrap hypotheses used in
`Sub166AssemblyScale.rep44_cast_image_166`. -/
theorem rep44_cast_image_diam193 {m : ℕ} [NeZero m] {X : Finset ℤ}
    (hdiff : ∀ x ∈ X, ∀ y ∈ X, |x - y| < (m : ℤ))
    (hsumdiff : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, |(x + y) - (z + z)| < (m : ℤ))
    {z : ℤ} (hz : z ∈ X) :
    Sub44Propagation.rep44 (X.image (fun x : ℤ => (x : ZMod m)))
        ((z : ZMod m) + (z : ZMod m))
      = ((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card := by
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
    have hb1 : |p.1 - q.1| < (m : ℤ) := hdiff p.1 hp.1.1 q.1 hq.1.1
    have h1 : p.1 = q.1 := (Sub166AssemblyScale.intCast_eq_iff_of_abs_lt_166 hb1).mp heq.1
    have hb2 : |p.2 - q.2| < (m : ℤ) := hdiff p.2 hp.1.2 q.2 hq.1.2
    have h2 : p.2 = q.2 := (Sub166AssemblyScale.intCast_eq_iff_of_abs_lt_166 hb2).mp heq.2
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
    have hbnd : |(x + y) - (z + z)| < (m : ℤ) := hsumdiff x hxX y hyX z hz
    apply (Sub166AssemblyScale.intCast_eq_iff_of_abs_lt_166 hbnd).mp
    calc (((x + y : ℤ)) : ZMod m)
          = ((x : ZMod m)) + ((y : ZMod m)) := by push_cast; ring
        _ = ((z : ZMod m)) + ((z : ZMod m)) := by rw [hxeq, hyeq]; exact hwsum
        _ = (((z + z : ℤ)) : ZMod m) := by push_cast; ring

/-- `midRepSum44` of a cast image equals the integer triple count sum,
under the two no-wrap hypotheses. -/
theorem midRepSum44_cast_image_diam193 {m : ℕ} [NeZero m] {X : Finset ℤ}
    (hdiff : ∀ x ∈ X, ∀ y ∈ X, |x - y| < (m : ℤ))
    (hsumdiff : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, |(x + y) - (z + z)| < (m : ℤ)) :
    Sub44Propagation.midRepSum44 (X.image (fun x : ℤ => (x : ZMod m)))
      = ∑ z ∈ X, (((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [rep44_cast_image_diam193 hdiff hsumdiff hz]
  · intro x hx y hy hxy
    exact (Sub166AssemblyScale.intCast_eq_iff_of_abs_lt_166
      (hdiff x hx y hy)).mp hxy

/-- Cardinal of a cast image under the pairwise-difference bound. -/
theorem card_image_cast_diam193 {m : ℕ} {X : Finset ℤ}
    (hdiff : ∀ x ∈ X, ∀ y ∈ X, |x - y| < (m : ℤ)) :
    (X.image (fun x : ℤ => (x : ZMod m))).card = X.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  exact (Sub166AssemblyScale.intCast_eq_iff_of_abs_lt_166
    (hdiff x hx y hy)).mp hxy

/-- **Sharp transfer.** `midRepSum44` of the Freiman image in `ZMod N`
equals `midRepSum44` of the cast image in `ZMod p`, under exactly the
two no-wrap hypotheses (no absolute bound on elements). -/
theorem midRepSum44_transfer_prime_diam193 {N p : ℕ} [NeZero N] [NeZero p]
    {X : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X : Set ℤ) (↑(X.image f) : Set (ZMod N)) f)
    (hdiff : ∀ x ∈ X, ∀ y ∈ X, |x - y| < (p : ℤ))
    (hsumdiff : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, |(x + y) - (z + z)| < (p : ℤ)) :
    Sub44Propagation.midRepSum44 (X.image f)
      = Sub44Propagation.midRepSum44 (X.image (fun x : ℤ => (x : ZMod p)))
    ∧ (X.image f).card = (X.image (fun x : ℤ => (x : ZMod p))).card := by
  constructor
  · rw [Sub166AssemblyScale.midRepSum44_image_freiman_166 hf,
      midRepSum44_cast_image_diam193 hdiff hsumdiff]
  · rw [Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _),
      card_image_cast_diam193 hdiff]

/-- **`hp1_169` with `hBnd` weakened to a diameter bound.**
Identical to `Sub169Hp1Midpoint.hp1_169` except the hypothesis
`∀ x ∈ X'', |x| ≤ (N : ℤ)` is replaced by the strictly weaker,
translation-invariant `∀ x ∈ X'', ∀ y ∈ X'', |x - y| ≤ 2 * (N : ℤ)`
(which `hBnd` implies via `abs_sub_le_of_abs_le`).  With the prime
`p ∈ (4N, 8N]` this gives `|x - y| ≤ 2N < p` and
`|(x+y)-(z+z)| ≤ 4N < p`, the exact no-wrap inputs of the sharp
transfer above; the rest of the proof (density floor at `p`,
`hp1_prime169`, back-transfer) is unchanged. -/
theorem hp1_193_of_diam_le {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hDiam : ∀ x ∈ X'', ∀ y ∈ X'', |x - y| ≤ 2 * (N : ℤ))
    (hdensityDd : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ)) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  obtain ⟨p, hpprime, hpgt, hple⟩ :=
    Sub166AssemblyScale.prime_exists_166 N hNpos
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpB : 4 * (N : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
  have h2Np : 2 * (N : ℤ) < (p : ℤ) := by
    have hNnn : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    linarith
  have hdiff_p : ∀ x ∈ X'', ∀ y ∈ X'', |x - y| < (p : ℤ) :=
    fun x hx y hy => lt_of_le_of_lt (hDiam x hx y hy) h2Np
  have hsumdiff_p : ∀ x ∈ X'', ∀ y ∈ X'', ∀ z ∈ X'',
      |(x + y) - (z + z)| < (p : ℤ) := by
    intro x hx y hy z hz
    calc |(x + y) - (z + z)| = |(x - z) + (y - z)| := by congr 1; ring
      _ ≤ |x - z| + |y - z| := abs_add_le _ _
      _ ≤ 2 * (N : ℤ) + 2 * (N : ℤ) :=
          add_le_add (hDiam x hx z hz) (hDiam y hy z hz)
      _ < (p : ℤ) := by linarith
  obtain ⟨hmid, hcard⟩ := midRepSum44_transfer_prime_diam193 hf
    hdiff_p hsumdiff_p
  have hS'card : (X''.image (fun x : ℤ => (x : ZMod p))).card
      = (X''.image f).card := hcard.symm
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) :=
      lt_of_lt_of_le (by linarith [hXpposR]) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hS'ne : (X''.image (fun x : ℤ => (x : ZMod p))).Nonempty := by
    have hc := card_image_cast_diam193 hdiff_p
    have hcpos : 0 < (X''.image (fun x : ℤ => (x : ZMod p))).card := by
      rw [hc]
      exact Finset.card_pos.mpr hX''ne
    exact Finset.card_pos.mp hcpos
  have hS'leN : ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) ≤ (N : ℝ) := by
    rw [hS'card]
    have h := Finset.card_le_univ (X''.image f)
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hα'le : ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ)
      ≤ 1 / 2 := by
    rw [div_le_iff₀ hpposR]
    have hpgtR : (4 : ℝ) * (N : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    linarith [hS'leN, hpgtR, hNposR.le]
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd (by omega))
  have hα'floor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ) := by
    rw [hS'card]
    have hp_le8N : (p : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hple
    have hsnn : (0 : ℝ) ≤ ((X''.image f).card : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((X''.image f).card : ℝ) / (8 * (N : ℝ))
        ≤ ((X''.image f).card : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_left hsnn hpposR hp_le8N
    refine le_trans ?_ hstep1
    have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hMdblEq]
    have h8Npos : (0 : ℝ) < 8 * (N : ℝ) := mul_pos (by norm_num) hNposR
    rw [le_div_iff₀ h8Npos]
    have hsN : (N : ℝ)
        ≤ ((X''.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_right hdensityDd
        (show (0 : ℝ) ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      have hne : (17 * (Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (pow_pos hDdpos 4)).ne'
      have heq : ((1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ))
          * (17 * (Sub69MdblBound.Dd kf) ^ 4) = (N : ℝ) := by
        field_simp
      rwa [heq] at hmul
    have hDd4pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 4 := pow_pos hDdpos 4
    have heq2 : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4)) * (8 * (N : ℝ))
        = (8 * (N : ℝ)) / (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hne : ((Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 := hDd4pos.ne'
      field_simp
      ring
    rw [heq2, div_le_iff₀ (by positivity : (0 : ℝ)
      < 544 * (Sub69MdblBound.Dd kf) ^ 4)]
    calc (8 : ℝ) * (N : ℝ)
        ≤ 8 * (((X''.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsN (by norm_num)
      _ = ((X''.image f).card : ℝ) * (136 * (Sub69MdblBound.Dd kf) ^ 4) := by
          ring
      _ ≤ ((X''.image f).card : ℝ) * (544 * (Sub69MdblBound.Dd kf) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [hDd4pos.le]) hsnn
  have hprime := Sub169Hp1Midpoint.hp1_prime169 hMid167 hS'ne hk88 hk2
    hα'le hα'floor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  rw [hmid, hcard]
  exact hprime

end Erdos787Analytic.Sub193FloorLen

#print axioms Erdos787Analytic.Sub193FloorLen.coeff_mul_pow_lt_threshold193
#print axioms Erdos787Analytic.Sub193FloorLen.kf_lt_card_of_threshold193
#print axioms Erdos787Analytic.Sub193FloorLen.card_lt_kf_of_diag193
#print axioms Erdos787Analytic.Sub193FloorLen.false_of_produced193
#print axioms Erdos787Analytic.Sub193FloorLen.floor_le_N_of_produced193
#print axioms Erdos787Analytic.Sub193FloorLen.final_conditional_produced193
#print axioms Erdos787Analytic.Sub193FloorLen.midRepSum44_transfer_prime_diam193
#print axioms Erdos787Analytic.Sub193FloorLen.hp1_193_of_diam_le
