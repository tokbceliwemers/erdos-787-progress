import Erdos787Analytic.Sub311SsP

/-!
# Sub268: proof of `LpSampling267` (SS Thm 2.1, tree-normalised)

Scratch only: `C:\Temp\opencode\sub268_sampling.lean`.
Namespace `Erdos787Analytic.Sub317Sampling`.
Verify with `lake env lean C:\Temp\opencode\sub268_sampling.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. No `lake build`.

## Statement proved

`LpSampling267` (Sub311SsP.lean:375-388, verbatim below in the report)
is proved for the explicit absolute constant `C0₀ = 4096001`:
`lpSampling267_proved268`.  In particular it holds at
`p = 3log(2/η)`, `epsp = ε/2` as consumed by `ssSampling267`
(`ss51_unconditional268`).

`LpSampling267` for *every* `C0 > 0` is false (Sub311
`not_lpSampling267_of_subgroup267`: small `C0` violates `Dexp ≥ log K`
on the subgroup family), so an absolute large `C0` is necessary and is
what SS Thm 2.1 provides (`K^{-Cpk²/ε²}` with absolute `C`).

## Proof (the Croot--Sisask random-sampling argument)

ss1408.tex quotes Thm 2.1 from [CS] (line 247) without proof.  We
formalise the proof of Bloom--Sisask, "Logarithmic bounds for Roth's
theorem via almost-periodicity", Discrete Analysis 2019, §6 +
Appendix B (Lemma B.1/B.2 + Theorem 6.5), specialised to our finite
abelian group with counting measure:

1. **Binomial central moments** (Bloom--Sisask App. B): for
   `x ∈ G`, `p̂ = g(x) = 𝔼_{a∈A} 1_L(x-a)`, sampling `N` points
   `c_j` iid uniform in `A`, `Z_j = 1_L(x-c_j) - p̂`,
   `𝔼|Σ_j Z_j|^{2m} ≤ Σ_{k≥1} S(2m,k) (N p̂(1-p̂))^k`
   with `S(2m,k) ≤ k^{2m}/k! ≤ m^{2m}(e/m)^k` (expansion over
   `φ : Fin(2m) → Fin N`; singleton fibres vanish by mean zero;
   `|im φ| ≤ m`).  Here `e ≤ 3` via `k^k ≤ e^k k!`
   (`Real.one_add_div_pow_le_exp`).
2. **Sampling lemma**: integrating over `x`, with `N ≥ 1000·m/δ²`,
   `𝔼_c 𝔼_x |emp_c(x)-g(x)|^{2m} ≤ 2δ^{2m}·l`, `l=|L|/|G|`
   (using `𝔼_x p̂(1-p̂)^k ≤ 𝔼_x p̂ = l`).
3. **Markov + double counting** (Bloom--Sisask Thm 6.5 proof):
   good tuples (both moments `2m`, `2m+2`) have density `≥ 1/2` in
   `A^N`; averaging `T_c = {t ∈ B : c-t good}` over
   `c ∈ (B+A)^N` and using `|A+B| ≤ K|A|` gives `c` with
   `|T_c| ≥ |B|/(2K^N)`.  For `b,a ∈ T_c`, the usual two-term
   comparison gives the single-shift bound for `s = b-a`;
   telescoping + Jensen (`(Σ|u_j|)^{2m} ≤ kk^{2m-1}Σ|u_j|^{2m}`)
   gives the `kk`-tuple bound.
4. **General real `p ≥ 2`**: Hölder interpolation between the even
   integers `2⌊p/2⌋` and `2⌊p/2⌋+2` (log-convexity of
   `lpAvgPow267`), keeping the factor `l` exact since both endpoints
   carry the same `epsp^p a^p l` form.

Constants: sample size `N = ⌈1000(m+1)/δ²⌉₊`, `δ = epsp/(64·kk)`,
density `exp(-Dexp)` with `Dexp ≥ (1000(m+1)/δ²+2)log(2K)`, and
`C0₀ = 4096001` absorbs `1000·64²·(m+1) ≤ 1000·4096·p` (using
`m+1 ≤ p` for `p ≥ 2`) plus the `+1`s.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub305L2Sampling
open Erdos787Analytic.Sub311SsP

namespace Erdos787Analytic.Sub317Sampling

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. The factorial bound `k^k ≤ e^k · k!` -/

/-- `(k:ℝ)^k ≤ (exp 1)^k * k!`, by induction using
`(1+1/k)^k ≤ exp 1` (`Real.one_add_div_pow_le_exp`). -/
theorem pow_le_exp_pow_mul_factorial268 (k : ℕ) :
    (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        simp
      · have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
        have hbase : ((1 : ℝ) + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
          have h := Real.one_add_div_pow_le_exp (m := k) (x := (1 : ℝ))
            (by linarith [hkR.le])
          -- h : (1 + 1 / ↑k) ^ k ≤ exp 1
          exact h
        have hsucc : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
          have heq : ((k : ℝ) + 1) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
            field_simp
          calc ((k : ℝ) + 1) ^ k
              = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by rw [heq, mul_pow]
            _ ≤ (k : ℝ) ^ k * Real.exp 1 :=
                mul_le_mul_of_nonneg_left hbase (pow_nonneg hkR.le _)
            _ = Real.exp 1 * (k : ℝ) ^ k := by ring
        have hstep : ((k : ℝ) + 1) ^ k ≤ (Real.exp 1) ^ (k + 1) * (k.factorial : ℝ) := by
          refine le_trans hsucc ?_
          have h2 : Real.exp 1 * (k : ℝ) ^ k ≤
              Real.exp 1 * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos 1).le
          refine le_trans h2 (le_of_eq ?_)
          rw [pow_succ]
          ring
        calc (((k + 1 : ℕ) : ℝ)) ^ (k + 1)
            = (((k : ℝ) + 1) ^ k) * ((k : ℝ) + 1) := by
                push_cast
                rw [pow_succ]
          _ ≤ ((Real.exp 1) ^ (k + 1) * (k.factorial : ℝ)) * ((k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = (Real.exp 1) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ]
                push_cast
                ring

/-- Corollary with constant `3`: `(k:ℝ)^k ≤ 3^k * k!`. -/
theorem pow_le_three_pow_mul_factorial268 (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  refine le_trans (pow_le_exp_pow_mul_factorial268 k) ?_
  have he3 : Real.exp 1 ≤ 3 :=
    le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hfact : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos 1).le he3 k) hfact

/-! ## §1. Counting maps by image cardinality -/

/-- Number of maps `φ : Fin(2m) → Fin N` with image of cardinality `k`
is at most `N.choose k * k^(2m)`. -/
theorem card_image_eq_le268 (N m k : ℕ) :
    ((Finset.univ.filter
      (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k)).card : ℝ)
      ≤ (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) := by
  classical
  -- Target: sigma type over subsets of cardinality k, maps into the subset.
  set Targ : Finset (Σ S : Finset (Fin N), Fin (2 * m) → S) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin N))).sigma
      (fun _ => Finset.univ) with hTarg
  have hcardTarg : Targ.card = N.choose k * k ^ (2 * m) := by
    have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
        (Finset.univ : Finset (Fin (2 * m) → S)).card = k ^ (2 * m) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp [hS.2]
    rw [hTarg, Finset.card_sigma, Finset.sum_eq_card_nsmul hconst,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- The injection.
  have hinj : Set.InjOn
      (fun φ : Fin (2 * m) → Fin N => (Sigma.mk (Finset.univ.image φ)
        (fun i => ⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) :
        Σ S : Finset (Fin N), Fin (2 * m) → S))
      (↑(Finset.univ.filter
        (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k)) : Set _) := by
    intro φ _ φ' _ hφφ'
    funext i
    have h := congrArg (fun s : Σ S : Finset (Fin N), Fin (2 * m) → S => (s.2 i : Fin N)) hφφ'
    exact h
  have hmaps : ∀ φ ∈ (Finset.univ.filter
        (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k)),
      (Sigma.mk (Finset.univ.image φ)
        (fun i => ⟨φ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) :
        Σ S : Finset (Fin N), Fin (2 * m) → S) ∈ Targ := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    rw [hTarg, Finset.mem_sigma]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hφ.2⟩
  have hle : (Finset.univ.filter
        (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k)).card
      ≤ Targ.card :=
    Finset.card_le_card_of_injOn _ (fun φ hφ => Finset.mem_coe.mpr (hmaps φ hφ))
      (by simpa using hinj)
  rw [hcardTarg] at hle
  exact_mod_cast hle

/-! ## §2. Empirical averages and the `2m`-th moment average -/

/-- Real indicator of `x - a ∈ L`. -/
noncomputable def indVal268 (L : Finset G) (x a : G) : ℝ :=
  if x - a ∈ L then 1 else 0

/-- `g(x) = 𝔼_{a∈A} 1_L(x-a)` (real version of `(|G|/|A|)·P(x)` for
`P = convExp (indFun263 A) (indFun263 L)`). -/
noncomputable def gVal268 (A L : Finset G) (x : G) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ a ∈ A, indVal268 L x a

/-- Empirical average over a tuple `c : Fin N → G`:
`(1/N) Σ_j 1_L(x - c_j)`. -/
noncomputable def empVal268 (L : Finset G) (N : ℕ) (c : Fin N → G) (x : G) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, indVal268 L x (c j)

/-- `𝔼_x |u x|^{2m}` for real `u` (nat power `2m`). -/
noncomputable def avgPow268 (u : G → ℝ) (m : ℕ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, |u x| ^ (2 * m)

theorem indVal268_mem (L : Finset G) (x a : G) :
    indVal268 L x a = 0 ∨ indVal268 L x a = 1 := by
  unfold indVal268; split_ifs <;> simp_all

theorem indVal268_sq (L : Finset G) (x a : G) :
    (indVal268 L x a) ^ 2 = indVal268 L x a := by
  rcases indVal268_mem L x a with h | h <;> rw [h] <;> norm_num

theorem indVal268_nonneg (L : Finset G) (x a : G) : 0 ≤ indVal268 L x a := by
  rcases indVal268_mem L x a with h | h <;> rw [h] <;> norm_num

theorem indVal268_le_one (L : Finset G) (x a : G) : indVal268 L x a ≤ 1 := by
  rcases indVal268_mem L x a with h | h <;> rw [h] <;> norm_num

theorem gVal268_nonneg (A L : Finset G) (x : G) : 0 ≤ gVal268 A L x := by
  unfold gVal268
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ => indVal268_nonneg L x a)

theorem gVal268_le_one {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G) :
    gVal268 A L x ≤ 1 := by
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  unfold gVal268
  rw [inv_mul_le_iff₀ hA0]
  calc (∑ a ∈ A, indVal268 L x a) ≤ ∑ _a ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => indVal268_le_one L x a
    _ = (A.card : ℝ) * 1 := by simp

theorem empVal268_nonneg (L : Finset G) (N : ℕ) (c : Fin N → G) (x : G) :
    0 ≤ empVal268 L N c x := by
  unfold empVal268
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => indVal268_nonneg L x _)

theorem empVal268_le_one {N : ℕ} (hN : 0 < N) (L : Finset G) (c : Fin N → G) (x : G) :
    empVal268 L N c x ≤ 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold empVal268
  rw [inv_mul_le_iff₀ hN0]
  calc (∑ j, indVal268 L x (c j)) ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => indVal268_le_one L x _
    _ = (N : ℝ) * 1 := by simp

theorem avgPow268_nonneg (u : G → ℝ) (m : ℕ) : 0 ≤ avgPow268 u m := by
  unfold avgPow268
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by positivity)

/-- Shift invariance of `avgPow268`. -/
theorem avgPow268_shift (u : G → ℝ) (m : ℕ) (s : G) :
    avgPow268 (fun x => u (x + s)) m = avgPow268 u m := by
  unfold avgPow268
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun x => rfl)

theorem avgPow268_zero {m : ℕ} (hm : 0 < m) :
    avgPow268 (fun _ : G => (0 : ℝ)) m = 0 := by
  unfold avgPow268
  simp [show 2 * m ≠ 0 by omega]

/-- `Σ_x g(x) = |L|`, i.e. `𝔼_x g = l`. -/
theorem sum_gVal268 (A L : Finset G) (hA : A.Nonempty) :
    (∑ x, gVal268 A L x) = (L.card : ℝ) := by
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hswap : (∑ x, ∑ a ∈ A, indVal268 L x a) = (A.card : ℝ) * (L.card : ℝ) := by
    have h1 : ∀ a ∈ A, (∑ x, indVal268 L x a) = (L.card : ℝ) := by
      intro a _
      have hterm : ∀ x : G, indVal268 L x a =
          if x ∈ L.image (fun y => y + a) then (1 : ℝ) else 0 := by
        intro x
        unfold indVal268
        by_cases hx : x - a ∈ L
        · have hmem : x ∈ L.image (fun y => y + a) :=
            Finset.mem_image.mpr ⟨x - a, hx, by abel⟩
          rw [if_pos hx, if_pos hmem]
        · have hmem : x ∉ L.image (fun y => y + a) := by
            rw [Finset.mem_image]
            rintro ⟨y, hy, hyy⟩
            apply hx
            have : x - a = y := by rw [← hyy]; abel
            rw [this]; exact hy
          rw [if_neg hx, if_neg hmem]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      have hinj : Function.Injective (fun y : G => y + a) := by
        intro y₁ y₂ h
        have := congrArg (· - a) h
        simpa using this
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.card_image_of_injective _ hinj]
      simp
    calc (∑ x, ∑ a ∈ A, indVal268 L x a)
        = ∑ a ∈ A, ∑ x, indVal268 L x a := Finset.sum_comm
      _ = ∑ _a ∈ A, (L.card : ℝ) := Finset.sum_congr rfl h1
      _ = (A.card : ℝ) * (L.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc (∑ x, gVal268 A L x)
      = (A.card : ℝ)⁻¹ * (∑ x, ∑ a ∈ A, indVal268 L x a) := by
          unfold gVal268
          rw [Finset.mul_sum]
    _ = (L.card : ℝ) := by
          rw [hswap]
          field_simp [hA0.ne']

/-! ## §3. Centred summands at a fixed point `x` -/

/-- Centred Bernoulli summand `Z(a) = 1_L(x-a) - g(x)`. -/
noncomputable def zVal268 (A L : Finset G) (x a : G) : ℝ :=
  indVal268 L x a - gVal268 A L x

theorem sum_indVal268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G) :
    (∑ a ∈ A, indVal268 L x a) = (A.card : ℝ) * gVal268 A L x := by
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  unfold gVal268
  rw [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul]

theorem sum_zVal268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G) :
    (∑ a ∈ A, zVal268 A L x a) = 0 := by
  have hterm : ∀ a ∈ A, zVal268 A L x a =
      indVal268 L x a - gVal268 A L x := fun a _ => rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_indVal268 hA]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem sum_zVal268_sq {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G) :
    (∑ a ∈ A, (zVal268 A L x a) ^ 2) =
      (A.card : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) := by
  have hterm : ∀ a ∈ A, (zVal268 A L x a) ^ 2 =
      indVal268 L x a * (1 - 2 * gVal268 A L x) + (gVal268 A L x) ^ 2 := by
    intro a _
    have hy := indVal268_sq L x a
    unfold zVal268
    linear_combination hy
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_indVal268 hA, Finset.sum_const, nsmul_eq_mul]
  ring

theorem abs_zVal268_le_one {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x a : G) :
    |zVal268 A L x a| ≤ 1 := by
  have hp0 : 0 ≤ gVal268 A L x := gVal268_nonneg A L x
  have hp1 : gVal268 A L x ≤ 1 := gVal268_le_one hA L x
  rcases indVal268_mem L x a with h | h <;> unfold zVal268 <;> rw [h]
  · rw [zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem abs_zVal268_pow_le_sq {A : Finset G} (hA : A.Nonempty) (L : Finset G)
    (x a : G) {t : ℕ} (ht : 2 ≤ t) :
    |zVal268 A L x a| ^ t ≤ (zVal268 A L x a) ^ 2 := by
  have h1 : |zVal268 A L x a| ^ t ≤ |zVal268 A L x a| ^ 2 :=
    pow_right_anti₀ (abs_nonneg _) (abs_zVal268_le_one hA L x a) ht
  have h2 : |zVal268 A L x a| ^ 2 = (zVal268 A L x a) ^ 2 := sq_abs _
  rwa [h2] at h1

/-! ## §4. Fibre bounds and the tuple expansion -/

/-- `φ : Fin(2m) → Fin N` has no singleton fibre. -/
abbrev noSing268 {N m : ℕ} (φ : Fin (2 * m) → Fin N) : Prop :=
  ∀ j : Fin N, (Finset.univ.filter (fun i => φ i = j)).card ≠ 1

theorem fiber_sum_abs_le268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G)
    {N m : ℕ} (φ : Fin (2 * m) → Fin N) (j : Fin N) :
    |∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j), zVal268 A L x a|
      ≤ (A.card : ℝ) * (if j ∈ Finset.univ.image φ
          then gVal268 A L x * (1 - gVal268 A L x) else 1) := by
  classical
  set F : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => φ i = j) with hFdef
  set p : ℝ := gVal268 A L x with hpdef
  have hp0 : 0 ≤ p := gVal268_nonneg A L x
  have hp1 : p ≤ 1 := gVal268_le_one hA L x
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hRHSnn : (0 : ℝ) ≤ (A.card : ℝ) * (if j ∈ Finset.univ.image φ
      then p * (1 - p) else 1) := by
    split_ifs <;> positivity
  rcases Nat.lt_trichotomy F.card 1 with ht | ht | ht
  · -- card = 0: fibre empty, product over empty filter is 1.
    have ht0 : F.card = 0 := by omega
    have hFempty : F = ∅ := Finset.card_eq_zero.mp ht0
    have hjnot : j ∉ Finset.univ.image φ := by
      intro hj
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      have : i ∈ F := by rw [hFdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hFempty] at this
      simp at this
    rw [hFempty]
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [if_neg hjnot, mul_one, abs_of_nonneg (Nat.cast_nonneg A.card)]
  · -- card = 1: factor is `Σ_a Z(a) = 0`.
    obtain ⟨i0, hF1⟩ := Finset.card_eq_one.mp ht
    have hsum0 : (∑ a ∈ A, ∏ _i ∈ F, zVal268 A L x a) = 0 := by
      rw [hF1]
      simp only [Finset.prod_singleton]
      exact sum_zVal268 hA L x
    rw [hsum0, abs_zero]
    exact hRHSnn
  · -- card ≥ 2: crude absolute bound by `Σ_a Z(a)^2`.
    have ht2 : 2 ≤ F.card := by omega
    have hjin : j ∈ Finset.univ.image φ := by
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hFne
      rw [hFdef, Finset.mem_filter] at hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩
    calc |∑ a ∈ A, ∏ _i ∈ F, zVal268 A L x a|
        ≤ ∑ a ∈ A, |∏ _i ∈ F, zVal268 A L x a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ A, |zVal268 A L x a| ^ F.card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.abs_prod, Finset.prod_const]
      _ ≤ ∑ a ∈ A, (zVal268 A L x a) ^ 2 :=
            Finset.sum_le_sum fun a _ => abs_zVal268_pow_le_sq hA L x a ht2
      _ = (A.card : ℝ) * (p * (1 - p)) := sum_zVal268_sq hA L x
      _ = (A.card : ℝ) * (if j ∈ Finset.univ.image φ then p * (1 - p) else 1) := by
            rw [if_pos hjin]

theorem prod_fiber_abs_le268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G)
    {N m : ℕ} (φ : Fin (2 * m) → Fin N) :
    |∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
        zVal268 A L x a|
      ≤ (A.card : ℝ) ^ N * (gVal268 A L x * (1 - gVal268 A L x)) ^
          (Finset.univ.image φ).card := by
  classical
  set p : ℝ := gVal268 A L x with hpdef
  have hp0 : 0 ≤ p := gVal268_nonneg A L x
  have hp1 : p ≤ 1 := gVal268_le_one hA L x
  have hbound : ∀ j : Fin N,
      |∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j), zVal268 A L x a|
        ≤ (A.card : ℝ) * (if j ∈ Finset.univ.image φ then p * (1 - p) else 1) :=
    fun j => fiber_sum_abs_le268 hA L x φ j
  calc |∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
          zVal268 A L x a|
      = ∏ j : Fin N, |∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
          zVal268 A L x a| := Finset.abs_prod _ _
    _ ≤ ∏ j : Fin N, ((A.card : ℝ) *
          (if j ∈ Finset.univ.image φ then p * (1 - p) else 1)) :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hbound j)
    _ = (∏ _j : Fin N, (A.card : ℝ)) *
          ∏ j : Fin N, (if j ∈ Finset.univ.image φ then p * (1 - p) else 1) :=
        Finset.prod_mul_distrib
    _ = (A.card : ℝ) ^ N * (p * (1 - p)) ^ (Finset.univ.image φ).card := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image φ))
            (fun j _ hj => if_neg hj),
            Finset.prod_congr rfl (fun j hj => if_pos hj)]
          exact Finset.prod_const _

theorem prod_fiber_eq_zero268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G)
    {N m : ℕ} {φ : Fin (2 * m) → Fin N}
    (h : ∃ j : Fin N, (Finset.univ.filter (fun i => φ i = j)).card = 1) :
    (∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
      zVal268 A L x a) = 0 := by
  classical
  obtain ⟨j, hj⟩ := h
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hj
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [hi0]
  simp only [Finset.prod_singleton]
  exact sum_zVal268 hA L x

/-- Tuple expansion: `Σ_c (Σ_j Z(c_j))^{2m}` over `c ∈ A^N` equals the
sum over `φ : Fin(2m) → Fin N` of the product of fibre sums. -/
theorem sum_tuple_pow268 {A : Finset G} (L : Finset G) (x : G) {N m : ℕ} :
    (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        (∑ j, zVal268 A L x (c j)) ^ (2 * m))
      = ∑ φ : Fin (2 * m) → Fin N,
          ∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a := by
  classical
  have hpi : Fintype.piFinset (fun _ : Fin (2 * m) => (Finset.univ : Finset (Fin N)))
      = Finset.univ := by
    ext φ
    simp [Fintype.mem_piFinset]
  have hper : ∀ φ : Fin (2 * m) → Fin N,
      (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          ∏ i, zVal268 A L x (c (φ i)))
        = ∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a := by
    intro φ
    have hfact : ∀ c : Fin N → G,
        (∏ i, zVal268 A L x (c (φ i)))
          = ∏ j : Fin N, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
              zVal268 A L x (c j) := by
      intro c
      rw [← Finset.prod_fiberwise Finset.univ φ
        (fun i => zVal268 A L x (c (φ i)))]
      refine Finset.prod_congr rfl fun j _ => ?_
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    rw [Finset.sum_congr rfl (fun c _ => hfact c)]
    exact Finset.sum_prod_piFinset A
      (fun j a => ∏ _i ∈ Finset.univ.filter (fun i => φ i = j), zVal268 A L x a)
  calc (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          (∑ j, zVal268 A L x (c j)) ^ (2 * m))
      = ∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          ∑ φ : Fin (2 * m) → Fin N, ∏ i, zVal268 A L x (c (φ i)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_pow', hpi]
    _ = ∑ φ : Fin (2 * m) → Fin N,
          ∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
            ∏ i, zVal268 A L x (c (φ i)) := Finset.sum_comm
    _ = ∑ φ : Fin (2 * m) → Fin N,
          ∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a :=
        Finset.sum_congr rfl fun φ _ => hper φ

/-! ## §5. Grouping by image cardinality and numeric relaxation -/

theorem image_card_mem_Icc268 {N m : ℕ} (hm : 1 ≤ m) {φ : Fin (2 * m) → Fin N}
    (hφ : noSing268 φ) :
    (Finset.univ.image φ).card ∈ Finset.Icc 1 m := by
  classical
  have hge1 : 1 ≤ (Finset.univ.image φ).card := by
    have hne : (Finset.univ.image φ).Nonempty :=
      ⟨φ ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    exact Finset.card_pos.mpr hne
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (2 * m)))) (t := Finset.univ.image φ) (f := φ)
    (fun i _ => Finset.mem_image_of_mem φ (Finset.mem_univ i))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hge : ∀ j ∈ Finset.univ.image φ,
      2 ≤ (Finset.univ.filter (fun i => φ i = j)).card := by
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    have hpos : 0 < (Finset.univ.filter (fun i => φ i = j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hne1 := hφ j
    omega
  have hle : (∑ j ∈ Finset.univ.image φ, 2) ≤
      ∑ j ∈ Finset.univ.image φ,
        (Finset.univ.filter (fun i => φ i = j)).card :=
    Finset.sum_le_sum hge
  have heq : (∑ j ∈ Finset.univ.image φ, 2) = 2 * (Finset.univ.image φ).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle2 : (Finset.univ.image φ).card ≤ m := by omega
  rw [Finset.mem_Icc]
  exact ⟨hge1, hle2⟩

theorem sum_pow_card_le268 {N m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 ≤ q) :
    (∑ φ ∈ Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
        q ^ (Finset.univ.image φ).card)
      ≤ ∑ k ∈ Finset.Icc 1 m, (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) * q ^ k := by
  classical
  have hgroup :
      (∑ φ ∈ Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
          q ^ (Finset.univ.image φ).card)
        = ∑ k ∈ Finset.Icc 1 m,
            ∑ φ ∈ (Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ)).filter
              (fun φ => (Finset.univ.image φ).card = k), q ^ k := by
    have hmaps : ∀ φ ∈ Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
        (Finset.univ.image φ).card ∈ Finset.Icc 1 m := by
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      exact image_card_mem_Icc268 hm hφ.2
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ))
      (t := Finset.Icc 1 m) (g := fun φ => (Finset.univ.image φ).card)
      (f := fun φ => q ^ (Finset.univ.image φ).card) hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [Finset.mem_filter] at hφ
    rw [hφ.2]
  rw [hgroup]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hcardle : (((Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ)).filter
        (fun φ => (Finset.univ.image φ).card = k)).card : ℝ)
      ≤ (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) := by
    have hsub : (Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ)).filter
          (fun φ => (Finset.univ.image φ).card = k)
        ⊆ Finset.univ.filter
          (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k) := by
      intro φ hφ
      rw [Finset.mem_filter] at hφ ⊢
      exact ⟨Finset.mem_univ φ, hφ.2⟩
    refine le_trans (b := ((Finset.univ.filter
        (fun φ : Fin (2 * m) → Fin N => (Finset.univ.image φ).card = k)).card : ℝ))
      (by exact_mod_cast Finset.card_le_card hsub) ?_
    exact card_image_eq_le268 N m k
  calc (∑ φ ∈ (Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ)).filter
          (fun φ => (Finset.univ.image φ).card = k), q ^ k)
      = (((Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ)).filter
          (fun φ => (Finset.univ.image φ).card = k)).card : ℝ) * q ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N.choose k : ℝ) * (k : ℝ) ^ (2 * m)) * q ^ k :=
        mul_le_mul_of_nonneg_right hcardle (pow_nonneg hq k)
    _ = (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) * q ^ k := by ring

/-- `k^{2m}/k! ≤ m^{2m}(3/m)^k` for `1 ≤ k ≤ m`, combined with
`N.choose k ≤ N^k/k!`. -/
theorem choose_mul_pow_le268 {N m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {q : ℝ} (hq : 0 ≤ q) :
    (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) * q ^ k
      ≤ (m : ℝ) ^ (2 * m) * (3 * (N : ℝ) * q / (m : ℝ)) ^ k := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hchoose : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
    have h := Nat.choose_le_pow_div (α := ℝ) k N
    push_cast at h ⊢
    exact h
  have hfactbound : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k := by
    rw [div_le_iff₀ hfact]
    have h := pow_le_three_pow_mul_factorial268 k
    calc (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := h
      _ = (3 : ℝ) ^ k * (k.factorial : ℝ) := rfl
  have hpow_eq : (k : ℝ) ^ (2 * m) = (k : ℝ) ^ k * (k : ℝ) ^ (2 * m - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hkle : (k : ℝ) ^ (2 * m - k) ≤ (m : ℝ) ^ (2 * m - k) :=
    pow_le_pow_left₀ hkR.le (by exact_mod_cast hkm) _
  have hdiv_le : (k : ℝ) ^ (2 * m) / (k.factorial : ℝ)
      ≤ (m : ℝ) ^ (2 * m) * (3 / (m : ℝ)) ^ k := by
    have hsplit : (k : ℝ) ^ (2 * m) / (k.factorial : ℝ)
        = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) ^ (2 * m - k) := by
      rw [hpow_eq]
      field_simp [hfact.ne']
    have htarget_eq : (m : ℝ) ^ (2 * m) * (3 / (m : ℝ)) ^ k
        = (3 : ℝ) ^ k * (m : ℝ) ^ (2 * m - k) := by
      have h2m : (m : ℝ) ^ (2 * m) = (m : ℝ) ^ (2 * m - k) * (m : ℝ) ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2m, div_pow]
      field_simp [hmR.ne']
    rw [hsplit, htarget_eq]
    exact mul_le_mul hfactbound hkle (pow_nonneg hkR.le _)
      (le_trans (div_nonneg (pow_nonneg hkR.le _) hfact.le) hfactbound)
  have h3 : (3 * (N : ℝ) * q / (m : ℝ)) ^ k
      = (N : ℝ) ^ k * (3 / (m : ℝ)) ^ k * q ^ k := by
    simp only [div_eq_mul_inv, mul_pow]
    ring
  calc (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) * q ^ k
      ≤ ((N : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) ^ (2 * m) * q ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq k)
          exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg hkR.le _)
    _ = ((k : ℝ) ^ (2 * m) / (k.factorial : ℝ)) * (N : ℝ) ^ k * q ^ k := by
          field_simp [hfact.ne']
    _ ≤ ((m : ℝ) ^ (2 * m) * (3 / (m : ℝ)) ^ k) * (N : ℝ) ^ k * q ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (by positivity) _))
          (pow_nonneg hq k)
    _ = (m : ℝ) ^ (2 * m) * (3 * (N : ℝ) * q / (m : ℝ)) ^ k := by
          rw [h3]
          ring

/-- Relaxation of the `k`-sum: each term is at most the max endpoint. -/
theorem sum_Icc_pow_le268 {N m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 ≤ q) :
    (∑ k ∈ Finset.Icc 1 m, (m : ℝ) ^ (2 * m) * (3 * (N : ℝ) * q / (m : ℝ)) ^ k)
      ≤ (m : ℝ) * ((m : ℝ) ^ (2 * m) *
          max (3 * (N : ℝ) * q / (m : ℝ)) ((3 * (N : ℝ) * q / (m : ℝ)) ^ m)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set z : ℝ := 3 * (N : ℝ) * q / (m : ℝ) with hzdef
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hterm : ∀ k ∈ Finset.Icc 1 m, z ^ k ≤ max z (z ^ m) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases le_total z 1 with hz1 | hz1
    · refine le_trans ?_ (le_max_left z (z ^ m))
      have h : z ^ k ≤ z ^ 1 := pow_right_anti₀ hz0 hz1 hk.1
      rwa [pow_one] at h
    · refine le_trans ?_ (le_max_right z (z ^ m))
      exact pow_le_pow_right₀ hz1 hk.2
  calc (∑ k ∈ Finset.Icc 1 m, (m : ℝ) ^ (2 * m) * z ^ k)
      ≤ ∑ _k ∈ Finset.Icc 1 m, ((m : ℝ) ^ (2 * m) * max z (z ^ m)) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hterm k hk) (pow_nonneg hmR.le _)
    _ = (m : ℝ) * ((m : ℝ) ^ (2 * m) * max z (z ^ m)) := by
          rw [Finset.sum_const, Nat.card_Icc,
            show m + 1 - 1 = m from by omega, nsmul_eq_mul]

/-! ## §6. Pointwise binomial moment bound (Bloom--Sisask App. B) -/

theorem moment_pointwise268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G)
    {N m : ℕ} (hm : 1 ≤ m) :
    (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        |∑ j, zVal268 A L x (c j)| ^ (2 * m))
      ≤ (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
          max (3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ))
            ((3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ)) ^ m)) := by
  classical
  set p : ℝ := gVal268 A L x with hpdef
  have hp0 : 0 ≤ p := gVal268_nonneg A L x
  have hp1 : p ≤ 1 := gVal268_le_one hA L x
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hEven : ∀ u : ℝ, |u| ^ (2 * m) = u ^ (2 * m) := by
    intro u
    rw [pow_mul (|u|) 2 m, pow_mul u 2 m, sq_abs]
  have hzero : ∀ φ : Fin (2 * m) → Fin N, ¬ noSing268 φ →
      (∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
        zVal268 A L x a) = 0 := by
    intro φ hφ
    rw [noSing268, not_forall] at hφ
    obtain ⟨j, hj⟩ := hφ
    push_neg at hj
    exact prod_fiber_eq_zero268 hA L x ⟨j, hj⟩
  calc (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          |∑ j, zVal268 A L x (c j)| ^ (2 * m))
      = ∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          (∑ j, zVal268 A L x (c j)) ^ (2 * m) :=
        Finset.sum_congr rfl fun c _ => hEven _
    _ = ∑ φ : Fin (2 * m) → Fin N,
          ∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a := sum_tuple_pow268 L x
    _ ≤ ∑ φ : Fin (2 * m) → Fin N,
          |∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a| :=
        Finset.sum_le_sum fun φ _ => le_abs_self _
    _ = ∑ φ ∈ Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
          |∏ j : Fin N, ∑ a ∈ A, ∏ _i ∈ Finset.univ.filter (fun i => φ i = j),
            zVal268 A L x a| := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro φ _ hφ
          rw [Finset.mem_filter] at hφ
          have hns : ¬ noSing268 φ := fun h => hφ ⟨Finset.mem_univ φ, h⟩
          rw [hzero φ hns, abs_zero]
    _ ≤ ∑ φ ∈ Finset.univ.filter (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
          (A.card : ℝ) ^ N * (p * (1 - p)) ^ (Finset.univ.image φ).card :=
        Finset.sum_le_sum fun φ _ => prod_fiber_abs_le268 hA L x φ
    _ = (A.card : ℝ) ^ N * ∑ φ ∈ Finset.univ.filter
          (fun φ : Fin (2 * m) → Fin N => noSing268 φ),
          (p * (1 - p)) ^ (Finset.univ.image φ).card := by
          rw [Finset.mul_sum]
    _ ≤ (A.card : ℝ) ^ N * ∑ k ∈ Finset.Icc 1 m,
          (N.choose k : ℝ) * (k : ℝ) ^ (2 * m) * (p * (1 - p)) ^ k :=
        mul_le_mul_of_nonneg_left (sum_pow_card_le268 hm hpq) (by positivity)
    _ ≤ (A.card : ℝ) ^ N * ∑ k ∈ Finset.Icc 1 m,
          (m : ℝ) ^ (2 * m) * (3 * (N : ℝ) * (p * (1 - p)) / (m : ℝ)) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          exact choose_mul_pow_le268 hm hk.1 hk.2 hpq
    _ ≤ (A.card : ℝ) ^ N * ((m : ℝ) * ((m : ℝ) ^ (2 * m) *
          max (3 * (N : ℝ) * (p * (1 - p)) / (m : ℝ))
            ((3 * (N : ℝ) * (p * (1 - p)) / (m : ℝ)) ^ m))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le268 hm hpq) (by positivity)
    _ = (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
          max (3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ))
            ((3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ)) ^ m)) := by
          ring

/-! ## §7. Integrated sampling bound -/

theorem card_piFinset_const268 (A : Finset G) (N : ℕ) :
    (Fintype.piFinset (fun _ : Fin N => A)).card = A.card ^ N := by
  classical
  simp [Fintype.piFinset, Finset.card_pi]

theorem empVal_sub_gVal268 {A : Finset G} (hA : A.Nonempty) (L : Finset G)
    {N : ℕ} (hN : 0 < N) (c : Fin N → G) (x : G) :
    empVal268 L N c x - gVal268 A L x
      = (∑ j, zVal268 A L x (c j)) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsumz : (∑ j, zVal268 A L x (c j))
      = (∑ j, indVal268 L x (c j)) - (N : ℝ) * gVal268 A L x := by
    have hterm : ∀ j : Fin N, zVal268 A L x (c j) =
        indVal268 L x (c j) - gVal268 A L x := fun j => rfl
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold empVal268
  rw [hsumz]
  field_simp [hNR.ne']

/-- Integrated moment bound: average over tuples `c ∈ A^N` of the
`L^{2m}` empirical error. -/
theorem sampling_avg268 {A : Finset G} (hA : A.Nonempty) (L : Finset G)
    {N m : ℕ} (hm : 1 ≤ m) (hN : 0 < N) :
    (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m)
      ≤ (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
          ((3 * (N : ℝ) / (m : ℝ)) * ((L.card : ℝ) / (Fintype.card G : ℝ)) +
            (3 * (N : ℝ) / (m : ℝ)) ^ m * ((L.card : ℝ) / (Fintype.card G : ℝ)))
          / (N : ℝ) ^ (2 * m)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Per-point quantities.
  have hpq_le : ∀ x : G, gVal268 A L x * (1 - gVal268 A L x) ≤ gVal268 A L x := by
    intro x
    have h0 : 0 ≤ gVal268 A L x := gVal268_nonneg A L x
    have h1 : gVal268 A L x ≤ 1 := gVal268_le_one hA L x
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ gVal268 A L x from h0)]
  have hpq1 : ∀ x : G, gVal268 A L x * (1 - gVal268 A L x) ≤ 1 := by
    intro x
    refine le_trans (hpq_le x) (gVal268_le_one hA L x)
  have hsum_pq : (∑ x, gVal268 A L x * (1 - gVal268 A L x)) ≤ (L.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun x _ => hpq_le x) ?_
    rw [sum_gVal268 A L hA]
  have hsum_pqm : (∑ x, (gVal268 A L x * (1 - gVal268 A L x)) ^ m) ≤ (L.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hsum_pq
    have hnn : 0 ≤ gVal268 A L x * (1 - gVal268 A L x) :=
      mul_nonneg (gVal268_nonneg A L x) (by linarith [gVal268_le_one hA L x])
    have hpow : (gVal268 A L x * (1 - gVal268 A L x)) ^ m
        ≤ (gVal268 A L x * (1 - gVal268 A L x)) ^ 1 :=
      pow_right_anti₀ hnn (hpq1 x) hm
    rwa [pow_one] at hpow
  -- The pointwise integrand bound, summed over `x`.
  have hpoint : ∀ x : G,
      (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          |empVal268 L N c x - gVal268 A L x| ^ (2 * m))
        ≤ (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m *
                (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m) := by
    intro x
    have hterm : ∀ c : Fin N → G,
        |empVal268 L N c x - gVal268 A L x| ^ (2 * m)
          = |∑ j, zVal268 A L x (c j)| ^ (2 * m) / (N : ℝ) ^ (2 * m) := by
      intro c
      rw [empVal_sub_gVal268 hA L hN c x, abs_div, div_pow,
        abs_of_nonneg hNR.le]
    rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.sum_div]
    have hmp := moment_pointwise268 (N := N) hA L x hm
    have hz0 : (0 : ℝ) ≤ 3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ) := by
      have hnn : 0 ≤ gVal268 A L x * (1 - gVal268 A L x) :=
        mul_nonneg (gVal268_nonneg A L x) (by linarith [gVal268_le_one hA L x])
      positivity
    have hpqnn : 0 ≤ gVal268 A L x * (1 - gVal268 A L x) :=
      mul_nonneg (gVal268_nonneg A L x) (by linarith [gVal268_le_one hA L x])
    have hmaxle : max (3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ))
          ((3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ)) ^ m)
        ≤ (3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
            (3 * (N : ℝ) / (m : ℝ)) ^ m *
              (gVal268 A L x * (1 - gVal268 A L x)) ^ m := by
      have heq1 : 3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ)
          = (3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) := by
        field_simp [hmR.ne']
      rw [heq1, mul_pow]
      exact max_le_iff.mpr
        ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)⟩
    calc (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
            |∑ j, zVal268 A L x (c j)| ^ (2 * m)) / (N : ℝ) ^ (2 * m)
        ≤ ((A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            max (3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ))
              ((3 * (N : ℝ) * (gVal268 A L x * (1 - gVal268 A L x)) / (m : ℝ)) ^ m)))
          / (N : ℝ) ^ (2 * m) :=
          (div_le_div_iff_of_pos_right (pow_pos hNR _)).mpr hmp
      _ ≤ ((A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m *
                (gVal268 A L x * (1 - gVal268 A L x)) ^ m))) / (N : ℝ) ^ (2 * m) := by
            refine (div_le_div_iff_of_pos_right (pow_pos hNR _)).mpr ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hmaxle (by positivity)
      _ = (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m *
                (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m) := by
            ring
  -- Assemble: swap `Σ_c Σ_x`, apply `hpoint`, then the two `x`-sums.
  have hswap : (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m)
      = (Fintype.card G : ℝ)⁻¹ * ∑ x,
          ∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
            |empVal268 L N c x - gVal268 A L x| ^ (2 * m) := by
    unfold avgPow268
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  have hstep1 : (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m)
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x, (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
          ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
            (3 * (N : ℝ) / (m : ℝ)) ^ m *
              (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m) := by
    rw [hswap]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x) (by positivity)
  refine le_trans hstep1 ?_
  · -- Sum the pointwise bounds over `x`.
    have hsumx : (∑ x, (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
          ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
            (3 * (N : ℝ) / (m : ℝ)) ^ m *
              (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m))
        ≤ (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (L.card : ℝ) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m * (L.card : ℝ))) / (N : ℝ) ^ (2 * m) := by
      -- factor the common coefficient out of the sum, then bound each part
      have hfact : (∑ x, (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m *
                (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m))
          = ((A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m))) / (N : ℝ) ^ (2 * m) *
            ((3 * (N : ℝ) / (m : ℝ)) * (∑ x, gVal268 A L x * (1 - gVal268 A L x)) +
              (3 * (N : ℝ) / (m : ℝ)) ^ m *
                (∑ x, (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) := by
        have hper : ∀ x : G, (A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m) *
              ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
                (3 * (N : ℝ) / (m : ℝ)) ^ m *
                  (gVal268 A L x * (1 - gVal268 A L x)) ^ m)) / (N : ℝ) ^ (2 * m)
            = ((A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m))) / (N : ℝ) ^ (2 * m) *
              ((3 * (N : ℝ) / (m : ℝ)) * (gVal268 A L x * (1 - gVal268 A L x)) +
                (3 * (N : ℝ) / (m : ℝ)) ^ m *
                  (gVal268 A L x * (1 - gVal268 A L x)) ^ m) := by
          intro x
          field_simp [hNR.ne']
        rw [Finset.sum_congr rfl (fun x _ => hper x), ← Finset.mul_sum,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hfact]
      have hcoefnn : (0 : ℝ) ≤ ((A.card : ℝ) ^ N * ((m : ℝ) * (m : ℝ) ^ (2 * m)))
          / (N : ℝ) ^ (2 * m) := by positivity
      have h1 : (3 * (N : ℝ) / (m : ℝ)) *
            (∑ x, gVal268 A L x * (1 - gVal268 A L x))
          ≤ (3 * (N : ℝ) / (m : ℝ)) * (L.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_pq (by positivity)
      have h2 : (3 * (N : ℝ) / (m : ℝ)) ^ m *
            (∑ x, (gVal268 A L x * (1 - gVal268 A L x)) ^ m)
          ≤ (3 * (N : ℝ) / (m : ℝ)) ^ m * (L.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_pqm (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoefnn)
        (le_of_eq ?_)
      ring
    have hmul := mul_le_mul_of_nonneg_left hsumx (inv_nonneg.mpr hG.le)
    refine le_trans hmul (le_of_eq ?_)
    field_simp [hG.ne', hNR.ne']

/-! ## §8. Numeric bound at `N ≥ 1000·m/δ²` -/

theorem three_mul_le_pow268 {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℝ) * (m : ℝ) ≤ (1000 : ℝ) ^ (2 * m - 1) := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with hm1 | hm2
  · subst hm1
    norm_num
  · have hm2' : (m : ℝ) < (2 : ℝ) ^ m := nat_lt_two_pow267 m
    have h2le : (2 : ℝ) ^ m ≤ (1000 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h3le : (3 : ℝ) ≤ (1000 : ℝ) ^ (m - 1) := by
      refine le_trans (by norm_num : (3 : ℝ) ≤ 1000) ?_
      have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1000 by norm_num)
        (show 1 ≤ m - 1 by omega)
      simpa using h
    calc (3 : ℝ) * (m : ℝ) ≤ 3 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hm2'.le (by norm_num)
      _ ≤ 3 * (1000 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left h2le (by norm_num)
      _ ≤ (1000 : ℝ) ^ (2 * m - 1) := by
            have hsplit : (1000 : ℝ) ^ (2 * m - 1)
                = (1000 : ℝ) ^ m * (1000 : ℝ) ^ (m - 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hsplit]
            have h := mul_le_mul_of_nonneg_right h3le
              (pow_nonneg (show (0 : ℝ) ≤ 1000 by norm_num) m)
            linarith [h]

theorem sampling_numeric268 {m N : ℕ} {δ l : ℝ} (hm : 1 ≤ m) (hN0 : 0 < N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hl : 0 ≤ l)
    (hN : 1000 * (m : ℝ) / δ ^ 2 ≤ (N : ℝ)) :
    (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l +
        (3 * (N : ℝ) / (m : ℝ)) ^ m * l) / (N : ℝ) ^ (2 * m)
      ≤ 2 * δ ^ (2 * m) * l := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hNm : (1000 : ℝ) * (m : ℝ) ≤ (N : ℝ) * δ ^ 2 :=
    (div_le_iff₀ (pow_pos hδ0 2)).mp hN
  have hmN : (m : ℝ) / (N : ℝ) ≤ δ ^ 2 / 1000 := by
    rw [div_le_iff₀ hNR]
    linarith [hNm]
  have hmNnn : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by positivity
  have h3m : (3 : ℝ) * (m : ℝ) ≤ (1000 : ℝ) ^ (2 * m - 1) := three_mul_le_pow268 hm
  -- First term.
  have hT1 : (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l)
        / (N : ℝ) ^ (2 * m) ≤ δ ^ (2 * m) * l := by
    have hmpow : (m : ℝ) ^ (2 * m) = (m : ℝ) ^ (2 * m - 1) * (m : ℝ) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ]
    have hNpow : (N : ℝ) ^ (2 * m) = (N : ℝ) ^ (2 * m - 1) * (N : ℝ) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ]
    have heq : (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l)
          / (N : ℝ) ^ (2 * m)
        = (3 * (m : ℝ)) * ((m : ℝ) / (N : ℝ)) ^ (2 * m - 1) * l := by
      rw [hmpow, hNpow, div_pow]
      field_simp [hmR.ne', hNR.ne', pow_ne_zero (2 * m - 1) hNR.ne']
    rw [heq]
    have hpowle : ((m : ℝ) / (N : ℝ)) ^ (2 * m - 1) ≤ (δ ^ 2 / 1000) ^ (2 * m - 1) :=
      pow_le_pow_left₀ hmNnn hmN _
    have hδpow1 : δ ^ (2 * m - 2) ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have hkey : (3 * (m : ℝ)) * δ ^ (2 * m - 2) ≤ (1000 : ℝ) ^ (2 * m - 1) := by
      refine le_trans ?_ h3m
      have h := mul_le_mul_of_nonneg_left hδpow1
        (show (0 : ℝ) ≤ 3 * (m : ℝ) by positivity)
      linarith [h]
    have hbase : (3 * (m : ℝ)) * (δ ^ 2 / 1000) ^ (2 * m - 1) ≤ δ ^ (2 * m) := by
      have hexp : (δ ^ 2 / 1000) ^ (2 * m - 1)
          = δ ^ (2 * m) * δ ^ (2 * m - 2) / (1000 : ℝ) ^ (2 * m - 1) := by
        rw [div_pow, ← pow_mul, show 2 * (2 * m - 1) = 2 * m + (2 * m - 2) by omega,
          pow_add]
      rw [hexp]
      have h1000 : (0 : ℝ) < (1000 : ℝ) ^ (2 * m - 1) := by positivity
      have heq2 : (3 * (m : ℝ)) * (δ ^ (2 * m) * δ ^ (2 * m - 2)
            / (1000 : ℝ) ^ (2 * m - 1))
          = δ ^ (2 * m) * ((3 * (m : ℝ)) * δ ^ (2 * m - 2)
              / (1000 : ℝ) ^ (2 * m - 1)) := by ring
      rw [heq2]
      have hfrac : (3 * (m : ℝ)) * δ ^ (2 * m - 2)
            / (1000 : ℝ) ^ (2 * m - 1) ≤ 1 :=
        (div_le_one h1000).mpr hkey
      calc δ ^ (2 * m) * ((3 * (m : ℝ)) * δ ^ (2 * m - 2)
              / (1000 : ℝ) ^ (2 * m - 1))
          ≤ δ ^ (2 * m) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (pow_pos hδ0 _).le
        _ = δ ^ (2 * m) := mul_one _
    calc (3 * (m : ℝ)) * ((m : ℝ) / (N : ℝ)) ^ (2 * m - 1) * l
        ≤ (3 * (m : ℝ)) * (δ ^ 2 / 1000) ^ (2 * m - 1) * l := by
            refine mul_le_mul_of_nonneg_right ?_ hl
            exact mul_le_mul_of_nonneg_left hpowle (by positivity)
      _ ≤ δ ^ (2 * m) * l := mul_le_mul_of_nonneg_right hbase hl
  -- Second term.
  have hT2 : (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) ^ m * l)
        / (N : ℝ) ^ (2 * m) ≤ δ ^ (2 * m) * l := by
    have heq : (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) ^ m * l)
          / (N : ℝ) ^ (2 * m)
        = (m : ℝ) * (3 * ((m : ℝ) / (N : ℝ))) ^ m * l := by
      have hm2m : (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m := by
        rw [← pow_add]
        congr 1
        ring
      have hN2m : (N : ℝ) ^ (2 * m) = (N : ℝ) ^ m * (N : ℝ) ^ m := by
        rw [← pow_add]
        congr 1
        ring
      rw [hm2m, hN2m]
      simp only [div_pow, mul_pow]
      field_simp [hmR.ne', hNR.ne', pow_ne_zero m hmR.ne', pow_ne_zero m hNR.ne']
    rw [heq]
    have h3mN : 3 * ((m : ℝ) / (N : ℝ)) ≤ (3 : ℝ) * δ ^ 2 / 1000 := by
      have h := mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ 3 by norm_num)
      have heq' : (3 : ℝ) * δ ^ 2 / 1000 = 3 * (δ ^ 2 / 1000) := by ring
      rw [heq']
      exact h
    have h3mNnn : (0 : ℝ) ≤ 3 * ((m : ℝ) / (N : ℝ)) := by positivity
    have hpowle : (3 * ((m : ℝ) / (N : ℝ))) ^ m ≤ ((3 : ℝ) * δ ^ 2 / 1000) ^ m :=
      pow_le_pow_left₀ h3mNnn h3mN _
    have hexp : ((3 : ℝ) * δ ^ 2 / 1000) ^ m = (3 / 1000) ^ m * δ ^ (2 * m) := by
      have hbase : (3 : ℝ) * δ ^ 2 / 1000 = (3 / 1000) * δ ^ 2 := by ring
      rw [hbase, mul_pow, ← pow_mul]
    have hmle1 : (m : ℝ) * (3 / 1000) ^ m ≤ 1 := by
      have hm2 : (m : ℝ) ≤ (1000 / 3 : ℝ) ^ m :=
        le_trans (nat_lt_two_pow267 m).le
          (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      calc (m : ℝ) * (3 / 1000) ^ m ≤ (1000 / 3 : ℝ) ^ m * (3 / 1000) ^ m :=
            mul_le_mul_of_nonneg_right hm2 (by positivity)
        _ = 1 := by
              rw [← mul_pow]
              norm_num
    calc (m : ℝ) * (3 * ((m : ℝ) / (N : ℝ))) ^ m * l
        ≤ (m : ℝ) * ((3 : ℝ) * δ ^ 2 / 1000) ^ m * l := by
            refine mul_le_mul_of_nonneg_right ?_ hl
            exact mul_le_mul_of_nonneg_left hpowle (by positivity)
      _ = ((m : ℝ) * (3 / 1000) ^ m) * (δ ^ (2 * m) * l) := by
            rw [hexp]
            ring
      _ ≤ 1 * (δ ^ (2 * m) * l) :=
          mul_le_mul_of_nonneg_right hmle1 (by positivity)
      _ = δ ^ (2 * m) * l := one_mul _
  -- Assemble.
  have hsplit : (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l +
        (3 * (N : ℝ) / (m : ℝ)) ^ m * l) / (N : ℝ) ^ (2 * m)
      = (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l)
          / (N : ℝ) ^ (2 * m) +
        (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) ^ m * l)
          / (N : ℝ) ^ (2 * m) := by ring
  rw [hsplit]
  calc (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) * l) / (N : ℝ) ^ (2 * m) +
        (m : ℝ) * (m : ℝ) ^ (2 * m) * ((3 * (N : ℝ) / (m : ℝ)) ^ m * l) / (N : ℝ) ^ (2 * m)
      ≤ δ ^ (2 * m) * l + δ ^ (2 * m) * l := add_le_add hT1 hT2
    _ = 2 * δ ^ (2 * m) * l := by ring

/-! ## §9. Good tuples: Markov count -/

/-- A tuple is `δ`-good (at moment `2m`) if its empirical error average
is at most `8δ^{2m}·l`. -/
abbrev good268 (A L : Finset G) (N m : ℕ) (δ : ℝ) (c : Fin N → G) : Prop :=
  avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m
    ≤ 8 * δ ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ))

theorem card_bad_le268 {A : Finset G} (hA : A.Nonempty) {L : Finset G}
    (hL : L.Nonempty) {N m : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N)
    (hNbig : 1000 * (m : ℝ) / δ ^ 2 ≤ (N : ℝ)) :
    (((Fintype.piFinset (fun _ : Fin N => A)).filter
        (fun c => ¬ good268 A L N m δ c)).card : ℝ)
      ≤ (1 / 4) * (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  set l : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hldef
  have hl0 : 0 < l := by
    rw [hldef]
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hG
  have hsumavg : (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
        avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m)
      ≤ (A.card : ℝ) ^ N * (2 * δ ^ (2 * m) * l) :=
    le_trans (sampling_avg268 hA L hm hN)
      (mul_le_mul_of_nonneg_left
        (sampling_numeric268 hm hN hδ0 hδ1 hl0.le hNbig) (by positivity))
  have hbadle : (((Fintype.piFinset (fun _ : Fin N => A)).filter
        (fun c => ¬ good268 A L N m δ c)).card : ℝ) * (8 * δ ^ (2 * m) * l)
      ≤ (∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
          avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m) := by
    calc (((Fintype.piFinset (fun _ : Fin N => A)).filter
            (fun c => ¬ good268 A L N m δ c)).card : ℝ) * (8 * δ ^ (2 * m) * l)
        = ∑ _c ∈ (Fintype.piFinset (fun _ : Fin N => A)).filter
            (fun c => ¬ good268 A L N m δ c), (8 * δ ^ (2 * m) * l) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ (Fintype.piFinset (fun _ : Fin N => A)).filter
            (fun c => ¬ good268 A L N m δ c),
            avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [Finset.mem_filter] at hc
            have hnot : ¬ avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m
                ≤ 8 * δ ^ (2 * m) * l := hc.2
            exact (not_le.mp hnot).le
      _ ≤ ∑ c ∈ Fintype.piFinset (fun _ : Fin N => A),
            avgPow268 (fun x => empVal268 L N c x - gVal268 A L x) m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun c _ _ => avgPow268_nonneg _ _)
  have h𝒜card : (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ))
      = (A.card : ℝ) ^ N := by
    rw [card_piFinset_const268]
    push_cast
    ring
  have hs : (0 : ℝ) < δ ^ (2 * m) * l := mul_pos (pow_pos hδ0 _) hl0
  have h8 : (((Fintype.piFinset (fun _ : Fin N => A)).filter
        (fun c => ¬ good268 A L N m δ c)).card : ℝ) * 8
      ≤ (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ)) * 2 := by
    have hle : (((Fintype.piFinset (fun _ : Fin N => A)).filter
          (fun c => ¬ good268 A L N m δ c)).card : ℝ) * (8 * δ ^ (2 * m) * l)
        ≤ (A.card : ℝ) ^ N * (2 * δ ^ (2 * m) * l) := le_trans hbadle hsumavg
    rw [← h𝒜card] at hle
    refine le_of_mul_le_mul_right ?_ hs
    calc (((Fintype.piFinset (fun _ : Fin N => A)).filter
            (fun c => ¬ good268 A L N m δ c)).card : ℝ) * 8 * (δ ^ (2 * m) * l)
        = (((Fintype.piFinset (fun _ : Fin N => A)).filter
            (fun c => ¬ good268 A L N m δ c)).card : ℝ) * (8 * δ ^ (2 * m) * l) := by
            ring
      _ ≤ (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ)) *
            (2 * δ ^ (2 * m) * l) := hle
      _ = (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ)) * 2 *
            (δ ^ (2 * m) * l) := by ring
  linarith [h8]

theorem card_goodBoth_ge268 {A : Finset G} (hA : A.Nonempty) {L : Finset G}
    (hL : L.Nonempty) {N m : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N)
    (hNbig : 1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 ≤ (N : ℝ)) :
    (1 / 2) * (((Fintype.piFinset (fun _ : Fin N => A)).card : ℝ))
      ≤ (((Fintype.piFinset (fun _ : Fin N => A)).filter
          (fun c => good268 A L N m δ c ∧ good268 A L N (m + 1) δ c)).card : ℝ) := by
  classical
  have hNbig_m : 1000 * (m : ℝ) / δ ^ 2 ≤ (N : ℝ) := by
    refine le_trans ?_ hNbig
    have hmle : (m : ℝ) ≤ (((m + 1 : ℕ)) : ℝ) := by
      exact_mod_cast Nat.le_succ m
    have h1000 : (0 : ℝ) < (1000 : ℝ) := by norm_num
    have hδ2 : (0 : ℝ) < δ ^ 2 := pow_pos hδ0 2
    exact (div_le_div_iff_of_pos_right hδ2).mpr (by linarith [hmle])
  have hbad1 := card_bad_le268 hA hL hm hδ0 hδ1 hN hNbig_m
  have hbad2 := card_bad_le268 hA hL (show 1 ≤ m + 1 by omega) hδ0 hδ1 hN hNbig
  set 𝒜 : Finset (Fin N → G) := Fintype.piFinset (fun _ : Fin N => A) with h𝒜def
  have hsub : 𝒜.filter (fun c => ¬ (good268 A L N m δ c ∧ good268 A L N (m + 1) δ c))
      ⊆ (𝒜.filter (fun c => ¬ good268 A L N m δ c)) ∪
        (𝒜.filter (fun c => ¬ good268 A L N (m + 1) δ c)) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [not_and_or] at hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hc.2 with h | h
    · exact Or.inl ⟨hc.1, h⟩
    · exact Or.inr ⟨hc.1, h⟩
  have hcardbad : (((𝒜.filter (fun c => ¬ (good268 A L N m δ c ∧
        good268 A L N (m + 1) δ c))).card : ℝ))
      ≤ (1 / 2) * ((𝒜.card : ℝ)) := by
    have h1 : ((𝒜.filter (fun c => ¬ (good268 A L N m δ c ∧
          good268 A L N (m + 1) δ c))).card : ℝ)
        ≤ (((𝒜.filter (fun c => ¬ good268 A L N m δ c)) ∪
            (𝒜.filter (fun c => ¬ good268 A L N (m + 1) δ c))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (((𝒜.filter (fun c => ¬ good268 A L N m δ c)) ∪
          (𝒜.filter (fun c => ¬ good268 A L N (m + 1) δ c))).card : ℝ)
        ≤ (((𝒜.filter (fun c => ¬ good268 A L N m δ c)).card : ℝ)) +
            (((𝒜.filter (fun c => ¬ good268 A L N (m + 1) δ c)).card : ℝ)) := by
      exact_mod_cast Finset.card_union_le _ _
    have h3 : ((((𝒜.filter (fun c => ¬ good268 A L N m δ c)).card : ℝ)) +
          (((𝒜.filter (fun c => ¬ good268 A L N (m + 1) δ c)).card : ℝ)))
        ≤ (1 / 2) * ((𝒜.card : ℝ)) := by linarith [hbad1, hbad2]
    linarith [h1, h2, h3]
  have hsplit : (((𝒜.filter
        (fun c => good268 A L N m δ c ∧ good268 A L N (m + 1) δ c)).card : ℝ)) +
      (((𝒜.filter (fun c => ¬ (good268 A L N m δ c ∧
        good268 A L N (m + 1) δ c))).card : ℝ)) = ((𝒜.card : ℝ)) := by
    have h := Finset.card_filter_add_card_filter_not (s := 𝒜)
      (fun c => good268 A L N m δ c ∧ good268 A L N (m + 1) δ c)
    exact_mod_cast h
  linarith [hcardbad, hsplit]

/-! ## §10. Double-counting helpers -/

theorem sumset265_comm268 (X Y : Finset G) :
    sumset265 X Y = sumset265 Y X := by
  ext z
  simp only [sumset265, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
    exact ⟨⟨b, a⟩, ⟨hb, ha⟩, by rw [add_comm]; exact h⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
    exact ⟨⟨b, a⟩, ⟨hb, ha⟩, by rw [add_comm]; exact h⟩

theorem zero_mem_bohrSet_of_nonempty268 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hB : (bohrSet Γ₀ ρ).Nonempty) : (0 : G) ∈ bohrSet Γ₀ ρ := by
  rcases eq_or_ne Γ₀ ∅ with hΓ | hΓ
  · subst hΓ
    rw [mem_bohrSet]
    intro γ hγ
    simp at hγ
  · obtain ⟨t, ht⟩ := hB
    obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ
    rw [mem_bohrSet] at ht
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg _) (ht γ hγ)
    exact zero_mem_bohrSet hρ

/-- Jensen: `(Σ|u_j|)^{2m} ≤ |s|^{2m-1} · Σ|u_j|^{2m}`. -/
theorem sum_abs_pow_le268 {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ s, |u j|) ^ (2 * m)
      ≤ (s.card : ℝ) ^ (2 * m - 1) * (∑ j ∈ s, |u j| ^ (2 * m)) := by
  rcases Nat.eq_zero_or_pos s.card with hcard0 | hcardpos
  · have hs : s = ∅ := Finset.card_eq_zero.mp hcard0
    subst hs
    simp [show 2 * m ≠ 0 by omega]
  · have hcardR : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hcardpos
    have hJensen := (convexOn_pow (𝕜 := ℝ) (2 * m)).map_sum_le
      (s := Set.Ici (0 : ℝ)) (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
      (p := fun j => |u j|)
      (fun j _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcardR.ne'])
      (fun j _ => abs_nonneg (u j))
    simp only [smul_eq_mul] at hJensen
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hJensen
    have hpow : (s.card : ℝ) ^ (2 * m) = (s.card : ℝ) ^ (2 * m - 1) * (s.card : ℝ) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ]
    calc (∑ j ∈ s, |u j|) ^ (2 * m)
        = (s.card : ℝ) ^ (2 * m) * ((s.card : ℝ)⁻¹ * (∑ j ∈ s, |u j|)) ^ (2 * m) := by
            rw [mul_pow, inv_pow, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hcardR.ne'), one_mul]
      _ ≤ (s.card : ℝ) ^ (2 * m) *
            ((s.card : ℝ)⁻¹ * (∑ j ∈ s, |u j| ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hJensen (by positivity)
      _ = (s.card : ℝ) ^ (2 * m - 1) * (∑ j ∈ s, |u j| ^ (2 * m)) := by
            rw [hpow]
            field_simp [hcardR.ne']

/-- Telescoping over `range kk`. -/
theorem telescope268 (s : ℕ → G) (g : G → ℝ) (x : G) (kk : ℕ) :
    g (x + ∑ j ∈ Finset.range kk, s j) - g x
      = ∑ j ∈ Finset.range kk,
          (g (x + ∑ ℓ ∈ Finset.range (j + 1), s ℓ) -
            g (x + ∑ ℓ ∈ Finset.range j, s ℓ)) := by
  induction kk with
  | zero => simp
  | succ kk ih =>
      calc g (x + ∑ j ∈ Finset.range (kk + 1), s j) - g x
          = (g (x + ∑ j ∈ Finset.range kk, s j) - g x) +
              (g (x + ∑ j ∈ Finset.range (kk + 1), s j) -
                g (x + ∑ j ∈ Finset.range kk, s j)) := by
              rw [Finset.sum_range_succ]
              ring
        _ = (∑ j ∈ Finset.range kk,
              (g (x + ∑ ℓ ∈ Finset.range (j + 1), s ℓ) -
                g (x + ∑ ℓ ∈ Finset.range j, s ℓ))) +
              (g (x + ∑ j ∈ Finset.range (kk + 1), s j) -
                g (x + ∑ j ∈ Finset.range kk, s j)) := by rw [ih]
        _ = ∑ j ∈ Finset.range (kk + 1),
              (g (x + ∑ ℓ ∈ Finset.range (j + 1), s ℓ) -
                g (x + ∑ ℓ ∈ Finset.range j, s ℓ)) :=
              (Finset.sum_range_succ _ kk).symm

theorem exists_T_density268 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {K : ℝ} (hK1 : (1 : ℝ) ≤ K)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {N m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N)
    (hNbig : 1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 ≤ (N : ℝ)) :
    ∃ (c : Fin N → G) (T : Finset G), T ⊆ bohrSet Γ₀ ρ ∧
      ((bohrSet Γ₀ ρ).card : ℝ) ≤ 2 * K ^ N * (T.card : ℝ) ∧
      T.Nonempty ∧
      ∀ t ∈ T, good268 A L N m δ (fun j => c j - t) ∧
        good268 A L N (m + 1) δ (fun j => c j - t) := by
  classical
  set B : Finset G := bohrSet Γ₀ ρ with hBdef
  set 𝒜 : Finset (Fin N → G) := Fintype.piFinset (fun _ : Fin N => A) with h𝒜def
  set 𝒞 : Finset (Fin N → G) :=
    Fintype.piFinset (fun _ : Fin N => sumset265 B A) with h𝒞def
  have hKpos : (0 : ℝ) < K := by linarith
  have hdbl' : ((sumset265 B A).card : ℝ) ≤ K * (A.card : ℝ) := by
    rw [sumset265_comm268]
    exact hdbl
  -- The candidate `T_c` for each `c`.
  set Tof : (Fin N → G) → Finset G := fun c => B.filter
    (fun t => good268 A L N m δ (fun j => c j - t) ∧
      good268 A L N (m + 1) δ (fun j => c j - t)) with hTofdef
  have hgood𝒜 : (1 / 2) * ((𝒜.card : ℝ)) ≤
      ((𝒜.filter (fun c => good268 A L N m δ c ∧
        good268 A L N (m + 1) δ c)).card : ℝ) :=
    card_goodBoth_ge268 hA hL hm hδ0 hδ1 hN hNbig
  -- Lower bound per `t`: many `c` with `c - t` good.
  have hper_t : ∀ t ∈ B, (1 / 2) * ((𝒜.card : ℝ)) ≤
      (((𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
        good268 A L N (m + 1) δ (fun j => c j - t))).card : ℝ)) := by
    intro t ht
    have hinj : Set.InjOn (fun d : Fin N → G => fun j => d j + t) (↑𝒜) := by
      intro d _ d' _ hdd
      funext j
      have h := congrFun hdd j
      simpa using h
    have hmaps : ∀ d ∈ 𝒜.filter (fun c => good268 A L N m δ c ∧
          good268 A L N (m + 1) δ c),
        (fun j => d j + t) ∈ 𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
          good268 A L N (m + 1) δ (fun j => c j - t)) := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      refine ⟨?_, ?_⟩
      · rw [h𝒞def, Fintype.mem_piFinset]
        intro j
        have hdj : d j ∈ A := by
          have := hd.1
          rw [h𝒜def, Fintype.mem_piFinset] at this
          exact this j
        rw [sumset265, Finset.mem_image]
        refine ⟨(t, d j), Finset.mem_product.mpr ⟨ht, hdj⟩, ?_⟩
        simp [add_comm]
      · have hsub : (fun j => (d j + t) - t) = d := by
          funext j
          simp
        rw [hsub]
        exact hd.2
    have hcardle : ((𝒜.filter (fun c => good268 A L N m δ c ∧
          good268 A L N (m + 1) δ c)).card : ℝ)
        ≤ (((𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t))).card : ℝ)) := by
      have hle := Finset.card_le_card_of_injOn
        (f := fun d : Fin N → G => fun j => d j + t)
        (fun d hd => Finset.mem_coe.mpr (hmaps d hd))
        (Set.InjOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hinj)
      exact_mod_cast hle
    linarith [hgood𝒜, hcardle]
  -- Sum over `c` of `|T_c|`, computed two ways.
  have hsum_eq : (∑ c ∈ 𝒞, ((Tof c).card : ℝ))
      = ∑ t ∈ B, (((𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
          good268 A L N (m + 1) δ (fun j => c j - t))).card : ℝ)) := by
    have h1 : ∀ c : Fin N → G, ((Tof c).card : ℝ)
        = ∑ t ∈ B, (if good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t) then (1 : ℝ) else 0) := by
      intro c
      rw [hTofdef, Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    calc (∑ c ∈ 𝒞, ((Tof c).card : ℝ))
        = ∑ c ∈ 𝒞, ∑ t ∈ B, (if good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun c _ => h1 c
      _ = ∑ t ∈ B, ∑ c ∈ 𝒞, (if good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ t ∈ B, (((𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t))).card : ℝ)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.card_filter]
            simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum_ge : (1 / 2) * ((𝒜.card : ℝ)) * ((B.card : ℝ))
      ≤ ∑ c ∈ 𝒞, ((Tof c).card : ℝ) := by
    rw [hsum_eq]
    calc (1 / 2) * ((𝒜.card : ℝ)) * ((B.card : ℝ))
        = ∑ _t ∈ B, (1 / 2) * ((𝒜.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ t ∈ B, (((𝒞.filter (fun c => good268 A L N m δ (fun j => c j - t) ∧
            good268 A L N (m + 1) δ (fun j => c j - t))).card : ℝ)) :=
          Finset.sum_le_sum fun t ht => hper_t t ht
  -- Cardinalities of `𝒜` and `𝒞`.
  have h𝒜card : ((𝒜.card : ℝ)) = (A.card : ℝ) ^ N := by
    rw [h𝒜def, card_piFinset_const268]
    push_cast
    ring
  have h𝒞cardle : ((𝒞.card : ℝ)) ≤ (K * (A.card : ℝ)) ^ N := by
    have h𝒞card : ((𝒞.card : ℝ)) = ((sumset265 B A).card : ℝ) ^ N := by
      rw [h𝒞def, card_piFinset_const268]
      push_cast
      ring
    rw [h𝒞card]
    exact pow_le_pow_left₀ (by positivity) hdbl' N
  have h𝒞ne : 𝒞.Nonempty := by
    rw [h𝒞def, Fintype.piFinset_nonempty]
    intro _
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨a0, ha0⟩ := hA
    refine ⟨b0 + a0, ?_⟩
    rw [sumset265, Finset.mem_image]
    exact ⟨(b0, a0), Finset.mem_product.mpr ⟨hb0, ha0⟩, rfl⟩
  -- Averaging: some `c` has large `T_c`.
  by_contra hcon
  have hsmall : ∀ c ∈ 𝒞, 2 * K ^ N * ((Tof c).card : ℝ) < ((B.card : ℝ)) := by
    intro c hc
    by_contra hlt
    push_neg at hlt
    have hTne : (Tof c).Nonempty := by
      by_contra hTempty
      rw [Finset.not_nonempty_iff_eq_empty] at hTempty
      have hcard0 : ((Tof c).card : ℝ) = 0 := by simp [hTempty]
      rw [hcard0, mul_zero] at hlt
      have hBpos : (0 : ℝ) < ((B.card : ℝ)) := by
        exact_mod_cast Finset.card_pos.mpr hBne
      linarith [hlt, hBpos]
    exact hcon ⟨c, Tof c, Finset.filter_subset _ _, hlt, hTne,
      fun t ht => (Finset.mem_filter.mp ht).2⟩
  have hsum_lt : (∑ c ∈ 𝒞, ((Tof c).card : ℝ))
      < ∑ _c ∈ 𝒞, (((B.card : ℝ)) / (2 * K ^ N)) := by
    refine Finset.sum_lt_sum_of_nonempty h𝒞ne fun c hc => ?_
    have h := hsmall c hc
    have hKN : (0 : ℝ) < 2 * K ^ N := by positivity
    rw [lt_div_iff₀ hKN]
    linarith [h]
  have hsum_const : (∑ _c ∈ 𝒞, (((B.card : ℝ)) / (2 * K ^ N)))
      = ((𝒞.card : ℝ)) * (((B.card : ℝ)) / (2 * K ^ N)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h𝒞bound : ((𝒞.card : ℝ)) * (((B.card : ℝ)) / (2 * K ^ N))
      ≤ (1 / 2) * ((𝒜.card : ℝ)) * ((B.card : ℝ)) := by
    have hKN : (0 : ℝ) < K ^ N := pow_pos hKpos N
    have hBnn : (0 : ℝ) ≤ ((B.card : ℝ)) := by positivity
    calc ((𝒞.card : ℝ)) * (((B.card : ℝ)) / (2 * K ^ N))
        ≤ (K * (A.card : ℝ)) ^ N * (((B.card : ℝ)) / (2 * K ^ N)) :=
          mul_le_mul_of_nonneg_right h𝒞cardle (by positivity)
      _ = (1 / 2) * ((𝒜.card : ℝ)) * ((B.card : ℝ)) := by
            rw [h𝒜card, mul_pow]
            field_simp [hKN.ne']
  linarith [hsum_ge, hsum_lt, hsum_const, h𝒞bound]

/-! ## §11. Single-shift bound from good tuples -/

theorem single_shift268 {A : Finset G} (hA : A.Nonempty) (L : Finset G)
    {N m : ℕ} {δ : ℝ} (c : Fin N → G) (b a : G)
    (hb : good268 A L N m δ (fun j => c j - b))
    (ha : good268 A L N m δ (fun j => c j - a)) :
    avgPow268 (fun x => gVal268 A L (x + (b - a)) - gVal268 A L x) m
      ≤ (2 : ℝ) ^ (2 * m) * 2 *
          (8 * δ ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  have h2 : ∀ u v : ℝ, |u + v| ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) * (|u| ^ (2 * m) + |v| ^ (2 * m)) := by
    intro u v
    have hmax : (max |u| |v|) ^ (2 * m) ≤ |u| ^ (2 * m) + |v| ^ (2 * m) := by
      rcases le_total |u| |v| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    calc |u + v| ^ (2 * m) ≤ (|u| + |v|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
      _ ≤ (2 * max |u| |v|) ^ (2 * m) := by
            refine pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ _
            have h1 := le_max_left |u| |v|
            have h2' := le_max_right |u| |v|
            linarith
      _ = (2 : ℝ) ^ (2 * m) * (max |u| |v|) ^ (2 * m) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * m) * (|u| ^ (2 * m) + |v| ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
  have hemp : ∀ x : G, empVal268 L N (fun j => c j - a) (x + (b - a))
      = empVal268 L N (fun j => c j - b) x := by
    intro x
    unfold empVal268
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold indVal268
    rw [show x + (b - a) - (c j - a) = x - (c j - b) by abel]
  have hpoint : ∀ x : G,
      |gVal268 A L (x + (b - a)) - gVal268 A L x| ^ (2 * m)
        ≤ (2 : ℝ) ^ (2 * m) *
            (|empVal268 L N (fun j => c j - a) (x + (b - a)) -
                gVal268 A L (x + (b - a))| ^ (2 * m) +
              |empVal268 L N (fun j => c j - b) x - gVal268 A L x| ^ (2 * m)) := by
    intro x
    have hdecomp : gVal268 A L (x + (b - a)) - gVal268 A L x
        = (gVal268 A L (x + (b - a)) -
            empVal268 L N (fun j => c j - a) (x + (b - a))) +
          (empVal268 L N (fun j => c j - b) x - gVal268 A L x) := by
      rw [hemp x]
      ring
    calc |gVal268 A L (x + (b - a)) - gVal268 A L x| ^ (2 * m)
        = |(gVal268 A L (x + (b - a)) -
            empVal268 L N (fun j => c j - a) (x + (b - a))) +
          (empVal268 L N (fun j => c j - b) x - gVal268 A L x)| ^ (2 * m) := by
            rw [hdecomp]
      _ ≤ (2 : ℝ) ^ (2 * m) *
            (|gVal268 A L (x + (b - a)) -
                empVal268 L N (fun j => c j - a) (x + (b - a))| ^ (2 * m) +
              |empVal268 L N (fun j => c j - b) x - gVal268 A L x| ^ (2 * m)) :=
          h2 _ _
      _ = (2 : ℝ) ^ (2 * m) *
            (|empVal268 L N (fun j => c j - a) (x + (b - a)) -
                gVal268 A L (x + (b - a))| ^ (2 * m) +
              |empVal268 L N (fun j => c j - b) x - gVal268 A L x| ^ (2 * m)) := by
            rw [abs_sub_comm (gVal268 A L (x + (b - a)))
              (empVal268 L N (fun j => c j - a) (x + (b - a)))]
  have hshift : (∑ x, |empVal268 L N (fun j => c j - a) (x + (b - a)) -
        gVal268 A L (x + (b - a))| ^ (2 * m))
      = ∑ y, |empVal268 L N (fun j => c j - a) y - gVal268 A L y| ^ (2 * m) :=
    Fintype.sum_equiv (Equiv.addRight (b - a)) _ _ (fun x => rfl)
  calc avgPow268 (fun x => gVal268 A L (x + (b - a)) - gVal268 A L x) m
      = (Fintype.card G : ℝ)⁻¹ * ∑ x,
          |gVal268 A L (x + (b - a)) - gVal268 A L x| ^ (2 * m) := rfl
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x, (2 : ℝ) ^ (2 * m) *
          (|empVal268 L N (fun j => c j - a) (x + (b - a)) -
              gVal268 A L (x + (b - a))| ^ (2 * m) +
            |empVal268 L N (fun j => c j - b) x - gVal268 A L x| ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x) (by positivity)
    _ = (2 : ℝ) ^ (2 * m) *
          (avgPow268 (fun y => empVal268 L N (fun j => c j - a) y - gVal268 A L y) m +
            avgPow268 (fun y => empVal268 L N (fun j => c j - b) y - gVal268 A L y) m) := by
          unfold avgPow268
          dsimp only
          conv_lhs => rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib, hshift]
          ring
    _ ≤ (2 : ℝ) ^ (2 * m) *
          ((8 * δ ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ))) +
            (8 * δ ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
    _ = (2 : ℝ) ^ (2 * m) * 2 *
          (8 * δ ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by ring

/-- Numeric factor for the `kk`-tuple bound at `δ = epsp/(64·kk)`. -/
theorem tuple_numeric268 {kk : ℕ} (hkk : 1 ≤ kk) {m' : ℕ} (hm' : 1 ≤ m')
    {epsp l ε' : ℝ} (he0 : 0 < epsp) (hl : 0 ≤ l) (hδ : ε' = epsp / (64 * (kk : ℝ))) :
    (kk : ℝ) ^ (2 * m') * ((2 : ℝ) ^ (2 * m') * 2 * (8 * ε' ^ (2 * m') * l))
      ≤ epsp ^ (2 * m') * l := by
  have hkkR : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast hkk
  have h64 : (64 : ℝ) ^ (2 * m') = (32 : ℝ) ^ (2 * m') * (2 : ℝ) ^ (2 * m') := by
    rw [← mul_pow]
    norm_num
  have heq : (kk : ℝ) ^ (2 * m') * ((2 : ℝ) ^ (2 * m') * 2 * (8 * ε' ^ (2 * m') * l))
      = 16 * (epsp ^ (2 * m') * l) * (1 / 32) ^ (2 * m') := by
    rw [hδ, div_pow, mul_pow, h64, one_div, inv_pow]
    field_simp [pow_ne_zero (2 * m') hkkR.ne',
      pow_ne_zero (2 * m') (show (32 : ℝ) ≠ 0 by norm_num),
      pow_ne_zero (2 * m') (show (2 : ℝ) ≠ 0 by norm_num)]
    ring
  have h16 : (16 : ℝ) * (1 / 32) ^ (2 * m') ≤ 1 := by
    have hle : (1 / 32 : ℝ) ^ (2 * m') ≤ (1 / 32) ^ 2 :=
      pow_right_anti₀ (by norm_num) (by norm_num) (by omega)
    have h := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 16 by norm_num)
    linarith [h]
  rw [heq]
  calc 16 * (epsp ^ (2 * m') * l) * (1 / 32) ^ (2 * m')
      = (16 * (1 / 32) ^ (2 * m')) * (epsp ^ (2 * m') * l) := by ring
    _ ≤ 1 * (epsp ^ (2 * m') * l) :=
        mul_le_mul_of_nonneg_right h16 (mul_nonneg (pow_nonneg he0.le _) hl)
    _ = epsp ^ (2 * m') * l := one_mul _

/-! ## §12. The pair lemma: sampling at both `2m` and `2m+2` -/

theorem exists_T_pair268 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (he0 : 0 < epsp) (he1 : epsp ≤ 1) (hK1 : (1 : ℝ) ≤ K)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {kk : ℕ} (hkk : 1 ≤ kk) {m : ℕ} (hm : 1 ≤ m)
    (hDexp : (1000 * (((m + 1 : ℕ)) : ℝ) / (epsp / (64 * (kk : ℝ))) ^ 2 + 2) *
        Real.log (2 * K) ≤ Dexp) :
    ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ a b : Fin kk → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
        avgPow268 (fun x => gVal268 A L (x + ∑ j, (b j - a j)) - gVal268 A L x) m
            ≤ epsp ^ (2 * m) * ((L.card : ℝ) / (Fintype.card G : ℝ)) ∧
          avgPow268 (fun x => gVal268 A L (x + ∑ j, (b j - a j)) - gVal268 A L x) (m + 1)
            ≤ epsp ^ (2 * (m + 1)) * ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hkkR : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast hkk
  set δ : ℝ := epsp / (64 * (kk : ℝ)) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    refine (div_le_one (by positivity)).mpr ?_
    have hkk1 : (1 : ℝ) ≤ (kk : ℝ) := by exact_mod_cast hkk
    linarith [he1, hkk1]
  set N : ℕ := ⌈1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2⌉₊ with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact Nat.ceil_pos.mpr (by positivity)
  have hNbig : 1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 ≤ (N : ℝ) := by
    rw [hNdef]
    exact Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 by positivity)
    rw [← hNdef] at h
    exact h.le
  obtain ⟨c, T, hTsub, hdensT, hTne, hgoodT⟩ :=
    exists_T_density268 hA hL hK1 hBne hdbl hm hδ0 hδ1 hN hNbig
  refine ⟨T, hTsub, hTne, ?_, ?_⟩
  · -- Density from the budget.
    have hKpos : (0 : ℝ) < K := by linarith
    have hlog2Knn : (0 : ℝ) ≤ Real.log (2 * K) :=
      Real.log_nonneg (by linarith)
    have hDexp' : (N : ℝ) * Real.log K + Real.log 2 ≤ Dexp := by
      have h1 : Real.log K ≤ Real.log (2 * K) :=
        Real.log_le_log hKpos (by linarith)
      have h2 : Real.log 2 ≤ Real.log (2 * K) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_left h1 hNnn
      have h4 : (N : ℝ) * Real.log K + Real.log 2
          ≤ (1000 * (((m + 1 : ℕ)) : ℝ) / δ ^ 2 + 2) * Real.log (2 * K) := by
        have hle1 : (N : ℝ) * Real.log K + Real.log 2
            ≤ ((N : ℝ) + 1) * Real.log (2 * K) := by linarith [h3, h2]
        refine le_trans hle1 ?_
        refine mul_le_mul_of_nonneg_right ?_ hlog2Knn
        linarith [hNle]
      exact le_trans h4 hDexp
    have hexp : Real.exp (-Dexp) ≤ 1 / (2 * K ^ N) := by
      calc Real.exp (-Dexp)
          ≤ Real.exp (-((N : ℝ) * Real.log K + Real.log 2)) :=
            Real.exp_le_exp.mpr (neg_le_neg hDexp')
        _ = 1 / (2 * K ^ N) := by
              rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul,
                Real.exp_log hKpos, Real.exp_log (show (0 : ℝ) < 2 by norm_num),
                one_div, mul_comm (K ^ N) (2 : ℝ)]
    have h2KN : (0 : ℝ) < 2 * K ^ N := by positivity
    calc Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ)
        ≤ (1 / (2 * K ^ N)) * ((bohrSet Γ₀ ρ).card : ℝ) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ (T.card : ℝ) := by
            rw [one_div, inv_mul_le_iff₀ h2KN]
            linarith [hdensT]
  · -- Tuple bound at a general moment index `m'` (applied to `m`, `m+1`).
    have tuple_bound : ∀ {m' : ℕ}, 1 ≤ m' →
        (∀ t ∈ T, good268 A L N m' δ (fun j => c j - t)) →
        ∀ a b : Fin kk → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
          avgPow268 (fun x => gVal268 A L (x + ∑ j, (b j - a j)) - gVal268 A L x) m'
            ≤ epsp ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
      intro m' hm' hgood a b ha hb
      classical
      set s' : ℕ → G := fun j => if hj : j < kk then b ⟨j, hj⟩ - a ⟨j, hj⟩ else 0 with hs'def
      have hs' : ∀ (j : ℕ) (hj : j < kk), s' j = b ⟨j, hj⟩ - a ⟨j, hj⟩ := by
        intro j hj
        exact dif_pos hj
      have hsum_eq : (∑ j : Fin kk, (b j - a j)) = ∑ j ∈ Finset.range kk, s' j := by
        have h1 : (∑ j : Fin kk, (b j - a j)) = ∑ j : Fin kk, s' (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hs' j j.isLt]
        rw [h1, Fin.sum_univ_eq_sum_range]
      -- Pointwise bound via telescope + Jensen.
      set F : ℕ → G → ℝ := fun j x =>
        |gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
          gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)| ^ (2 * m') with hFdef
      have hpoint : ∀ x : G,
          |gVal268 A L (x + ∑ j : Fin kk, (b j - a j)) - gVal268 A L x| ^ (2 * m')
            ≤ (kk : ℝ) ^ (2 * m' - 1) * ∑ j ∈ Finset.range kk, F j x := by
        intro x
        have htel : gVal268 A L (x + ∑ j : Fin kk, (b j - a j)) - gVal268 A L x
            = ∑ j ∈ Finset.range kk,
                (gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                  gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)) := by
          rw [hsum_eq]
          exact telescope268 s' (gVal268 A L) x kk
        calc |gVal268 A L (x + ∑ j : Fin kk, (b j - a j)) - gVal268 A L x| ^ (2 * m')
            = |∑ j ∈ Finset.range kk,
                (gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                  gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ))| ^ (2 * m') := by
                rw [htel]
          _ ≤ (∑ j ∈ Finset.range kk,
                |gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                  gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)|) ^ (2 * m') :=
              pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
          _ ≤ (kk : ℝ) ^ (2 * m' - 1) * ∑ j ∈ Finset.range kk, F j x := by
                have hJ := sum_abs_pow_le268 (Finset.range kk)
                  (fun j => gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                    gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)) hm'
                rwa [Finset.card_range] at hJ
      -- Each summand average is a single-shift average.
      have hΔ : ∀ j ∈ Finset.range kk,
          avgPow268 (fun x => gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
              gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)) m'
            ≤ (2 : ℝ) ^ (2 * m') * 2 *
                (8 * δ ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hfun : (fun x => gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
              gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ))
            = fun x => (fun y => gVal268 A L (y + s' j) - gVal268 A L y)
                (x + ∑ ℓ ∈ Finset.range j, s' ℓ) := by
          funext x
          show gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
              gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)
            = gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ + s' j) -
              gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)
          rw [Finset.sum_range_succ, add_assoc]
        rw [hfun,
          avgPow268_shift (fun y => gVal268 A L (y + s' j) - gVal268 A L y) m'
            (∑ ℓ ∈ Finset.range j, s' ℓ), hs' j hj]
        exact single_shift268 hA L c (b ⟨j, hj⟩) (a ⟨j, hj⟩)
          (hgood (b ⟨j, hj⟩) (hb ⟨j, hj⟩)) (hgood (a ⟨j, hj⟩) (ha ⟨j, hj⟩))
      -- Integrate.
      calc avgPow268 (fun x => gVal268 A L (x + ∑ j : Fin kk, (b j - a j)) -
              gVal268 A L x) m'
          = (Fintype.card G : ℝ)⁻¹ * ∑ x,
              |gVal268 A L (x + ∑ j : Fin kk, (b j - a j)) - gVal268 A L x| ^ (2 * m') := rfl
        _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x, (kk : ℝ) ^ (2 * m' - 1) *
              ∑ j ∈ Finset.range kk, F j x :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x) (by positivity)
        _ = (kk : ℝ) ^ (2 * m' - 1) * ∑ j ∈ Finset.range kk,
              avgPow268 (fun x => gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)) m' := by
              unfold avgPow268
              dsimp only
              rw [← Finset.mul_sum, Finset.sum_comm]
              conv_rhs => rw [← Finset.mul_sum]
              ring
        _ ≤ (kk : ℝ) ^ (2 * m' - 1) * ((kk : ℝ) *
              ((2 : ℝ) ^ (2 * m') * 2 *
                (8 * δ ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (∑ j ∈ Finset.range kk,
                    avgPow268 (fun x => gVal268 A L (x + ∑ ℓ ∈ Finset.range (j + 1), s' ℓ) -
                      gVal268 A L (x + ∑ ℓ ∈ Finset.range j, s' ℓ)) m')
                  ≤ ∑ _j ∈ Finset.range kk, ((2 : ℝ) ^ (2 * m') * 2 *
                      (8 * δ ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ)))) :=
                    Finset.sum_le_sum fun j hj => hΔ j hj
                _ = (kk : ℝ) * ((2 : ℝ) ^ (2 * m') * 2 *
                      (8 * δ ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ)))) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (kk : ℝ) ^ (2 * m') * ((2 : ℝ) ^ (2 * m') * 2 *
              (8 * δ ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ)))) := by
              have hpow : (kk : ℝ) ^ (2 * m') = (kk : ℝ) ^ (2 * m' - 1) * (kk : ℝ) := by
                conv_lhs => rw [show 2 * m' = (2 * m' - 1) + 1 by omega]
                rw [pow_succ]
              rw [hpow]
              ring
        _ ≤ epsp ^ (2 * m') * ((L.card : ℝ) / (Fintype.card G : ℝ)) :=
            tuple_numeric268 hkk hm' he0 (by positivity) hδdef
    intro a b ha hb
    exact ⟨tuple_bound hm (fun t ht => (hgoodT t ht).1) a b ha hb,
      tuple_bound (show 1 ≤ m + 1 by omega) (fun t ht => (hgoodT t ht).2) a b ha hb⟩

/-! ## §13. Conversion to `convExp` and `lpAvgPow267` -/

theorem convExp_pair_eq_gVal268 {A : Finset G} (hA : A.Nonempty) (L : Finset G) (x : G) :
    convExp (indFun263 A) (indFun263 L) x
      = (((A.card : ℝ) / (Fintype.card G : ℝ)) * gVal268 A L x : ℝ) := by
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hreal : ((A.card : ℝ) / (Fintype.card G : ℝ)) * gVal268 A L x
      = (Fintype.card G : ℝ)⁻¹ * ∑ a ∈ A, indVal268 L x a := by
    unfold gVal268
    field_simp [hG.ne', hA0.ne']
  rw [hreal]
  unfold convExp
  push_cast
  congr 1
  have hterm : ∀ y : G, indFun263 A y * indFun263 L (x - y)
      = if y ∈ A then indFun263 L (x - y) else 0 := by
    intro y
    unfold indFun263
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold indFun263 indVal268
  split_ifs <;> simp_all

theorem lpAvgPow267_eq_avgPow268 {A : Finset G} (hA : A.Nonempty) (L : Finset G)
    (m : ℕ) (t : G) :
    lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) (((2 * m : ℕ)) : ℝ)
      = (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m)) *
          avgPow268 (fun x => gVal268 A L (x + t) - gVal268 A L x) m := by
  have ha0 : (0 : ℝ) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  have hterm : ∀ x : G,
      ‖convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x‖ ^ (((2 * m : ℕ)) : ℝ)
        = (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (2 * m)) *
            |gVal268 A L (x + t) - gVal268 A L x| ^ (2 * m) := by
    intro x
    rw [convExp_pair_eq_gVal268 hA L (x + t), convExp_pair_eq_gVal268 hA L x]
    have hdiff : ((((A.card : ℝ) / (Fintype.card G : ℝ)) * gVal268 A L (x + t) : ℝ) : ℂ) -
          ((((A.card : ℝ) / (Fintype.card G : ℝ)) * gVal268 A L x : ℝ) : ℂ)
        = ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
            (gVal268 A L (x + t) - gVal268 A L x) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast, abs_mul,
      abs_of_nonneg ha0, mul_pow]
  unfold lpAvgPow267 avgPow268
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  ring

/-! ## §14. Hölder interpolation between even integers -/

set_option maxHeartbeats 1600000 in
theorem lpAvgPow267_interp268 {h : G → ℂ} {p q r Aq Ar : ℝ}
    (hq : 0 < q) (hqr : q ≤ p) (hpr : p ≤ r) (hqr' : q < r)
    (h1 : lpAvgPow267 h q ≤ Aq) (h2 : lpAvgPow267 h r ≤ Ar) :
    lpAvgPow267 h p ≤ Aq ^ ((r - p) / (r - q)) * Ar ^ ((p - q) / (r - q)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hrq : (0 : ℝ) < r - q := sub_pos.mpr hqr'
  have hAq : 0 ≤ Aq := le_trans (lpAvgPow267_nonneg267 h q) h1
  have hAr : 0 ≤ Ar := le_trans (lpAvgPow267_nonneg267 h r) h2
  rcases eq_or_lt_of_le hqr with rfl | hpq
  · rw [div_self hrq.ne', show q - q = (0 : ℝ) by ring, zero_div,
      Real.rpow_one, Real.rpow_zero, mul_one]
    exact h1
  rcases eq_or_lt_of_le hpr with rfl | hpr''
  · rw [show p - p = (0 : ℝ) by ring, zero_div, div_self hrq.ne',
      Real.rpow_zero, Real.rpow_one, one_mul]
    exact h2
  -- Main case `q < p < r`.
  set α : ℝ := (r - p) / (r - q) with hαdef
  set β : ℝ := (p - q) / (r - q) with hβdef
  have hαβ : α + β = 1 := by
    rw [hαdef, hβdef, ← add_div]
    have htmp : r - p + (p - q) = r - q := by ring
    rw [htmp, div_self hrq.ne']
  have hα0 : 0 < α := div_pos (sub_pos.mpr hpr'') hrq
  have hβ0 : 0 < β := div_pos (sub_pos.mpr hpq) hrq
  have hconj : Real.HolderConjugate α⁻¹ β⁻¹ :=
    ⟨by simp [hαβ], inv_pos.mpr hα0, inv_pos.mpr hβ0⟩
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hq hqr
  have hr0 : (0 : ℝ) < r := lt_trans hp0 hpr''
  have hpoint : ∀ x : G, ‖h x‖ ^ p
      = (‖h x‖ ^ (α * q)) * (‖h x‖ ^ (β * r)) := by
    intro x
    by_cases hx0 : ‖h x‖ = 0
    · rw [hx0]
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow (mul_pos hα0 hq).ne',
        Real.zero_rpow (mul_pos hβ0 hr0).ne']
    · have hpos : (0 : ℝ) < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      rw [← Real.rpow_add hpos]
      congr 1
      rw [hαdef, hβdef]
      field_simp [hrq.ne']
      ring
  have hnormq : ∀ x : G, (‖h x‖ ^ (α * q)) ^ (α⁻¹) = ‖h x‖ ^ q := by
    intro x
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [mul_comm α q, mul_assoc, mul_inv_cancel₀ hα0.ne', mul_one]
  have hnormr : ∀ x : G, (‖h x‖ ^ (β * r)) ^ (β⁻¹) = ‖h x‖ ^ r := by
    intro x
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [mul_comm β r, mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one]
  have hsumq : (∑ x, ‖h x‖ ^ q) = (Fintype.card G : ℝ) * lpAvgPow267 h q := by
    unfold lpAvgPow267
    rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
  have hsumr : (∑ x, ‖h x‖ ^ r) = (Fintype.card G : ℝ) * lpAvgPow267 h r := by
    unfold lpAvgPow267
    rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
  have hgg : (Fintype.card G : ℝ)⁻¹ *
        ((Fintype.card G : ℝ) ^ α * (Fintype.card G : ℝ) ^ β) = 1 := by
    rw [← Real.rpow_add hG, hαβ, Real.rpow_one, inv_mul_cancel₀ hG.ne']
  calc lpAvgPow267 h p
      = (Fintype.card G : ℝ)⁻¹ * ∑ x,
          (‖h x‖ ^ (α * q)) * (‖h x‖ ^ (β * r)) := by
            unfold lpAvgPow267
            rw [Finset.sum_congr rfl (fun x _ => hpoint x)]
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
          ((∑ x, ‖h x‖ ^ q) ^ α * (∑ x, ‖h x‖ ^ r) ^ β) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
            have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
              (f := fun x => ‖h x‖ ^ (α * q)) (g := fun x => ‖h x‖ ^ (β * r))
              (fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
              (fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
            simp only [one_div, inv_inv] at hhold
            have heq1 : (∑ x, (‖h x‖ ^ (α * q)) ^ (α⁻¹)) = ∑ x, ‖h x‖ ^ q :=
              Finset.sum_congr rfl fun x _ => hnormq x
            have heq2 : (∑ x, (‖h x‖ ^ (β * r)) ^ (β⁻¹)) = ∑ x, ‖h x‖ ^ r :=
              Finset.sum_congr rfl fun x _ => hnormr x
            rw [heq1, heq2] at hhold
            exact hhold
    _ = (lpAvgPow267 h q) ^ α * (lpAvgPow267 h r) ^ β := by
            rw [hsumq, hsumr, Real.mul_rpow hG.le (lpAvgPow267_nonneg267 h q),
              Real.mul_rpow hG.le (lpAvgPow267_nonneg267 h r)]
            calc (Fintype.card G : ℝ)⁻¹ *
                  ((Fintype.card G : ℝ) ^ α * (lpAvgPow267 h q) ^ α *
                    ((Fintype.card G : ℝ) ^ β * (lpAvgPow267 h r) ^ β))
                = ((Fintype.card G : ℝ)⁻¹ *
                    ((Fintype.card G : ℝ) ^ α * (Fintype.card G : ℝ) ^ β)) *
                    ((lpAvgPow267 h q) ^ α * (lpAvgPow267 h r) ^ β) := by ring
              _ = (lpAvgPow267 h q) ^ α * (lpAvgPow267 h r) ^ β := by
                    rw [hgg, one_mul]
    _ ≤ Aq ^ α * Ar ^ β :=
        mul_le_mul (Real.rpow_le_rpow (lpAvgPow267_nonneg267 h q) h1 hα0.le)
          (Real.rpow_le_rpow (lpAvgPow267_nonneg267 h r) h2 hβ0.le)
          (Real.rpow_nonneg (lpAvgPow267_nonneg267 h r) β)
          (Real.rpow_nonneg hAq α)

/-! ## §15. `LpSampling267` at the explicit absolute constant -/

/-- The absolute constant in SS Thm 2.1 produced by the proof above:
sample coefficient `1000` times `64² = 4096`, plus `1`. -/
def C0268 : ℝ := 4096001

theorem C0268_pos268 : (0 : ℝ) < C0268 := by norm_num [C0268]

set_option maxHeartbeats 1600000 in
/-- **`LpSampling267` proved** at `C0 = C0268 = 4096001`, for all real
`p ≥ 2`.  (For small `C0` the statement is false by
`Sub311SsP.not_lpSampling267_of_subgroup267`; SS Thm 2.1 provides an
absolute large `C`, which is `C0268` here.) -/
theorem lpSampling267_proved268 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p epsp K Dexp : ℝ) (kk : ℕ) :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L) p epsp K C0268 Dexp kk := by
  classical
  intro _hC0 hK1 hp he0 he1 hBne hdbl hbud
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog2Knn : (0 : ℝ) ≤ Real.log (2 * K) :=
    Real.log_nonneg (by linarith)
  have hDexp1 : (1 : ℝ) ≤ Dexp := by
    have hC0nn : (0 : ℝ) ≤ C0268 := C0268_pos268.le
    have hpnn : (0 : ℝ) ≤ p := hp0.le
    have hnn : (0 : ℝ) ≤ C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 := by
      positivity
    linarith [hbud, hnn]
  have hexp1 : Real.exp (-Dexp) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [hDexp1]
  have hdensB : Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ)
      ≤ ((bohrSet Γ₀ ρ).card : ℝ) :=
    mul_le_of_le_one_left (by positivity) hexp1
  -- Degenerate cases: `A = ∅` or `L = ∅` (pair convolution is `0`).
  rcases eq_or_ne A ∅ with hAempty | hAne
  · subst hAempty
    refine ⟨bohrSet Γ₀ ρ, Finset.Subset.refl _, hBne, hdensB, fun a b _ _ => ?_⟩
    simp [lpAvgPow267, convExp, indFun263, Real.zero_rpow hp0.ne']
  rcases eq_or_ne L ∅ with hLempty | hLne
  · subst hLempty
    refine ⟨bohrSet Γ₀ ρ, Finset.Subset.refl _, hBne, hdensB, fun a b _ _ => ?_⟩
    simp [lpAvgPow267, convExp, indFun263, Real.zero_rpow hp0.ne']
  have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
  have hL : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hLne
  rcases Nat.eq_zero_or_pos kk with hkk0 | hkkpos
  · subst hkk0
    refine ⟨bohrSet Γ₀ ρ, Finset.Subset.refl _, hBne, hdensB, fun a b _ _ => ?_⟩
    have hsum0 : (∑ j : Fin 0, (b j - a j)) = 0 := by simp
    rw [hsum0]
    have h0le : (0 : ℝ) ≤ epsp ^ p * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ p) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by positivity
    simp only [lpAvgPow267, add_zero, sub_self, norm_zero,
      Real.zero_rpow hp0.ne', Finset.sum_const_zero, mul_zero]
    exact h0le
  -- Main case.
  set m₀ : ℕ := ⌊p / 2⌋₊ with hm₀def
  have hm₀ : 1 ≤ m₀ := by
    rw [hm₀def]
    exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast (show (1 : ℝ) ≤ p / 2 by linarith))
  have hqle : (2 : ℝ) * (m₀ : ℝ) ≤ p := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ p / 2 by linarith)
    rw [← hm₀def] at h
    linarith [h]
  have hrgt : p < 2 * (m₀ : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (p / 2)
    rw [← hm₀def] at h
    linarith [h]
  set δ : ℝ := epsp / (64 * (kk : ℝ)) with hδdef
  have hkkR : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast hkkpos
  -- Budget transfer to the pair lemma.
  have hDexp_pair : (1000 * (((m₀ + 1 : ℕ)) : ℝ) / δ ^ 2 + 2) * Real.log (2 * K)
      ≤ Dexp := by
    have hδeq : 1000 * (((m₀ + 1 : ℕ)) : ℝ) / δ ^ 2
        = 4096000 * ((m₀ : ℝ) + 1) * (kk : ℝ) ^ 2 / epsp ^ 2 := by
      have hcast : (((m₀ + 1 : ℕ)) : ℝ) = (m₀ : ℝ) + 1 := by push_cast; ring
      rw [hcast, hδdef]
      field_simp [he0.ne', hkkR.ne']
      ring
    have hm1le : (m₀ : ℝ) + 1 ≤ p := by linarith [hqle, hp]
    have hX : (2 : ℝ) ≤ p * (kk : ℝ) ^ 2 / epsp ^ 2 := by
      have h1 : (1 : ℝ) ≤ (kk : ℝ) ^ 2 / epsp ^ 2 := by
        rw [one_le_div (pow_pos he0 2)]
        have he2 : epsp ^ 2 ≤ 1 := by nlinarith [he0, he1]
        have hk2 : (1 : ℝ) ≤ (kk : ℝ) ^ 2 := by
          have hkk1 : (1 : ℝ) ≤ (kk : ℝ) := by exact_mod_cast hkkpos
          nlinarith [hkk1]
        linarith [he2, hk2]
      have h2 : (2 : ℝ) * 1 ≤ p * ((kk : ℝ) ^ 2 / epsp ^ 2) :=
        mul_le_mul hp h1 (by norm_num) (by linarith)
      have heq : p * (kk : ℝ) ^ 2 / epsp ^ 2 = p * ((kk : ℝ) ^ 2 / epsp ^ 2) := by ring
      rw [heq]
      linarith [h2]
    have hinner : 4096000 * ((m₀ : ℝ) + 1) * (kk : ℝ) ^ 2 / epsp ^ 2 + 2
        ≤ (4096000 + 1) * (p * (kk : ℝ) ^ 2 / epsp ^ 2) := by
      have hle1 : 4096000 * ((m₀ : ℝ) + 1) * (kk : ℝ) ^ 2 / epsp ^ 2
          ≤ 4096000 * (p * (kk : ℝ) ^ 2 / epsp ^ 2) := by
        have hmul : 4096000 * ((m₀ : ℝ) + 1) * (kk : ℝ) ^ 2
            ≤ 4096000 * p * (kk : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hm1le (by norm_num)
        have h := (div_le_div_iff_of_pos_right (pow_pos he0 2)).mpr hmul
        refine le_trans h (le_of_eq ?_)
        ring
      have hle2 : (2 : ℝ) ≤ (p * (kk : ℝ) ^ 2 / epsp ^ 2) := hX
      linarith [hle1, hle2]
    rw [hδeq]
    refine le_trans (mul_le_mul_of_nonneg_right hinner hlog2Knn) ?_
    refine le_trans ?_ hbud
    have heq : ((4096000 + 1) * (p * (kk : ℝ) ^ 2 / epsp ^ 2)) * Real.log (2 * K)
        = C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 := by
      unfold C0268
      ring
    rw [heq]
    linarith
  obtain ⟨T, hTsub, hTne, hdens, hpair⟩ :=
    exists_T_pair268 hA hL he0 he1 hK1 hBne hdbl hkkpos hm₀ hDexp_pair
  refine ⟨T, hTsub, hTne, hdens, fun a b ha hb => ?_⟩
  -- Convert both even bounds to `lpAvgPow267` bounds.
  set t : G := ∑ j, (b j - a j) with htdef
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  set l0 : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hl0def
  have ha0nn : 0 ≤ a0 := by rw [ha0def]; positivity
  have ha0pos : (0 : ℝ) < a0 := by
    rw [ha0def]
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hG
  have hl0pos : 0 < l0 := by
    rw [hl0def]
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hG
  obtain ⟨hpairm, hpairm1⟩ := hpair a b ha hb
  have hbound_q : lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) (((2 * m₀ : ℕ)) : ℝ)
      ≤ epsp ^ (((2 * m₀ : ℕ)) : ℝ) * a0 ^ (((2 * m₀ : ℕ)) : ℝ) * l0 := by
    rw [lpAvgPow267_eq_avgPow268 hA L m₀ t]
    have h := mul_le_mul_of_nonneg_left hpairm
      (pow_nonneg ha0nn (2 * m₀))
    rw [Real.rpow_natCast, Real.rpow_natCast]
    refine le_trans h (le_of_eq ?_)
    rw [ha0def, hl0def]
    ring
  have hbound_r : lpAvgPow267 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) (((2 * (m₀ + 1) : ℕ)) : ℝ)
      ≤ epsp ^ (((2 * (m₀ + 1) : ℕ)) : ℝ) * a0 ^ (((2 * (m₀ + 1) : ℕ)) : ℝ) * l0 := by
    rw [lpAvgPow267_eq_avgPow268 hA L (m₀ + 1) t]
    have h := mul_le_mul_of_nonneg_left hpairm1
      (pow_nonneg ha0nn (2 * (m₀ + 1)))
    rw [Real.rpow_natCast, Real.rpow_natCast]
    refine le_trans h (le_of_eq ?_)
    rw [ha0def, hl0def]
    ring
  -- Interpolation between `q = 2m₀` and `r = 2(m₀+1)`.
  set q : ℝ := (((2 * m₀ : ℕ)) : ℝ) with hqdef
  set r : ℝ := (((2 * (m₀ + 1) : ℕ)) : ℝ) with hrdef
  have hqcast : q = 2 * (m₀ : ℝ) := by rw [hqdef]; push_cast; ring
  have hrcast : r = 2 * (m₀ : ℝ) + 2 := by rw [hrdef]; push_cast; ring
  have hqpos : (0 : ℝ) < q := by rw [hqcast]; positivity
  have hqr : q ≤ p := by rw [hqcast]; exact hqle
  have hpr : p ≤ r := by rw [hrcast]; linarith [hrgt]
  have hqr' : q < r := by rw [hqcast, hrcast]; linarith
  by_cases hpqeq : q = p
  · rw [← hpqeq]
    exact hbound_q
  have hpq : q < p := lt_of_le_of_ne hqr hpqeq
  by_cases hpreq : p = r
  · rw [hpreq]
    exact hbound_r
  have hpr'' : p < r := lt_of_le_of_ne hpr hpreq
  -- Main interpolation.
  have hinterp := lpAvgPow267_interp268 (h := fun x =>
      convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x)
    (p := p) (q := q) (r := r)
    (Aq := epsp ^ q * a0 ^ q * l0) (Ar := epsp ^ r * a0 ^ r * l0)
    hqpos hqr hpr hqr' hbound_q hbound_r
  refine le_trans hinterp (le_of_eq ?_)
  set α : ℝ := (r - p) / (r - q) with hαdef
  set β : ℝ := (p - q) / (r - q) with hβdef
  have hrq : (0 : ℝ) < r - q := sub_pos.mpr hqr'
  have hαβ : α + β = 1 := by
    rw [hαdef, hβdef, ← add_div]
    have htmp : r - p + (p - q) = r - q := by ring
    rw [htmp, div_self hrq.ne']
  have hexp_e : q * α + r * β = p := by
    rw [hαdef, hβdef]
    field_simp [hrq.ne']
    ring
  have hfact1 : (epsp ^ q * a0 ^ q * l0) ^ α * (epsp ^ r * a0 ^ r * l0) ^ β
      = (epsp ^ (q * α) * epsp ^ (r * β)) * (a0 ^ (q * α) * a0 ^ (r * β)) *
          (l0 ^ α * l0 ^ β) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg he0.le _) (Real.rpow_nonneg ha0nn _)) hl0pos.le,
      Real.mul_rpow (Real.rpow_nonneg he0.le _) (Real.rpow_nonneg ha0nn _),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg he0.le _) (Real.rpow_nonneg ha0nn _)) hl0pos.le,
      Real.mul_rpow (Real.rpow_nonneg he0.le _) (Real.rpow_nonneg ha0nn _),
      ← Real.rpow_mul he0.le, ← Real.rpow_mul he0.le,
      ← Real.rpow_mul ha0nn, ← Real.rpow_mul ha0nn]
    ring
  rw [hfact1, ← Real.rpow_add he0, ← Real.rpow_add ha0pos, ← Real.rpow_add hl0pos,
    hexp_e, hαβ, Real.rpow_one]

/-- **SS Thm 5.1 output unconditionally** at `C0 = C0268`: `ssSampling267`
(Sub311) fed with the proved `LpSampling267`. -/
theorem ss51_unconditional268 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} (hρ : 0 ≤ ρ)
    {ε K η p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : M.Nonempty) (hL : L.Nonempty)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hpdef : p = 3 * Real.log (2 / η))
    (hηle : (M.card : ℝ) ≤ (L.card : ℝ)) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {kk : ℕ} :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) kk ε
      (C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) :=
  ssSampling267 hρ hε hε1 C0268_pos268 hM hL hηdef hpdef hηle hK1 hdbl
    (lpSampling267_proved268 p (ε / 2) K
      (C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) kk)

end Erdos787Analytic.Sub317Sampling

#print axioms Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#print axioms Erdos787Analytic.Sub317Sampling.ss51_unconditional268
#print axioms Erdos787Analytic.Sub317Sampling.exists_T_pair268
#print axioms Erdos787Analytic.Sub317Sampling.sampling_avg268
