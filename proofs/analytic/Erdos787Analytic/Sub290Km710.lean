import Erdos787Analytic.Sub285Km7
import Erdos787Analytic.BohrCovering
import Erdos787Analytic.BohrRegular

/-!
# Sub263 (KM §7): the `12r` size bound needed by Cor 7.10 (scratch)

Scratch only: `C:\Temp\opencode\sub263_km710.lean` (+ report
`C:\Temp\opencode\sub263_km710.md`). No edits to `proofs/`.

Paper: Kelley--Meka, arXiv:2302.05537v6, §7.
* Def 7.5 (`regular-bohr-set`, main.tex:2023): `B` of rank `r` is regular if
  for all `δ ∈ [0, 1/(12r)]`, `|B_{1+δ}|/|B| ≤ 1+12rδ` and
  `|B_{1-δ}|/|B| ≥ 1-12rδ`.
* Prop 7.6 (`regularize`, main.tex:2036): given a Bohr set `B`, some
  `δ ∈ [1/2,1]` has `B_δ` regular.
* Cor 7.10 (`smoothing-bohr`, main.tex:2101): for regular `B`,
  `⟨B_{1+δ} * B_δ, f⟩ ≥ (1-12δr)⟨B,f⟩`; proof splits at `δ ≥ 1/(12r)`
  (trivial) and otherwise uses only the *upper* bound
  `|B_{1+δ}| ≤ (1+12δr)|B|`.

In-tree (`BohrSets.lean:98`) `IsRegularBohr` has constant `100·#Γ` and
range `δ ≤ 1/(100#Γ)`; `exists_isRegularBohr_dilate` (`BohrRegular.lean:807`)
gives dilates in `[ρ/2,ρ]` for that weaker notion.  That does *not* give
the `12r` bound: for `δ ≤ 1/(100d)` it allows growth `1+100δd`, and for
`1/(100d) < δ ≤ 1/(12d)` it says nothing.

What is proved here is exactly the `hsize` hypothesis of
`Sub285Km7.cor710_counting262` at KM constants, in the form Cor 7.10's
proof consumes it: for a *given* `η ∈ (0, 1/(12#Γ)]` there is a dilate
`ρ' ∈ [ρ/2,ρ]` (depending on `η`) with
`|Bohr(Γ,(1+η)ρ')| ≤ (1+12η#Γ)·|Bohr(Γ,ρ')|`
(`exists_km_hsize_dilate263`).  Hence Cor 7.10 in KM constants at that
dilate (`cor710_kmForm263`, with the paper's trivial case `η > 1/(12#Γ)`).

Proof (multi-geometric-scale pigeonhole, not dyadic doubling): scales
`s_k = ρ/(1+η)^k`, `k = 0,…,K`, `K = ⌊1/(2η)⌋₊`.  Then `s_K ≥ ρ/2`
(`(1+η)^K ≤ exp(ηK) ≤ exp(1/2) ≤ 2`), total growth
`|Bohr(Γ,ρ)| ≤ 10^d·|Bohr(Γ,s_K)|` by the in-tree covering bound
`card_bohrSet_two_mul_le`, while `ηK > 5/12` gives
`(1+12ηd)^K ≥ 10^d` (via `log(1+x) ≥ x/2` for `x ≤ 1`, in-tree
`exp_le_one_add_two_mul`, and in-tree `log_ten_lt : log 10 < 5/2`:
`K·log(1+12ηd) ≥ 6d·ηK > (5/2)d > d·log 10`).  So some step does not grow
by more than `1+12ηd`.

Not proved here: the uniform two-sided KM Prop 7.6 statement
(`∃δ∈[1/2,1], ∀η∈[0,1/(12r)],` upper *and* lower bounds at the same
dilate).  Cor 7.10 needs only the upper bound at the single smoothing
parameter in use; see the report for the honest comparison.
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub290Km710

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `exp (1/2) ≤ 2`, from `exp 1 < 4` (`Real.exp_one_lt_d9`). -/
theorem exp_half_le_two263 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  by_contra h
  push Not at h
  have hprod : (0 : ℝ) < (Real.exp (1 / 2 : ℝ) - 2) * (Real.exp (1 / 2 : ℝ) + 2) :=
    mul_pos (by linarith) (by linarith [Real.exp_pos (1 / 2 : ℝ)])
  nlinarith [hsq, hexp1, hprod]

/-- **The KM-form size bound for Cor 7.10, at a dilate depending on `η`.**
For `0 < ρ ≤ 2`, `0 < η ≤ 1/(12#Γ)`, there is `ρ' ∈ [ρ/2, ρ]` with
`|Bohr(Γ,(1+η)ρ')| ≤ (1 + 12η#Γ)·|Bohr(Γ,ρ')|`.  This is exactly the
hypothesis `hsize` of `Sub285Km7.cor710_counting262` with
`ε = 12η#Γ`, at the dilate `ρ'`. -/
theorem exists_km_hsize_dilate263 {Γ : Finset (AddChar G ℂ)} {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hη0 : 0 < η)
    (hηle : η ≤ 1 / (12 * (Γ.card : ℝ))) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      ((bohrSet Γ ((1 + η) * ρ')).card : ℝ) ≤
        (1 + 12 * η * (Γ.card : ℝ)) * ((bohrSet Γ ρ').card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos Γ.card with hd | hd
  · -- `#Γ = 0`: `Γ = ∅`, every Bohr set is `univ`, take `ρ' = ρ`.
    have hΓ : Γ = ∅ := Finset.card_eq_zero.mp hd
    subst hΓ
    refine ⟨ρ, by linarith [hρ0], le_refl ρ, ?_⟩
    simp [bohrSet, hd]
  · -- The pigeonhole argument, `#Γ ≥ 1`.
    have hdRpos : (0 : ℝ) < (Γ.card : ℝ) := by exact_mod_cast hd
    have hdR1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hd
    -- `η·(12d) ≤ 1`, hence `η ≤ 1/12` and `ε := 12ηd ≤ 1`.
    have hη12d : η * (12 * (Γ.card : ℝ)) ≤ 1 := by
      have h := (le_div_iff₀ (show (0 : ℝ) < 12 * (Γ.card : ℝ) by positivity)).mp hηle
      simpa using h
    have hη12 : η ≤ 1 / 12 := by
      have h1 : η * 12 ≤ η * (12 * (Γ.card : ℝ)) := by
        have h2 : (0 : ℝ) ≤ 12 * η := by linarith [hη0]
        nlinarith [hdR1, h2, hη12d, mul_le_mul_of_nonneg_left hdR1 h2]
      linarith [h1, hη12d]
    set dR : ℝ := (Γ.card : ℝ) with hdRdef
    set ε : ℝ := 12 * η * dR with hεdef
    have hε0 : (0 : ℝ) ≤ ε := by rw [hεdef]; positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef]
      have heq : 12 * η * dR = η * (12 * dR) := by ring
      rw [heq]
      exact hη12d
    have h1η : (0 : ℝ) < 1 + η := by linarith [hη0]
    have h1η1 : (1 : ℝ) ≤ 1 + η := by linarith [hη0.le]
    -- Number of steps and scales.
    set K : ℕ := ⌊1 / (2 * η)⌋₊ with hKdef
    set s : ℕ → ℝ := fun k => ρ / (1 + η) ^ k with hsdef
    set C : ℕ → ℝ := fun k => ((bohrSet Γ (s k)).card : ℝ) with hCdef
    have hs_pos : ∀ k : ℕ, 0 < s k := fun k => div_pos hρ0 (pow_pos h1η k)
    have hs0 : s 0 = ρ := by simp [hsdef]
    have hCpos : ∀ k : ℕ, 0 < C k := by
      intro k
      have hne : (bohrSet Γ (s k)).Nonempty :=
        ⟨0, zero_mem_bohrSet (hs_pos k).le⟩
      have hpos : (0 : ℝ) < ((bohrSet Γ (s k)).card : ℝ) := by
        exact_mod_cast hne.card_pos
      simpa [hCdef] using hpos
    have hηK_le : η * (K : ℝ) ≤ 1 / 2 := by
      have hfloor : (K : ℝ) ≤ 1 / (2 * η) :=
        Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hfloor hη0.le
      have heq : η * (1 / (2 * η)) = 1 / 2 := by field_simp
      linarith [hmul, heq]
    have hηK_gt : (5 : ℝ) / 12 < η * (K : ℝ) := by
      have hlt : 1 / (2 * η) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_left hlt hη0
      have heq : η * (1 / (2 * η)) = 1 / 2 := by field_simp
      have heq2 : η * ((K : ℝ) + 1) = η * (K : ℝ) + η := by ring
      linarith [hmul, heq, heq2, hη12]
    -- `(1+η)^K ≤ 2`, so `s K ≥ ρ/2`.
    have hpowK_le : (1 + η) ^ K ≤ 2 := by
      calc (1 + η) ^ K ≤ (Real.exp η) ^ K :=
            pow_le_pow_left₀ h1η.le (by simpa [add_comm] using Real.add_one_le_exp η) K
        _ = Real.exp ((K : ℝ) * η) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 2 : ℝ) := by
            apply Real.exp_le_exp.mpr
            linarith [hηK_le]
        _ ≤ 2 := exp_half_le_two263
    have hsK_ge : ρ / 2 ≤ s K := by
      rw [hsdef]
      simp only
      rw [le_div_iff₀ (pow_pos h1η K)]
      have h1 : (ρ / 2) * (1 + η) ^ K ≤ (ρ / 2) * 2 :=
        mul_le_mul_of_nonneg_left hpowK_le (by linarith [hρ0.le])
      linarith [h1]
    -- Scales decrease.
    have hs_anti : ∀ {j k : ℕ}, j ≤ k → s k ≤ s j := by
      intro j k hjk
      rw [hsdef]
      simp only
      rw [div_le_div_iff₀ (pow_pos h1η k) (pow_pos h1η j)]
      have hpow : (1 + η) ^ j ≤ (1 + η) ^ k :=
        pow_le_pow_right₀ h1η1 hjk
      exact mul_le_mul_of_nonneg_left hpow hρ0.le
    -- Total growth across all steps, from the covering bound.
    have htotal : C 0 ≤ (10 : ℝ) ^ Γ.card * C K := by
      have hC0 : C 0 = ((bohrSet Γ ρ).card : ℝ) := by simp [hCdef, hs0]
      have hCK : C K = ((bohrSet Γ (s K)).card : ℝ) := by simp [hCdef]
      rw [hC0, hCK]
      by_cases hsK1 : s K ≤ 1
      · have hcover := card_bohrSet_two_mul_le (Γ := Γ) (ρ := s K) (hs_pos K) hsK1
        have hmono : ((bohrSet Γ ρ).card : ℝ) ≤ ((bohrSet Γ (2 * s K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (bohrSet_mono (show ρ ≤ 2 * s K by linarith [hsK_ge]))
        exact le_trans hmono hcover
      · have hsKgt : (1 : ℝ) < s K := lt_of_not_ge hsK1
        have hcover1 := card_bohrSet_two_mul_le (Γ := Γ) (ρ := (1 : ℝ))
          (by norm_num) le_rfl
        have hmono1 : ((bohrSet Γ ρ).card : ℝ) ≤ ((bohrSet Γ (2 * (1 : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (bohrSet_mono hρ2)
        have hmono2 : ((bohrSet Γ (1 : ℝ)).card : ℝ) ≤ ((bohrSet Γ (s K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (bohrSet_mono hsKgt.le)
        refine le_trans hmono1 (le_trans hcover1 ?_)
        exact mul_le_mul_of_nonneg_left hmono2 (by positivity)
    -- Numerical exponent comparison: `(1+ε)^K > 10^d`.
    have hlog_half : ε / 2 ≤ Real.log (1 + ε) := by
      have hexpbound := exp_le_one_add_two_mul (x := ε / 2)
        (by linarith [hε0]) (by linarith [hε1])
      have hlog := Real.log_le_log (Real.exp_pos (ε / 2)) hexpbound
      rw [Real.log_exp] at hlog
      have heq : (1 : ℝ) + 2 * (ε / 2) = 1 + ε := by ring
      rw [heq] at hlog
      exact hlog
    have hKlog : dR * Real.log 10 < (K : ℝ) * Real.log (1 + ε) := by
      have h1 : dR * Real.log 10 < dR * (5 / 2) :=
        mul_lt_mul_of_pos_left log_ten_lt hdRpos
      have h2 : (K : ℝ) * (ε / 2) ≤ (K : ℝ) * Real.log (1 + ε) :=
        mul_le_mul_of_nonneg_left hlog_half (Nat.cast_nonneg K)
      have h3 : (5 : ℝ) / 2 * dR < (K : ℝ) * (ε / 2) := by
        have heq : (K : ℝ) * (ε / 2) = 6 * dR * (η * (K : ℝ)) := by
          rw [hεdef, hdRdef]; ring
        have hmul : 6 * dR * (5 / 12 : ℝ) < 6 * dR * (η * (K : ℝ)) :=
          mul_lt_mul_of_pos_left hηK_gt (by positivity)
        linarith [heq, hmul]
      linarith [h1, h2, h3]
    have hpow_gt : (10 : ℝ) ^ Γ.card < (1 + ε) ^ K := by
      have hloglt : Real.log ((10 : ℝ) ^ Γ.card) < Real.log ((1 + ε) ^ K) := by
        rw [Real.log_pow, Real.log_pow]
        rw [hdRdef] at hKlog
        exact hKlog
      exact (Real.log_lt_log_iff (pow_pos (by norm_num : (0 : ℝ) < 10) _)
        (pow_pos (by linarith [hε0, h1η]) K)).mp hloglt
    -- Pigeonhole: some step does not grow by `1+ε`.
    by_contra hcon
    push Not at hcon
    have hstep_s : ∀ k : ℕ, (1 + η) * s (k + 1) = s k := by
      intro k
      rw [hsdef]
      simp only
      rw [pow_succ]
      field_simp
    have hbad : ∀ k : ℕ, k < K → (1 + ε) * C (k + 1) < C k := by
      intro k hk
      have hge : ρ / 2 ≤ s (k + 1) :=
        le_trans hsK_ge (hs_anti (Nat.succ_le_of_lt hk))
      have hle : s (k + 1) ≤ ρ := by
        have h := hs_anti (Nat.zero_le (k + 1))
        rwa [hs0] at h
      have h := hcon (s (k + 1)) hge hle
      -- `h : (1 + 12ηd) * card(s(k+1)) < card((1+η)·s(k+1))`; rewrite both sides.
      rw [hstep_s k] at h
      have hεeq : (1 : ℝ) + ε = 1 + 12 * η * (Γ.card : ℝ) := by
        rw [hεdef, hdRdef]
      rw [hεeq]
      exact h
    have hiter : ∀ j : ℕ, j ≤ K → (1 + ε) ^ j * C j ≤ C 0 := by
      intro j
      induction j with
      | zero =>
          intro _
          simp
      | succ j ih =>
          intro hj
          have hjK : j < K := Nat.lt_of_succ_le hj
          have ih' := ih (Nat.le_of_succ_le hj)
          have hbadj := hbad j hjK
          have hpospow : (0 : ℝ) < (1 + ε) ^ j := pow_pos (by linarith [hε0]) j
          have hstep : (1 + ε) ^ (j + 1) * C (j + 1) ≤ (1 + ε) ^ j * C j := by
            have hmul := mul_lt_mul_of_pos_left hbadj hpospow
            rw [pow_succ]
            have heq1 : (1 + ε) ^ j * (1 + ε) * C (j + 1)
                = (1 + ε) ^ j * ((1 + ε) * C (j + 1)) := by ring
            rw [heq1]
            exact hmul.le
          linarith [hstep, ih']
    have hle_final : (1 + ε) ^ K ≤ (10 : ℝ) ^ Γ.card := by
      have h1 := hiter K le_rfl
      have h2 : (1 + ε) ^ K * C K ≤ (10 : ℝ) ^ Γ.card * C K :=
        le_trans h1 htotal
      exact le_of_mul_le_mul_right h2 (hCpos K)
    linarith [hle_final, hpow_gt]

/-- **Cor 7.10 at KM constants, at the `η`-dependent dilate.**  For
`0 < ρ ≤ 2` and `0 ≤ η ≤ 1/(12#Γ)`, some `ρ' ∈ [ρ/2,ρ]` satisfies
`(1 - 12η#Γ)·⟨B_{ρ'}, f⟩ ≤ ⟨B_{(1+η)ρ'} * B_{ηρ'}, f⟩` (counting form),
`f ≥ 0`.  This is `Sub285Km7.cor710_counting262` fed with
`exists_km_hsize_dilate263` (and `ρ' = ρ` if `η = 0`). -/
theorem cor710_of_kmDilate263 {Γ : Finset (AddChar G ℂ)} {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / (12 * (Γ.card : ℝ)))
    {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      (1 - 12 * η * (Γ.card : ℝ)) *
          Sub285Km7.avgOn262 (bohrSet Γ ρ') f ≤
        Sub285Km7.convAvg262 (bohrSet Γ ((1 + η) * ρ'))
          (bohrSet Γ (η * ρ')) f := by
  rcases hη0.eq_or_lt with hηz | hηpos
  · -- `η = 0`: take `ρ' = ρ`; both widths are `ρ` and `ε = 0`.
    refine ⟨ρ, by linarith [hρ0], le_refl ρ, ?_⟩
    have hsize : ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) ≤
        (1 + 12 * η * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ) := by
      have hη0' : η = 0 := hηz.symm
      rw [hη0']
      simp
    exact Sub285Km7.cor710_counting262 hρ0.le hη0 (by positivity) hsize hf
  · obtain ⟨ρ', hρ'ge, hρ'le, hsize⟩ :=
      exists_km_hsize_dilate263 hρ0 hρ2 hηpos hηle
    have hρ'0 : (0 : ℝ) ≤ ρ' := le_trans (by linarith [hρ0.le]) hρ'ge
    refine ⟨ρ', hρ'ge, hρ'le, ?_⟩
    exact Sub285Km7.cor710_counting262 hρ'0 hη0 (by positivity) hsize hf

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Averaging a nonnegative function is nonnegative (counting form). -/
theorem avgOn262_nonneg263 {A : Finset G} {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Sub285Km7.avgOn262 A f := by
  unfold Sub285Km7.avgOn262
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

omit [Fintype G] [DecidableEq G] in
/-- The counting convolution average of a nonnegative function is
nonnegative. -/
theorem convAvg262_nonneg263 {S B : Finset G} {f : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Sub285Km7.convAvg262 S B f := by
  unfold Sub285Km7.convAvg262
  exact div_nonneg (Finset.sum_nonneg fun p _ => hf _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **KM Cor 7.10 form, all `η ≥ 0`, dilate depending on `η`** (rank `≥ 1`):
some `ρ' ∈ [ρ/2,ρ]` has
`(1 - 12η#Γ)·⟨B_{ρ'},f⟩ ≤ ⟨B_{(1+η)ρ'} * B_{ηρ'},f⟩`.
For `η > 1/(12#Γ)` the factor `1 - 12η#Γ ≤ 0` and the inequality is
trivial (the paper's proof of Cor 7.10), with `ρ' = ρ`. -/
theorem cor710_kmForm263 {Γ : Finset (AddChar G ℂ)} {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hd : 0 < Γ.card) (hη0 : 0 ≤ η)
    {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧
      (1 - 12 * η * (Γ.card : ℝ)) *
          Sub285Km7.avgOn262 (bohrSet Γ ρ') f ≤
        Sub285Km7.convAvg262 (bohrSet Γ ((1 + η) * ρ'))
          (bohrSet Γ (η * ρ')) f := by
  by_cases hηle : η ≤ 1 / (12 * (Γ.card : ℝ))
  · exact cor710_of_kmDilate263 hρ0 hρ2 hη0 hηle hf
  · refine ⟨ρ, by linarith [hρ0], le_refl ρ, ?_⟩
    have hdRpos : (0 : ℝ) < (Γ.card : ℝ) := by exact_mod_cast hd
    have hgt : (1 : ℝ) < 12 * η * (Γ.card : ℝ) := by
      have h := (not_le.mp hηle)
      have hmul := mul_lt_mul_of_pos_right h
        (show (0 : ℝ) < 12 * (Γ.card : ℝ) by positivity)
      have heq1 : (1 / (12 * (Γ.card : ℝ))) * (12 * (Γ.card : ℝ)) = 1 := by
        field_simp
      have heq2 : η * (12 * (Γ.card : ℝ)) = 12 * η * (Γ.card : ℝ) := by ring
      linarith [hmul, heq1, heq2]
    have havg := avgOn262_nonneg263 (A := bohrSet Γ ρ) hf
    have hconv := convAvg262_nonneg263 (S := bohrSet Γ ((1 + η) * ρ))
      (B := bohrSet Γ (η * ρ)) hf
    have hle0 : (1 - 12 * η * (Γ.card : ℝ)) *
        Sub285Km7.avgOn262 (bohrSet Γ ρ) f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hgt]) havg
    linarith [hle0, hconv]

end Erdos787Analytic.Sub290Km710

#print axioms Erdos787Analytic.Sub290Km710.exp_half_le_two263
#print axioms Erdos787Analytic.Sub290Km710.exists_km_hsize_dilate263
#print axioms Erdos787Analytic.Sub290Km710.cor710_of_kmDilate263
#print axioms Erdos787Analytic.Sub290Km710.cor710_kmForm263
