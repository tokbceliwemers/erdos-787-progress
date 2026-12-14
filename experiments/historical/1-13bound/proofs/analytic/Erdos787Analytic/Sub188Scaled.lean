import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub181HtHrep
import Erdos787Analytic.Sub166AssemblyScale

/-!
# Sub188: end assembly — scaled transfer with minimal restricted hypotheses

Scratch only: `C:\Temp\opencode\sub188_scaled.lean`. Built against in-tree
oleans (`lake env lean` from `proofs\analytic`); no in-tree file edited.
No `sorry`/`native_decide`.

## What is proved

ONE conditional end-assembly theorem (`scaled_transfer_and_lower_bound188`,
end of file): under the six hypotheses below, it proves

* `HasOneThirteenthTransferScaled (1/51200) (1/1024) x Mr`
  (`OneThirteenthScale.lean:311-313`, the scaled — not coefficient-1 — form), and
* `((1/51200)/4) * x^(14/13) * (log x)^(-(22/13)) ≤ Mr`, derived from the
  first by the in-tree consumer `sub3_one_thirteenth_lower_bound_of_scaled`
  (`OneThirteenthScale.lean:429-445`).

## Constant computation (verbatim chain readings)

* `final_conditional166` (`Sub166AssemblyScale.lean:974-1013`) and
  `final_conditional169` (`Sub169Hp1Midpoint.lean:553-603`) both require
  `0 < c ∧ c ≤ 1/800` and conclude `(c/4)·x^(14/13)·(log x)^(-(22/13)) ≤ Mr`.
  Taking the maximal allowed `c = 1/800` gives the intermediate bound
  `(1/3200)·X ≤ Mr` for `X = x^(14/13)·(log x)^(-(22/13))`
  (`final_interval_bound188` below, the `final_interval_bound166` proof with
  `hP1exp166`/`hRep166` replaced at the single produced tuple).
* The scaled transfer is a `∀ k` statement.  From the threshold antecedent
  one proves (lemma `k_le_32_scale188`, scale arithmetic via
  `sub3_threshold_le_sqrt_exp_iff`, `oneThirteenthScale` bounds and `hx61`,
  in the spirit of `Sub63QDChoice.qd63_all`'s scale inputs) that every
  admissible `k` satisfies `k ≤ 32 · oneThirteenthScale x`.  Since
  `X = 2·oneThirteenthScale x·(x/log x)`, `(1/3200)·X` dominates
  `c·(k·x/log x)` as soon as `c ≤ (2/3200)/32 = 1/51200`.  Hence the explicit
  absolute constant `c = 1/51200 = (1/800)/64`, and the consumer yields the
  final explicit constant `(1/51200)/4 = 1/204800`.

## Hypothesis list (minimal; each verbatim-named) and FALSE-form flags

1. `hx : 640000 ≤ x` and `hx61` — verbatim scale hyps of
   `final_conditional166/169` (`Sub166:975-979`, `Sub169:554-558`), including
   `115200·C1² ≤ ⌊oneThirteenthScale x⌋₊`, `2 ≤ oneThirteenthScale x`.
   From these, `hk88_169` (`2^88 ≤ kf`, `Sub169:566-567`) and `hk2_169`
   (`Sub169:568`) are *derived* inside `final_interval_bound188`, not assumed.
2. `hMboundReal` — verbatim `Mr`-bound hyp of `final_conditional166/169`.
3. `hMidInit188 : InitMid188` — the β-midpoint bound **restricted to actual
   `init160` pairs**: `Γ₀` dissociated, in `Spec_{1/2}(T₀)` with the span
   property, `|Γ₀| ≤ 8ℓ₁₆₀T₀`, phase alignment `AlignInv159 (1/8)` on the
   translated Bohr set `B_init`, `β_init ≥ α₀`, init floor, `T_init = T₀ ∩ B_init`
   (all components verbatim from `init160`, `Sub160AlignedIteration.lean:1481-1503`),
   conclusion `(|T_init|²·β_init)/(8·10^(2|Γ₀|)) ≤ P40 T_init`.  This is exactly
   the single instance consumed at `Sub169Hp1Midpoint.lean:261`
   (`hp1_prime169`'s second-disjunct step, reproduced as `hp1_prime188`).
   **FLAG: `Mid167Hyp` in its ∀-form (`Sub169:95-101`, arbitrary `Γ B T` with
   only alignment/subset/nonempty) is FALSE** — refuted in-tree by
   `Sub179Mid167.not_mid167Hyp179` (Γ=∅, powers-of-two family).  It is NOT
   assumed here.  `InitMid188` remains a genuine unproved input (audit
   §2.2/§6.1); Sub186 shows Alt1-at-init gives only the weaker denominator
   `(256/43)(210(d+1))^d`, so the exact `8·10^(2d)` form is the gap.
4. `hBnd188` — `∀ z ∈ X'', |z| ≤ N` **only for `Produced188` tuples**
   (definition below).  **FLAG: the ∀-tuple form `hBnd169`
   (`Sub169:569-578`) is false for arbitrary tuples** (audit §2.5); it is not
   assumed.  `Produced188` packages exactly the retained witnesses of the
   tuple constructed inside `final_interval_bound166`'s proof: the verbatim
   Sub87 tuple hyps at `Dr = Dd kf`, the difference-set bounds
   `4|2•Xp−2•Xp| < N ≤ 8|2•Xp−2•Xp|+1` (from `exists_odd_N_and_embedding`),
   the `ssv87_of_thresholdData` threshold bound
   `oneThirteenthThreshold (1/1024) kf ≤ 691200·C1²·kf^29·|Xp|`, and
   `(0:ℤ) ∉ Xp` (from `ThresholdData`; excludes the Sub184 evens obstruction).
5. `hExt188` — `ExtStageOrSmall181` (`Sub181HtHrep.lean:567-573`, verbatim)
   **only for `Produced188` tuples**, at `K = 8·exp(363·kf)`.
   **FLAG: `hRep166` in ∀-tuple form (`Sub166:999-1011`) is not assumed**
   (false as a ∀-tuple statement, audit §2.3).  The conclusion
   `MidAvgExtRep44 … (8·exp(363·kf)) 1 0` at the produced tuple is instead
   obtained from the *proved* Sub181 lemma `hRep166_stage181`
   (`Sub181HtHrep.lean:601-614`).  `ExtStageOrSmall181` ∀-tuple is likewise
   false (Sub184 scratch, interval-evens); for `Produced188` tuples it is a
   genuine remaining input.  `StageProdExp181` (`Sub181:643-657`) is NOT
   assumed (false ∀-tuple, Sub184; and not needed: `hP1` goes via Sub169 +
   `InitMid188`, not via stage unions).
6. `hdensity169` (∀-tuple, `Sub169:579-589`) is **not assumed**: the
   `Dd`-density at the produced tuple,
   `(1/(17·(Dd kf)^4))·N ≤ |X''.image f|`, is *proved* inside
   `final_interval_bound188` by `embedding_package_of_Nle_real`, exactly as
   in `final_interval_bound166` (`Sub166:886-891`).

## Proof provenance (verbatim blocks, targeted replacements only)

* `hp1_prime188` = `hp1_prime169` (`Sub169:206-430`) verbatim, with
  `(hMid167 : Mid167Hyp)` replaced by `(hMidInit188 : InitMid188)` and the
  single application at `Sub169:261` replaced by the full `init160` package.
* `hp1_188` = `hp1_169` (`Sub169:447-540`) verbatim, same replacement.
* `final_interval_bound188` = `final_interval_bound166` (`Sub166:795-961`)
  verbatim, with `hP1exp166`/`hRep166` (∀-tuple) replaced by
  `hMidInit188`/`hBnd188`/`hExt188` applied at the one produced tuple
  (the `embedding_package` obtain moved before them so the produced
  `hdensityDd` is available; `hk88_169` derived from `hx61`).
-/

namespace Erdos787Analytic.Sub188Scaled

open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise

/-- **Restricted init-pair midpoint hypothesis (`InitMid188`).**  The exact
`init160` package (`Sub160AlignedIteration.lean:1481-1503`: dissociated
`Γ₀ ⊆ Spec_{1/2}(T₀)`, span property, `|Γ₀| ≤ 8ℓ₁₆₀T₀`, `β_init ≥ α₀`,
`α_init ≤ α₀`, init floor, `T_init ⊆ B_init`, `T_init ⊆ T₀`, nonempty),
with phase-form alignment `AlignInv159 (1/8)` on
`B_init = (fun b => z₀+b) '' bohrSet Γ₀ (rho0160 Γ₀)` (the form `Mid167Hyp`
uses; proved for init translates by `Sub169Hp1Midpoint.align159_init169`),
concluding the `Mid167Hyp` bound at `(Γ₀, B_init, T_init)`:
`(|T_init|²·(|T_init|/|B_init|))/(8·10^(2|Γ₀|)) ≤ P40 T_init`.
This is the single instance consumed at `Sub169Hp1Midpoint.lean:261`. -/
abbrev InitMid188 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {T0 : Finset (ZMod p)}
      {Γ0 : Finset (AddChar (ZMod p) ℂ)} {z0 : ZMod p},
    Odd p → T0.Nonempty → ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ →
      χ ∈ Sub108LocalizedGamma.signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ)
        / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
        * Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b))
      ⊆ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b) →
    (T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).Nonempty →
    (((T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ) ^ 2
        * (((T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ0.card))
    ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) : ℕ) : ℝ)

/-- **Produced tuple (`Produced188`).**  The verbatim Sub87 tuple hyps at
`kf = ⌊oneThirteenthScale x⌋₊` (as in `hP1exp166`/`hRep166`,
`Sub166AssemblyScale.lean:807-832`), the difference-set bounds from
`exists_odd_N_and_embedding` (`TuranConflict.lean:9802-9807`), the
`ssv87_of_thresholdData` threshold bound (`TuranConflict.lean:26984-26985`),
and `(0 : ℤ) ∉ Xp` (from `ThresholdData`'s `(0:ℤ) ∉ Y` with `Xp ⊆ X ⊆ Y`):
exactly the retained witnesses of the tuple constructed inside
`final_interval_bound166`'s proof.  This excludes the Sub184
interval-evens obstruction to `ExtStageOrSmall181` (preimage containing `0`). -/
def Produced188 {x : ℝ} (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N]
    (X'' : Finset ℤ) (f : ℤ → ZMod N) : Prop :=
  Xp.Nonempty ∧
    ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) * (Xp.card : ℝ) ∧
    X'' ⊆ Xp ∧ ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) ∧ Odd N ∧ (0 : ℤ) ∉ Xp ∧
    4 * (2 • Xp - 2 • Xp).card < N ∧
    N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
    oneThirteenthThreshold (1 / 1024) (Nat.floor (oneThirteenthScale x))
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 29 * (Xp.card : ℝ)

/-- **Prime bound (`hp1_prime188`).**  Verbatim `hp1_prime169`
(`Sub169Hp1Midpoint.lean:206-430`) with `Mid167Hyp` (∀) replaced by the
restricted `InitMid188` at the single init-pair application (`Sub169:261`). -/
theorem hp1_prime188 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hMidInit188 : InitMid188) {T : Finset (ZMod p)} (hTne : T.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (p : ℝ)) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos hTposR hpposR
  by_cases hdiag : (T.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ))
  · -- Diagonal: `|T|²/(8exp) ≤ |T| ≤ P40 T`.
    have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
    have hd := Sub166AssemblyScale.hp1_diag_166
      (K := 8 * Real.exp (363 * (kf : ℝ))) (by positivity) hdiag
    rwa [hcast]
  · push_neg at hdiag
    have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
      Sub69MdblBound.one_le_Mdbl (by omega)
    have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
        ≤ 250 * Real.log (kf : ℝ) + 700 :=
      Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
    -- `p` is odd: `|T| ≤ p` and `|T| > 8·exp(363kf) ≥ 8`.
    have hcardle : (T.card : ℝ) ≤ (p : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card p] at h
      exact_mod_cast h
    have hexpge1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hTgt8 : (8 : ℝ) < (T.card : ℝ) :=
      lt_of_le_of_lt (by linarith [hexpge1]) hdiag
    have hpgt2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by linarith) hcardle
    have hpne2 : p ≠ 2 := by
      have h2p : (2 : ℕ) < p := by exact_mod_cast hpgt2
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
    -- Init package at `T₀ := T`.
    obtain ⟨Γ0, z0, hΓdis, hspec188, hmax188, hΓ0le, hAlign160c188, hβinit,
      hαinit188, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Sub169Hp1Midpoint.align159_init169 (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hiter := Sub168Iteration162.iteration162 hpodd hΓdis hTne hα0le
      hΓ0le (by norm_num : (0 : ℝ) ≤ 1 / 42) (le_refl _)
      hAlign42 hTinitB hTinitT0 hTinitne hβinit hInitFloor
    have hEbudget := Sub168Iteration162.budget162 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le
    rcases hiter with hfirst | _hsecond
    · exact Sub166AssemblyScale.hp1_first_363k_166 hfirst hEbudget
    · -- Second disjunct: β-midpoint bound at the init pair.
      have hMid := hMidInit188 hpodd hTne hα0le hΓdis hspec188 hmax188 hΓ0le
        hAlign8 hβinit hαinit188 hInitFloor hTinitB hTinitT0 hTinitne
      have hPmono : ((P40 (T ∩ (bohrSet Γ0
            (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)
          ≤ ((P40 T : ℕ) : ℝ) := by
        exact_mod_cast P40_mono hTinitT0
      have hℓ1 : (1 : ℝ) ≤ Sub160AlignedIteration.ℓ160 T :=
        Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
          hαpos hα0le
      have hlog10le : Real.log 10 ≤ 3 := by
        calc Real.log 10 ≤ Real.log 16 :=
              Real.log_le_log (by norm_num) (by norm_num)
          _ = 4 * Real.log 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
              norm_num
          _ ≤ 3 := by linarith [Real.log_two_lt_d9]
      have hXle : 2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
            + Sub160AlignedIteration.ℓ160 T
            + 2 * (Γ0.card : ℝ) * Real.log 10 ≤ 363 * (kf : ℝ) := by
        have hstrong := Sub169Hp1Midpoint.budget161_strong169 hk88 hk2R hMdbl1 hlogMdbl
          hαpos hαfloor hα0le
        have hEnn : (0 : ℝ) ≤ Erdos787Analytic.Sub168Iteration162.E162
            (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) := by
          rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
          unfold Erdos787Analytic.Sub161HstepDischarge.E161
            Erdos787Analytic.Sub161HstepDischarge.Loss161
          have hlog1 : (1 : ℝ)
              ≤ Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := hℓ1
          have hnn : (0 : ℝ)
              ≤ (Real.log (2 / ((T.card : ℝ) / (p : ℝ))) + 1) ^ 4 := by
            positivity
          linarith [hnn, hlog1]
        have hterm : 2 * (Γ0.card : ℝ) * Real.log 10
            ≤ 48 * Sub160AlignedIteration.ℓ160 T := by
          have hmul := mul_le_mul hΓ0le hlog10le
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10))
            (by linarith [hℓ1] : (0 : ℝ) ≤ 8 * Sub160AlignedIteration.ℓ160 T)
          linarith [hmul]
        have hℓeq : Sub160AlignedIteration.ℓ160 T
            = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
        rw [hℓeq]
        linarith [hstrong, hEnn, hterm]
      have hαexp : Real.exp (-(Sub160AlignedIteration.ℓ160 T))
          ≤ (T.card : ℝ) / (p : ℝ) := by
        have hℓdef : Sub160AlignedIteration.ℓ160 T
            = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
        have hexpℓ : Real.exp (Sub160AlignedIteration.ℓ160 T)
            = 2 / ((T.card : ℝ) / (p : ℝ)) := by
          rw [hℓdef]
          exact Real.exp_log (div_pos (by norm_num) hαpos)
        have hhalf : ((T.card : ℝ) / (p : ℝ)) / 2
            = Real.exp (-(Sub160AlignedIteration.ℓ160 T)) := by
          rw [Real.exp_neg, hexpℓ, inv_div]
        linarith [(Real.exp_pos (-(Sub160AlignedIteration.ℓ160 T))).le]
      have hA2 : (T.card : ℝ) ^ 2
            * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
          ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hInitFloor 2
        have e : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            = (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))) ^ 2 := by
          rw [pow_two (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))),
            ← Real.exp_add]
          congr 1
          ring
        rw [e, ← mul_pow]
        exact hsq
      have hgeom : (T.card : ℝ) ^ 2
            * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
          ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)) := by
        calc (T.card : ℝ) ^ 2
              * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
              * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * ((T.card : ℝ) / (p : ℝ)) :=
              mul_le_mul hA2 hαexp (Real.exp_pos _).le
                (pow_nonneg (Nat.cast_nonneg _) 2)
          _ ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hβinit (pow_nonneg (Nat.cast_nonneg _) 2)
      have h10eq : (10 : ℝ) ^ (2 * Γ0.card)
          = Real.exp (2 * (Γ0.card : ℝ) * Real.log 10) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ (2 * Γ0.card)),
          Real.log_pow]
        push_cast
        ring_nf
      have hβnn : (0 : ℝ) ≤ ((T ∩ (bohrSet Γ0
            (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) :=
        le_trans hαpos.le hβinit
      have hexp363ge : Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
            + Sub160AlignedIteration.ℓ160 T
            + 2 * (Γ0.card : ℝ) * Real.log 10)
          ≤ Real.exp (363 * (kf : ℝ)) := Real.exp_le_exp.mpr hXle
      have hinner : (T.card : ℝ) ^ 2 * (10 : ℝ) ^ (2 * Γ0.card)
          ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * Real.exp (363 * (kf : ℝ)) := by
        have eexp : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + 2 * (Γ0.card : ℝ) * Real.log 10)
            = Real.exp (2 * (Γ0.card : ℝ) * Real.log 10) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc (T.card : ℝ) ^ 2 * (10 : ℝ) ^ (2 * Γ0.card)
            = ((T.card : ℝ) ^ 2
                * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
                * Real.exp (-(Sub160AlignedIteration.ℓ160 T)))
              * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                + Sub160AlignedIteration.ℓ160 T
                + 2 * (Γ0.card : ℝ) * Real.log 10) := by
              rw [h10eq, ← eexp]; ring
          _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)))
              * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                + Sub160AlignedIteration.ℓ160 T
                + 2 * (Γ0.card : ℝ) * Real.log 10) :=
              mul_le_mul_of_nonneg_right hgeom (Real.exp_pos _).le
          _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)))
              * Real.exp (363 * (kf : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp363ge
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) hβnn)
      refine le_trans ?_ (le_trans hMid hPmono)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (T.card : ℝ) ^ 2 * (8 * (10 : ℝ) ^ (2 * Γ0.card))
          = 8 * ((T.card : ℝ) ^ 2 * (10 : ℝ) ^ (2 * Γ0.card)) := by ring
        _ ≤ 8 * ((((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * Real.exp (363 * (kf : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ = (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * (8 * Real.exp (363 * (kf : ℝ))) := by ring


/-- **Tuple bound (`hp1_188`).**  Verbatim `hp1_169`
(`Sub169Hp1Midpoint.lean:447-540`) with the same replacement. -/
theorem hp1_188 {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hMidInit188 : InitMid188)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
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
  obtain ⟨hmid, hcard⟩ := Sub166AssemblyScale.midRepSum44_transfer_prime_166
    hf hBnd hpB
  have hS'card : (X''.image (fun x : ℤ => (x : ZMod p))).card
      = (X''.image f).card := hcard.symm
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) :=
      lt_of_lt_of_le (by linarith [hXpposR]) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hS'ne : (X''.image (fun x : ℤ => (x : ZMod p))).Nonempty := by
    have hc := Sub166AssemblyScale.card_image_cast_166 hBnd hpB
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
  have hprime := hp1_prime188 hMidInit188 hS'ne hk88 hk2 hα'le hα'floor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  exact Sub166AssemblyScale.hp1_166_of_prime hf hBnd hpB hprime


/-- **Single-scale final bound (`final_interval_bound188`).**  Verbatim
`final_interval_bound166` (`Sub166AssemblyScale.lean:795-961`) with
`hP1exp166`/`hRep166` (∀-tuple) replaced by `InitMid188` + `hBnd188` +
`hExt188` at the one produced tuple; `hk88_169` derived from `hx61`;
produced `hdensityDd` proved via `embedding_package_of_Nle_real`. -/
theorem final_interval_bound188 {x c Mr : ℝ}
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
    (hMidInit188 : InitMid188)
    (hBnd188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f → ∀ z ∈ X'', |z| ≤ (N : ℤ))
    (hExt188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f →
      Sub181HtHrep.ExtStageOrSmall181 (Nat.floor (oneThirteenthScale x)) X'' f
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, hMbound, hA1, hA2, hkbig60, hDthr, hk2,
    _htle, _htgt, _hZcard, _hZstep⟩ :=
    sub80_hhost_discharge_interval hx hx61 hc0 hc hMboundReal
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) :=
    hkbig60

  have hk88_188 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
    have hC143 : (2 : ℝ) ^ 43 ≤ Sub69MdblBound.C1 := by
      unfold Sub69MdblBound.C1
      have h128 : (128 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := by norm_num
      have e128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      calc (2 : ℝ) ^ 43 = (2 : ℝ) ^ 36 * 128 := by
            rw [e128, ← pow_add]
        _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
            mul_le_mul_of_nonneg_left h128 (by positivity)
    have hsq86 : ((2 : ℝ) ^ 43) ^ 2 ≤ (Sub69MdblBound.C1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hC143 2
    have h115200 : (2 : ℝ) ^ 16 ≤ 115200 := by norm_num
    have e102 : (2 : ℝ) ^ 16 * ((2 : ℝ) ^ 43) ^ 2 = (2 : ℝ) ^ 102 := by
      rw [← pow_mul, ← pow_add]
    calc (2 : ℝ) ^ 88 ≤ (2 : ℝ) ^ 102 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ 16 * ((2 : ℝ) ^ 43) ^ 2 := e102.symm
      _ ≤ 115200 * (Sub69MdblBound.C1) ^ 2 :=
          mul_le_mul h115200 hsq86 (by positivity) (by norm_num)
      _ ≤ (kf : ℝ) := hkbig69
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
    obtain ⟨_hkX, hXY188, h0Y188, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
      _hrawX, _hkbigX⟩ := hdata2
    obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
      hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
    have havoid : ∀ y ∈ Y0 ∩ X, y + y ∉ Y :=
      fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
    obtain ⟨N, X'', f, hNodd, hNgtDiff, hNle, hX''sub, hX''card, hf⟩ :=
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
    obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
      hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
      _hAlePkg, _hAeqsumPkg⟩ :=
      Sub51EmbeddingPackage.embedding_package_of_Nle_real
        hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
        hX''sub hX''card hf
    have h0Xp188 : (0 : ℤ) ∉ Xp :=
      fun h0x => h0Y188 (hXY188 (Finset.mem_inter.mp (hXpsub h0x)).2)
    have hprod188 : Produced188 (x := x) Xp (Sub69MdblBound.Dd kf) N X'' f :=
      ⟨hXpne, hXpdouble, hX''sub, hX''card, hf, hNbound, hNodd, h0Xp188,
        hNgtDiff, hNle, hthrXp⟩
    have hBndS : ∀ z ∈ X'', |z| ≤ (N : ℤ) :=
      hBnd188 Xp (Sub69MdblBound.Dd kf) N X'' f hprod188
    have hExtS : Sub181HtHrep.ExtStageOrSmall181 kf X'' f
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) :=
      hExt188 Xp (Sub69MdblBound.Dd kf) N X'' f hprod188
    have hP1S := hp1_188 hMidInit188 hk88_188 hk2 hXpne hXpdouble
      hX''sub hX''card hf hNbound hNodd hBndS hdensityDd
    have hRepS := Sub181HtHrep.hRep166_stage181 hf hk2 hkbig69 hExtS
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
        (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
    have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
      sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
        hX''card hf hthrXp
    have hthresh_raw := Sub166AssemblyScale.sigma44_collision166 (k := kf) (Nnat := N)
      (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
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


/-- **Scale bound (`k_le_32_scale188`).**  Every `k` whose threshold fits
under `sqrt (exp x)` satisfies `k ≤ 32 · oneThirteenthScale x`, under
`640000 ≤ x` and the `hx61` scale hyps.  Proof: the threshold antecedent is
`k^13·(log(2k)+1)^9 ≤ 512x` (`sub3_threshold_le_sqrt_exp_iff`); under `hx61`,
`log x ≥ 654` (from `x ≥ 2^949`, via `kf ≥ 2^72` and
`x = 8192·scale^13·(log x)^9`), hence `log(scale) ≥ (log x)/26`
(`log L ≤ L/128 + 7`); if `k > 32·scale` then `log(2k)+1 ≥ (log x)/26` and
`k^13·(log(2k)+1)^9 > 512x` since `2^43 > 26^9`, contradiction. -/
theorem k_le_32_scale188 {x : ℝ} {k : ℕ} (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hthr : oneThirteenthThreshold (1 / 1024) k ≤ Real.sqrt (Real.exp x)) :
    (k : ℝ) ≤ 32 * oneThirteenthScale x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hL2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hs2 : 2 ≤ oneThirteenthScale x := hx61.2.1
  have hspos : (0 : ℝ) < oneThirteenthScale x := by linarith
  have hscale13 : (oneThirteenthScale x) ^ 13
      = (1 / 8192 : ℝ) * x * ((Real.log x) ^ 9)⁻¹ := by
    have h := Sub181HtHrep.scale_pow13_181 hxpos hLpos
    have e : ((1 / 2 : ℝ)) ^ 13 = 1 / 8192 := by norm_num
    rwa [e] at h
  have hEqT : (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ 512 * x := by
    have hiff := (sub3_threshold_le_sqrt_exp_iff (C := (1 / 1024 : ℝ)) (x := x) k).mp hthr
    have heq : (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9
        = 1024 * ((1 / 1024 : ℝ) * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) := by ring
    rw [heq]
    linarith [hiff]
  -- `log x ≥ 654`: `x ≥ 2^949`.
  have hkf_le_s : ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ≤ oneThirteenthScale x :=
    Nat.floor_le (oneThirteenthScale_nonneg hxpos hLpos.le)
  have hs72 : (2 : ℝ) ^ 72 ≤ oneThirteenthScale x := by
    have hC1ge : (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
      have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ 36 = (2 : ℝ) ^ 36 * 1 := by ring
        _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hC1sq : (2 : ℝ) ^ 72 ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 36) hC1ge 2
      have e : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by rw [← pow_mul]
      rwa [e] at h
    calc (2 : ℝ) ^ 72 ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 := hC1sq
      _ ≤ 115200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) := hx61.1
      _ ≤ oneThirteenthScale x := hkf_le_s
  have hxeq : (8192 : ℝ) * (oneThirteenthScale x) ^ 13 * (Real.log x) ^ 9 = x := by
    have hL9ne : ((Real.log x) ^ 9 : ℝ) ≠ 0 := pow_ne_zero 9 hLpos.ne'
    rw [hscale13]
    field_simp
  have hxge : (2 : ℝ) ^ 949 ≤ x := by
    have hs13 : ((2 : ℝ) ^ 72) ^ 13 ≤ (oneThirteenthScale x) ^ 13 :=
      pow_le_pow_left₀ (by positivity) hs72 13
    have hL9 : (1 : ℝ) ≤ (Real.log x) ^ 9 := one_le_pow₀ (by linarith)
    have e949 : (2 : ℝ) ^ 949 = 8192 * (((2 : ℝ) ^ 72) ^ 13) := by
      have e1 : (((2 : ℝ) ^ 72) ^ 13) = (2 : ℝ) ^ 936 := by rw [← pow_mul]
      have e2 : (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
      rw [e1, e2, ← pow_add]
    have hstep1 : (8192 : ℝ) * (((2 : ℝ) ^ 72) ^ 13)
        ≤ 8192 * (oneThirteenthScale x) ^ 13 :=
      mul_le_mul_of_nonneg_left hs13 (by norm_num)
    have hstep2 : (8192 : ℝ) * (oneThirteenthScale x) ^ 13
        ≤ 8192 * (oneThirteenthScale x) ^ 13 * (Real.log x) ^ 9 := by
      have hnn : (0 : ℝ) ≤ 8192 * (oneThirteenthScale x) ^ 13 :=
        mul_nonneg (by norm_num) (pow_nonneg hspos.le 13)
      calc (8192 : ℝ) * (oneThirteenthScale x) ^ 13
          = (8192 * (oneThirteenthScale x) ^ 13) * 1 := (mul_one _).symm
        _ ≤ (8192 * (oneThirteenthScale x) ^ 13) * (Real.log x) ^ 9 :=
            mul_le_mul_of_nonneg_left hL9 hnn
    rw [e949, ← hxeq]
    exact le_trans hstep1 hstep2
  have hL654 : (654 : ℝ) ≤ Real.log x := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    calc (654 : ℝ) ≤ 949 * Real.log 2 := by linarith [hlog2]
      _ = Real.log ((2 : ℝ) ^ 949) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log x := Real.log_le_log (by positivity) hxge
  -- `log(scale) ≥ (log x)/26`.
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogL : Real.log (Real.log x) ≤ Real.log x / 128 + 7 := by
    have h128 : Real.log (128 : ℝ) ≤ 7 := by
      have e : Real.log (128 : ℝ) = 7 * Real.log 2 := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow]
        push_cast; ring
      rw [e]; linarith [hlog2le]
    have hsplit : Real.log (Real.log x)
        = Real.log 128 + Real.log (Real.log x / 128) := by
      rw [← Real.log_mul (by norm_num : (128 : ℝ) ≠ 0)
        (div_ne_zero hLpos.ne' (by norm_num))]
      congr 1; field_simp
    have hle2 : Real.log (Real.log x / 128) ≤ Real.log x / 128 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith [hsplit, h128, hle2]
  have hlogs : Real.log x / 26 ≤ Real.log (oneThirteenthScale x) := by
    have hseq : Real.log (oneThirteenthScale x)
        = -Real.log 2 + (1 / 13) * Real.log x - (9 / 13) * Real.log (Real.log x) := by
      unfold oneThirteenthScale
      rw [Real.log_mul
          (mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
            (Real.rpow_pos_of_pos hxpos (1 / 13 : ℝ)).ne')
          (Real.rpow_pos_of_pos hLpos (-(9 / 13) : ℝ)).ne',
        Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)
          (Real.rpow_pos_of_pos hxpos (1 / 13 : ℝ)).ne',
        Real.log_rpow hxpos, Real.log_rpow hLpos,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    linarith [hseq, hlog2le, hlogL, hL654]
  by_cases hk32 : (k : ℝ) ≤ 32 * oneThirteenthScale x
  · exact hk32
  · exfalso
    push_neg at hk32
    have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk32, hspos]
    have hbase : Real.log x / 26 ≤ Real.log (2 * (k : ℝ)) + 1 := by
      have hlog2k : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) :=
        Real.log_mul (by norm_num) hkposR.ne'
      have hlogk_ge : Real.log (oneThirteenthScale x) ≤ Real.log (k : ℝ) :=
        Real.log_le_log hspos (by linarith [hk32, hspos] : oneThirteenthScale x ≤ (k : ℝ))
      have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [hlogs, hlogk_ge, hlog2nn, hlog2k]
    have hpow9 : (Real.log x / 26) ^ 9 ≤ (Real.log (2 * (k : ℝ)) + 1) ^ 9 :=
      pow_le_pow_left₀ (by linarith [hLpos]) hbase 9
    have hpow13 : (32 * oneThirteenthScale x) ^ 13 < (k : ℝ) ^ 13 :=
      pow_lt_pow_left₀ hk32 (by linarith [hspos]) (by norm_num)
    have hprod_lt : (32 * oneThirteenthScale x) ^ 13 * (Real.log x / 26) ^ 9
        < (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 := by
      calc (32 * oneThirteenthScale x) ^ 13 * (Real.log x / 26) ^ 9
          < (k : ℝ) ^ 13 * (Real.log x / 26) ^ 9 :=
            mul_lt_mul_of_pos_right hpow13 (pow_pos (by linarith [hLpos]) 9)
        _ ≤ (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 :=
            mul_le_mul_of_nonneg_left hpow9 (pow_nonneg hkposR.le 13)
    have heq : (32 * oneThirteenthScale x) ^ 13 * (Real.log x / 26) ^ 9
        = ((32 : ℝ) ^ 13 / (8192 * 26 ^ 9)) * x := by
      have hL9ne : ((Real.log x) ^ 9 : ℝ) ≠ 0 := pow_ne_zero 9 hLpos.ne'
      rw [mul_pow, hscale13, div_pow]
      field_simp
    have hgt : 512 * x
        < (32 * oneThirteenthScale x) ^ 13 * (Real.log x / 26) ^ 9 := by
      rw [heq]
      exact mul_lt_mul_of_pos_right (by norm_num) hxpos
    have hcontra : 512 * x < 512 * x :=
      lt_of_lt_of_le (lt_trans hgt hprod_lt) hEqT
    exact lt_irrefl _ hcontra

/-- **Scaled transfer (`scaled_transfer188`).**  The single-scale bound at
`c = 1/800` (`final_interval_bound188`, from `final_conditional166/169`'s
`hc800`) gives `(1/3200)·X ≤ Mr`; with `k_le_32_scale188` and
`X = 2·scale·(x/log x)` this yields the scaled transfer at the explicit
absolute constant `c = 1/51200`. -/
theorem scaled_transfer188 {x Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMidInit188 : InitMid188)
    (hBnd188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f → ∀ z ∈ X'', |z| ≤ (N : ℤ))
    (hExt188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f →
      Sub181HtHrep.ExtStageOrSmall181 (Nat.floor (oneThirteenthScale x)) X'' f
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x Mr := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hL2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hspos : (0 : ℝ) < oneThirteenthScale x := by linarith [hx61.2.1]
  have hfinal : ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
    final_interval_bound188 hx hx61 (by norm_num) (by norm_num) hMboundReal
      hMidInit188 hBnd188 hExt188
  have hXid : x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
      = (2 * oneThirteenthScale x) * (x / Real.log x) := by
    have hx13 : x ^ (1 / 13 : ℝ) * x = x ^ (14 / 13 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      norm_num
    have hy9 : (Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)
        = (Real.log x) ^ (-(22 / 13) : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hxdiv : x / Real.log x = x * (Real.log x) ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, Real.rpow_neg_one]
    unfold oneThirteenthScale
    rw [hxdiv]
    calc x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
        = (x ^ (1 / 13 : ℝ) * x)
          * ((Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)) := by
          rw [hx13, hy9]
      _ = (2 * ((1 / 2) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)))
          * (x * (Real.log x) ^ (-1 : ℝ)) := by ring
  intro k hthr
  have hk32 := k_le_32_scale188 hx hx61 hthr
  have hxLpos : (0 : ℝ) < x / Real.log x := div_pos hxpos hLpos
  have hle : (1 / 51200 : ℝ) * ((k : ℝ) * (x / Real.log x))
      ≤ ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) := by
    calc (1 / 51200 : ℝ) * ((k : ℝ) * (x / Real.log x))
        ≤ (1 / 51200 : ℝ) * ((32 * oneThirteenthScale x) * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk32 hxLpos.le) (by norm_num)
      _ = ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
            * (Real.log x) ^ (-(22 / 13) : ℝ) := by
          have e : ((1 / 800 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
                * (Real.log x) ^ (-(22 / 13) : ℝ)
              = ((1 / 800 : ℝ) / 4)
                * (x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)) := by ring
          rw [e, hXid]; ring
  exact le_trans hle hfinal

/-- **END ASSEMBLY (`scaled_transfer_and_lower_bound188`).**  The one
conditional end-assembly theorem: from `hx`, `hx61`, `hMboundReal`,
`hMidInit188` (restricted init-pair midpoint), `hBnd188` (produced-tuple
bound) and `hExt188` (produced-tuple stage-or-small extensions, giving
`hRep166` at the produced tuple via the proved Sub181 lemma), prove the
scaled transfer `HasOneThirteenthTransferScaled (1/51200) (1/1024) x Mr`
and, via `sub3_one_thirteenth_lower_bound_of_scaled`, the final bound
`((1/51200)/4)·x^(14/13)·(log x)^(-(22/13)) ≤ Mr`.  No ∀-tuple
`hRep166`, `Mid167Hyp`, `hBnd169`, `hdensity169` or `StageProdExp181`
hypothesis is assumed (all false as ∀-tuple statements; see header). -/
theorem scaled_transfer_and_lower_bound188 {x Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMidInit188 : InitMid188)
    (hBnd188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f → ∀ z ∈ X'', |z| ≤ (N : ℤ))
    (hExt188 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Produced188 (x := x) Xp Dr N X'' f →
      Sub181HtHrep.ExtStageOrSmall181 (Nat.floor (oneThirteenthScale x)) X'' f
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))) :
    HasOneThirteenthTransferScaled (1 / 51200) (1 / 1024) x Mr ∧
      ((1 / 51200 : ℝ) / 4) * x ^ (14 / 13 : ℝ)
        * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  have hscaled := scaled_transfer188 hx hx61 hMboundReal hMidInit188 hBnd188 hExt188
  refine ⟨hscaled, ?_⟩
  exact sub3_one_thirteenth_lower_bound_of_scaled (by norm_num) (by linarith)
    (a1_two_le_log_of_640000_le hx) hx61.2.1 (by norm_num) le_rfl hscaled

end Erdos787Analytic.Sub188Scaled

#print axioms Erdos787Analytic.Sub188Scaled.hp1_prime188
#print axioms Erdos787Analytic.Sub188Scaled.hp1_188
#print axioms Erdos787Analytic.Sub188Scaled.final_interval_bound188
#print axioms Erdos787Analytic.Sub188Scaled.k_le_32_scale188
#print axioms Erdos787Analytic.Sub188Scaled.scaled_transfer188
#print axioms Erdos787Analytic.Sub188Scaled.scaled_transfer_and_lower_bound188
