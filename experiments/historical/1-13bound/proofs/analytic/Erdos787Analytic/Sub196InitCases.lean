import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub183HmcardHunif
import Erdos787Analytic.Sub161HstepDischarge
import Erdos787Analytic.Sub168Iteration162

/-!
# Sub196: closing the init160 sector/spec/half cases — precise downstream disjunction

Scratch only: `C:\Temp\opencode\sub196_initcases.lean`. Built against in-tree
oleans available at writing time (Sub186/Sub192 in-tree files exist but their
oleans were not yet built; the needed definitions/lemmas from them are copied
verbatim below under `196` names: `Dalt196` is definitionally Sub192's
`Dalt186` / Sub186's `Dalt186`, `(256/43)·(210(d+1))^d`).

## 1. Trace of `hp1_prime169_from_init_weak` (Sub192, = Sub169:206-430 in-tree)

* `hp1_prime169_from_init_weak` (Sub192WeakDenom.lean:316-546) consumes
  `InitMid167Weak186` at **exactly one instance** (:371-373), in the
  `iteration162` **second-disjunct** branch (`rcases hiter with hfirst |
  _hsecond` :368; first branch done by `hp1_first_363k_166`+`budget162`
  :369, discarding nothing; second branch `_hsecond` is *discarded* and the
  init bound is used instead, then only `P40_mono`). Diagonal case
  (:329-334) and first-disjunct case need no init bound.
* `iteration162` (Sub168Iteration162.lean:345-755) internally, at each fuel
  state, first splits on density `1/2 < |T|/|B|` (`hdense`, :496-501 →
  `second_stop161`, i.e. second disjunct), else (`s<F`) applies
  `hstep161_discharge` (:507-509) — `sector_trichotomy159` at
  `α0 := |T0|/p` (**original** α0, not α_init), radius `radius160/2` —
  whose Sector/Spec/Half outcomes insert `ψ` and recurse (:533-735);
  Alt1a+`64α0≤75α` → first form (:510-520), Alt1b/small-α/dense →
  second form (:521-532, :497-501); fuel exhaustion → threshold Alt1
  (:736-747). So sector/spec/half *at init in the α0_orig sense* are
  absorbed as the first fuel step; they do not by themselves yield either
  hp1 disjunct. Formalized below as `init_step196` (the initial
  `hstep161_discharge` output at the init pair) and `first_of_alt1a196`.
* The second disjunct is in fact **always** available from the init floor
  alone (`second_always196` below, via `second_stop161` at `T_init`):
  `|T0|exp(−E162 ℓ) ≤ P40 T0`. It is linear in `|T0|` and is weaker than
  hp1's quadratic target by the factor `|T0|/8·exp(E−363k)`; hp1 therefore
  needs, in the second branch, exactly the disjunction
  **`InitFirstOrWeak196`**: iteration162-first-form at `T0` **∨** weak init
  bound at the pair. `hp1_prime169_from_first_or_weak196` below proves hp1
  from this disjunction (Sub192's proof verbatim except this case split).
  `InitMid167Weak196 ⇒ InitFirstOrWeak196` and threshold ⇒ weak are proved.

## 2. Sector/spec at init (α_init trichotomy): no contradiction with (3); exact loss

`muHat_inter_eq196` is the exact convolution identity (translated-free form)
`μ̂_{T0∩B}(χ) = (|T0||B|/(p|T0∩B|))·Σ_η μ̂_{T0}(η)μ̂_B(χ−η)`.
With (3) (`‖μ̂_{T0}η‖≤1/2` for `η∉M`, `≤1` for `η∈M`) this gives
`norm_muHat_inter_le196`, and with Parseval+CS
`sector_trigger_necessary196`: a sector/spec trigger
`α_init|M|/4 < ‖μ̂_{T_init}χ‖` forces exactly
`(α_init|M|/4)² < (|T0||B|/(p|T_init|))²·(p²/|B|)`, i.e.
`β⁴|B|³|M|² < 16α0²p⁴` (using `α_init=β|B|/p`). Contrapositively maximality
contradicts the trigger only under `16α0²p⁴ ≤ β⁴|B|³|M|²`, which in
particular requires `|M|² ≥ 16α0²p` (using `β≤1,|B|≤p`): the `1/2`-threshold
of (3) loses the factor `(α0/β)·(p/√|B|)` against the trigger threshold
`α_init|M|/4 = β|B||M|/(4p)`, and this loss is not in general ≤1. The
spec sub-case (`‖μ̂_Bχ‖` large) is the `η=0` term `μ̂_B(χ)` itself, so it is
consistent with (3) (the `η=χ` term carries the small `μ̂_{T0}(χ)`).
Absorption is by `iteration162`'s step, §1 — not by contradiction.

## 3. Half case: main term over `M` alone is insufficient exactly below threshold

`main_over_M196`: under alignment `dev≤1/8`,
`P40 T ≥ |M|(107/256)p²α³ − p²α²` (main over `M` minus *trivial* tail
`U=α`, no uniformity). The weak RHS is `p²α³·(p/|B|)/Dalt196 −` and
`(p/|B|)/Dalt196 ≤ (43/256)|M|` (`pB_div_Dalt_le196`), so main-minus-tail
implies the weak bound iff `107α|M|/256 − 1 ≥ α(p/|B|)/Dalt196`; the
clean sufficient-and-breakeven form is `α|M| ≥ 4`
(`weak_of_threshold_via_main196`), and the deficit is exactly
`p²α²[1 + α(p/|B|)/Dalt196 − 107α|M|/256]` (`weak_minus_mainLB196`).
In particular if `α|M| < 256/107` the main-minus-tail lower bound is
**negative** (`mainLB_neg196`), so it cannot yield the (nonnegative) weak
RHS at all in that range. Half characters show the obstruction is real for
the Alt1 route: `muHat_ge_of_align196` gives `‖μ̂_{T_init}(ψ+ψ)‖ ≥ 41/42`
(dev `1/42` at init) whenever `ψ+ψ∈M`, hence uniformity at `α_init` fails
whenever `α_init|M| < 82/21` (`half_uniformity_fails196`; cf. Sub183/Sub186).
The single half term `term108 ψ` has no controlled sign
(`(term108 ψ).re ≥ −p²α³`, `half_term_re196`), so one large coefficient
does not by itself lower-bound `P40`. Below threshold the weak bound is
therefore **not** obtained here; `InitMid167Weak196` unconditionally is
**not** proved in this file (see verdict).

## 4. `β_init ≤ 1/2` side condition

`β_init ≤ 1` always (`beta_le_one196`); `≤1/2` is not supplied by
`init160`. `init160_disjunction196` therefore splits:
Alt1 ∨ `1/2<β_init` ∨ sector/spec-trigger ∨ half-trigger
(plus `4≤α|M|⇒Alt1`, `Alt1⇒weak`). In the dense case `β>1/2`:
`α_init|M| > (1/2)(210(d+1))^{−d}` (`beta_gt_half_gap196`), and this lower
bound is `≤1/2<4`, so density does **not** force the threshold `4≤α|M|`;
the dense route in `iteration162` gives only the (always-available)
second disjunct. The weak bound in the dense case would follow from
`card_le_P40` iff `|T_init|·β_init ≤ Dalt196` (`weak_of_card_le196`),
which is exactly the missing estimate in general.

## Verdict

Proved unconditionally at the actual init pair: the four-way disjunction
above, threshold⇒Alt1⇒weak, the convolution transfer with exact loss,
the main-over-`M` bound with exact deficit, half non-uniformity, the
initial `hstep161` classification with Alt1a⇒first-form, second-always,
and hp1 from the precise disjunction `InitFirstOrWeak196`.
**Not** proved: `InitMid167Weak196` from components (1)–(11)+(5′)
unconditionally. The remaining open case is exactly
subthreshold `α_init|M₀|<4` (any `β_init`), where sector/spec triggers are
absorbed only as iteration steps and the half trigger defeats Alt1
uniformity; no argument here (nor in Sub183/Sub186) derives the weak
bound there, and the main-term deficit above shows the Alt1/main-tail
route cannot. `InitFirstOrWeak196` is the exact weaker statement hp1 needs.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma

namespace Erdos787Analytic.Sub196InitCases

/-- Denominator `(256/43)·(210(d+1))^d` (Sub192/Sub186 `Dalt186`, copied). -/
noncomputable def Dalt196 (d : ℕ) : ℝ :=
  (256 / 43) * (210 * ((d : ℝ) + 1)) ^ d

theorem Dalt196_pos (d : ℕ) : (0 : ℝ) < Dalt196 d := by
  unfold Dalt196
  positivity

/-- `log (Dalt196 d) ≤ 75ℓ²` for `ℓ≥1`, `d≤8ℓ` (Sub192 verbatim). -/
theorem log_Dalt196_le {d : ℕ} {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    (hdle : (d : ℝ) ≤ 8 * ℓ) :
    Real.log (Dalt196 d) ≤ 75 * ℓ ^ 2 := by
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hbasepos : (0 : ℝ) < 210 * ((d : ℝ) + 1) := by positivity
  have hbasege1 : (1 : ℝ) ≤ 210 * ((d : ℝ) + 1) := by linarith [hdnn]
  have hlogbase_nn : (0 : ℝ) ≤ Real.log (210 * ((d : ℝ) + 1)) :=
    Real.log_nonneg hbasege1
  have hlogcoef : Real.log (256 / 43 : ℝ) ≤ 3 := by
    calc Real.log (256 / 43 : ℝ) ≤ Real.log 8 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hbasele : 210 * ((d : ℝ) + 1) ≤ 1890 * ℓ := by
    linarith [hdle, hdnn, hℓ1]
  have hlog1890 : Real.log 1890 ≤ 8 := by
    calc Real.log (1890 : ℝ) ≤ Real.log 2048 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 11 * Real.log 2 := by
          rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 8 := by linarith [Real.log_two_lt_d9]
  have hlogℓle : Real.log ℓ ≤ ℓ := by
    have h := Real.log_le_sub_one_of_pos hℓpos
    linarith
  have hlogbasele : Real.log (210 * ((d : ℝ) + 1)) ≤ 9 * ℓ := by
    calc Real.log (210 * ((d : ℝ) + 1)) ≤ Real.log (1890 * ℓ) :=
          Real.log_le_log hbasepos hbasele
      _ = Real.log 1890 + Real.log ℓ :=
          Real.log_mul (by norm_num) hℓpos.ne'
      _ ≤ 9 * ℓ := by linarith [hlog1890, hlogℓle, hℓ1]
  have hprod : (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) ≤ 72 * ℓ ^ 2 := by
    have hmul := mul_le_mul hdle hlogbasele hlogbase_nn
      (by linarith [hℓpos] : (0 : ℝ) ≤ 8 * ℓ)
    have heq : (8 * ℓ) * (9 * ℓ) = 72 * ℓ ^ 2 := by ring
    rwa [heq] at hmul
  have hlogDalt : Real.log (Dalt196 d)
      = Real.log (256 / 43 : ℝ) + (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) := by
    unfold Dalt196
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbasepos.ne'), Real.log_pow]
  have hℓ2ge1 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  rw [hlogDalt]
  linarith [hlogcoef, hprod, hℓ2ge1]

/-- Strong budget with weak denominator (Sub192 verbatim, `Dalt196`). -/
theorem budget161_strong_weak196 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    Erdos787Analytic.Sub168Iteration162.E162 (Real.log (2 / α0))
      + (2000 * (Real.log (2 / α0) + 1) ^ 2 + Real.log (2 / α0)
        + 75 * (Real.log (2 / α0)) ^ 2) ≤ 363 * k := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hℓle4 : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : Erdos787Analytic.Sub168Iteration162.E162 ℓ
      ≤ 134400006 * ℓ ^ 4 := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
      Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4, hℓ4ge1, hℓle4]
  have hInitLe : 2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2 ≤ 8076 * ℓ ^ 4 := by
    have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 4 := by
      have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
      have h2 : ℓ ^ 2 ≤ ℓ ^ 4 :=
        pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
      nlinarith [h1, h2]
    have hℓ2le4 : ℓ ^ 2 ≤ ℓ ^ 4 :=
      pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
    nlinarith [hsq, hℓle4, hℓ2le4]
  have hsum : Erdos787Analytic.Sub168Iteration162.E162 ℓ
        + (2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2)
      ≤ 134408082 * ℓ ^ 4 := by linarith [hEle, hInitLe]
  refine le_trans hsum ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

/-! ## Part A: convolution identity and maximality transfer (sector/spec) -/

/-- **Fourier of a pointwise product** (convolution form):
`widehat{f·g}(χ) = Σ_η f̂(η)ĝ(χ−η)`. -/
theorem fourierCoeff_mul196 {p : ℕ} [Fact p.Prime] (f g : ZMod p → ℂ)
    (χ : AddChar (ZMod p) ℂ) :
    fourierCoeff (fun x => f x * g x) χ =
      ∑ η : AddChar (ZMod p) ℂ, fourierCoeff f η * fourierCoeff g (χ - η) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hterm : ∀ (η : AddChar (ZMod p) ℂ) (x : ZMod p),
      η x * (starRingEnd ℂ) (χ x) = (starRingEnd ℂ) ((χ - η) x) := by
    intro η x
    have h1 : (χ - η) x = χ x * (starRingEnd ℂ) (η x) := by
      rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply,
        AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply η x)]
    rw [h1, map_mul]
    simp [mul_comm]
  have hinv : ∀ x : ZMod p, f x * g x * (starRingEnd ℂ) (χ x) =
      ∑ η : AddChar (ZMod p) ℂ, fourierCoeff f η *
        (g x * (starRingEnd ℂ) ((χ - η) x)) := by
    intro x
    have h1 : f x * g x * (starRingEnd ℂ) (χ x) =
        (∑ η : AddChar (ZMod p) ℂ, fourierCoeff f η * η x) *
          (g x * (starRingEnd ℂ) (χ x)) := by
      rw [fourier_inversion f x]
      ring
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    calc fourierCoeff f η * η x * (g x * (starRingEnd ℂ) (χ x))
        = fourierCoeff f η * (g x * (η x * (starRingEnd ℂ) (χ x))) := by ring
      _ = fourierCoeff f η * (g x * (starRingEnd ℂ) ((χ - η) x)) := by
          rw [hterm η x]
  calc fourierCoeff (fun x => f x * g x) χ
      = (Fintype.card (ZMod p) : ℂ)⁻¹ *
          ∑ x : ZMod p, ∑ η : AddChar (ZMod p) ℂ, fourierCoeff f η *
            (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        unfold fourierCoeff
        congr 1
        refine Finset.sum_congr rfl fun x _ => hinv x
    _ = ∑ η : AddChar (ZMod p) ℂ,
          (Fintype.card (ZMod p) : ℂ)⁻¹ *
            ∑ x : ZMod p, fourierCoeff f η *
              (g x * (starRingEnd ℂ) ((χ - η) x)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ η : AddChar (ZMod p) ℂ, fourierCoeff f η *
          fourierCoeff g (χ - η) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have hgg : fourierCoeff g (χ - η) =
            (Fintype.card (ZMod p) : ℂ)⁻¹ *
              ∑ x : ZMod p, g x * (starRingEnd ℂ) ((χ - η) x) := rfl
        rw [hgg]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring

/-- Density of an intersection is a scalar multiple of the pointwise
product of the densities. -/
theorem density_inter196 {p : ℕ} [Fact p.Prime] {T0 B : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hBne : B.Nonempty) (hIne : (T0 ∩ B).Nonempty) :
    densityOfSubset (T0 ∩ B) = fun x =>
      (((T0.card : ℂ) * (B.card : ℂ)) /
        ((p : ℂ) * ((T0 ∩ B).card : ℂ))) *
        (densityOfSubset T0 x * densityOfSubset B x) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hT00 : (T0.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hT0ne).ne'
  have hB0 : (B.card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hBne).ne'
  have hI0 : ((T0 ∩ B).card : ℂ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hIne).ne'
  funext x
  simp only [densityOfSubset]
  by_cases hxT : x ∈ T0 <;> by_cases hxB : x ∈ B <;>
    simp [hxT, hxB, Finset.mem_inter, ZMod.card p] <;>
    field_simp <;> ring

/-- **Exact convolution identity for `μ̂_{T0∩B}`**:
`μ̂_{T0∩B}(χ) = c · Σ_η μ̂_{T0}(η)μ̂_B(χ−η)`,
`c = |T0||B|/(p|T0∩B|) = α0/β` in density notation. -/
theorem muHat_inter_eq196 {p : ℕ} [Fact p.Prime] {T0 B : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hBne : B.Nonempty) (hIne : (T0 ∩ B).Nonempty)
    (χ : AddChar (ZMod p) ℂ) :
    fourierCoeff (densityOfSubset (T0 ∩ B)) χ =
      (((T0.card : ℂ) * (B.card : ℂ)) / ((p : ℂ) * ((T0 ∩ B).card : ℂ))) *
        ∑ η : AddChar (ZMod p) ℂ, fourierCoeff (densityOfSubset T0) η *
          fourierCoeff (densityOfSubset B) (χ - η) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  rw [density_inter196 hT0ne hBne hIne]
  have hscal : ∀ (c : ℂ) (f : ZMod p → ℂ),
      fourierCoeff (fun x => c * f x) χ = c * fourierCoeff f χ := by
    intro c f
    have h2 : fourierCoeff f χ =
        (Fintype.card (ZMod p) : ℂ)⁻¹ *
          ∑ x : ZMod p, f x * (starRingEnd ℂ) (χ x) := rfl
    have h1 : fourierCoeff (fun x => c * f x) χ =
        (Fintype.card (ZMod p) : ℂ)⁻¹ *
          ∑ x : ZMod p, c * (f x * (starRingEnd ℂ) (χ x)) := by
      unfold fourierCoeff
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [mul_assoc]
    rw [h1, h2, ← Finset.mul_sum]
    ring
  have hfun : (fun x => (((T0.card : ℂ) * (B.card : ℂ)) /
        ((p : ℂ) * ((T0 ∩ B).card : ℂ))) *
        (densityOfSubset T0 x * densityOfSubset B x)) =
      fun x => (((T0.card : ℂ) * (B.card : ℂ)) /
        ((p : ℂ) * ((T0 ∩ B).card : ℂ))) *
        ((fun y => densityOfSubset T0 y * densityOfSubset B y) x) := rfl
  rw [hfun, hscal, fourierCoeff_mul196]

/-- **Maximality transfer bound**: if `‖μ̂_{T0}η‖≤1/2` for `η∉M`, then
`‖μ̂_{T0∩B}χ‖ ≤ c·Σ_η (if η∈M then 1 else 1/2)·‖μ̂_B(χ−η)‖`. -/
theorem norm_muHat_inter_le196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 B : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hBne : B.Nonempty) (hIne : (T0 ∩ B).Nonempty)
    (hmax : ∀ η : AddChar (ZMod p) ℂ, η ∉ signedSpan108 Γ →
      ‖fourierCoeff (densityOfSubset T0) η‖ ≤ 1 / 2)
    (χ : AddChar (ZMod p) ℂ) :
    ‖fourierCoeff (densityOfSubset (T0 ∩ B)) χ‖ ≤
      (((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ))) *
        ∑ η : AddChar (ZMod p) ℂ,
          (if η ∈ signedSpan108 Γ then (1 : ℝ) else 1 / 2) *
            ‖fourierCoeff (densityOfSubset B) (χ - η)‖ := by
  classical
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcnn : (0 : ℝ) ≤ ((T0.card : ℝ) * (B.card : ℝ)) /
      ((p : ℝ) * ((T0 ∩ B).card : ℝ)) := by positivity
  rw [muHat_inter_eq196 hT0ne hBne hIne χ]
  have hcnorm : ‖(((T0.card : ℂ) * (B.card : ℂ)) /
        ((p : ℂ) * ((T0 ∩ B).card : ℂ)))‖ =
      ((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ)) := by
    simp [Complex.norm_div]
  rw [norm_mul, hcnorm]
  refine mul_le_mul_of_nonneg_left ?_ hcnn
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun η _ => ?_
  rw [norm_mul]
  by_cases hη : η ∈ signedSpan108 Γ
  · rw [if_pos hη]
    have h1 := norm_fourierCoeff_densityOfSubset_le_one hT0ne η
    exact mul_le_mul_of_nonneg_right h1
      (norm_nonneg (fourierCoeff (densityOfSubset B) (χ - η)))
  · rw [if_neg hη]
    exact mul_le_mul_of_nonneg_right (hmax η hη)
      (norm_nonneg (fourierCoeff (densityOfSubset B) (χ - η)))

/-- Parseval for a subset density: `Σ_ψ ‖μ̂_B ψ‖² = p/|B|`. -/
theorem sum_norm_sq_muHat196 {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hBne : B.Nonempty) :
    ∑ ψ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ψ‖ ^ 2 =
      (p : ℝ) / (B.card : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have h1 := fourier_parseval (densityOfSubset B)
  have h2 := parsevalRHS_densityOfSubset hBne (G := ZMod p)
  rw [ZMod.card p] at h1 h2
  rw [h1]
  exact h2

/-- Reindexing `Σ_η F(χ−η) = Σ_ξ F(ξ)` over the dual group. -/
theorem sum_sub_left_eq196 {p : ℕ} [Fact p.Prime]
    (F : AddChar (ZMod p) ℂ → ℝ) (χ : AddChar (ZMod p) ℂ) :
    ∑ η : AddChar (ZMod p) ℂ, F (χ - η) = ∑ ξ : AddChar (ZMod p) ℂ, F ξ := by
  classical
  have he : ∀ a : AddChar (ZMod p) ℂ, χ - (χ - a) = a := by
    intro a
    abel
  refine Finset.sum_bij (fun η _ => χ - η) (fun η _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro a _ b _ hab
    have h2 := congrArg (fun y : AddChar (ZMod p) ℂ => χ - y) hab
    rwa [he a, he b] at h2
  · intro ξ _
    exact ⟨χ - ξ, Finset.mem_univ _, he ξ⟩
  · intro η _
    rfl

/-- **Squared Parseval bound for the transfer sum**:
`(Σ_ξ ‖μ̂_B ξ‖)² ≤ p²/|B|`. -/
theorem sum_norm_muHat_sq_le196 {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hBne : B.Nonempty) :
    (∑ ξ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ξ‖) ^ 2 ≤
      (p : ℝ) ^ 2 / (B.card : ℝ) := by
  classical
  have hcard : Fintype.card (AddChar (ZMod p) ℂ) = p := by
    rw [AddChar.card_eq, ZMod.card p]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
    (fun _ : AddChar (ZMod p) ℂ => (1 : ℝ))
    (fun ξ => ‖fourierCoeff (densityOfSubset B) ξ‖)
  have hsum1 : (∑ _ξ : AddChar (ZMod p) ℂ, (1 : ℝ) ^ 2) = (p : ℝ) := by
    simp [hcard]
  have heq1 : (∑ ξ : AddChar (ZMod p) ℂ, (1 : ℝ) *
      ‖fourierCoeff (densityOfSubset B) ξ‖) =
      ∑ ξ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ξ‖ := by
    simp
  rw [hsum1, sum_norm_sq_muHat196 hBne] at hcs
  rw [heq1] at hcs
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have heq : (p : ℝ) * ((p : ℝ) / (B.card : ℝ)) = (p : ℝ) ^ 2 / (B.card : ℝ) := by
    rw [pow_two, div_eq_mul_inv]
    ring
  rwa [heq] at hcs

/-- **Sector/spec trigger forces the exact loss inequality**: under (3),
`α_init|M|/4 < ‖μ̂_{T_init}χ‖` implies
`(α_init|M|/4)² < c²·(p²/|B|)`, `c=|T0||B|/(p|T_init|)`. -/
theorem sector_trigger_necessary196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 B : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hBne : B.Nonempty) (hIne : (T0 ∩ B).Nonempty)
    (hmax : ∀ η : AddChar (ZMod p) ℂ, η ∉ signedSpan108 Γ →
      ‖fourierCoeff (densityOfSubset T0) η‖ ≤ 1 / 2)
    {χ : AddChar (ZMod p) ℂ}
    (htrig : (((T0 ∩ B).card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ) / 4 <
      ‖fourierCoeff (densityOfSubset (T0 ∩ B)) χ‖) :
    ((((T0 ∩ B).card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4) ^ 2 <
      ((((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ))) ^ 2) *
        ((p : ℝ) ^ 2 / (B.card : ℝ)) := by
  classical
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hIpos : (0 : ℝ) < ((T0 ∩ B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hIne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hcnn : (0 : ℝ) ≤ ((T0.card : ℝ) * (B.card : ℝ)) /
      ((p : ℝ) * ((T0 ∩ B).card : ℝ)) := by positivity
  have hbound := norm_muHat_inter_le196 hT0ne hBne hIne hmax χ
  have hsumle : (∑ η : AddChar (ZMod p) ℂ,
        (if η ∈ signedSpan108 Γ then (1 : ℝ) else 1 / 2) *
          ‖fourierCoeff (densityOfSubset B) (χ - η)‖) ≤
      ∑ ξ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ξ‖ := by
    rw [← sum_sub_left_eq196 (fun ξ => ‖fourierCoeff (densityOfSubset B) ξ‖) χ]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases hη : η ∈ signedSpan108 Γ
    · rw [if_pos hη, one_mul]
    · rw [if_neg hη]
      have hnn : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset B) (χ - η)‖ :=
        norm_nonneg _
      linarith
  have hsqsum := sum_norm_muHat_sq_le196 hBne
  have hμnn : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset (T0 ∩ B)) χ‖ :=
    norm_nonneg _
  have htrig_nn : (0 : ℝ) ≤ (((T0 ∩ B).card : ℝ) / (p : ℝ)) *
      ((signedSpan108 Γ).card : ℝ) / 4 := by positivity
  have h1 : ((((T0 ∩ B).card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ) / 4) ^ 2 <
      ‖fourierCoeff (densityOfSubset (T0 ∩ B)) χ‖ ^ 2 :=
    pow_lt_pow_left₀ htrig htrig_nn (by norm_num)
  have h2 : ‖fourierCoeff (densityOfSubset (T0 ∩ B)) χ‖ ^ 2 ≤
      ((((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ))) *
        ∑ ξ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ξ‖) ^ 2 := by
    refine pow_le_pow_left₀ hμnn ?_ 2
    refine le_trans hbound ?_
    exact mul_le_mul_of_nonneg_left hsumle hcnn
  have h3 : ((((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ))) *
        ∑ ξ : AddChar (ZMod p) ℂ, ‖fourierCoeff (densityOfSubset B) ξ‖) ^ 2 ≤
      ((((T0.card : ℝ) * (B.card : ℝ)) / ((p : ℝ) * ((T0 ∩ B).card : ℝ))) ^ 2) *
        ((p : ℝ) ^ 2 / (B.card : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsqsum (sq_nonneg _)
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-! ## Part B: Alt1 ⇒ weak, threshold, init disjunction, β cases -/

/-- Bohr lower bound for the init translate (Sub186 verbatim). -/
theorem bohr_init_card_ge196 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) :
    (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).image
          (fun b => z0 + b)).card : ℝ) := by
  have hcard : ((bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).image
        (fun b => z0 + b)).card
      = (bohrSet Γ (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)).card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    exact add_left_cancel_iff.mp hab
  have h := pow_card_mul_le_card_bohrSet (Γ := Γ)
    (ρ := Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ)
    (Erdos787Analytic.Sub160AlignedIteration.rho0160_nonneg Γ)
    (le_trans (Erdos787Analytic.Sub160AlignedIteration.rho0160_le_one_div_42 Γ)
      (by norm_num))
  rw [ZMod.card p] at h
  rw [hcard]
  exact h

/-- Ambient density `α_T = |T|/p`. -/
noncomputable def Alpha196 {p : ℕ} (T : Finset (ZMod p)) : ℝ :=
  (T.card : ℝ) / (p : ℝ)

/-- Alt1 at `(Γ,T)` with parameter `α_T` (Sub186 verbatim). -/
def Alt1At196 {p : ℕ} [Fact p.Prime] (Γ : Finset (AddChar (ZMod p) ℂ))
    (T : Finset (ZMod p)) : Prop :=
  ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
      (107 * (Alpha196 T) / 256 - (Alpha196 T) / 4)
    ≤ ((P40 T : ℕ) : ℝ)

/-- Threshold Alt1 (Sub186 verbatim): `4 ≤ α_T|M|` ⇒ Alt1. -/
theorem alt1_of_threshold196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hthresh : 4 ≤ ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)) :
    ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 T : ℕ) : ℝ) := by
  refine Erdos787Analytic.Sub159AlignedTrichotomy.alt1_aligned159
    hAlign hdev0 hdev8 hsub hTne ?_ ?_
  · exact div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (Fact.out : p.Prime).pos.le)
  · intro ψ _hψ
    have h1 := norm_fourierCoeff_densityOfSubset_le_one hTne (ψ + ψ)
    linarith [h1, hthresh]

/-- Product lower bound `((210(d+1))^d)⁻¹ ≤ |M|·(|B|/p)` (Sub186). -/
theorem prod_inv_le196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)}
    (hdis : DissociatedSet Γ)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ)) :
    ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹
      ≤ ((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hMge : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h := Erdos787Analytic.Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated hdis
    exact_mod_cast h
  have hBp : ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
      ≤ (B.card : ℝ) / (p : ℝ) :=
    (le_div_iff₀ hpposR).mpr hBge
  have hρ5 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
      = (210 * ((Γ.card : ℝ) + 1))⁻¹ := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    have hk : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
    field_simp
    ring
  have hmul := mul_le_mul hMge hBp
    (pow_nonneg (div_nonneg hρpos.le (by norm_num)) _)
    (Nat.cast_nonneg _)
  have heq : (2 : ℝ) ^ Γ.card *
      ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
      = ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ := by
    have e1 : (2 : ℝ) ^ Γ.card *
        ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
        = ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5) ^ Γ.card := by
      have e2 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
          = 2 * ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) := by ring
      rw [e2, mul_pow]
    rw [e1, hρ5, inv_pow]
  rwa [heq] at hmul

/-- **Alt1 ⇒ weak β bound** (Sub186 `weak_of_alt1_186`, `Dalt196`). -/
theorem weak_of_alt1_196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (hdis : DissociatedSet Γ) (hTne : T.Nonempty) (hsub : T ⊆ B)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ))
    (hAlt1 : Alt1At196 Γ T) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card)
        * (p : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hBge
  have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ) :=
    div_nonneg htposR.le hBposR.le
  have hprodge := prod_inv_le196 hdis hBge
  have hDpos : (0 : ℝ) < Dalt196 Γ.card := Dalt196_pos _
  have hfirst : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      = ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ := by
    unfold Dalt196
    field_simp
  have hsecond : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹
      ≤ ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ))) :=
    mul_le_mul_of_nonneg_left hprodge
      (mul_nonneg (mul_nonneg (pow_nonneg htposR.le 2) hβnn) (by norm_num))
  have heqAlt : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) * (43 / 256)
        * (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))
      = ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4) := by
    have hBne : (B.card : ℝ) ≠ 0 := hBposR.ne'
    have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
    field_simp
    ring
  have hAlt1' : ((signedSpan108 Γ).card : ℝ) * (T.card : ℝ) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 T : ℕ) : ℝ) := hAlt1
  exact le_trans (by rw [hfirst]; exact hsecond) (le_trans heqAlt.le hAlt1')

/-- **Conversion bound** `(p/|B|)/Dalt196 ≤ (43/256)|M|`. -/
theorem pB_div_Dalt_le196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)}
    (hdis : DissociatedSet Γ)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ)) :
    ((p : ℝ) / (B.card : ℝ)) / Dalt196 Γ.card ≤
      (43 / 256) * ((signedSpan108 Γ).card : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card)
        * (p : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hBge
  have hprodge := prod_inv_le196 hdis hBge
  have hXpos : (0 : ℝ) < (210 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by positivity
  have hfirst : ((p : ℝ) / (B.card : ℝ)) / Dalt196 Γ.card
      = (43 / 256) * (((p : ℝ) / (B.card : ℝ)) *
          ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹) := by
    unfold Dalt196
    field_simp
  rw [hfirst]
  have hstep : ((p : ℝ) / (B.card : ℝ)) *
        ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹
      ≤ ((p : ℝ) / (B.card : ℝ)) *
        (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ))) :=
    mul_le_mul_of_nonneg_left hprodge
      (div_nonneg hpposR.le hBposR.le)
  have heq : ((p : ℝ) / (B.card : ℝ)) *
        (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))
      = ((signedSpan108 Γ).card : ℝ) := by
    have hBne : (B.card : ℝ) ≠ 0 := hBposR.ne'
    have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
    field_simp
  calc (43 / 256 : ℝ) * (((p : ℝ) / (B.card : ℝ)) *
          ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹)
      ≤ (43 / 256 : ℝ) * (((p : ℝ) / (B.card : ℝ)) *
          (((signedSpan108 Γ).card : ℝ) * ((B.card : ℝ) / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = (43 / 256) * ((signedSpan108 Γ).card : ℝ) := by rw [heq]

/-- Weak RHS in `p²α³` form: algebra identity. -/
theorem weakRHS_eq196 {p : ℕ} [Fact p.Prime] {T B : Finset (ZMod p)} {d : ℕ}
    (hTne : T.Nonempty) (hBpos : (0 : ℝ) < (B.card : ℝ)) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 d =
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3 *
        (((p : ℝ) / (B.card : ℝ)) / Dalt196 d) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hBne : (B.card : ℝ) ≠ 0 := hBpos.ne'
  have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
  have hDne : Dalt196 d ≠ 0 := (Dalt196_pos d).ne'
  field_simp

/-- Init package (Sub186 `InitPkg186` verbatim, `196` name). -/
def InitPkg196 {p : ℕ} [Fact p.Prime] (T0 : Finset (ZMod p))
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) : Prop :=
  DissociatedSet Γ0 ∧
  (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
    ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T0) γ‖) ∧
  (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
    ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset T0) χ‖ →
      χ ∈ signedSpan108 Γ0) ∧
  (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 ∧
  Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
    ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) ∧
  ((T0.card : ℝ) / (p : ℝ))
    ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ)
      / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ) ∧
  (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) ∧
  (T0.card : ℝ)
    * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
    ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ) ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b))
    ⊆ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b) ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) ⊆ T0 ∧
  (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).Nonempty

theorem init160_pkg196 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p), InitPkg196 T0 Γ0 z0 := by
  obtain ⟨Γ0, z0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    Erdos787Analytic.Sub160AlignedIteration.init160 hpodd hT0ne hα0le
  exact ⟨Γ0, z0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

set_option maxHeartbeats 1600000 in
/-- **Init disjunction at the actual `init160` pair, with `β>1/2` split**
(Sub186 trichotomy + the missing dense disjunct + `Alt1⇒weak`):
Alt1 ∨ `1/2<β_init` ∨ sector/spec-trigger ∨ half-trigger; moreover
`4≤α_init|M|⇒Alt1` and `Alt1⇒weak Dalt196 bound`. -/
theorem init160_disjunction196 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg196 T0 Γ0 z0 ∧
      ((Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))) ∨
        ((1 / 2 : ℝ) < (((T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ))) ∨
        (∃ ψ0 : AddChar (ZMod p) ℂ, ψ0 ∉ signedSpan108 Γ0 ∧
            Alpha196 (T0 ∩ (bohrSet Γ0
                (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))
              * ((signedSpan108 Γ0).card : ℝ) / 4
            < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
                (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b))) ψ0‖) ∨
        (∃ ψ : AddChar (ZMod p) ℂ, ψ ∉ signedSpan108 Γ0 ∧
            ψ + ψ ∈ signedSpan108 Γ0 ∧
            Alpha196 (T0 ∩ (bohrSet Γ0
                (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b))
              * ((signedSpan108 Γ0).card : ℝ) / 4
            < ‖Erdos787Analytic.fourierCoeff (Erdos787Analytic.densityOfSubset
                (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b))) (ψ + ψ)‖ ∧
            ((signedSpan108 Γ0).card : ℝ)
              * Alpha196 (T0 ∩ (bohrSet Γ0
                  (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)) < 4)) ∧
      (4 ≤ Alpha196 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))
          * ((signedSpan108 Γ0).card : ℝ) →
        Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b))) ∧
      (Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
            (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)) →
        (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) ^ 2
          * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
            / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
          / Dalt196 Γ0.card
        ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)) : ℕ) : ℝ)) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg196 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, hαle, _hfloor,
    hsubB, _hsubT, hne⟩ := hpkg
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < ((T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hαpos : (0 : ℝ) < Alpha196 (T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) := div_pos htposR hpposR
  have hαle12 : Alpha196 (T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) ≤ 1 / 2 := le_trans hαle hα0le
  have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
    (p := p) (Γ0 := Γ0) (z0 := z0)
  have hthreshAlt1 : 4 ≤ Alpha196 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) * ((signedSpan108 Γ0).card : ℝ) →
      Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) := by
    intro hthresh
    have h := alt1_of_threshold196 hAlign42 (by norm_num) (by norm_num)
      hsubB hne hthresh
    exact h
  have hAlt1weak : Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) →
      (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ) ^ 2
        * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)))
        / Dalt196 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)) : ℕ) : ℝ) :=
    fun hAlt1 => weak_of_alt1_196 hdis hne hsubB (bohr_init_card_ge196 Γ0 z0) hAlt1
  refine ⟨Γ0, z0, hpkg_keep, ?_, hthreshAlt1, hAlt1weak⟩
  by_cases hβle : (((T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)).card : ℝ)
      / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)).card : ℝ)) ≤ 1 / 2
  · obtain halt1 | hSec | hSpec | hHalf :=
      Erdos787Analytic.Sub159AlignedTrichotomy.sector_trichotomy159
        (Γ := Γ0) (dev := 1 / 42) (r := 1 / 4)
        (α0 := Alpha196 (T0 ∩ (bohrSet Γ0
          (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
          (fun b => z0 + b)))
        hdis hAlign42 (by norm_num) (by norm_num) hsubB hne
        (by norm_num) (by norm_num) hαpos hαle12 le_rfl hβle
    · exact Or.inl halt1
    · obtain ⟨ψ0, _T'', _B'', _z, hψ0, htrig, _⟩ := hSec
      exact Or.inr (Or.inr (Or.inl ⟨ψ0, hψ0, htrig⟩))
    · obtain ⟨ψ0, _T'', _B'', _z, hψ0, htrig, _⟩ := hSpec
      exact Or.inr (Or.inr (Or.inl ⟨ψ0, hψ0, htrig⟩))
    · obtain ⟨ψ, _B'', _T'', _z, _w, hψ, h2ψ, htrig, hMα4, _⟩ := hHalf
      exact Or.inr (Or.inr (Or.inr ⟨ψ, hψ, h2ψ, htrig, hMα4⟩))
  · exact Or.inr (Or.inl (not_le.mp hβle))

/-- `β ≤ 1` for any `T ⊆ B`. -/
theorem beta_le_one196 {p : ℕ} {T B : Finset (ZMod p)} (hsub : T ⊆ B)
    (hBpos : (0 : ℝ) < (B.card : ℝ)) :
    (T.card : ℝ) / (B.card : ℝ) ≤ 1 := by
  rw [div_le_one hBpos]
  exact_mod_cast Finset.card_le_card hsub

/-- **Dense case gap**: `β>1/2` gives
`α|M| > (1/2)(210(d+1))^{-d}`, and this lower bound is `≤1/2<4`:
density alone does not force the threshold `4≤α|M|`. -/
theorem beta_gt_half_gap196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (hdis : DissociatedSet Γ) (hTne : T.Nonempty) (hsub : T ⊆ B)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ))
    (hβ : (1 / 2 : ℝ) < (T.card : ℝ) / (B.card : ℝ)) :
    (1 / 2 : ℝ) * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ <
        ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∧
      (1 / 2 : ℝ) * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ ≤ 1 / 2 := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card)
        * (p : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hBge
  have hMge : (2 : ℝ) ^ Γ.card ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h := Erdos787Analytic.Sub110HMCard.two_pow_card_le_card_signedSpan108_of_dissociated hdis
    exact_mod_cast h
  have hMpos : (0 : ℝ) < ((signedSpan108 Γ).card : ℝ) := by
    have h0mem : (signedSpan108 Γ).card ≠ 0 :=
      (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
    exact_mod_cast Nat.pos_of_ne_zero h0mem
  have hBp : ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
      ≤ (B.card : ℝ) / (p : ℝ) :=
    (le_div_iff₀ hpposR).mpr hBge
  have hρ5 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
      = (210 * ((Γ.card : ℝ) + 1))⁻¹ := by
    unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
    have hk : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
    field_simp
    ring
  have heq : (2 : ℝ) ^ Γ.card *
      ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
      = ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ := by
    have e1 : (2 : ℝ) ^ Γ.card *
        ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card
        = ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5) ^ Γ.card := by
      have e2 : (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 5
          = 2 * ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) := by ring
      rw [e2, mul_pow]
    rw [e1, hρ5, inv_pow]
  have hρnn : (0 : ℝ) ≤ ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card :=
    pow_nonneg (div_nonneg hρpos.le (by norm_num)) _
  have h2powpos : (0 : ℝ) < (2 : ℝ) ^ Γ.card := by positivity
  have hstep1 : (1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card <
      ((T.card : ℝ) / (B.card : ℝ)) * ((signedSpan108 Γ).card : ℝ) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card
        ≤ (1 / 2 : ℝ) * ((signedSpan108 Γ).card : ℝ) :=
          mul_le_mul_of_nonneg_left hMge (by norm_num)
      _ < ((T.card : ℝ) / (B.card : ℝ)) * ((signedSpan108 Γ).card : ℝ) :=
          mul_lt_mul_of_pos_right hβ hMpos
  have hstep2 : ((1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card) *
        ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card <
      (((T.card : ℝ) / (B.card : ℝ)) * ((signedSpan108 Γ).card : ℝ)) *
        ((B.card : ℝ) / (p : ℝ)) := by
    have hle1 : ((1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card) *
          ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card ≤
        ((1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card) * ((B.card : ℝ) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hBp (mul_pos (by norm_num) h2powpos).le
    have hlt2 : ((1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card) * ((B.card : ℝ) / (p : ℝ)) <
        (((T.card : ℝ) / (B.card : ℝ)) * ((signedSpan108 Γ).card : ℝ)) *
          ((B.card : ℝ) / (p : ℝ)) :=
      mul_lt_mul_of_pos_right hstep1 (div_pos hBposR hpposR)
    exact lt_of_le_of_lt hle1 hlt2
  have heqα : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) =
      (((T.card : ℝ) / (B.card : ℝ)) * ((signedSpan108 Γ).card : ℝ)) *
        ((B.card : ℝ) / (p : ℝ)) := by
    have hBne : (B.card : ℝ) ≠ 0 := hBposR.ne'
    have hpne : (p : ℝ) ≠ 0 := hpposR.ne'
    field_simp
  have hbase1 : (1 : ℝ) ≤ (210 * ((Γ.card : ℝ) + 1)) ^ Γ.card := by
    have h1 : (1 : ℝ) ≤ 210 * ((Γ.card : ℝ) + 1) := by
      have hdnn : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact one_le_pow₀ h1
  refine ⟨?_, ?_⟩
  · rw [heqα]
    have e : (1 / 2 : ℝ) * ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ =
        ((1 / 2 : ℝ) * (2 : ℝ) ^ Γ.card) *
          ((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card := by
      rw [← heq]; ring
    rw [e]
    exact hstep2
  · have hinv : ((210 * ((Γ.card : ℝ) + 1)) ^ Γ.card)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hbase1
    linarith [hinv]

/-- Weak bound from `card_le_P40` iff `|T|·β ≤ Dalt`: the dense-case gap. -/
theorem weak_of_card_le196 {p : ℕ} [Fact p.Prime] {T B : Finset (ZMod p)} {d : ℕ}
    (hBpos : (0 : ℝ) < (B.card : ℝ))
    (h : (T.card : ℝ) * ((T.card : ℝ) / (B.card : ℝ)) ≤ Dalt196 d) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 d
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < Dalt196 d := Dalt196_pos d
  have htpos : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hle1 : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 d
      ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ hDpos]
    calc ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
        = (T.card : ℝ) * ((T.card : ℝ) * ((T.card : ℝ) / (B.card : ℝ))) := by ring
      _ ≤ (T.card : ℝ) * Dalt196 d :=
          mul_le_mul_of_nonneg_left h htpos
      _ = (T.card : ℝ) * Dalt196 d := rfl
  refine le_trans hle1 ?_
  exact_mod_cast card_le_P40 T

/-! ## Part C: main term over `M` minus trivial tail; half case -/

/-- Main term over `M` under alignment (copied from `alt1_aligned159`'s
`hmain`, Sub159): each `ψ∈M` contributes `≥(107/256)p²α³`. -/
theorem term108_re_ge196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty) :
    ∀ ψ ∈ signedSpan108 Γ,
      (107 : ℝ) / 256 * (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3 ≤
        (Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ).re := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαnn : (0 : ℝ) ≤ (T.card : ℝ) / (p : ℝ) :=
    div_nonneg htposR.le hpposR.le
  set α : ℝ := (T.card : ℝ) / (p : ℝ) with hαdef
  intro ψ hψ
  obtain ⟨φ, hφ1, hφdev⟩ := hAlign ψ hψ
  have hdevT : ∀ x ∈ T, ‖ψ x - φ‖ ≤ dev :=
    fun x hx => hφdev x (hsub hx)
  have hdev2T : ∀ x ∈ T, ‖(ψ + ψ) x - φ ^ 2‖ ≤ 2 * dev :=
    fun x hx => Erdos787Analytic.Sub159AlignedTrichotomy.norm_add_self_sub_sq_le159
      hφ1 (hdevT x hx)
  have hc1 := Erdos787Analytic.Sub159AlignedTrichotomy.norm_fourierCoeff_ind40_sub_alpha_conj_le159
    hdev0 hdevT (ψ := ψ) (φ := φ)
  have hc2 := Erdos787Analytic.Sub159AlignedTrichotomy.norm_fourierCoeff_ind40_sub_alpha_conj_le159
    (mul_nonneg (by norm_num) hdev0) hdev2T (ψ := ψ + ψ) (φ := φ ^ 2)
  have hAapprox : ‖(starRingEnd ℂ)
        (Erdos787Analytic.fourierCoeff (ind40 T) ψ) - (α : ℂ) * φ‖ ≤ α / 8 := by
    have heq : (starRingEnd ℂ) (Erdos787Analytic.fourierCoeff (ind40 T) ψ) -
          (α : ℂ) * φ =
        (starRingEnd ℂ) (Erdos787Analytic.fourierCoeff (ind40 T) ψ -
          (α : ℂ) * (starRingEnd ℂ) φ) := by
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [heq, Complex.norm_conj]
    refine le_trans hc1 ?_
    have hle : α * dev ≤ α * (1 / 8) :=
      mul_le_mul_of_nonneg_left hdev8 hαnn
    have heq' : α / 8 = α * (1 / 8) := by ring
    rw [heq']
    rw [hαdef] at hle ⊢
    exact hle
  have hBapprox : ‖Erdos787Analytic.fourierCoeff (ind40 T) (ψ + ψ) -
        (α : ℂ) * (starRingEnd ℂ) (φ ^ 2)‖ ≤ α / 4 := by
    refine le_trans hc2 ?_
    have hle : α * (2 * dev) ≤ α * (1 / 4) := by
      refine mul_le_mul_of_nonneg_left ?_ hαnn
      linarith [hdev8]
    have heq' : α / 4 = α * (1 / 4) := by ring
    rw [heq']
    rw [hαdef] at hle ⊢
    exact hle
  have hre := Erdos787Analytic.Sub159AlignedTrichotomy.re_mul_sq_ge_of_aligned_approx159
    hφ1 hαnn hAapprox hBapprox
  have htermre : (Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ).re =
      (p : ℝ) ^ 2 * (((starRingEnd ℂ)
        (Erdos787Analytic.fourierCoeff (ind40 T) ψ)) ^ 2 *
        Erdos787Analytic.fourierCoeff (ind40 T) (ψ + ψ)).re := by
    have hpcast : ((p : ℂ) ^ 2) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have heq : Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ =
        (((p : ℝ) ^ 2 : ℝ) : ℂ) *
        (((starRingEnd ℂ) (Erdos787Analytic.fourierCoeff (ind40 T) ψ)) ^ 2 *
          Erdos787Analytic.fourierCoeff (ind40 T) (ψ + ψ)) := by
      unfold Erdos787Analytic.Sub108LocalizedGamma.term108
      rw [hpcast, mul_assoc]
    rw [heq, Complex.re_ofReal_mul]
  rw [htermre]
  have hmul := mul_le_mul_of_nonneg_left hre
    (pow_nonneg (Nat.cast_nonneg (p : ℕ)) 2 : (0 : ℝ) ≤ (p : ℝ) ^ 2)
  linarith [hmul]

/-- **Main over `M` minus trivial tail** (no uniformity):
`P40 T ≥ |M|(107/256)p²α³ − p²α²`. -/
theorem main_over_M196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty) :
    ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3) -
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 ≤ ((P40 T : ℕ) : ℝ) := by
  classical
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  set α : ℝ := (T.card : ℝ) / (p : ℝ) with hαdef
  have hαnn : (0 : ℝ) ≤ α := div_nonneg htposR.le hpposR.le
  have hU : ∀ ψ ∉ signedSpan108 Γ,
      ‖Erdos787Analytic.fourierCoeff (ind40 T) (ψ + ψ)‖ ≤ α := by
    intro ψ _hψ
    rw [Erdos787Analytic.Sub146SectorSpec.norm_ind40_eq_alpha_mul146 hTne (ψ + ψ)]
    have h1 := norm_fourierCoeff_densityOfSubset_le_one hTne (ψ + ψ)
    calc α * ‖Erdos787Analytic.fourierCoeff (densityOfSubset T) (ψ + ψ)‖
        ≤ α * 1 := mul_le_mul_of_nonneg_left h1 hαnn
      _ = α := mul_one _
  have hmain := term108_re_ge196 hAlign hdev0 hdev8 hsub hTne
  have hbound := Erdos787Analytic.Sub159AlignedTrichotomy.P40_ge_main_sub_tail159
    (T := T) (M := signedSpan108 Γ) (U := α) hαnn hU hmain
  have heq : (p : ℝ) ^ 2 * α * α = (p : ℝ) ^ 2 * α ^ 2 := by ring
  rw [heq] at hbound
  rw [hαdef] at hbound ⊢
  exact hbound

/-- **Exact deficit identity**: weak RHS minus main-minus-tail lower bound. -/
theorem weak_minus_mainLB196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T B : Finset (ZMod p)} {d : ℕ}
    (hTne : T.Nonempty) (hBpos : (0 : ℝ) < (B.card : ℝ)) :
    (((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 d) -
        (((signedSpan108 Γ).card : ℝ) *
            ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3) -
          (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2) =
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 *
        (1 + ((T.card : ℝ) / (p : ℝ)) * (((p : ℝ) / (B.card : ℝ)) / Dalt196 d) -
          107 * ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 256) := by
  rw [weakRHS_eq196 hTne hBpos]
  ring

/-- Main-minus-tail lower bound is negative when `α|M| < 256/107`. -/
theorem mainLB_neg196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T B : Finset (ZMod p)}
    (hTne : T.Nonempty) (hBpos : (0 : ℝ) < (B.card : ℝ)) {d : ℕ}
    (hcond : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) < 256 / 107) :
    ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3) -
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 <
    (((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 d) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hfact : ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3) -
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 =
      (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 *
        (107 * ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 256 - 1) := by
    ring
  have hneg : (107 : ℝ) * ((T.card : ℝ) / (p : ℝ)) *
      ((signedSpan108 Γ).card : ℝ) / 256 - 1 < 0 := by
    have h1 : (107 : ℝ) * (((T.card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ)) / 256 < 1 := by
      have hmul := mul_lt_mul_of_pos_left hcond (show (0:ℝ) < 107 by norm_num)
      have heq : (107 : ℝ) * (256 / 107) = 256 := by norm_num
      rw [heq] at hmul
      have h2 : (107 : ℝ) * (((T.card : ℝ) / (p : ℝ)) *
          ((signedSpan108 Γ).card : ℝ)) / 256 =
          ((107 : ℝ) * (((T.card : ℝ) / (p : ℝ)) *
            ((signedSpan108 Γ).card : ℝ))) / 256 := rfl
      rw [h2]
      exact (div_lt_one (by norm_num)).mpr hmul
    have heq2 : (107 : ℝ) * ((T.card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ) / 256 =
        (107 : ℝ) * (((T.card : ℝ) / (p : ℝ)) *
          ((signedSpan108 Γ).card : ℝ)) / 256 := by ring
    rw [heq2]
    linarith [h1]
  have hposfac : (0 : ℝ) < (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 := by positivity
  have hweaknn : (0 : ℝ) ≤ (((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) /
      Dalt196 d) := by
    have hDpos : (0 : ℝ) < Dalt196 d := Dalt196_pos d
    positivity
  rw [hfact]
  have hlt0 : (p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 2 *
      (107 * ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 256 - 1) < 0 :=
    mul_neg_of_pos_of_neg hposfac hneg
  exact lt_of_lt_of_le hlt0 hweaknn

/-- **Threshold via main-minus-tail** (breakeven at `α|M|=4`): main over `M`
minus trivial tail already gives the weak bound when `4≤α|M|`. -/
theorem weak_of_threshold_via_main196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    (hdis : DissociatedSet Γ)
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card) * (p : ℝ)
      ≤ (B.card : ℝ))
    (hthresh : 4 ≤ ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ)) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hρpos : (0 : ℝ) < Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ :=
    Erdos787Analytic.Sub160AlignedIteration.rho0160_pos Γ
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10) ^ Γ.card)
        * (p : ℝ) := by positivity
    exact lt_of_lt_of_le hpos hBge
  set α : ℝ := (T.card : ℝ) / (p : ℝ) with hαdef
  have hmainLB := main_over_M196 hAlign hdev0 hdev8 hsub hTne
  have hq := pB_div_Dalt_le196 hdis hBge
  have hnn1 : (0 : ℝ) ≤ (p : ℝ) ^ 2 * α ^ 3 := by positivity
  have h1 : (p : ℝ) ^ 2 * α ^ 3 * (((p : ℝ) / (B.card : ℝ)) / Dalt196 Γ.card) ≤
      (p : ℝ) ^ 2 * α ^ 3 * ((43 / 256) * ((signedSpan108 Γ).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hq hnn1
  have hαM4 : (1 : ℝ) ≤ α * ((signedSpan108 Γ).card : ℝ) / 4 := by
    rw [hαdef]; linarith [hthresh]
  have hnn2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 * α ^ 2 *
      (α * ((signedSpan108 Γ).card : ℝ) / 4 - 1) := by
    refine mul_nonneg (by positivity) ?_
    linarith [hαM4]
  have heq : ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * α ^ 3) -
      (p : ℝ) ^ 2 * α ^ 2 -
      ((p : ℝ) ^ 2 * α ^ 3 * ((43 / 256) * ((signedSpan108 Γ).card : ℝ))) =
      (p : ℝ) ^ 2 * α ^ 2 * (α * ((signedSpan108 Γ).card : ℝ) / 4 - 1) := by ring
  have h2 : (p : ℝ) ^ 2 * α ^ 3 * ((43 / 256) * ((signedSpan108 Γ).card : ℝ)) ≤
      ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * α ^ 3) - (p : ℝ) ^ 2 * α ^ 2 := by
    linarith [hnn2, heq.le]
  rw [weakRHS_eq196 hTne hBpos]
  have hmainLB' : ((signedSpan108 Γ).card : ℝ) *
        ((107 : ℝ) / 256 * (p : ℝ) ^ 2 * α ^ 3) - (p : ℝ) ^ 2 * α ^ 2 ≤
      ((P40 T : ℕ) : ℝ) := hmainLB
  exact le_trans h1 (le_trans h2 hmainLB')

/-- Aligned characters have large `μ̂_T`: `1−dev ≤ ‖μ̂_T χ‖` for `χ∈M`. -/
theorem muHat_ge_of_align196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {T B : Finset (ZMod p)}
    {χ : AddChar (ZMod p) ℂ}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hχ : χ ∈ signedSpan108 Γ) :
    1 - dev ≤ ‖fourierCoeff (densityOfSubset T) χ‖ := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  set α : ℝ := (T.card : ℝ) / (p : ℝ) with hαdef
  have hαpos : (0 : ℝ) < α := div_pos htposR hpposR
  obtain ⟨φ, hφ1, hφdev⟩ := hAlign χ hχ
  have hdevT : ∀ x ∈ T, ‖χ x - φ‖ ≤ dev :=
    fun x hx => hφdev x (hsub hx)
  have hc := Erdos787Analytic.Sub159AlignedTrichotomy.norm_fourierCoeff_ind40_sub_alpha_conj_le159
    hdev0 hdevT (ψ := χ) (φ := φ)
  have hnormeq := Erdos787Analytic.Sub146SectorSpec.norm_ind40_eq_alpha_mul146 hTne χ
  have hnormφ : ‖(α : ℂ) * (starRingEnd ℂ) φ‖ = α := by
    rw [norm_mul, Complex.norm_conj, hφ1, mul_one]
    simp [Complex.norm_real, abs_of_pos hαpos]
  have htri : α ≤ α * ‖fourierCoeff (densityOfSubset T) χ‖ + α * dev := by
    have hle : ‖(α : ℂ) * (starRingEnd ℂ) φ‖ ≤
        ‖fourierCoeff (ind40 T) χ‖ +
          ‖fourierCoeff (ind40 T) χ -
            (α : ℂ) * (starRingEnd ℂ) φ‖ := by
      have hsub' := norm_sub_le (fourierCoeff (ind40 T) χ)
        (fourierCoeff (ind40 T) χ - (α : ℂ) * (starRingEnd ℂ) φ)
      have heq3 : fourierCoeff (ind40 T) χ -
            (fourierCoeff (ind40 T) χ - (α : ℂ) * (starRingEnd ℂ) φ) =
          (α : ℂ) * (starRingEnd ℂ) φ := by ring
      rwa [heq3] at hsub'
    rw [hnormφ] at hle
    have hc' : ‖fourierCoeff (ind40 T) χ -
        (α : ℂ) * (starRingEnd ℂ) φ‖ ≤ α * dev := hc
    rw [hnormeq] at hle
    have hαeq : ((T.card : ℝ) / (p : ℝ)) = α := rfl
    rw [hαeq] at hle
    linarith [hle, hc']
  have hcancel : (1 : ℝ) ≤ ‖fourierCoeff (densityOfSubset T) χ‖ + dev := by
    by_contra hcon
    push_neg at hcon
    have hlt : α * (‖fourierCoeff (densityOfSubset T) χ‖ + dev) < α * 1 :=
      mul_lt_mul_of_pos_left hcon hαpos
    have heq : α * (‖fourierCoeff (densityOfSubset T) χ‖ + dev) =
        α * ‖fourierCoeff (densityOfSubset T) χ‖ + α * dev := by ring
    rw [heq] at hlt
    linarith [htri, hlt]
  linarith [hcancel]

/-- **Half non-uniformity**: if `ψ+ψ∈M` and `α|M|<82/21` (dev `1/42`),
uniformity at `α` fails at `ψ`; indeed `‖μ̂_T(ψ+ψ)‖≥41/42`. -/
theorem half_uniformity_fails196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T B : Finset (ZMod p)}
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 42) Γ B)
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ∉ signedSpan108 Γ)
    (h2ψ : ψ + ψ ∈ signedSpan108 Γ)
    (hq : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) < 82 / 21) :
    ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
      ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ∧
    ¬ (∀ ψ' ∉ signedSpan108 Γ,
      ‖fourierCoeff (densityOfSubset T) (ψ' + ψ')‖ ≤
        ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4) := by
  have hge := muHat_ge_of_align196 hAlign (by norm_num) hsub hTne h2ψ
  have htrig : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
      ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ := by
    have h41 : ((T.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
        41 / 42 := by linarith [hq]
    have hge' : (41 : ℝ) / 42 ≤ ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ := by
      linarith [hge]
    exact lt_of_lt_of_le h41 hge'
  refine ⟨htrig, fun hunif => ?_⟩
  exact absurd (hunif ψ hψ) (not_le.mpr htrig)

/-- A single Fourier term has no controlled sign:
`(term108 ψ).re ≥ −p²α³` for every `ψ`. -/
theorem half_term_re196 {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hTne : T.Nonempty) (ψ : AddChar (ZMod p) ℂ) :
    -((p : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) ^ 3) ≤
      (Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ).re := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  set α : ℝ := (T.card : ℝ) / (p : ℝ) with hαdef
  have hαnn : (0 : ℝ) ≤ α := div_nonneg htposR.le hpposR.le
  have hcle : ∀ χ : AddChar (ZMod p) ℂ,
      ‖fourierCoeff (ind40 T) χ‖ ≤ α := by
    intro χ
    rw [Erdos787Analytic.Sub146SectorSpec.norm_ind40_eq_alpha_mul146 hTne χ]
    have h1 := norm_fourierCoeff_densityOfSubset_le_one hTne χ
    calc ((T.card : ℝ) / (p : ℝ)) *
          ‖fourierCoeff (densityOfSubset T) χ‖
        ≤ ((T.card : ℝ) / (p : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 hαnn
      _ = α := by rw [hαdef]; ring
  have hnormle : ‖Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ‖ ≤
      (p : ℝ) ^ 2 * α ^ 3 := by
    have h1 : ‖fourierCoeff (ind40 T) ψ‖ ≤ α := hcle ψ
    have h2 : ‖fourierCoeff (ind40 T) (ψ + ψ)‖ ≤ α := hcle (ψ + ψ)
    unfold Erdos787Analytic.Sub108LocalizedGamma.term108
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    have hpnorm : ‖((p : ℂ))‖ = (p : ℝ) := by simp
    rw [hpnorm]
    have hnn : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
    calc (p : ℝ) ^ 2 * ‖fourierCoeff (ind40 T) ψ‖ ^ 2 *
          ‖fourierCoeff (ind40 T) (ψ + ψ)‖
        ≤ (p : ℝ) ^ 2 * α ^ 2 * α := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) h1 2) hnn) h2
            (norm_nonneg _) (by positivity)
      _ = (p : ℝ) ^ 2 * α ^ 3 := by ring
  have hre := Complex.abs_re_le_norm
    (Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ)
  have hneg : -‖Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ‖ ≤
      (Erdos787Analytic.Sub108LocalizedGamma.term108 T ψ).re :=
    (abs_le.mp hre).1
  rw [hαdef] at hnormle
  linarith [hneg, hnormle]

/-! ## Part D: iteration162 routes at the init pair -/

/-- `1000(ℓ+1)² ≤ E162 ℓ` for `ℓ≥1`. -/
theorem D_le_E162196 {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) :
    1000 * (ℓ + 1) ^ 2 ≤ Erdos787Analytic.Sub168Iteration162.E162 ℓ := by
  rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
  unfold Erdos787Analytic.Sub161HstepDischarge.E161
    Erdos787Analytic.Sub161HstepDischarge.Loss161
  have hsq : (4 : ℝ) ≤ (ℓ + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ ℓ + 1 by linarith) 2
    norm_num at h
    exact h
  have hmul : (4 : ℝ) * (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 2 * (ℓ + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  nlinarith [hmul, hℓ1]

/-- `3·1000(ℓ+1)² + ℓ ≤ E162 ℓ` for `ℓ≥1` (for `alt1_stop161`). -/
theorem threeD_add_le_E162196 {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) :
    3 * (1000 * (ℓ + 1) ^ 2) + ℓ ≤
      Erdos787Analytic.Sub168Iteration162.E162 ℓ := by
  rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
  unfold Erdos787Analytic.Sub161HstepDischarge.E161
    Erdos787Analytic.Sub161HstepDischarge.Loss161
  have hsq : (4 : ℝ) ≤ (ℓ + 1) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ ℓ + 1 by linarith) 2
    norm_num at h
    exact h
  have hmul : (4 : ℝ) * (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 2 * (ℓ + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  nlinarith [hmul, hℓ1]

/-- **Second disjunct is always available** from the init floor
(`second_stop161` at `T_init`): `|T0|exp(−E162 ℓ) ≤ P40 T0`. Hence
iteration162's second disjunct carries no information beyond the floor,
and hp1 needs first∨weak, not second. -/
theorem second_always196 {p : ℕ} [Fact p.Prime]
    {T0 Tinit : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hsubT : Tinit ⊆ T0)
    (hfloor : (T0.card : ℝ) *
        Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ)) :
    (T0.card : ℝ) *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)))
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hℓ1 : (1 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  exact Erdos787Analytic.Sub161HstepDischarge.second_stop161 hsubT hfloor
    (D_le_E162196 hℓ1)

/-- **Alt1a at init ⇒ first form**: corrected Alt1 with `64α0≤75α_init`
converts (`eight_le_of_corrected161`+`alt1_stop161`) to iteration162's
first disjunct at `T0`. -/
theorem first_of_alt1a196 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 Tinit : Finset (ZMod p)}
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hsubT : Tinit ⊆ T0)
    (hfloor : (T0.card : ℝ) *
        Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (haltcorr : ((signedSpan108 Γ).card : ℝ) * (Tinit.card : ℝ) ^ 2 *
        (107 * ((Tinit.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 Tinit : ℕ) : ℝ))
    (h64 : 64 * ((T0.card : ℝ) / (p : ℝ)) ≤ 75 * ((Tinit.card : ℝ) / (p : ℝ))) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have htposR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hℓ1 : (1 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  have hα0eq : ((T0.card : ℝ) / (p : ℝ)) =
      2 * Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
    have hℓdef : Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 =
        Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
    have hexpℓ : Real.exp (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) =
        2 / ((T0.card : ℝ) / (p : ℝ)) := by
      rw [hℓdef]
      exact Real.exp_log (div_pos (by norm_num) hαpos)
    have hhalf : ((T0.card : ℝ) / (p : ℝ)) / 2 =
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h0mem : (signedSpan108 Γ).card ≠ 0 :=
      (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
  have h8 : (Tinit.card : ℝ) ^ 2 * ((Tinit.card : ℝ) / (p : ℝ)) / 8
      ≤ ((P40 Tinit : ℕ) : ℝ) :=
    Erdos787Analytic.Sub161HstepDischarge.eight_le_of_corrected161 hM1 h64 haltcorr
  exact Erdos787Analytic.Sub161HstepDischarge.alt1_stop161 hsubT hα0eq hfloor
    (threeD_add_le_E162196 hℓ1) h8

set_option maxHeartbeats 1600000 in
/-- **Initial `hstep161` classification at the init pair** (the α0_orig
step that `iteration162`'s fuel induction applies first, Sub168:507-509):
Alt1a (corrected) ∨ Alt1b (small-α) ∨ Sector ∨ Spec ∨ Half successor
data, at `Γ=Γ0`, `dev=1/42`, `α0=|T0|/p`. Sector/spec/half are thus
absorbed as successor steps inside `iteration162`; they do not by
themselves give hp1's first disjunct (cf. `first_of_alt1a196`). -/
theorem init_step196 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      InitPkg196 T0 Γ0 z0 ∧
      ∀ {B T : Finset (ZMod p)},
        B = (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b) →
        T = T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b) →
        ((T.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 →
        ((((signedSpan108 Γ0).card : ℝ) * (T.card : ℝ) ^ 2 *
            (107 * ((T.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4) ≤
          ((P40 T : ℕ) : ℝ))
        ∨ (((T.card : ℝ) / (p : ℝ)) ≤ 64 * ((T0.card : ℝ) / (p : ℝ)) / 75 ∧
            (T.card : ℝ) ≤ ((P40 T : ℕ) : ℝ))
        ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
            ψ0 ∉ signedSpan108 Γ0 ∧
            ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) / 4 <
              ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
            ‖fourierCoeff (densityOfSubset B) ψ0‖ ≤
              ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4 ∧
            B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2)) ∧
            T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2)) ∧
            T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
            ((T.card : ℝ) / (B.card : ℝ)) *
                (1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 16)
              ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
            ((T.card : ℝ) / (B.card : ℝ)) *
                (1 + (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ)) / 64)
              ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
            (T.card : ℝ) *
                ‖fourierCoeff (densityOfSubset T) ψ0‖ *
                (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2) / 256
              ≤ (B''.card : ℝ) ∧
            ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) * ((T0.card : ℝ) / (p : ℝ))
                * (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2) / 1024
              ≤ (B''.card : ℝ) ∧
            ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
            Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 (insert ψ0 Γ0) B'' ∧
            DissociatedSet (insert ψ0 Γ0))
        ∨ (∃ (ψ0 : AddChar (ZMod p) ℂ) (T'' B'' : Finset (ZMod p)) (z : ZMod p),
            ψ0 ∉ signedSpan108 Γ0 ∧
            ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) / 4 <
              ‖fourierCoeff (densityOfSubset T) ψ0‖ ∧
            (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ)) / 16 <
              ‖fourierCoeff (densityOfSubset B) ψ0‖ ∧
            ((1 / 8 : ℝ) < ‖fourierCoeff (densityOfSubset B) ψ0‖ ∨
              ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) < 2) ∧
            ψ0 ∈ Erdos787Analytic.Sub146SectorSpec.spec146 B
              (((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) / 16) ∧
            B'' = B.filter (fun y => z - y ∈ bohrSet {ψ0}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2)) ∧
            T'' = T.filter (fun y => z - y ∈ bohrSet {ψ0}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2)) ∧
            T'' ⊆ T ∧ B'' ⊆ B ∧ T'' ⊆ B'' ∧
            ((T.card : ℝ) / (B.card : ℝ)) *
                ((1 + ‖fourierCoeff (densityOfSubset T) ψ0‖ / 4) /
                  (1 + ‖fourierCoeff (densityOfSubset B) ψ0‖))
              ≤ (T''.card : ℝ) / (B''.card : ℝ) ∧
            (((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (T.card : ℝ) *
                ‖fourierCoeff (densityOfSubset T) ψ0‖ *
                (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2) / 256
              ≤ (B''.card : ℝ) ∧
            ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
            Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 (insert ψ0 Γ0) B'' ∧
            DissociatedSet (insert ψ0 Γ0))
        ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B'' T'' : Finset (ZMod p)) (z : ZMod p) (w : ℂ),
            ψ ∉ signedSpan108 Γ0 ∧ ψ + ψ ∈ signedSpan108 Γ0 ∧
            ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) / 4 <
              ‖fourierCoeff (densityOfSubset T) (ψ + ψ)‖ ∧
            ((signedSpan108 Γ0).card : ℝ) * ((T.card : ℝ) / (p : ℝ)) < 4 ∧
            ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ0).card : ℝ) < 4 ∧
            ‖w‖ = 1 ∧
            B'' ⊆ B ∧ T'' ⊆ T ∧ T'' ⊆ B'' ∧
            (B'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2))) ∧
            (T'' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ}
              (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2))) ∧
            (((∀ y ∈ B'', ‖ψ y - w‖ ≤ 1 / 42) ∧
                (∀ y ∈ B'', (7 : ℝ) / 8 ≤ ((starRingEnd ℂ) w * ψ y).re)) ∨
              ((∀ y ∈ B'', ‖ψ y + w‖ ≤ 1 / 42) ∧
                (∀ y ∈ B'', ((starRingEnd ℂ) w * ψ y).re ≤ -7 / 8))) ∧
            (((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
            (((T.card : ℝ) / (B.card : ℝ)) *
                ((7 / 8 + |(∑ x ∈ T, ((starRingEnd ℂ) w * ψ x).re) / (T.card : ℝ)|) / 4)
              ≤ (T''.card : ℝ) / (B''.card : ℝ)) ∧
            ((T.card : ℝ) *
                (Erdos787Analytic.Sub160AlignedIteration.radius160 Γ0 Γ0 / 2) / 1024
              ≤ (B''.card : ℝ)) ∧
            ((P40 T'' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
            Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 (insert ψ Γ0) B'' ∧
            DissociatedSet (insert ψ Γ0))) := by
  obtain ⟨Γ0, z0, hpkg⟩ := init160_pkg196 hpodd hT0ne hα0le
  have hpkg_keep := hpkg
  obtain ⟨hdis, _hspec, _hspan, _hcardle, _halign160, _hβ, _hαle, _hfloor,
    hsubB, hsubT, hne⟩ := hpkg
  have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
    (p := p) (Γ0 := Γ0) (z0 := z0)
  refine ⟨Γ0, z0, hpkg_keep, ?_⟩
  intro B T hBeq hTeq hβle
  subst hBeq
  subst hTeq
  exact Erdos787Analytic.Sub161HstepDischarge.hstep161_discharge hpodd Γ0 Γ0
    _ _ T0 (1 / 42) hdis (Finset.Subset.refl Γ0) (by norm_num)
    (by rw [Erdos787Analytic.Sub161HstepDischarge.devBound161_self])
    hAlign42 hsubB hsubT hne hβle hα0le

/-! ## Part E: precise downstream disjunction and hp1 transport -/

/-- **Weak init bound for all component tuples** (`InitWeak196`):
Sub192/Sub186 `InitMid167Weak186` conclusion (`Dalt196`), components
(1)–(11)+(5′) as hypotheses. -/
def InitWeak196 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt196 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)

/-- **Precise downstream disjunction** (`InitFirstOrWeak196`): at every
component tuple, iteration162's first form at `T0` **∨** the weak init
bound. This is exactly what `hp1_prime169_from_init_weak` consumes
(second-disjunct branch only; §1 trace). -/
def InitFirstOrWeak196 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    (((T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ)) ∨
    ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt196 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)))

/-- `InitWeak196 ⇒ InitFirstOrWeak196` (right disjunct). -/
theorem initFirstOrWeak196_of_initWeak196 (hW : InitWeak196) :
    InitFirstOrWeak196 := by
  intro p _inst Γ0 z0 T0 hpodd hT0ne hα0le hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne
  exact Or.inr (hW Γ0 z0 T0 hpodd hT0ne hα0le hdis hspec hspan hcardle
    hcentre hphase hβ hαinit hfloor hsubB hsubT0 hne)

/-- Threshold ⇒ `InitFirstOrWeak196` at a component tuple (via Alt1⇒weak). -/
theorem firstOrWeak196_of_threshold {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p) (T0 : Finset (ZMod p))
    (_hpodd : Odd p) (_hT0ne : T0.Nonempty)
    (_hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hdis : DissociatedSet Γ0)
    (_hspec : ∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖)
    (_hspan : ∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0)
    (_hcardle : (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
    (_hcentre : Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)))
    (hphase : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)))
    (_hβ : ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ))
    (_hαinit : (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)))
    (_hfloor : (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ))
    (hsubB : (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)))
    (_hsubT0 : (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0)
    (hne : (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty)
    (hthresh : 4 ≤ Alpha196 (T0 ∩ (bohrSet Γ0
        (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b))
        * ((signedSpan108 Γ0).card : ℝ)) :
    (((T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ)) ∨
    ((((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt196 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ))) := by
  refine Or.inr ?_
  have hAlt1 : Alt1At196 Γ0 (T0 ∩ (bohrSet Γ0
      (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image
      (fun b => z0 + b)) :=
    alt1_of_threshold196 hphase (by norm_num) (le_refl _) hsubB hne hthresh
  exact weak_of_alt1_196 hdis hne hsubB (bohr_init_card_ge196 Γ0 z0) hAlt1

set_option maxHeartbeats 1600000 in
/-- **`hp1_prime169_from_first_or_weak196`**: Sub192's
`hp1_prime169_from_init_weak` proof verbatim, except the hypothesis is
the precise downstream disjunction `InitFirstOrWeak196` (first form ∨
weak init bound) instead of `InitMid167Weak186`: the first disjunct is
closed by `hp1_first_363k_166` in the second-branch case split, the weak
disjunct by Sub192's exponent-budget arithmetic. -/
theorem hp1_prime169_from_first_or_weak196 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hFW : InitFirstOrWeak196) {T : Finset (ZMod p)} (hTne : T.Nonempty)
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
  · have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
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
    obtain ⟨Γ0, z0, hΓdis, hspec, hmax, hΓ0le, hAlign160, hβinit,
      hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169 (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hiter := Sub168Iteration162.iteration162 hpodd hΓdis hTne hα0le
      hΓ0le (by norm_num : (0 : ℝ) ≤ 1 / 42) (le_refl _)
      hAlign42 hTinitB hTinitT0 hTinitne hβinit hInitFloor
    have hEbudget := Sub168Iteration162.budget162 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le
    rcases hiter with hfirst | _hsecond
    · exact Sub166AssemblyScale.hp1_first_363k_166 hfirst hEbudget
    · -- Second disjunct: first∨weak at the init pair (precise disjunction).
      obtain hfirst2 | hMid := hFW Γ0 z0 T hpodd hTne hα0le hΓdis hspec hmax
        hΓ0le hAlign160 hAlign8 hβinit hαinit hInitFloor hTinitB hTinitT0
        hTinitne
      · exact Sub166AssemblyScale.hp1_first_363k_166 hfirst2 hEbudget
      · have hPmono : ((P40 (T ∩ (bohrSet Γ0
              (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)
            ≤ ((P40 T : ℕ) : ℝ) := by
          exact_mod_cast P40_mono hTinitT0
        have hℓ1 : (1 : ℝ) ≤ Sub160AlignedIteration.ℓ160 T :=
          Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
            hαpos hα0le
        have hDpos192 : (0 : ℝ) < Dalt196 Γ0.card := Dalt196_pos Γ0.card
        have hlogDalt8 : Real.log (Dalt196 Γ0.card / 8)
            ≤ 75 * (Sub160AlignedIteration.ℓ160 T) ^ 2 := by
          have hle1 : Real.log (Dalt196 Γ0.card / 8)
              ≤ Real.log (Dalt196 Γ0.card) :=
            Real.log_le_log (div_pos hDpos192 (by norm_num)) (by linarith [hDpos192])
          have hle2 := log_Dalt196_le hℓ1 hΓ0le
          linarith [hle1, hle2]
        have hXle : 2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + Real.log (Dalt196 Γ0.card / 8) ≤ 363 * (kf : ℝ) := by
          have hstrong := budget161_strong_weak196 hk88 hk2R hMdbl1 hlogMdbl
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
          have hterm : Real.log (Dalt196 Γ0.card / 8)
              ≤ 75 * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 2 := by
            have hℓeq2 : Sub160AlignedIteration.ℓ160 T
                = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
            rw [← hℓeq2]
            exact hlogDalt8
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
        have hDeq : (Dalt196 Γ0.card / 8)
            = Real.exp (Real.log (Dalt196 Γ0.card / 8)) :=
          (Real.exp_log (div_pos hDpos192 (by norm_num))).symm
        have hβnn : (0 : ℝ) ≤ ((T ∩ (bohrSet Γ0
              (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
            / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) :=
          le_trans hαpos.le hβinit
        have hexp363ge : Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + Real.log (Dalt196 Γ0.card / 8))
            ≤ Real.exp (363 * (kf : ℝ)) := Real.exp_le_exp.mpr hXle
        have hinner : (T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)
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
                + Real.log (Dalt196 Γ0.card / 8))
              = Real.exp (Real.log (Dalt196 Γ0.card / 8)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc (T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)
              = ((T.card : ℝ) ^ 2
                  * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
                  * Real.exp (-(Sub160AlignedIteration.ℓ160 T)))
                * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                  + Sub160AlignedIteration.ℓ160 T
                  + Real.log (Dalt196 Γ0.card / 8)) := by
                conv_lhs => rw [hDeq]
                rw [← eexp]; ring
            _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ) ^ 2
                  * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                      (fun b => z0 + b)).card : ℝ)
                    / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                        (fun b => z0 + b)).card : ℝ)))
                * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                  + Sub160AlignedIteration.ℓ160 T
                  + Real.log (Dalt196 Γ0.card / 8)) :=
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
        rw [div_le_div_iff₀ (by positivity) (Dalt196_pos Γ0.card)]
        calc (T.card : ℝ) ^ 2 * Dalt196 Γ0.card
            = 8 * ((T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)) := by ring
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

/-- hp1 from `InitWeak196` (Sub192's conclusion, via first-or-weak). -/
theorem hp1_prime169_from_initWeak196 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hW : InitWeak196) {T : Finset (ZMod p)} (hTne : T.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (p : ℝ)) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 T : ℕ) : ℝ) :=
  hp1_prime169_from_first_or_weak196 (initFirstOrWeak196_of_initWeak196 hW)
    hTne hk88 hk2 hα0le hαfloor

end Erdos787Analytic.Sub196InitCases

#print axioms Erdos787Analytic.Sub196InitCases.log_Dalt196_le
#print axioms Erdos787Analytic.Sub196InitCases.budget161_strong_weak196
#print axioms Erdos787Analytic.Sub196InitCases.muHat_inter_eq196
#print axioms Erdos787Analytic.Sub196InitCases.norm_muHat_inter_le196
#print axioms Erdos787Analytic.Sub196InitCases.sector_trigger_necessary196
#print axioms Erdos787Analytic.Sub196InitCases.weak_of_alt1_196
#print axioms Erdos787Analytic.Sub196InitCases.pB_div_Dalt_le196
#print axioms Erdos787Analytic.Sub196InitCases.init160_disjunction196
#print axioms Erdos787Analytic.Sub196InitCases.beta_gt_half_gap196
#print axioms Erdos787Analytic.Sub196InitCases.main_over_M196
#print axioms Erdos787Analytic.Sub196InitCases.weak_minus_mainLB196
#print axioms Erdos787Analytic.Sub196InitCases.mainLB_neg196
#print axioms Erdos787Analytic.Sub196InitCases.weak_of_threshold_via_main196
#print axioms Erdos787Analytic.Sub196InitCases.muHat_ge_of_align196
#print axioms Erdos787Analytic.Sub196InitCases.half_uniformity_fails196
#print axioms Erdos787Analytic.Sub196InitCases.half_term_re196
#print axioms Erdos787Analytic.Sub196InitCases.second_always196
#print axioms Erdos787Analytic.Sub196InitCases.first_of_alt1a196
#print axioms Erdos787Analytic.Sub196InitCases.init_step196
#print axioms Erdos787Analytic.Sub196InitCases.initFirstOrWeak196_of_initWeak196
#print axioms Erdos787Analytic.Sub196InitCases.firstOrWeak196_of_threshold
#print axioms Erdos787Analytic.Sub196InitCases.hp1_prime169_from_first_or_weak196
#print axioms Erdos787Analytic.Sub196InitCases.hp1_prime169_from_initWeak196
