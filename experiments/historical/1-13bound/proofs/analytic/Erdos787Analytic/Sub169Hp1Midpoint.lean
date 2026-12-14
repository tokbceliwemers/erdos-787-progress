import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub168Iteration162
import Erdos787Analytic.Sub162FuelBound
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub154FreshGamma
import Erdos787Analytic.Sub160AlignedIteration

/-!
# Sub169: `hp1_prime169` / `hp1_169` / `final_conditional169`

Scratch file only: `C:\Temp\opencode\sub169_hp1_midpoint.lean`.

Goal: replace the **false** named hypothesis `hSecSmall166` of
`Sub166AssemblyScale.hp1_prime166_of_budget` (MidpointCount, spliced
sub166) by a proof from

* `Sub168Iteration162.iteration162` (in-tree module
  `Erdos787Analytic.Sub168Iteration162`) and its budget
  `Sub168Iteration162.budget162`,
* the init package `Sub160AlignedIteration.init160`
  (maximal dissociated `Γ₀ ⊆ Spec_{1/2}(T)`, Bernstein
  `|Γ₀| ≤ 8ℓ`, maximizing translate double count,
  `β_init ≥ α₀`, init floor),
* the diagonal bound `Sub40Midpoint.card_le_P40`, and
* the **named (flagged) β-midpoint hypothesis `hMid167`**
  (`Mid167Hyp` below; sub170's job): for `T ⊆ B` with sub159 alignment
  `AlignInv159 (1/8) Γ B`,
  `(|T|²·(|T|/|B|)) / (8·10^{2|Γ|}) ≤ P40 T`.

The prime-modulus conclusion (`hp1_prime169`) is at denominator
`8·exp(363·kf)` (the corrected scale of sub166; **not** `(Mdbl kf)²`):
`|T|²/(8·exp(363·kf)) ≤ P40 T` for `α₀ = |T|/p ≤ 1/2` with the sub117
density floor `α₀ ≥ 1/(34·(Mdbl kf)⁴)`, `2^88 ≤ kf`.

Proof structure for `hp1_prime169`:

* **Diagonal case** `|T| ≤ 8·exp(363·kf)`:
  `|T|²/(8exp) ≤ |T| ≤ P40 T` (`Sub166AssemblyScale.hp1_diag_166` +
  `Sub152FinalAssembly.P40_cast_eq_midRepSum44_152`).
* **Large case** `|T| > 8·exp(363·kf)`: then `p > 2` is odd.  Apply
  `init160` to `T` (sub159-form alignment at deviation `1/42` is proved
  in `align159_init169` from
  `Sub108LocalizedGamma.norm_sub_one_le_of_mem_signedSpan108` applied
  to the translate of `bohrSet Γ₀ ρ₀`), then `iteration162`.
  - First disjunct: `|T|²exp(−E162)/8 ≤ P40 T` + `budget162`
    (`E162 ≤ 363·kf`) ⇒ conclusion
    (`Sub166AssemblyScale.hp1_first_363k_166`).
  - Second disjunct: `|T|exp(−E162) ≤ P40 T` alone is insufficient for
    huge `p`, so use the β-midpoint bound `hMid167` at the init pair
    `(B_init, T_init)`:
    `P40 T ≥ P40 T_init ≥ β_init·|T_init|²/(8·10^{2|Γ₀|})`, with
    `β_init ≥ α₀ ≥ exp(−ℓ)`, `|T_init| ≥ |T|·exp(−1000(ℓ+1)²)`
    (init floor), `|Γ₀| ≤ 8ℓ`.  The exponent loss
    `2000(ℓ+1)² + ℓ + 2|Γ₀|·log 10 ≤ 363·kf`
    (`budget161_strong169`: `E162 ℓ + (2000(ℓ+1)² + ℓ + 48ℓ) ≤ 363k`
    via sub149's `budget149_ineq` with `C = 134408055 ≤ 1.4e9`, plus
    `E162 ≥ 0` and `2|Γ₀|·log 10 ≤ 48ℓ`).

`hp1_169` is the tuple form over a sub87 tuple
`(Xp, Dr, N, X'', f)` (verbatim hyps of
`Sub87IntervalFinal.final_interval_bound`'s `hP1`, at the corrected
denominator): choose a prime `p ∈ (4N, 8N]`
(`Sub166AssemblyScale.prime_exists_166`), transfer by
`Sub166AssemblyScale.midRepSum44_transfer_prime_166` (needs the flagged
bound `|x| ≤ N` on `X''`, so that `4N < p`), and apply `hp1_prime169`
at the cast image.  The density floor at `p` comes from the flagged
tuple density `(1/(17·(Dd kf)⁴))·N ≤ |S|` (the `hdensityDd` of the
final-proof context): since `Mdbl kf = 2·Dd kf` and `p ≤ 8N`,
`|S|/p ≥ 1/(136·(Dd kf)⁴) ≥ 1/(34·(Mdbl kf)⁴)`, and `|S|/p ≤ 1/2`
since `|S| ≤ N < p/4`.

`final_conditional169` is `Sub166AssemblyScale.final_conditional166`
with `hP1exp166` no longer assumed but proved from `hMid167` via
`hp1_169` at each tuple (the two flagged tuple inputs `hBnd169`,
`hdensity169` and the sub117 scale hyps `hk88_169`, `hk2_169` at
`kf = ⌊oneThirteenthScale x⌋₊` are added), keeping `hRep166`.

**No incomplete proofs.**
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open scoped Pointwise

namespace Erdos787Analytic.Sub169Hp1Midpoint

/-- **Named β-midpoint hypothesis (`hMid167`, flagged; sub170's job).**
For every prime modulus `p`, every `Γ B T` with `T ⊆ B` nonempty and
sub159 alignment `AlignInv159 (1/8) Γ B`
(`Sub159AlignedTrichotomy.AlignInv159`: every `η ∈ signedSpan108 Γ` is
within `1/8` of a unit phase on `B`), the β-midpoint bound
`(|T|²·(|T|/|B|)) / (8·10^{2|Γ|}) ≤ P40 T`. -/
def Mid167Hyp : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ : Finset (AddChar (ZMod p) ℂ))
      (B T : Finset (ZMod p)),
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ B →
    T ⊆ B → T.Nonempty →
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((P40 T : ℕ) : ℝ)

/-! ## Part 1: sub159 alignment of the init Bohr translate -/

/-- **Sub159 alignment of the init translate (`align159_init169`).**
For `B_init = (bohrSet Γ₀ ρ₀).image (z₀ + ·)` with
`ρ₀ = rho0160 Γ₀ = 1/(42(|Γ₀|+1))`, every `η ∈ signedSpan108 Γ₀` is
within `1/42` of the phase `η z₀` on `B_init`: for `y = z₀ + b`,
`b ∈ bohrSet Γ₀ ρ₀`, `‖ηy − ηz₀‖ = ‖ηb − 1‖ ≤ |Γ₀|·ρ₀ ≤ 1/42`
(`norm_sub_one_le_of_mem_signedSpan108`). -/
theorem align159_init169 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {z0 : ZMod p} :
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 42) Γ0
      ((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
        (fun b => z0 + b)) := by
  intro η hη
  refine ⟨η z0, AddChar.norm_apply η z0, ?_⟩
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hdev : ‖η b - 1‖
      ≤ (Γ0.card : ℝ) * Sub160AlignedIteration.rho0160 Γ0 :=
    Erdos787Analytic.Sub108LocalizedGamma.norm_sub_one_le_of_mem_signedSpan108
      (Sub160AlignedIteration.rho0160_nonneg Γ0) hη hb
  have hγρ : (Γ0.card : ℝ) * Sub160AlignedIteration.rho0160 Γ0 ≤ 1 / 42 := by
    have hpos : (0 : ℝ) < 42 * ((Γ0.card : ℝ) + 1) := by positivity
    have heq2 : (Γ0.card : ℝ) * Sub160AlignedIteration.rho0160 Γ0
        = (Γ0.card : ℝ) / (42 * ((Γ0.card : ℝ) + 1)) := by
      unfold Sub160AlignedIteration.rho0160
      rw [mul_one_div]
    rw [heq2, div_le_iff₀ hpos]
    have e : (1 / 42 : ℝ) * (42 * ((Γ0.card : ℝ) + 1))
        = (Γ0.card : ℝ) + 1 := by ring
    rw [e]
    linarith
  have heq : η (z0 + b) - η z0 = η z0 * (η b - 1) := by
    rw [AddChar.map_add_eq_mul]; ring
  calc ‖η (z0 + b) - η z0‖ = ‖η b - 1‖ := by
        rw [heq, norm_mul, AddChar.norm_apply, one_mul]
    _ ≤ (Γ0.card : ℝ) * Sub160AlignedIteration.rho0160 Γ0 := hdev
    _ ≤ 1 / 42 := hγρ

/-! ## Part 2: strong budget (`budget161_strong169`) -/

/-- **Strong budget (`budget161_strong169`):**
`E162 ℓ + (2000(ℓ+1)² + ℓ + 48ℓ) ≤ 363k` for `ℓ = log(2/α₀)`, under
exactly the sub117 inputs (`hk88`, `hk2`, `hMdbl1`, `hlogMdbl`,
`α₀ ≥ 1/(34·Mdbl⁴)`, `0 < α₀ ≤ 1/2`).  Proof: `E162 ℓ = E161 ℓ ≤
134400006·ℓ⁴` (as in `budget161`: `(ℓ+1)⁴ ≤ 16ℓ⁴`, `ℓ ≤ ℓ⁴`) and the
init-loss bracket `≤ 8049·ℓ⁴` (`(ℓ+1)² ≤ 4ℓ⁴`, `ℓ ≤ ℓ⁴`), so the sum
is `≤ 134408055·ℓ⁴ ≤ 363k` by sub149's `budget149_ineq`
(`C = 134408055 ≤ 1.4e9`). -/
theorem budget161_strong169 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    Erdos787Analytic.Sub168Iteration162.E162 (Real.log (2 / α0))
      + (2000 * (Real.log (2 / α0) + 1) ^ 2 + Real.log (2 / α0)
        + 48 * Real.log (2 / α0)) ≤ 363 * k := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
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
  have hInitLe : 2000 * (ℓ + 1) ^ 2 + ℓ + 48 * ℓ ≤ 8049 * ℓ ^ 4 := by
    have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 4 := by
      have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
      have h2 : ℓ ^ 2 ≤ ℓ ^ 4 :=
        pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
      nlinarith [h1, h2]
    nlinarith [hsq, hℓle4]
  have hsum : Erdos787Analytic.Sub168Iteration162.E162 ℓ
        + (2000 * (ℓ + 1) ^ 2 + ℓ + 48 * ℓ)
      ≤ 134408055 * ℓ ^ 4 := by linarith [hEle, hInitLe]
  refine le_trans hsum ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

/-! ## Part 3: the prime bound (`hp1_prime169`) -/

/-- **Deliverable (1) (`hp1_prime169`).** For a prime `p`, nonempty
`T ⊆ ZMod p` with `α₀ = |T|/p ≤ 1/2` and the sub117 floor
`1/(34·(Mdbl kf)⁴) ≤ α₀`, `2^88 ≤ kf`, `2 ≤ kf`, and the named
β-midpoint hypothesis `hMid167` (`Mid167Hyp`, flagged):
`|T|²/(8·exp(363·kf)) ≤ P40 T`.  Proof: diagonal case
`|T| ≤ 8·exp(363·kf)`; otherwise `iteration162` at the `init160`
package — first disjunct via `budget162`, second disjunct via the
β-midpoint bound at the init pair with exponent loss
`2000(ℓ+1)² + ℓ + 2|Γ₀|·log 10 ≤ 363·kf`
(`budget161_strong169` + `E162 ≥ 0`). -/
theorem hp1_prime169 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hMid167 : Mid167Hyp) {T : Finset (ZMod p)} (hTne : T.Nonempty)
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
    obtain ⟨Γ0, z0, hΓdis, _hspec, _hmax, hΓ0le, _hAlign160, hβinit,
      _hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := align159_init169 (p := p) (Γ0 := Γ0) (z0 := z0)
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
      have hMid := hMid167 Γ0 _ _ hAlign8 hTinitB hTinitne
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
        have hstrong := budget161_strong169 hk88 hk2R hMdbl1 hlogMdbl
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

/-! ## Part 4: tuple form (`hp1_169`) -/

/-- **Deliverable (2) (`hp1_169`, tuple form).** For a sub87 tuple
`(Xp, Dr, N, X'', f)` (verbatim hyps of
`Sub87IntervalFinal.final_interval_bound`'s `hP1`, at `kf` and the
corrected denominator `8·exp(363·kf)`), the flagged bound
`∀ x ∈ X'', |x| ≤ (N : ℤ)` (`hBnd`) and the flagged `Dd`-density
`(1/(17·(Dd kf)⁴))·N ≤ |X''.image f|` (`hdensityDd`, the `hdensityDd`
of the final-proof context), `2^88 ≤ kf`, `2 ≤ kf`, and `hMid167`:
`|X''.image f|²/(8·exp(363·kf)) ≤ midRepSum44 (X''.image f)`.
Proof: prime `p ∈ (4N, 8N]`, transfer
(`midRepSum44_transfer_prime_166`), `hp1_prime169` at the cast image
(`|S|/p ≤ 1/2` since `|S| ≤ N < p/4`; floor from `hdensityDd` via
`Mdbl kf = 2·Dd kf`, `p ≤ 8N`), back-transfer
(`hp1_166_of_prime`). -/
theorem hp1_169 {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hMid167 : Mid167Hyp)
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
  have hprime := hp1_prime169 hMid167 hS'ne hk88 hk2 hα'le hα'floor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  exact Sub166AssemblyScale.hp1_166_of_prime hf hBnd hpB hprime

/-! ## Part 5: final conditional (`final_conditional169`) -/

/-- **Deliverable (3) (`final_conditional169`):**
`Sub166AssemblyScale.final_conditional166` with `hP1exp166` proved
instead of assumed: the per-tuple input is supplied by `hp1_169` from
`hMid167` (flagged β-midpoint hypothesis), the sub117 scale hyps
`hk88_169`/`hk2_169` at `kf = ⌊oneThirteenthScale x⌋₊`, and the two
flagged ∀-tuple inputs `hBnd169` (`|x| ≤ N` on `X''`) and
`hdensity169` (`Dd`-density at `N`).  `hRep166` is kept verbatim.
Conclusion is exactly Sub87's
`(c/4)·x^(14/13)·(log x)^(−(22/13)) ≤ Mr`. -/
theorem final_conditional169 {x c Mr : ℝ}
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
    (hMid167 : Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hk2_169 : 2 ≤ Nat.floor (oneThirteenthScale x))
    (hBnd169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensity169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (1 / (17 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4))
        * (N : ℝ) ≤ ((X''.image f).card : ℝ))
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
  Sub166AssemblyScale.final_interval_bound166 hx hx61 hc0 hc800 hMboundReal
    (by
      intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
      exact hp1_169 hMid167 hk88_169 hk2_169 hXpne hdouble hXsub hhalf hf
        hNbound hNodd
        (hBnd169 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)
        (hdensity169 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd))
    hRep166

end Erdos787Analytic.Sub169Hp1Midpoint
