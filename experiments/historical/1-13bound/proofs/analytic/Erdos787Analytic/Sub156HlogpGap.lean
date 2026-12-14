import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub148DyadicChain

/-!
# Sub156: the `hlogp153` incompatibility gap, and dyadic depth no-bound

Sub153 is not integrated in-tree as a module (no `Sub153Termination`
file under `proofs/analytic/Erdos787Analytic`), so `Loss153` below is
copied verbatim from `C:\Temp\opencode\sub153_termination.lean`
(lines 402–403):

`Loss153 ℓ Lp = 3000 * (ℓ^2 + ℓ*Lp + Lp^2 + ℓ + Lp + 1)`,

and `budget153` there (lines 593–598) assumes in particular

`hlogp153 : Lp ≤ 1050 * Real.log k`   (with `Lp` instantiated by `log p`)

together with `(2:ℝ)^88 ≤ k`, `2 ≤ k`, `0 ≤ Lp`, concluding
`Loss153 (log (2/α0)) Lp ≤ 363 * k`.

This file proves the threshold-regime incompatibility:

* (1) `loss153_ge_lp_sq156`: `3000 * Lp^2 ≤ Loss153 ℓ Lp` for `ℓ, Lp ≥ 0`.
* (2) `not_budget_of_threshold156`: if `(2:ℝ)^88 ≤ k` and `k^13 ≤ Lp`,
  then `363 * k < Loss153 ℓ Lp` for every `ℓ ≥ 0` — the `363k` budget
  cannot hold in the threshold regime.
* (3) `hlogp_incompat156`: if `2 ≤ k`, `(2:ℝ)^88 ≤ k` and
  `Lp ≤ 1050 * log k`, then `¬ (k^13 ≤ Lp)`.  Hence `hlogp153` and the
  threshold `k^13 ≤ log p` are incompatible.
* (4) `threshold_implies_logp156` / `threshold_logp_of_ge_N156`:
  `k^13 ≤ log N` (the `sub83_k_pow13_le_log_N_of_threshold_le_mul_card`
  form) plus `N ≤ pR` gives `k^13 ≤ log pR` and `363k < Loss153 ℓ (log pR)`;
  and `budget153_vacuous_in_threshold156` (plus its `α0` form
  `budget153_vacuous_alpha156` matching sub153's `ℓ = log (2/α0)`):
  `¬ ((Lp ≤ 1050 * log k) ∧ Loss153 ℓ Lp ≤ 363 * k)` in the threshold
  regime.  `threshold_sub83_implies_not_budget156` instantiates this
  directly from the in-tree sub83 hypotheses.
* (5) `depth_no_bound156`: restatement of
  `Sub148DyadicChain.length_vs_ell148` — for every real `C` there is a
  dyadic chain of length (depth) `K` with `C * (ℓ + 1) < K`,
  `ℓ = log (2/α₀)`, `α₀ = |T₀|/p`; and
  `depth_insert_containment_trigger156` unpacks `ChainProps148` to
  exhibit, at every depth `i ≤ K`, the two Bohr containments
  `Bᵢ ⊆ bohrSet Γᵢ ρ*` and `Bᵢ ⊆ bohrSet Γᵢ ρᵢ` with
  `ρᵢ = 1/(21 * (|Γᵢ| + 1))`, both trigger inequalities at `ψᵢ`, and at
  every step `i < K` the insert `ψ_{i+1} ∉ signedSpan108 Γᵢ` with
  `ψ_{i+1} + ψ_{i+1} = ψᵢ` (so `ψ_{i+1} = γ/2^{i+1}` is inserted at
  step `i+1`, in particular `ψ_K` at depth `K`).
-/

namespace Erdos787Analytic.Sub156HlogpGap

open Erdos787Analytic
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub40Midpoint

/-- **Loss153** (verbatim copy of sub153's definition, lines 402–403 of
`C:\Temp\opencode\sub153_termination.lean`; sub153 is not integrated
in-tree, so there is no module to import it from). -/
noncomputable def Loss153 (ℓ Lp : ℝ) : ℝ :=
  3000 * (ℓ ^ 2 + ℓ * Lp + Lp ^ 2 + ℓ + Lp + 1)

/-- Helper: `(2:ℝ)^88 ≤ k` implies `2 ≤ k`. -/
theorem two_le_of_pow88_156 {k : ℝ} (hk88 : (2 : ℝ) ^ 88 ≤ k) : 2 ≤ k := by
  have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ 88 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  simpa using le_trans h hk88

/-! ## (1) `Loss153` dominates `3000 * Lp^2` -/

/-- **(1) `loss153_ge_lp_sq156`:** for `ℓ, Lp ≥ 0`,
`3000 * Lp^2 ≤ Loss153 ℓ Lp` (the remaining terms `ℓ^2, ℓ*Lp, ℓ, Lp, 1`
are all nonnegative). -/
theorem loss153_ge_lp_sq156 {ℓ Lp : ℝ} (hℓ : 0 ≤ ℓ) (hLp : 0 ≤ Lp) :
    3000 * Lp ^ 2 ≤ Loss153 ℓ Lp := by
  unfold Loss153
  nlinarith [sq_nonneg ℓ, mul_nonneg hℓ hLp, hℓ, hLp]

/-! ## (2) Threshold regime beats the `363k` budget -/

/-- **(2) `not_budget_of_threshold156`:** if `(2:ℝ)^88 ≤ k` and
`k^13 ≤ Lp`, then `363 * k < Loss153 ℓ Lp` for every `ℓ ≥ 0`.
Indeed `Loss153 ℓ Lp ≥ 3000 * Lp^2 ≥ 3000 * (k^13)^2 = 3000 * k^26`,
and `3000 * k^26 ≥ 3000 * 2^25 * k > 363 * k` since `k ≥ 2`. -/
theorem not_budget_of_threshold156 {k ℓ Lp : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) (hℓ : 0 ≤ ℓ) :
    363 * k < Loss153 ℓ Lp := by
  have hk2 : 2 ≤ k := two_le_of_pow88_156 hk88
  have hkpos : (0 : ℝ) < k := by linarith
  have hk13nn : (0 : ℝ) ≤ k ^ 13 := pow_nonneg hkpos.le 13
  have hLpnn : 0 ≤ Lp := le_trans hk13nn hk13
  have hge1 : 3000 * Lp ^ 2 ≤ Loss153 ℓ Lp := loss153_ge_lp_sq156 hℓ hLpnn
  have hLp2 : k ^ 26 ≤ Lp ^ 2 := by
    have h := pow_le_pow_left₀ hk13nn hk13 2
    have e : (k ^ 13) ^ 2 = k ^ 26 := by ring
    rwa [e] at h
  have hk25 : (2 : ℝ) ^ 25 ≤ k ^ 25 :=
    pow_le_pow_left₀ (by norm_num) hk2 25
  have hk26ge : (2 : ℝ) ^ 25 * k ≤ k ^ 26 := by
    have h := mul_le_mul_of_nonneg_right hk25 hkpos.le
    have e : k ^ 26 = k ^ 25 * k := by ring
    rw [e]
    exact h
  have h363 : 363 * k < 3000 * k ^ 26 := by
    have hmul := mul_le_mul_of_nonneg_left hk26ge
      (show (0 : ℝ) ≤ 3000 by norm_num)
    have h2pow : (2 : ℝ) ^ 25 = 33554432 := by norm_num
    have hbig : 363 * k < 3000 * ((2 : ℝ) ^ 25 * k) := by
      rw [h2pow]
      linarith [hkpos]
    linarith [hmul, hbig]
  exact lt_of_lt_of_le h363
    (le_trans (mul_le_mul_of_nonneg_left hLp2 (by norm_num)) hge1)

/-! ## (3) `hlogp153` is incompatible with the threshold -/

/-- **(3) `hlogp_incompat156`:** if `2 ≤ k`, `(2:ℝ)^88 ≤ k` and
`Lp ≤ 1050 * log k` (the shape of sub153's `hlogp153`), then
`¬ (k^13 ≤ Lp)`.
Proof: `k^13 ≤ Lp ≤ 1050 * log k ≤ 1050 * k` (using `log k ≤ k`),
so `k^12 ≤ 1050`; but `k ≥ 2^88` gives
`1050 < 2048 = (2:ℝ)^11 ≤ (2:ℝ)^88 ≤ ((2:ℝ)^88)^12 ≤ k^12 ≤ 1050`,
contradiction (the middle step uses base `≥ 1` and exponent `12 ≥ 1`;
this avoids forming the literal `(2:ℝ)^1056`). -/
theorem hlogp_incompat156 {k Lp : ℝ} (hk2 : 2 ≤ k)
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hlogp : Lp ≤ 1050 * Real.log k) :
    ¬ (k ^ 13 ≤ Lp) := by
  intro hk13
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) hk2
  have hlogkle : Real.log k ≤ k :=
    le_trans (Real.log_le_sub_one_of_pos hkpos) (by linarith)
  have h1 : k ^ 13 ≤ 1050 * k :=
    le_trans hk13 (le_trans hlogp
      (mul_le_mul_of_nonneg_left hlogkle (by norm_num)))
  have hk12 : k ^ 12 ≤ 1050 := by
    have e : k ^ 13 = k ^ 12 * k := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 hkpos
  have hlt1050 : (1050 : ℝ) < k ^ 12 := by
    calc (1050 : ℝ) < 2048 := by norm_num
      _ = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (2 : ℝ) ^ 88 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 88) ^ 1 := by rw [pow_one]
      _ ≤ ((2 : ℝ) ^ 88) ^ 12 :=
          pow_le_pow_right₀
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
      _ ≤ k ^ 12 :=
          pow_le_pow_left₀
            (show (0 : ℝ) ≤ (2 : ℝ) ^ 88 by positivity) hk88 12
  exact (not_le.mpr hlt1050) hk12

/-- Contrapositive form of (3): in the threshold regime `hlogp153`
itself is false. -/
theorem not_hlogp_of_threshold156 {k Lp : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) :
    ¬ (Lp ≤ 1050 * Real.log k) := by
  intro hlogp
  exact hlogp_incompat156 (two_le_of_pow88_156 hk88) hk88 hlogp hk13

/-! ## (4) Application regime: threshold `k^13 ≤ log N`, `log p ≥ log N` -/

/-- **(4a) `threshold_implies_logp156`:** `k^13 ≤ LN` and `LN ≤ Lp`
(in the application `LN = log N`, `Lp = log p` with `p ≥ N`) imply
`k^13 ≤ Lp` and `363 * k < Loss153 ℓ Lp`. -/
theorem threshold_implies_logp156 {k ℓ Lp LN : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ LN) (hpN : LN ≤ Lp)
    (hℓ : 0 ≤ ℓ) :
    k ^ 13 ≤ Lp ∧ 363 * k < Loss153 ℓ Lp :=
  ⟨le_trans hk13 hpN,
    not_budget_of_threshold156 hk88 (le_trans hk13 hpN) hℓ⟩

/-- **(4b) `threshold_logp_of_ge_N156`:** the `log`-monotone form:
`k^13 ≤ log NR` and `NR ≤ pR` (with `NR > 0`) imply
`k^13 ≤ log pR` and `363 * k < Loss153 ℓ (log pR)`. -/
theorem threshold_logp_of_ge_N156 {k ℓ pR NR : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Real.log NR)
    (hpN : NR ≤ pR) (hNR : 0 < NR) (hℓ : 0 ≤ ℓ) :
    k ^ 13 ≤ Real.log pR ∧ 363 * k < Loss153 ℓ (Real.log pR) := by
  have hlogmono : Real.log NR ≤ Real.log pR := Real.log_le_log hNR hpN
  exact threshold_implies_logp156 hk88 hk13 hlogmono hℓ

/-- **(4c) `budget153_vacuous_in_threshold156`:** sub153's `budget153`
conjunction — its hypothesis `hlogp153 : Lp ≤ 1050 * log k` together
with its conclusion `Loss153 ℓ Lp ≤ 363 * k` — is vacuous in the
threshold regime `(2:ℝ)^88 ≤ k`, `k^13 ≤ Lp` (any `ℓ ≥ 0`). -/
theorem budget153_vacuous_in_threshold156 {k ℓ Lp : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) (hℓ : 0 ≤ ℓ) :
    ¬ ((Lp ≤ 1050 * Real.log k) ∧ Loss153 ℓ Lp ≤ 363 * k) := by
  intro h
  have hgt := not_budget_of_threshold156 hk88 hk13 hℓ
  linarith [h.2, hgt]

/-- **(4c') `budget153_vacuous_threshold_of_ge_N156`:** the
`hpNge` form of (4c): threshold `k^13 ≤ LN` together with
`LN ≤ Lp` (i.e. `log N ≤ log p` in the application) makes
`¬ ((Lp ≤ 1050 * log k) ∧ Loss153 ℓ Lp ≤ 363 * k)`. -/
theorem budget153_vacuous_threshold_of_ge_N156 {k ℓ Lp LN : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ LN) (hpNge : LN ≤ Lp)
    (hℓ : 0 ≤ ℓ) :
    ¬ ((Lp ≤ 1050 * Real.log k) ∧ Loss153 ℓ Lp ≤ 363 * k) :=
  budget153_vacuous_in_threshold156 hk88 (le_trans hk13 hpNge) hℓ

/-- **(4d) `budget153_vacuous_alpha156`:** the same vacuity at sub153's
`ℓ = log (2/α0)` (nonnegative when `0 < α0 ≤ 1/2`, as in `budget153`). -/
theorem budget153_vacuous_alpha156 {α0 k Lp : ℝ}
    (hαpos : 0 < α0) (hα0le : α0 ≤ 1 / 2)
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk13 : k ^ 13 ≤ Lp) :
    ¬ ((Lp ≤ 1050 * Real.log k) ∧ Loss153 (Real.log (2 / α0)) Lp ≤ 363 * k) := by
  have hℓnn : 0 ≤ Real.log (2 / α0) := by
    apply Real.log_nonneg
    rw [one_le_div hαpos]
    linarith [hα0le]
  exact budget153_vacuous_in_threshold156 hk88 hk13 hℓnn

/-- **(4e) `threshold_sub83_implies_not_budget156`:** direct application
instantiation.  From the in-tree sub83 hypotheses
(`Erdos787Analytic.sub83_k_pow13_le_log_N_of_threshold_le_mul_card`,
giving `(k:ℝ)^13 ≤ log (N:ℝ)`), `(2:ℝ)^88 ≤ (k:ℝ)` and `(N:ℝ) ≤ pR`:
`363 * (k:ℝ) < Loss153 ℓ (log pR)` and `¬ (log pR ≤ 1050 * log (k:ℝ))`. -/
theorem threshold_sub83_implies_not_budget156 {k : ℕ}
    {Xp X'' : Finset ℤ} {N : ℕ} [NeZero N] {f : ℤ → ZMod N} {ℓ pR : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (k : ℝ)) (hk : 2 ≤ k) (_hX''sub : X'' ⊆ Xp)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hXp : oneThirteenthThreshold (1 / 1024) k
      ≤ ((691200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (k : ℝ) ^ 29)
        * (Xp.card : ℝ))
    (hpN : (N : ℝ) ≤ pR) (hℓ : 0 ≤ ℓ) :
    363 * (k : ℝ) < Loss153 ℓ (Real.log pR) ∧
      ¬ (Real.log pR ≤ 1050 * Real.log (k : ℝ)) := by
  have hk13 := Erdos787Analytic.sub83_k_pow13_le_log_N_of_threshold_le_mul_card
    hk _hX''sub hhalf hf hXp
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlogmono : Real.log (N : ℝ) ≤ Real.log pR := Real.log_le_log hNpos hpN
  refine ⟨(threshold_logp_of_ge_N156 hk88 hk13 hpN hNpos hℓ).2, ?_⟩
  exact not_hlogp_of_threshold156 hk88 (le_trans hk13 hlogmono)

/-! ## (5) Dyadic depth: no bound from containment + trigger -/

/-- **(5a) `depth_no_bound156`:** restatement of sub148's
`Sub148DyadicChain.length_vs_ell148`.  For every real `C` there is a
dyadic chain of depth `K` (in `ZMod p`, with `ChainProps148`) such that
`C * (ℓ + 1) < K`, where `ℓ = log (2/α₀)`, `α₀ = |T₀|/p` is the chain's
initial density parameter.  Hence no bound `K ≤ C * (ℓ + 1)` — and a
fortiori none of the form `K ≤ C * (ℓ + log (2 + |Γ₀|))` with
`|Γ₀| = 1` — follows from the half-step conclusions, trigger,
dissociativity and `β ≤ 1/2` alone. -/
theorem depth_no_bound156 (C : ℝ) :
    ∃ K p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p,
      @Sub148DyadicChain.ChainProps148 p hF hNZ K ∧
      C * (Real.log (2 / (((Sub148DyadicChain.T148 (p := p) K 0).card : ℝ)
        / (p : ℝ))) + 1) < (K : ℝ) :=
  Sub148DyadicChain.length_vs_ell148 C

/-- **(5b) `depth_insert_containment_trigger156`:** unpacking of
`ChainProps148` (verified against its definition in
`Erdos787Analytic/Sub148DyadicChain.lean`, lines 1634–1681).  At every
depth `i ≤ K`:

* `Bᵢ ⊆ bohrSet Γᵢ ρ*` with the fixed radius `ρ* = rhoSt148 K`, and
* `Bᵢ ⊆ bohrSet Γᵢ ρᵢ` with the shrinking radius
  `ρᵢ = 1 / (21 * (|Γᵢ| + 1))`;

and both trigger inequalities hold at `ψᵢ = dyad148 i` (the density
form `|Mᵢ| * αᵢ / 4 < ‖μ̂_{Tᵢ}(ψᵢ)‖` and the indicator form
`|Mᵢ| * αᵢ^2 / 4 < ‖ĉ_{Tᵢ}(ψᵢ)‖`, where
`|Mᵢ| = |signedSpan108 Γᵢ|`, `αᵢ = |Tᵢ|/p`).  At every step `i < K`
the dyadic character `ψ_{i+1} = γ/2^{i+1}` is inserted:
`ψ_{i+1} ∉ signedSpan108 Γᵢ` and `ψ_{i+1} + ψ_{i+1} = ψᵢ`.
In particular, for the chain supplied by (5a) at depth `K ≥ 1`, the insert
`ψ_K` at step `K` satisfies the `ρ_K`-containment (at `i = K`) and the
trigger at `ψ_{K-1} = 2 * ψ_K` — at arbitrary depth. -/
theorem depth_insert_containment_trigger156 {p K : ℕ} [Fact p.Prime] [NeZero p]
    (hchain : Sub148DyadicChain.ChainProps148 (p := p) K) :
    (∀ i, i ≤ K →
      Sub148DyadicChain.Bchain148 (p := p) K i ⊆
        bohrSet (Sub148DyadicChain.gammaSet148 (p := p) i)
          (Sub148DyadicChain.rhoSt148 K)) ∧
    (∀ i, i ≤ K →
      Sub148DyadicChain.Bchain148 (p := p) K i ⊆
        bohrSet (Sub148DyadicChain.gammaSet148 (p := p) i)
          (1 / (21 * (((Sub148DyadicChain.gammaSet148 (p := p) i).card : ℝ) + 1)))) ∧
    (∀ i, i < K →
      Sub148DyadicChain.dyad148 (p := p) (i + 1) ∉
          signedSpan108 (Sub148DyadicChain.gammaSet148 (p := p) i) ∧
        Sub148DyadicChain.dyad148 (p := p) (i + 1) +
            Sub148DyadicChain.dyad148 (p := p) (i + 1) =
          Sub148DyadicChain.dyad148 (p := p) i) ∧
    (∀ i, i ≤ K →
      ((signedSpan108 (Sub148DyadicChain.gammaSet148 (p := p) i)).card : ℝ)
          * (((Sub148DyadicChain.T148 (p := p) K i).card : ℝ) / (p : ℝ)) / 4
        < ‖Erdos787Analytic.fourierCoeff
            (densityOfSubset (Sub148DyadicChain.T148 (p := p) K i))
            (Sub148DyadicChain.dyad148 (p := p) i)‖) ∧
    (∀ i, i ≤ K →
      ((signedSpan108 (Sub148DyadicChain.gammaSet148 (p := p) i)).card : ℝ)
          * ((((Sub148DyadicChain.T148 (p := p) K i).card : ℝ) / (p : ℝ))) ^ 2 / 4
        < ‖Erdos787Analytic.fourierCoeff
            (ind40 (Sub148DyadicChain.T148 (p := p) K i))
            (Sub148DyadicChain.dyad148 (p := p) i)‖) := by
  obtain ⟨-, -, hstate, hstep, -, -, -⟩ := hchain
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨-, -, -, hcont, -, -, -, -, -, -, -, -, -⟩ := hstate i hi
    exact hcont
  · intro i hi
    obtain ⟨-, -, -, -, hcont, -, -, -, -, -, -, -, -⟩ := hstate i hi
    exact hcont
  · intro i hi
    obtain ⟨hnotin, -, hdouble, -, -, -, -, -, -, -, -⟩ := hstep i hi
    exact ⟨hnotin, hdouble⟩
  · intro i hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htrig, -⟩ := hstate i hi
    exact htrig
  · intro i hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htrig⟩ := hstate i hi
    exact htrig

end Erdos787Analytic.Sub156HlogpGap
