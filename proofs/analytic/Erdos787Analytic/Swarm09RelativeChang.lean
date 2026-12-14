import Erdos787Analytic.RelativeChang
import Erdos787Analytic.SandersAssembly
import Erdos787Analytic.RelativeEntropy

/-!
# Corrected radius-budget interface for relative Chang (paper §2.3, eq. (13′))

The paper's referee repair replaces the literal `|Δ|` by the budget

  `D := ⌈C (1 + L_T)⌉₊`,   `L_T := log (2 |B₀| / |T|)`,

in the radius charged by Schoen–Sisask Prop. 5.3, giving the width form
`ρ′ ≫ ρ ν / (r d³ D)` with `|Δ| ≤ D` (eq. (13′); §2.3 of
`paper/luna_1_13_proof_2026-12-10.md`).

This module formalizes only the arithmetic interface, honestly
conditionally:

* `RelativeChangInput` packages exactly the weak relative-Chang
  conclusion proved in `RelativeChang.lean`
  (`exists_dissociated_span_relative`): some `Δ ⊆ Spec_δ(X)` with
  `|Δ| δ² ≤ 2 (log (|B| / |X|) + d log (10 / ρ))`, where
  `B = Bohr(Γ, ρ)`.  The constructor
  `RelativeChangInput.of_relativeChang` builds it from that theorem.
* `samplerLogT B₀ T = log (2 |B₀| / |T|)` and
  `radiusBudgetD C L_T = ⌈C (1 + L_T)⌉₊` are the definitions above.
* `RelativeChangInput.card_le_radiusBudgetD` derives `|Δ| ≤ D` at the
  threshold `δ = 1/2` from the input, under the explicit numeric
  hypotheses `C ≥ 16`, `X ⊆ B₀`, and the absorption bound
  `d log (10 / ρ) ≤ L_T` (the term the clean SS 5.3 removes; here it is
  assumed, not proved).  The link `log (|B₀| / |X|) ≤ L_T` is proved
  from the definition of `L_T`.
* `RelativeChangInput.budget_and_width` and
  `RelativeChangInput.width_form_13prime` put `D` (not `|Δ|`) in the
  width denominator, via the pure reciprocal lemma
  `one_div_le_one_div_of_budget`: for `0 < a ≤ D`, `1 / D ≤ 1 / a`.
  (Note the direction: `D ≥ 1 + L_T` gives `1 / D ≤ 1 / (1 + L_T)`, so a
  lower bound with denominator `1 + L_T` implies the weaker lower
  bound with denominator `D`, with `C` absorbed as in (13′).)

What remains assumed (not proved here): the clean Schoen–Sisask
Prop. 5.3 radius itself.  The weak `d log (10 / ρ)` error term of
`RelativeChang.lean` is absorbed only through the explicit hypothesis
`hdlog_le_LT`.  No other input is hidden: every remaining hypothesis is
a named field or hypothesis of the statements below.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The sampler log-density `L_T := log (2 |B₀| / |T|)` of paper §2.3,
where `T` is the sampler output and `B₀` its ambient Bohr set. -/
noncomputable def samplerLogT (B0 T : Finset G) : ℝ :=
  Real.log (2 * (B0.card : ℝ) / (T.card : ℝ))

/-- The radius budget `D := ⌈C (1 + L_T)⌉₊` of paper §2.3, as a natural
number (cast to `ℝ` when used as a real bound). -/
noncomputable def radiusBudgetD (C LT : ℝ) : ℕ :=
  ⌈C * (1 + LT)⌉₊

/-- `L_T = log 2 + log (|B₀| / |T|)` for nonempty `B₀, T`. -/
theorem samplerLogT_eq_log_add {B0 T : Finset G} (hB0 : B0.Nonempty)
    (hT : T.Nonempty) :
    samplerLogT B0 T =
      Real.log 2 + Real.log ((B0.card : ℝ) / (T.card : ℝ)) := by
  have hBpos : (0 : ℝ) < (B0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB0
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have heq : 2 * (B0.card : ℝ) / (T.card : ℝ) =
      2 * ((B0.card : ℝ) / (T.card : ℝ)) := by ring
  rw [samplerLogT, heq,
    Real.log_mul (by norm_num) (div_ne_zero hBpos.ne' hTpos.ne')]

/-- Linking bound: `log (|B₀| / |T|) ≤ L_T`, since
`L_T = log 2 + log (|B₀| / |T|)` and `log 2 ≥ 0`. -/
theorem log_card_div_le_samplerLogT {B0 T : Finset G} (hB0 : B0.Nonempty)
    (hT : T.Nonempty) :
    Real.log ((B0.card : ℝ) / (T.card : ℝ)) ≤ samplerLogT B0 T := by
  rw [samplerLogT_eq_log_add hB0 hT]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [hlog2]

/-- `L_T ≥ 0` when `T ⊆ B₀` is nonempty (indeed then
`2 |B₀| / |T| ≥ 2`). -/
theorem samplerLogT_nonneg_of_subset {B0 T : Finset G} (hT : T.Nonempty)
    (hsub : T ⊆ B0) : 0 ≤ samplerLogT B0 T := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hcard : (T.card : ℝ) ≤ (B0.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [samplerLogT]
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hTpos]
  linarith [hcard, hTpos.le]

/-- The budget dominates its real argument: `C (1 + L_T) ≤ D`. -/
theorem le_radiusBudgetD (C LT : ℝ) :
    C * (1 + LT) ≤ (radiusBudgetD C LT : ℝ) := by
  simpa [radiusBudgetD] using Nat.le_ceil (C * (1 + LT))

/-- If `1 ≤ C` and `0 ≤ L_T` then `1 + L_T ≤ D`. -/
theorem one_add_le_radiusBudgetD {C LT : ℝ} (hC : 1 ≤ C) (hLT : 0 ≤ LT) :
    1 + LT ≤ (radiusBudgetD C LT : ℝ) := by
  have hmul : 1 * (1 + LT) ≤ C * (1 + LT) :=
    mul_le_mul_of_nonneg_right hC (by linarith [hLT])
  rw [one_mul] at hmul
  exact le_trans hmul (le_radiusBudgetD C LT)

/-- Pure reciprocal lemma (corrected direction): if `0 < a ≤ D` then
`1 / D ≤ 1 / a`.  In particular `D ≥ 1 + L_T > 0` gives
`1 / D ≤ 1 / (1 + L_T)`. -/
theorem one_div_le_one_div_of_budget {a D : ℝ} (ha : 0 < a) (h : a ≤ D) :
    1 / D ≤ 1 / a :=
  one_div_le_one_div_of_le ha h

/-- Pure division lemma: if `0 ≤ N` and `0 < a ≤ D` then
`N / D ≤ N / a`. -/
theorem div_le_div_of_budget {N a D : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (h : a ≤ D) : N / D ≤ N / a := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hD : (0 : ℝ) < D := lt_of_lt_of_le ha h
  have hinv : D⁻¹ ≤ a⁻¹ := (inv_le_inv₀ ha hD).mpr h
  exact mul_le_mul_of_nonneg_left hinv hN

/-- Width transfer with budget denominator: a lower bound with
denominator `K (1 + L_T)` implies the weaker lower bound with
denominator `K D`, whenever `0 < 1 + L_T ≤ D` and `0 < K`.  The
conclusion's denominator involves `D`, not `|Δ|`. -/
theorem width_lower_of_budget {w N K LT D : ℝ} (hN : 0 ≤ N) (hK : 0 < K)
    (ha : 0 < 1 + LT) (hD : 1 + LT ≤ D)
    (hlb : N / (K * (1 + LT)) ≤ w) : N / (K * D) ≤ w := by
  have hKD : K * (1 + LT) ≤ K * D := mul_le_mul_of_nonneg_left hD hK.le
  have hpos : (0 : ℝ) < K * (1 + LT) := mul_pos hK ha
  exact le_trans (div_le_div_of_budget hN hpos hKD) hlb

/-- Pure threshold arithmetic: `n (1/2)² ≤ R` implies `n ≤ 8 R`. -/
theorem le_eight_mul_of_half_sq_le {n R : ℝ} (h : n * (1 / 2 : ℝ) ^ 2 ≤ R) :
    n ≤ 8 * R := by
  have h2 : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rw [h2] at h
  linarith [h]

/-- Pure budget arithmetic: if `n ≤ 8 (lr + dlog)`, `lr ≤ L_T`,
`dlog ≤ L_T`, `0 ≤ L_T` and `16 ≤ C`, then `n ≤ C (1 + L_T) ≤ D`. -/
theorem le_budget_of_absorb {n lr dlog LT C : ℝ}
    (hcard : n ≤ 8 * (lr + dlog)) (hlr : lr ≤ LT) (hdlog : dlog ≤ LT)
    (hLT : 0 ≤ LT) (hC : 16 ≤ C) :
    n ≤ (radiusBudgetD C LT : ℝ) := by
  have hCmul : 16 * (1 + LT) ≤ C * (1 + LT) :=
    mul_le_mul_of_nonneg_right hC (by linarith [hLT])
  have hbound : n ≤ C * (1 + LT) := by linarith [hcard, hlr, hdlog, hCmul, hLT]
  exact le_trans hbound (le_radiusBudgetD C LT)

/-- Relative-Chang input: the conclusion of
`exists_dissociated_span_relative` (`RelativeChang.lean`), packaged as
a structure.  For `X ⊆ B := Bohr(Γ, ρb)` and threshold `δ`, it carries
a dissociated `Δ` inside the `δ`-large spectrum of `X` with
`|Δ| δ² ≤ 2 (log (|B| / |X|) + d log (10 / ρb))`, `d = |Γ|`. -/
structure RelativeChangInput {Γ : Finset (AddChar G ℂ)} {ρb : ℝ}
    {X : Finset G} {δ : ℝ} where
  Δ : Finset (AddChar G ℂ)
  hΔsub : Δ ⊆ Finset.univ.filter
    (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖)
  hΔdis : DissociatedSet Δ
  hcard : (Δ.card : ℝ) * δ ^ 2 ≤
    2 * (Real.log (((bohrSet Γ ρb).card : ℝ) / (X.card : ℝ)) +
      (Γ.card : ℝ) * Real.log (10 / ρb))

/-- The weak relative-Chang theorem of `RelativeChang.lean` produces a
`RelativeChangInput`. -/
theorem RelativeChangInput.of_relativeChang {Γ : Finset (AddChar G ℂ)}
    {ρb : ℝ} {X : Finset G} (hX : X ⊆ bohrSet Γ ρb) (hXne : X.Nonempty)
    (hρ0 : 0 < ρb) (hρ2 : ρb ≤ 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    RelativeChangInput (Γ := Γ) (ρb := ρb) (X := X) (δ := δ) := by
  obtain ⟨Δ, hΔsub, hΔdis, _hspan, hcard⟩ :=
    exists_dissociated_span_relative hX hXne hρ0 hρ2 hδ
  exact ⟨Δ, hΔsub, hΔdis, hcard⟩

/-- Budget bound for the relative-Chang set at threshold `1/2`
(paper §2.3): from a `RelativeChangInput` for `X ⊆ B₀ := Bohr(Γ, ρb)`,
the explicit absorption hypothesis
`hdlog_le_LT : d log (10 / ρb) ≤ L_T` with
`L_T = log (2 |B₀| / |X|)`, and `16 ≤ C`, one gets `|Δ| ≤ D` where
`D = ⌈C (1 + L_T)⌉₊`.  The hypothesis `hdlog_le_LT` is exactly where
the clean SS 5.3 input remains assumed. -/
theorem RelativeChangInput.card_le_radiusBudgetD
    {Γ : Finset (AddChar G ℂ)} {ρb : ℝ} {X : Finset G} {δ : ℝ}
    (h : RelativeChangInput (Γ := Γ) (ρb := ρb) (X := X) (δ := δ))
    (hδhalf : δ = 1 / 2)
    (hXsub : X ⊆ bohrSet Γ ρb) (hXne : X.Nonempty)
    (hdlog_le_LT : (Γ.card : ℝ) * Real.log (10 / ρb) ≤
      samplerLogT (bohrSet Γ ρb) X)
    {C : ℝ} (hC : 16 ≤ C) :
    (h.Δ.card : ℝ) ≤
      (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ) := by
  have hB0ne : (bohrSet Γ ρb).Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x, hXsub hx⟩
  have hlogle : Real.log (((bohrSet Γ ρb).card : ℝ) / (X.card : ℝ)) ≤
      samplerLogT (bohrSet Γ ρb) X :=
    log_card_div_le_samplerLogT hB0ne hXne
  have hLTnn : 0 ≤ samplerLogT (bohrSet Γ ρb) X :=
    samplerLogT_nonneg_of_subset hXne hXsub
  have hc := h.hcard
  rw [hδhalf] at hc
  have hc8 : (h.Δ.card : ℝ) ≤
      8 * (Real.log (((bohrSet Γ ρb).card : ℝ) / (X.card : ℝ)) +
        (Γ.card : ℝ) * Real.log (10 / ρb)) :=
    le_eight_mul_of_half_sq_le hc
  exact le_budget_of_absorb hc8 hlogle hdlog_le_LT hLTnn hC

/-- Combined corrected interface (13′): under the hypotheses of
`card_le_radiusBudgetD`, both `|Δ| ≤ D` and the width denominator
bound hold, with `D` (not `|Δ|`) in the denominator:
`N / (K D) ≤ w` follows from `N / (K (1 + L_T)) ≤ w`, and
`1 / D ≤ 1 / (1 + L_T)`. -/
theorem RelativeChangInput.budget_and_width
    {Γ : Finset (AddChar G ℂ)} {ρb : ℝ} {X : Finset G} {δ : ℝ}
    (h : RelativeChangInput (Γ := Γ) (ρb := ρb) (X := X) (δ := δ))
    (hδhalf : δ = 1 / 2)
    (hXsub : X ⊆ bohrSet Γ ρb) (hXne : X.Nonempty)
    (hdlog_le_LT : (Γ.card : ℝ) * Real.log (10 / ρb) ≤
      samplerLogT (bohrSet Γ ρb) X)
    {C : ℝ} (hC : 16 ≤ C)
    {N K w : ℝ} (hN : 0 ≤ N) (hK : 0 < K)
    (hlb : N / (K * (1 + samplerLogT (bohrSet Γ ρb) X)) ≤ w) :
    (h.Δ.card : ℝ) ≤
        (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ) ∧
      N / (K * (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ)) ≤ w ∧
      1 / (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ) ≤
        1 / (1 + samplerLogT (bohrSet Γ ρb) X) := by
  have hcardle := h.card_le_radiusBudgetD hδhalf hXsub hXne hdlog_le_LT hC
  have hLTnn : 0 ≤ samplerLogT (bohrSet Γ ρb) X :=
    samplerLogT_nonneg_of_subset hXne hXsub
  have ha : (0 : ℝ) < 1 + samplerLogT (bohrSet Γ ρb) X := by linarith [hLTnn]
  have hC1 : (1 : ℝ) ≤ C := by linarith [hC]
  have hDge : 1 + samplerLogT (bohrSet Γ ρb) X ≤
      (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ) :=
    one_add_le_radiusBudgetD hC1 hLTnn
  exact ⟨hcardle, width_lower_of_budget hN hK ha hDge hlb,
    one_div_le_one_div_of_budget ha hDge⟩

/-- Width form of eq. (13′) with denominator `r d³ D`: from a lower
bound `ρout ν / (r d³ (1 + L_T)) ≤ w` one obtains
`ρout ν / (r d³ D) ≤ w`, where `d = |Γ|`.  This is the corrected
denominator of §2.3: the budget `D`, not the literal `|Δ|`. -/
theorem RelativeChangInput.width_form_13prime
    {Γ : Finset (AddChar G ℂ)} {ρb : ℝ} {X : Finset G}
    (hXsub : X ⊆ bohrSet Γ ρb) (hXne : X.Nonempty)
    {C : ℝ} (hC : 16 ≤ C)
    {ρout ν r w : ℝ} (hr : 0 < r) (hd : 0 < (Γ.card : ℝ))
    (hN : 0 ≤ ρout * ν)
    (hlb : (ρout * ν) /
        ((r * (Γ.card : ℝ) ^ 3) * (1 + samplerLogT (bohrSet Γ ρb) X)) ≤ w) :
    (ρout * ν) /
      ((r * (Γ.card : ℝ) ^ 3) *
        (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ)) ≤ w := by
  have hLTnn : 0 ≤ samplerLogT (bohrSet Γ ρb) X :=
    samplerLogT_nonneg_of_subset hXne hXsub
  have ha : (0 : ℝ) < 1 + samplerLogT (bohrSet Γ ρb) X := by linarith [hLTnn]
  have hC1 : (1 : ℝ) ≤ C := by linarith [hC]
  have hDge : 1 + samplerLogT (bohrSet Γ ρb) X ≤
      (radiusBudgetD C (samplerLogT (bohrSet Γ ρb) X) : ℝ) :=
    one_add_le_radiusBudgetD hC1 hLTnn
  have hK : (0 : ℝ) < r * (Γ.card : ℝ) ^ 3 := by positivity
  exact width_lower_of_budget hN hK ha hDge hlb

end Erdos787Analytic
