import Erdos787Analytic.Sub298CrootSisask

/-!
# Sub265: Ss51Output264 modulo one named L²-sampling sub-lemma

Scratch only: `C:\Temp\opencode\sub265_ss51.lean`. No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub265_ss51.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Target (Sub298, `Sub298CrootSisask.lean:278-287`): `Ss51Output264` says
that for `F₀ = convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)`
there is `T ⊆ bohrSet Γ₀ ρ`, nonempty, of relative density at least
`exp(-Dexp)`, with `L∞` tuple invariance
`‖F₀(x + ∑ⱼ(b j - a j)) - F₀ x‖ ≤ ε·(|A|/|G|)(|M|/|G|)` for all tuples
`a, b` from `T`.

As stated there are **no hypotheses** on `ε, Dexp, ρ, Γ₀, A, M, L`, and
the unconditional statement is false (see `not_ss51_of_bohr_empty265`
below: `Γ₀` nonempty and `ρ < 0` force `bohrSet Γ₀ ρ = ∅`, so no
nonempty `T` exists).  This file therefore proves the KM-hypothesised
form, modulo exactly one named sub-lemma:

* `L2Sampling265` (§5): the `p = 2` case of Schoen--Sisask Thm 2.1
  (`L^p` sampling, ss1408.tex lines 249-252), tree-normalised, in
  single-shift form for the pair convolution `1_A * 1_L`, under the
  doubling hypothesis `|A + B| ≤ K|A|` for `B = bohrSet Γ₀ ρ` and the
  density-exponent hypothesis
  `2·C0·log(2K)/eps2² + 1 ≤ Dexp` (SS density
  `|T| ≥ 0.99·K^{-Cpk²/eps2²}|S|` at `p = 2`, `k = 1`, with `C0` the
  SS absolute constant and the `+1` absorbing `0.99`).

Everything else is proved here from in-tree inputs:

* §1: `convExp` commutativity (via Fourier inversion +
  `fourierCoeff_convExp`) and the regrouping
  `(1_A*1_M)*1_L = (1_A*1_L)*1_M` (in-tree `convExp_assoc`, SamplerAssembly);
* §2: the Hölder step at `p = q = 2` (Cauchy--Schwarz): an `L²`
  pair-translation bound for `1_A*1_L` gives a pointwise `L∞` bound
  for the triple convolution, with factor `√(|M|/|G|)`;
* §3: tuple invariance by iterating single-shift invariance `2k`
  times (shifts `b j` and `-a j`), pointwise triangle inequality;
* §4: the spectrum-`Bohr` attempt quantified unconditionally
  (in-tree Sub287 `l2sq_translate_sub_le262` at `Γ = Spec_ηs(1_A*1_L)`),
  showing the `L²` bound and exactly where its density budget blows up;
* §6: parameter assembly: with `η = |M|/|L| ≤ 1` and
  `eps2 = ε√η/(2(2k+1))`, CS gives single-shift bound
  `ε·a·m/(2(2k+1))` (`√η·√((|L|/|G|)(|M|/|G|)) = |M|/|G|`, the
  `η^{1/2}` cancellation), and `2k` iterations give `Ss51Output264`.

Budget caveat (report §4): at `p = 2` the density exponent is
`≍ k²log(2K)/(ε²η)`, i.e. `1/η` rather than SS Thm 5.1's
`log(2/η)`.  Feeding Sub292's `D263 ≤ 2·Dexp + 4log2` budget at KM
scale therefore still needs SS's `p ≍ 3log(2/η)` choice in Thm 5.1
(ss1408.tex lines 512-523); that `L^p`-sampling step is precisely
`L2Sampling265`'s general-`p` form and is the one remaining gap.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub298CrootSisask

namespace Erdos787Analytic.Sub299Ss51

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Convolution commutativity and regrouping -/

/-- **`convExp` commutativity** (via Fourier inversion): both sides
have Fourier coefficients `f̂ψ·ĝψ = ĝψ·f̂ψ`. -/
theorem convExp_comm265 (f g : G → ℂ) (z : G) :
    convExp f g z = convExp g f z := by
  calc convExp f g z
      = ∑ ψ : AddChar G ℂ, (fourierCoeff f ψ * fourierCoeff g ψ) * ψ z := by
        rw [fourier_inversion (convExp f g) z]
        simp only [fourierCoeff_convExp]
    _ = ∑ ψ : AddChar G ℂ, (fourierCoeff g ψ * fourierCoeff f ψ) * ψ z :=
        Finset.sum_congr rfl fun ψ _ => by
          rw [mul_comm (fourierCoeff f ψ) (fourierCoeff g ψ)]
    _ = convExp g f z := by
        rw [fourier_inversion (convExp g f) z]
        simp only [fourierCoeff_convExp]

theorem convExp_comm_fun265 (f g : G → ℂ) :
    convExp f g = convExp g f :=
  funext fun z => convExp_comm265 f g z

/-- **Regrouping the triple convolution**: `(1_A*1_M)*1_L = (1_A*1_L)*1_M`
(in-tree `convExp_assoc` + commutativity). This puts `M` in the outer
slot for the Cauchy--Schwarz (Hölder `p = q = 2`) step of §2. -/
theorem triple_eq_pair265 (A M L : Finset G) (z : G) :
    convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) z =
      convExp (convExp (indFun263 A) (indFun263 L)) (indFun263 M) z := by
  calc convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) z
      = convExp (indFun263 A) (convExp (indFun263 M) (indFun263 L)) z :=
        convExp_assoc _ _ _ z
    _ = convExp (indFun263 A) (convExp (indFun263 L) (indFun263 M)) z := by
        rw [convExp_comm_fun265 (indFun263 M) (indFun263 L)]
    _ = convExp (convExp (indFun263 A) (indFun263 L)) (indFun263 M) z :=
        (convExp_assoc _ _ _ z).symm

/-! ## §2. Cauchy--Schwarz: L² pair bound ⟹ L∞ triple bound -/

/-- **Hölder step (p = q = 2)**: for any `P : G → ℂ` and `Mset`,
`‖(P*1_{Mset})(x+t) - (P*1_{Mset})(x)‖ ≤ √((𝔼_y‖P(y+t)-P y‖²)·(|Mset|/|G|))`.
Proof: rewrite the difference as `convExp (τ_t P - P) 1_{Mset}` at `x`
(reindex `y ↦ y+t`), bound by `(|G|)⁻¹Σ_y‖τ_tP-P‖·‖1_{Mset}‖`, then
Cauchy--Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) with
`Σ_y‖1_{Mset}(x-y)‖² = |Mset|`. -/
theorem norm_convExp_pair_diff_le265 {P : G → ℂ} {Mset : Finset G} {t x : G} :
    ‖convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x‖ ≤
      Real.sqrt (l2sq262 (fun y => P (y + t) - P y) *
        ((Mset.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  have hNnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  have heq : convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x =
      convExp (fun y => P (y + t) - P y) (indFun263 Mset) x := by
    have hre : (∑ y, P y * indFun263 Mset (x + t - y)) =
        ∑ y, P (y + t) * indFun263 Mset (x - y) := by
      rw [← Equiv.sum_comp (Equiv.addRight t)
        (fun y => P y * indFun263 Mset (x + t - y))]
      refine Finset.sum_congr rfl fun y _ => ?_
      show P (y + t) * indFun263 Mset (x + t - (y + t)) =
        P (y + t) * indFun263 Mset (x - y)
      rw [show x + t - (y + t) = x - y by abel]
    calc convExp P (indFun263 Mset) (x + t) - convExp P (indFun263 Mset) x
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ y, (P (y + t) - P y) * indFun263 Mset (x - y) := by
          unfold convExp
          rw [hre, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sub_mul]
      _ = convExp (fun y => P (y + t) - P y) (indFun263 Mset) x := rfl
  rw [heq]
  have hnormInv : ‖((Fintype.card G : ℂ))⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by simp
  have htri : ‖convExp (fun y => P (y + t) - P y) (indFun263 Mset) x‖ ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ y, ‖P (y + t) - P y‖ * ‖indFun263 Mset (x - y)‖ := by
    unfold convExp
    rw [norm_mul, hnormInv]
    refine mul_le_mul_of_nonneg_left ?_ hNnn
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_mul]
  refine le_trans htri ?_
  have hsumInd : (∑ y, ‖indFun263 Mset (x - y)‖ ^ 2) = (Mset.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun y _ => norm_indFun263_sq Mset (x - y))]
    have hreindex : (∑ y, if x - y ∈ Mset then (1 : ℝ) else 0) =
        ∑ z, if z ∈ Mset then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => rfl)
    rw [hreindex, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => ‖P (y + t) - P y‖) (fun y => ‖indFun263 Mset (x - y)‖)
  rw [hsumInd] at hCS
  have hnn : 0 ≤ ∑ y, ‖P (y + t) - P y‖ * ‖indFun263 Mset (x - y)‖ :=
    Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsqrt : (Fintype.card G : ℝ)⁻¹ *
        (∑ y, ‖P (y + t) - P y‖ * ‖indFun263 Mset (x - y)‖) ≤
      (Fintype.card G : ℝ)⁻¹ *
        Real.sqrt ((∑ y, ‖P (y + t) - P y‖ ^ 2) * (Mset.card : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (by rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hCS) hNnn
  refine le_trans hsqrt ?_
  have heqSqrt : (Fintype.card G : ℝ)⁻¹ *
        Real.sqrt ((∑ y, ‖P (y + t) - P y‖ ^ 2) * (Mset.card : ℝ)) =
      Real.sqrt (l2sq262 (fun y => P (y + t) - P y) *
        ((Mset.card : ℝ) / (Fintype.card G : ℝ))) := by
    rw [l2sq262]
    nth_rewrite 1 [← Real.sqrt_sq hNnn]
    rw [← Real.sqrt_mul (sq_nonneg ((Fintype.card G : ℝ)⁻¹))]
    congr 1
    rw [div_eq_mul_inv]
    ring
  rw [heqSqrt]

/-! ## §3. Tuple invariance by iterating single shifts -/

/-- **Iteration over a finset of shifts**: if every `u j` (`j ∈ s`) is a
`δ`-almost-period of `F` at every point, then the total shift
`∑_{j∈s} u j` is a `|s|·δ`-almost-period. Pointwise triangle
inequality, induction on `s`. -/
theorem norm_add_sum_le265 {F : G → ℂ} {κ : Type*} {δ : ℝ} {u : κ → G} :
    ∀ (s : Finset κ), (∀ j ∈ s, ∀ y : G, ‖F (y + u j) - F y‖ ≤ δ) →
      ∀ x : G, ‖F (x + ∑ j ∈ s, u j) - F x‖ ≤ (s.card : ℝ) * δ := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      intro _ x
      simp
  | insert j s hj ih =>
      intro hu x
      have hu' : ∀ i ∈ s, ∀ y : G, ‖F (y + u i) - F y‖ ≤ δ :=
        fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have hstep : ‖F (x + (u j + ∑ i ∈ s, u i)) - F x‖ ≤
          ‖F ((x + ∑ i ∈ s, u i) + u j) - F (x + ∑ i ∈ s, u i)‖ +
            ‖F (x + ∑ i ∈ s, u i) - F x‖ := by
        have hdecomp : F (x + (u j + ∑ i ∈ s, u i)) - F x =
            (F ((x + ∑ i ∈ s, u i) + u j) - F (x + ∑ i ∈ s, u i)) +
              (F (x + ∑ i ∈ s, u i) - F x) := by
          have e : x + (u j + ∑ i ∈ s, u i) = (x + ∑ i ∈ s, u i) + u j := by abel
          rw [e]
          ring
        rw [hdecomp]
        exact norm_add_le _ _
      have h1 : ‖F ((x + ∑ i ∈ s, u i) + u j) - F (x + ∑ i ∈ s, u i)‖ ≤ δ :=
        hu j (Finset.mem_insert_self j s) _
      have h2 := ih hu' x
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      refine le_trans hstep ?_
      calc ‖F ((x + ∑ i ∈ s, u i) + u j) - F (x + ∑ i ∈ s, u i)‖ +
              ‖F (x + ∑ i ∈ s, u i) - F x‖
          ≤ δ + (s.card : ℝ) * δ := add_le_add h1 h2
        _ = ((s.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Tuple invariance from single-shift invariance**: if every
`t ∈ T` is a `δ`-almost-period of `F` at every point, then every
tuple shift `∑ⱼ(b j - a j)` with `a, b` tuples from `T` is a
`2k·δ`-almost-period. (`-a j` is handled by applying the single-shift
bound at `x - a j` and `norm_sub_rev`.) -/
theorem norm_tuple_diff_le265 {F : G → ℂ} {T : Finset G} {δ : ℝ}
    (hsingle : ∀ t ∈ T, ∀ x : G, ‖F (x + t) - F x‖ ≤ δ)
    {k : ℕ} {a b : Fin k → G} (ha : ∀ j, a j ∈ T) (hb : ∀ j, b j ∈ T) (x : G) :
    ‖F (x + ∑ j, (b j - a j)) - F x‖ ≤ (2 * (k : ℝ)) * δ := by
  classical
  have hneg : ∀ t ∈ T, ∀ y : G, ‖F (y + (-t)) - F y‖ ≤ δ := by
    intro t ht y
    have h := hsingle t ht (y - t)
    rw [show (y - t) + t = y by abel, norm_sub_rev] at h
    rw [show y + (-t) = y - t by abel]
    exact h
  have hsumEq : (∑ j, (b j - a j)) = (∑ j, b j) + (∑ j, (-a j)) := by
    rw [Finset.sum_congr rfl (fun j _ => sub_eq_add_neg (b j) (a j)),
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hb1 := norm_add_sum_le265 (u := b) Finset.univ
    (fun j _ y => hsingle (b j) (hb j) y) (x + ∑ j, (-a j))
  have ha1 := norm_add_sum_le265 (u := fun j => (-a j)) Finset.univ
    (fun j _ y => hneg (a j) (ha j) y) x
  simp only [Finset.card_univ, Fintype.card_fin] at hb1 ha1
  rw [hsumEq, show x + ((∑ j, b j) + (∑ j, (-a j))) =
      (x + ∑ j, (-a j)) + ∑ j, b j by abel]
  have hdecomp : F ((x + ∑ j, (-a j)) + ∑ j, b j) - F x =
      (F ((x + ∑ j, (-a j)) + ∑ j, b j) - F (x + ∑ j, (-a j))) +
        (F (x + ∑ j, (-a j)) - F x) := by ring
  calc ‖F ((x + ∑ j, (-a j)) + ∑ j, b j) - F x‖
      ≤ ‖F ((x + ∑ j, (-a j)) + ∑ j, b j) - F (x + ∑ j, (-a j))‖ +
          ‖F (x + ∑ j, (-a j)) - F x‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (k : ℝ) * δ + (k : ℝ) * δ := add_le_add hb1 ha1
    _ = (2 * (k : ℝ)) * δ := by ring

/-! ## §4. The spectrum-Bohr attempt, quantified (unconditional) -/

/-- **Spectrum route for the pair, quantified**: for
`P = 1_A * 1_L` (tree normalization), every
`t ∈ Bohr(Spec_{ηs}(P), ν)` satisfies
`𝔼‖τ_t P - P‖² ≤ ν²·a²·l + 4ηs·√(a·l)`, where `a = |A|/|G|`,
`l = |L|/|G|`. From in-tree Sub287 `l2sq_translate_sub_le262` at
`Γ = Spec_{ηs}(P)`, the trivial bound `‖Âψ‖ ≤ a` with Parseval on
`L̂` (`l2sq262 P ≤ a²l`), and Cauchy--Schwarz
`Σ‖Â‖‖L̂‖ ≤ √(a·l)` (Sub292 `sum_norm_mul_norm_indFun263_le`).

This is the L²-averaging/spectrum attempt of the assignment made
precise: all shifts in the spectrum Bohr set are good in L², so no
Markov step is needed — but the density of that Bohr set in `G` is
only `≥ (ν/10)^{|Spec_{ηs}(P)|}` with
`|Spec_{ηs}(P)|·ηs² ≤ a²l` (in-tree `card_largeSpectrum_le`), so
reaching the `Ss51Output264` target at Sub292's `Dexp` budget forces
`ηs ≲ ε²√η`-scale and `|Spec|` exponential in `log(1/η)` (report §4),
exactly Sub298 §3.2's obstruction. The sampling sub-lemma of §5 is
the SS replacement for this step. -/
theorem l2sq_pair_diff_le_of_specBohr265 {A L : Finset G} {ηs ν : ℝ}
    (hηs : 0 ≤ ηs) (hν : 0 ≤ ν) {t : G}
    (ht : t ∈ bohrSet (specOf262 (convExp (indFun263 A) (indFun263 L)) ηs) ν) :
    l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤
      ν ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) +
        4 * ηs * Real.sqrt (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  have hclose : ∀ ψ ∈ specOf262 (convExp (indFun263 A) (indFun263 L)) ηs,
      ‖ψ t - 1‖ ≤ ν := by
    intro ψ hψ
    exact (mem_bohrSet.mp ht) ψ hψ
  have hoff : ∀ ψ ∉ specOf262 (convExp (indFun263 A) (indFun263 L)) ηs,
      ‖fourierCoeff (convExp (indFun263 A) (indFun263 L)) ψ‖ ≤ ηs := by
    intro ψ hψ
    by_contra hc
    exact hψ (mem_specOf262.mpr (not_le.mp hc).le)
  have hmain := l2sq_translate_sub_le262 hν hηs t hclose hoff
  have hl2 : l2sq262 (convExp (indFun263 A) (indFun263 L)) ≤
      ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
    rw [l2sq262_eq_sum]
    have hterm : ∀ ψ : AddChar G ℂ,
        ‖fourierCoeff (convExp (indFun263 A) (indFun263 L)) ψ‖ ^ 2 =
          ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := by
      intro ψ
      rw [fourierCoeff_convExp, norm_mul, mul_pow]
    rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ)]
    calc (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2)
        ≤ ∑ ψ, (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2) := by
          refine Finset.sum_le_sum fun ψ _ => ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_fourierCoeff_indFun263_le A ψ) 2) (sq_nonneg _)
      _ = (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
          rw [← Finset.mul_sum, sum_norm_sq_fourierCoeff_indFun263]
  have hL1 : fourierL1_262 (convExp (indFun263 A) (indFun263 L)) ≤
      Real.sqrt (((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
    rw [fourierL1_262]
    have hterm : ∀ ψ : AddChar G ℂ,
        ‖fourierCoeff (convExp (indFun263 A) (indFun263 L)) ψ‖ =
          ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 L) ψ‖ := by
      intro ψ
      rw [fourierCoeff_convExp, norm_mul]
    rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ)]
    exact sum_norm_mul_norm_indFun263_le A L
  refine le_trans hmain ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left hl2 (sq_nonneg ν))
    (mul_le_mul_of_nonneg_left hL1 (by positivity))

/-! ## §5. The one named sub-lemma: L² sampling (SS Thm 2.1 at p = 2) -/

/-- Sumset `A + S` as a finset (product image; avoids pointwise
`Finset` instances whose notation is not available here). -/
noncomputable def sumset265 (A S : Finset G) : Finset G :=
  (A ×ˢ S).image (fun p => p.1 + p.2)

/-- **The one remaining sub-lemma — `L²` sampling (Schoen--Sisask
Thm 2.1 at `p = 2`, tree normalization, single-shift form). NOT
proved here and not in-tree.**

SS Thm 2.1 (ss1408.tex:249-252): for `p ≥ 2`, `ε ∈ (0,1)`, `k ∈ ℕ`,
finite `A, L, S` in an abelian group with `|A+S| ≤ K|A|`, there is
`T ⊆ S` with `|T| ≥ 0.99·K^{-Cpk²/ε²}|S|` and
`‖1_A*1_L(·+t) - 1_A*1_L‖_p ≤ ε|A||L|^{1/p}` for all `t ∈ kT-kT`
(unnormalized SS convolution and norm).

Tree conversion at `p = 2` (report §2): SS `1_A*1_L^{SS} = |G|·P`
for tree `P = convExp (indFun263 A) (indFun263 L)`, and SS
`‖·‖_2 = |G|^{1/2}·√(l2sq262 ·)`, so SS's bound is exactly
`l2sq262 (τ_t P - P) ≤ (eps2·a·√l)²` with `a = |A|/|G|`,
`l = |L|/|G|`. SS's tuple conclusion (`t ∈ kT-kT`) follows from the
single-shift form stated here by `L²` triangle`, and conversely
SS's proof produces the single-shift set first; we take the
single-shift form with SS's `k = 1` density exponent
`2·C0·log(2K)/eps2²` (the `+1` in the `Dexp` hypothesis absorbs
`0.99` and `log K ≤ log(2K)`; `C0` is SS's absolute constant).
`S` is specialised to the ambient Bohr set `bohrSet Γ₀ ρ`. -/
def L2Sampling265 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A L : Finset G}
    (eps2 K C0 Dexp : ℝ) : Prop :=
  (0 : ℝ) < C0 → 1 ≤ K → 0 < eps2 → eps2 ≤ 1 →
  (bohrSet Γ₀ ρ).Nonempty →
  ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ) →
  2 * C0 * Real.log (2 * K) / eps2 ^ 2 + 1 ≤ Dexp →
  ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
    Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
    ∀ t ∈ T, l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤
      (eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2

/-! ## §6. Assembly: Ss51Output264 modulo `L2Sampling265` -/

set_option maxHeartbeats 800000 in
/-- **`Ss51Output264` modulo `L2Sampling265`** (the single named
sub-lemma of §5). Hypotheses are exactly KM/SS Thm 5.1's: `0 ≤ ρ`
(so the ambient Bohr set is nonempty), `ε ∈ (0,1]`, `M, L` nonempty,
`η = |M|/|L| ≤ 1` (as `|M| ≤ |L|`), doubling `|A + B| ≤ K|A|` for
`B = bohrSet Γ₀ ρ` with `K ≥ 1`, and `Dexp` at least the `L2Sampling265`
exponent at `eps2 = ε√η/(2(2k+1))`.

Proof: §2 (Cauchy--Schwarz) turns the sub-lemma's `L²` pair bound at
each `t ∈ T` into the pointwise triple bound
`ε·a·m/(2(2k+1))` (using `√η·√(l·m) = m`, §6 `hηmul`); §3 iterates
the `2k` shifts `b j`, `-a j` to the tuple bound `2k·δ₁ ≤ ε·a·m`;
density is passed through from the sub-lemma. -/
theorem ss51Output264_of_L2Sampling265 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} (hρ : 0 ≤ ρ)
    {ε K C0 Dexp : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC0 : 0 < C0)
    (hM : M.Nonempty) (hL : L.Nonempty)
    (hηle : (M.card : ℝ) ≤ (L.card : ℝ)) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {k : ℕ}
    (hDexp : 2 * C0 * Real.log (2 * K) /
        ((ε * Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) /
          (2 * (2 * (k : ℝ) + 1))) ^ 2) + 1 ≤ Dexp)
    (hsub : L2Sampling265 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      (ε * Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) /
        (2 * (2 * (k : ℝ) + 1))) K C0 Dexp) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) k ε Dexp := by
  classical
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL0 : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL
  have hM0 : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM
  set η : ℝ := (M.card : ℝ) / (L.card : ℝ) with hηdef
  set eps2 : ℝ := ε * Real.sqrt η / (2 * (2 * (k : ℝ) + 1)) with heps2def
  have hηpos : 0 < η := div_pos hM0 hL0
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one hL0]
    exact hηle
  have hsqrtη1 : Real.sqrt η ≤ 1 := by
    have h := Real.sqrt_le_sqrt hη1
    rwa [Real.sqrt_one] at h
  have hdenpos : (0 : ℝ) < 2 * (2 * (k : ℝ) + 1) := by positivity
  have heps2pos : 0 < eps2 := by
    rw [heps2def]
    exact div_pos (mul_pos hε (Real.sqrt_pos.mpr hηpos)) hdenpos
  have heps2le1 : eps2 ≤ 1 := by
    rw [heps2def, div_le_one hdenpos]
    calc ε * Real.sqrt η ≤ 1 * 1 :=
          mul_le_mul hε1 hsqrtη1 (Real.sqrt_nonneg η) zero_le_one
      _ ≤ 2 * (2 * (k : ℝ) + 1) := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
  obtain ⟨T, hTsub, hTne, hdens, hpair⟩ :=
    hsub hC0 hK1 heps2pos heps2le1 ⟨0, zero_mem_bohrSet hρ⟩ hdbl hDexp
  -- The `η^{1/2}` cancellation: `√η · √(l·m) = m`.
  have hηmul : Real.sqrt η *
        Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) =
      (M.card : ℝ) / (Fintype.card G : ℝ) := by
    calc Real.sqrt η *
          Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))
        = Real.sqrt (η * (((L.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) :=
          (Real.sqrt_mul hηpos.le _).symm
      _ = Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) := by
          congr 1
          rw [hηdef]
          field_simp
      _ = (M.card : ℝ) / (Fintype.card G : ℝ) :=
          Real.sqrt_sq (by positivity)
  -- Single-shift triple bound (Cauchy--Schwarz, §2).
  have hsingle : ∀ t ∈ T, ∀ x : G,
      ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) /
          (2 * (2 * (k : ℝ) + 1)) := by
    intro t ht x
    rw [triple_eq_pair265 A M L (x + t), triple_eq_pair265 A M L x]
    refine le_trans (norm_convExp_pair_diff_le265
      (P := convExp (indFun263 A) (indFun263 L)) (Mset := M) (t := t) (x := x)) ?_
    have hp := hpair t ht
    have hsqrtle : Real.sqrt (l2sq262
          (fun y => convExp (indFun263 A) (indFun263 L) (y + t) -
            convExp (indFun263 A) (indFun263 L) y) *
        ((M.card : ℝ) / (Fintype.card G : ℝ))) ≤
        Real.sqrt ((eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hp (by positivity))
    refine le_trans hsqrtle ?_
    have heq1 : Real.sqrt ((eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) =
        eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((M.card : ℝ) / (Fintype.card G : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ)) from
          mul_nonneg (mul_nonneg heps2pos.le (by positivity))
            (Real.sqrt_nonneg _))]
    rw [heq1]
    have hldmd : Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((M.card : ℝ) / (Fintype.card G : ℝ)) =
        Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have heq2 : eps2 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((M.card : ℝ) / (Fintype.card G : ℝ)) =
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) /
          (2 * (2 * (k : ℝ) + 1)) := by
      rw [heps2def]
      have hrearr : (ε * Real.sqrt η / (2 * (2 * (k : ℝ) + 1))) *
            ((A.card : ℝ) / (Fintype.card G : ℝ)) *
            Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) =
          (ε * ((A.card : ℝ) / (Fintype.card G : ℝ)) /
            (2 * (2 * (k : ℝ) + 1))) *
            (Real.sqrt η *
              Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
                ((M.card : ℝ) / (Fintype.card G : ℝ)))) := by
        ring
      calc (ε * Real.sqrt η / (2 * (2 * (k : ℝ) + 1))) *
              ((A.card : ℝ) / (Fintype.card G : ℝ)) *
              Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ)) *
              Real.sqrt ((M.card : ℝ) / (Fintype.card G : ℝ))
          = (ε * Real.sqrt η / (2 * (2 * (k : ℝ) + 1))) *
              ((A.card : ℝ) / (Fintype.card G : ℝ)) *
              Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
                ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
            rw [mul_assoc, hldmd]
        _ = (ε * ((A.card : ℝ) / (Fintype.card G : ℝ)) /
              (2 * (2 * (k : ℝ) + 1))) *
              (Real.sqrt η *
                Real.sqrt (((L.card : ℝ) / (Fintype.card G : ℝ)) *
                  ((M.card : ℝ) / (Fintype.card G : ℝ)))) := hrearr
        _ = ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) /
              (2 * (2 * (k : ℝ) + 1)) := by
            rw [hηmul]
            ring
    rw [heq2]
  refine ⟨T, hTsub, hTne, hdens, fun a b ha hb x => ?_⟩
  have htup := norm_tuple_diff_le265 hsingle ha hb x
  refine le_trans htup ?_
  have hbase : (0 : ℝ) ≤ ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
      ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
    mul_nonneg hε.le (by positivity)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [← mul_div_assoc, div_le_iff₀ hdenpos]
  nlinarith [hbase, hk]

/-! ## §7. The unconditional statement is false (no hypotheses in the def) -/

/-- **`Ss51Output264` needs hypotheses**: if `Γ₀` is nonempty and
`ρ < 0`, then `bohrSet Γ₀ ρ = ∅` (every candidate would need
`0 ≤ ‖γx - 1‖ ≤ ρ`), so no nonempty `T ⊆ bohrSet Γ₀ ρ` exists and
`Ss51Output264` is false for every `k, ε, Dexp, A, M, L`. This is
why §6 is stated with the KM hypotheses (`0 ≤ ρ`, `η ≤ 1`,
doubling, `Dexp` lower bound) rather than for `Ss51Output264`
unconditionally. -/
theorem not_ss51Output264_of_bohr_empty265 {Γ₀ : Finset (AddChar G ℂ)}
    {ρ : ℝ} (hΓ : Γ₀.Nonempty) (hρ : ρ < 0)
    {A M L : Finset G} {k : ℕ} {ε Dexp : ℝ} :
    ¬ Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) k ε Dexp := by
  rintro ⟨T, hTsub, hTne, -, -⟩
  obtain ⟨γ, hγ⟩ := hΓ
  obtain ⟨t, ht⟩ := hTne
  have hmem := hTsub ht
  rw [mem_bohrSet] at hmem
  have hle := hmem γ hγ
  have hnn : (0 : ℝ) ≤ ρ := le_trans (norm_nonneg _) hle
  linarith

end Erdos787Analytic.Sub299Ss51
