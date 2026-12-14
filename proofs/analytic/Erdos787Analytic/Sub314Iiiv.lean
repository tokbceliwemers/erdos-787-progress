import Erdos787Analytic.Sub310FibreLemma2

/-!
# Sub268 — (iii-V) of Sub310: span-Γ mass proved; closeness-on-span is false;
# corrected dichotomy lemma (v2) with no (iii-V) assumption

Target: input (iii-V) (`hVrel`) of
`Sub310FibreLemma2.fibreConditionalMeanLemma267_proved`, verbatim

`(|G|/|B|)(1+c₀) ≤ ∑ ψ, ‖relCoeff264 X ψ‖² ‖μ̂_{B'}ψ‖²`
at every regular `ρ' ∈ [floor265, 2·floor265]`, `B' = Bohr(insert χ Γ, ρ')`.

What is proved here (namespace `Erdos787Analytic.Sub314Iiiv`):

* `spanChars268 γ := {ψ | ∀ y ∈ coordKer γ, ψ y = 1}` (the annihilator of
  `ker Φ_γ`, i.e. span Γ operationally) and the exact quotient-Parseval
  identity `spanSum_eq_chiSq_add_one268`:
  `∑_{ψ ∈ spanChars268 γ} ‖relCoeff264 X ψ‖² = chiSq γ X + 1`
  (via `sum_sq_quotient_eq_chiSq_add_one`, ChangEntropyIncrement:2145,
  and the bijection `AddChar (G ⧸ ker Φ_γ) ≃ spanChars268 γ`).
* `spanMass_ge268`: the span-Γ mass bound
  `|G|/|B| ≤ ∑_{ψ ∈ spanChars268 γ} ‖relCoeff264 X ψ‖²`
  for `X ⊆ B = Bohr(Γ,ρ)`, by Cauchy over `Φ_γ`-fibres meeting `B`
  (`chiSq_add_one` + `|B| = |T|·|ker Φ_γ|`).  This is the unweighted
  span-mass half of the assigned argument; its normalisation is the
  verbatim Sub296 one (`relCoeff264 X ψ = μ̂_X ψ`, total Parseval
  `∑‖relCoeff‖² = |G|/|X| = (|G|/|B|)/β`, `β = |X|/|B|`).
* `weighted_ge_of_subset268`: a span-restricted weighted bound implies
  the full weighted bound (off-span terms are `≥ 0`) — the correct
  sufficient form of (iii-V) to ask a modelling step for.
* `FibreConditionalMeanLemma267_v2` (no (iii-V), no (iii-Q)), proved:
  conclusions (i) verbatim, unconditional `Q`-gain
  `(|X|/|S|)τ₀²/2 ≤ Q_γ(μ_S,χ)/2` (Sub310 §E), span mass (above),
  off-spectrum mass `≥ 8` from `¬dom` (Sub296), and at every regular
  `ρ' ∈ [floor,2·floor]` the dichotomy
  `(∃ x', β(1+c₀) ≤ dens127 S B' x') ∨ (weightedSum < (|G|/|B|)(1+c₀))`,
  plus the diagonal shadow `1 + τ₀²/4 ≤ weightedSum` (Sub310) and
  `weightedSum ≤ |G|/|X|` (total Parseval bound).

What is NOT proved, and why (iii-V) itself is not claimed: the assigned
route needs `‖μ̂_{B'}ψ‖ ≥ 1/2` on all of span(Γ∪{χ}).  That is false for
large powers (see report: `G = ZMod 100`, `ψ = γ²⁵`, `‖μ̂_{B'}ψ‖ = 1/13`).
Also (iii-V) implies `β ≤ 1/(1+c₀)` (weighted `≤` total Parseval), which
is not among the hypotheses.  So (iii-V) remains a genuine extra
modelling hypothesis; v2 isolates exactly the per-radius alternative.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub310FibreLemma2

namespace Erdos787Analytic.Sub314Iiiv

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Span-Γ characters and quotient Parseval -/

/-- Span-Γ characters, operationally: characters trivial on `ker Φ_γ`.
These are exactly the characters factoring through `G ⧸ ker Φ_γ`. -/
noncomputable def spanChars268 {k : ℕ} (γ : Fin k → AddChar G ℂ) :
    Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ => ∀ y ∈ coordKer γ, ψ y = 1)

theorem mem_spanChars268 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ψ : AddChar G ℂ} :
    ψ ∈ spanChars268 γ ↔ ∀ y ∈ coordKer γ, ψ y = 1 := by
  classical
  simp [spanChars268]

set_option maxHeartbeats 800000 in
/-- **Span-Γ Parseval:** `∑_{ψ trivial on ker Φ_γ} ‖relCoeff264 X ψ‖²
= chiSq γ X + 1`.  Via Parseval on the quotient by `ker Φ_γ`
(`sum_sq_quotient_eq_chiSq_add_one`) and the bijection between quotient
characters and span-Γ characters (pullback along `G →+ G ⧸ ker Φ_γ`,
inverse `charQuotLift`). -/
theorem spanSum_eq_chiSq_add_one268 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {X : Finset G} (hX : X.Nonempty) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2) = chiSq γ X + 1 := by
  classical
  set K : AddSubgroup G := coordKerSubgroup γ with hKdef
  set π : G →+ (G ⧸ K) := QuotientAddGroup.mk' K with hπdef
  set pull : AddChar (G ⧸ K) ℂ → AddChar G ℂ :=
    fun ψ => ψ.compAddMonoidHom π with hpulldef
  have hsurj : Function.Surjective π := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  have hinj : Function.Injective pull := by
    intro ψ1 ψ2 hψ
    ext q
    obtain ⟨x, rfl⟩ := hsurj q
    have h := DFunLike.ext_iff.mp hψ x
    exact h
  have himage : Finset.univ.image pull = spanChars268 γ := by
    ext ψ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_spanChars268]
    constructor
    · rintro ⟨ψQ, rfl⟩
      intro y hy
      have hyK : y ∈ K := mem_coordKerSubgroup.mpr (mem_coordKer.mp hy)
      have hπy : π y = 0 := by
        have heq : π y = π 0 := by
          show QuotientAddGroup.mk y = QuotientAddGroup.mk (0 : G)
          rw [QuotientAddGroup.eq]
          simpa using (coordKerSubgroup γ).neg_mem hyK
        exact heq.trans (map_zero π)
      show ψQ (π y) = 1
      rw [hπy]
      exact ψQ.map_zero_eq_one
    · intro hψ
      refine ⟨charQuotLift ψ (fun x hxK =>
        hψ x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK))), ?_⟩
      ext x
      show charQuotLift ψ (fun x hxK =>
        hψ x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK))) (π x) = ψ x
      exact charQuotLift_comp_mk ψ _ x
  have hcoeff : ∀ ψQ : AddChar (G ⧸ K) ℂ,
      (∑ q, (((∑ x ∈ Finset.univ.filter (fun x => π x = q),
          subsetProb X x : ℝ)) : ℂ) * (starRingEnd ℂ) (ψQ q)) =
        relCoeff264 X (pull ψQ) := by
    intro ψQ
    have hE : (∑ q, (((∑ x ∈ Finset.univ.filter (fun x => π x = q),
          subsetProb X x : ℝ)) : ℂ) * (starRingEnd ℂ) (ψQ q)) =
        ∑ x, ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ (π x)) := by
      calc
        (∑ q, (((∑ x ∈ Finset.univ.filter (fun x => π x = q),
            subsetProb X x : ℝ)) : ℂ) * (starRingEnd ℂ) (ψQ q)) =
            ∑ q, ∑ x ∈ Finset.univ.filter (fun x => π x = q),
              ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ (π x)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hterm : ∀ x ∈ Finset.univ.filter (fun x => π x = q),
              ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ (π x)) =
                ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ q) := by
            intro x hx
            rw [(Finset.mem_filter.mp hx).2]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hterm x hx]
        _ = ∑ x, ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ (π x)) :=
          Finset.sum_fiberwise Finset.univ π _
    calc (∑ q, (((∑ x ∈ Finset.univ.filter (fun x => π x = q),
            subsetProb X x : ℝ)) : ℂ) * (starRingEnd ℂ) (ψQ q)) =
          ∑ x, ((subsetProb X x : ℝ) : ℂ) * (starRingEnd ℂ) (ψQ (π x)) := hE
      _ = ∑ x, ((subsetProb X x : ℝ) : ℂ) *
            (starRingEnd ℂ) ((pull ψQ) x) :=
          Finset.sum_congr rfl fun x _ => by
            rw [show ψQ (π x) = (pull ψQ) x from rfl]
      _ = relCoeff264 X (pull ψQ) :=
          sum_uniformSubset_mul_conj_eq_fourierCoeff hX _
  calc (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2) =
        ∑ ψ ∈ Finset.univ.image pull, ‖relCoeff264 X ψ‖ ^ 2 := by rw [himage]
    _ = ∑ ψQ : AddChar (G ⧸ K) ℂ, ‖relCoeff264 X (pull ψQ)‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ hab => hinj hab)
    _ = ∑ ψQ : AddChar (G ⧸ K) ℂ,
          ‖∑ q, (((∑ x ∈ Finset.univ.filter (fun x => π x = q),
            subsetProb X x : ℝ)) : ℂ) * (starRingEnd ℂ) (ψQ q)‖ ^ 2 :=
        Finset.sum_congr rfl fun ψQ _ => by rw [hcoeff ψQ]
    _ = chiSq γ X + 1 := sum_sq_quotient_eq_chiSq_add_one hX

/-! ## §B. Span-Γ mass lower bound -/

/-- **Span-Γ mass:** for nonempty `X ⊆ B = Bohr(Γ,ρ)`,
`(|G|/|B|) ≤ ∑_{ψ ∈ span Γ} ‖relCoeff264 X ψ‖²`.
Proof: span Parseval (§A) gives `chiSq γ X + 1 = |Im Φ| · ∑_v P_v²`
with `P_v` the `Φ_γ`-fibre masses of `μ_X`; `P_v = 0` off the fibres
meeting `B`, there are `|T|` of those with `|T|·|ker Φ_γ| = |B|`
(`B` is `Φ_γ`-saturated), and Cauchy gives `∑_v P_v² ≥ 1/|T|`;
`|Im Φ|/|T| = |G|/|B|` since `|Im Φ|·|ker Φ_γ| = |G|`. -/
theorem spanMass_ge268 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {X : Finset G} (hρ0 : 0 < ρ) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ) :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
      ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 := by
  classical
  have hBposR : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hKpos : 0 < (coordKer γ).card :=
    Finset.card_pos.mpr ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩
  have hKposR : (0 : ℝ) < ((coordKer γ).card : ℝ) := by exact_mod_cast hKpos
  -- Saturation: a `Φ_γ`-fibre meeting `B` is contained in `B`.
  have hsat : ∀ v : (Finset.univ.image (coordMap γ)),
      ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
        bohrSet (Finset.univ.image γ) ρ).Nonempty →
      (Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
        bohrSet (Finset.univ.image γ) ρ =
        Finset.univ.filter (fun x => coordMapImage γ x = v) := by
    intro v hv
    obtain ⟨x0, hx0⟩ := hv
    have hx0B := (Finset.mem_inter.mp hx0).2
    have hx0F := (Finset.mem_inter.mp hx0).1
    refine Finset.Subset.antisymm Finset.inter_subset_left ?_
    intro x hxF
    have hΦ : coordMapImage γ x = coordMapImage γ x0 := by
      rw [(Finset.mem_filter.mp hxF).2, (Finset.mem_filter.mp hx0F).2]
    have hcoord : coordMap γ x = coordMap γ x0 := by
      have h := congrArg Subtype.val hΦ
      simp only [coordMapImage_apply] at h
      exact h
    refine Finset.mem_inter.mpr ⟨hxF, ?_⟩
    rw [mem_bohrSet] at hx0B ⊢
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hψ
    have hγ : γ j x = γ j x0 := congrFun hcoord j
    rw [hγ]
    exact hx0B (γ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  set T : Finset (Finset.univ.image (coordMap γ)) :=
    Finset.univ.filter (fun v =>
      ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
        bohrSet (Finset.univ.image γ) ρ).Nonempty) with hTdef
  have hterm : ∀ v : (Finset.univ.image (coordMap γ)),
      ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
        bohrSet (Finset.univ.image γ) ρ).card =
        if v ∈ T then (coordKer γ).card else 0 := by
    intro v
    by_cases hv : v ∈ T
    · rw [if_pos hv]
      have hne : ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
          bohrSet (Finset.univ.image γ) ρ).Nonempty := by
        have hv2 := hv
        rw [hTdef] at hv2
        exact (Finset.mem_filter.mp hv2).2
      rw [hsat v hne, filter_coordMapImage, card_fiber_eq_card_ker γ v.property]
    · rw [if_neg hv]
      have hempty : (Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
          bohrSet (Finset.univ.image γ) ρ = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        have hvmem : v ∈ T := by
          rw [hTdef]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        exact hv hvmem
      simp [hempty]
  have hTcard : T.card * (coordKer γ).card =
      (bohrSet (Finset.univ.image γ) ρ).card := by
    have hpart : (bohrSet (Finset.univ.image γ) ρ).card =
        ∑ v : (Finset.univ.image (coordMap γ)),
          ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
            bohrSet (Finset.univ.image γ) ρ).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (fun x _ => Finset.mem_univ (coordMapImage γ x))]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_inter, true_and]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hpart]
    have hsumEq : (∑ v : (Finset.univ.image (coordMap γ)),
          ((Finset.univ.filter (fun x => coordMapImage γ x = v)) ∩
            bohrSet (Finset.univ.image γ) ρ).card) =
        ∑ v : (Finset.univ.image (coordMap γ)),
          (if v ∈ T then (coordKer γ).card else 0) :=
      Finset.sum_congr rfl fun v _ => hterm v
    rw [hsumEq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul]
  set P : (Finset.univ.image (coordMap γ)) → ℝ := fun v =>
    ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
      (if x ∈ X then ((X.card : ℝ))⁻¹ else 0) with hPdef
  have hP1 : (∑ v, P v) = 1 := by
    have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ)
      (fun x => if x ∈ X then ((X.card : ℝ))⁻¹ else 0)
    rw [sum_uniformSubset_eq_one hX] at h
    exact h
  have hPT : (∑ v ∈ T, P v) = 1 := by
    rw [← hP1]
    refine Finset.sum_subset (Finset.subset_univ T) ?_
    intro v _ hvT
    have hPX : ∀ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
        (if x ∈ X then ((X.card : ℝ))⁻¹ else 0) = 0 := by
      intro x hx
      by_cases hxX : x ∈ X
      · exfalso
        apply hvT
        rw [hTdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          ⟨x, Finset.mem_inter.mpr ⟨hx, hXB hxX⟩⟩⟩
      · simp [hxX]
    show (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
      (if x ∈ X then ((X.card : ℝ))⁻¹ else 0)) = 0
    exact Finset.sum_eq_zero fun x hx => hPX x hx
  have hCS : (1 : ℝ) ≤ (T.card : ℝ) * ∑ v ∈ T, (P v) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) P
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
    rw [hPT] at h
    simpa using h
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    have hne : T.Nonempty := by
      refine ⟨coordMapImage γ 0, ?_⟩
      rw [hTdef]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0,
        Finset.mem_inter.mpr ⟨?_, zero_mem_bohrSet hρ0.le⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hImK : ((Finset.univ.image (coordMap γ)).card : ℝ) *
      ((coordKer γ).card : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast card_image_mul_card_ker γ
  have hTK : (T.card : ℝ) * ((coordKer γ).card : ℝ) =
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast hTcard
  have hImT : ((Finset.univ.image (coordMap γ)).card : ℝ) / (T.card : ℝ) =
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    have h := (mul_div_mul_right
      ((Finset.univ.image (coordMap γ)).card : ℝ) (T.card : ℝ)
      hKposR.ne').symm
    rw [hImK, hTK] at h
    exact h
  have hge : (1 : ℝ) / (T.card : ℝ) ≤ ∑ v ∈ T, (P v) ^ 2 := by
    rw [div_le_iff₀ hTpos, mul_comm (∑ v ∈ T, (P v) ^ 2) ((T.card : ℝ))]
    exact hCS
  have hsumTle : (∑ v ∈ T, (P v) ^ 2) ≤ ∑ v, (P v) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun v _ _ => sq_nonneg (P v))
  calc ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) =
        ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ((1 : ℝ) / (T.card : ℝ)) := by rw [mul_one_div, hImT]
    _ ≤ ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v ∈ T, (P v) ^ 2 :=
        mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
    _ ≤ ((Finset.univ.image (coordMap γ)).card : ℝ) * ∑ v, (P v) ^ 2 :=
        mul_le_mul_of_nonneg_left hsumTle (Nat.cast_nonneg _)
    _ = ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 := by
        have h1 := spanSum_eq_chiSq_add_one268 (γ := γ) hX
        rw [chiSq_add_one] at h1
        exact h1.symm

/-! ## §C. Span-restricted weighted bound ⇒ full weighted bound -/

/-- **Corrected sufficient form of (iii-V):** it suffices to prove the
weighted bound summed only over any subset `U` of characters (e.g.
span(Γ∪{χ})); off-`U` terms are nonnegative.  Sub310's density
argument then applies verbatim at that radius. -/
theorem weighted_ge_of_subset268 {U : Finset (AddChar G ℂ)} {B' X : Finset G}
    {t : ℝ}
    (h : t ≤ ∑ ψ ∈ U, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) :
    t ≤ ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 :=
  le_trans h (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun ψ _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) 2)
      (pow_nonneg (norm_nonneg _) 2)))

/-! ## §D. Density at one radius from the weighted bound (Sub310 §F/H) -/

/-- Density conclusion of Sub310's lemma at a single radius, from the
weighted bound at that radius plus the link (ii).  This is Sub310's
density argument (`exists_dens_ge_alpha_mul_sum127` for `X`, then
`dens127_translate_le267`), isolated so v2 can case-split on the
weighted bound per radius. -/
theorem exists_dens_of_weighted_ge268 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ} {S X : Finset G} (hX : X.Nonempty) (hρ0 : 0 < ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} {c₀ ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hV : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
      ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) :
    ∃ x' : G,
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  classical
  obtain ⟨x0, hx0eq⟩ := hlink
  have hmemS : ∀ t ∈ X, x0 + t ∈ S := mem_S_of_link267 hx0eq
  have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'pos.le⟩
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  obtain ⟨x', hx'⟩ := exists_dens_ge_alpha_mul_sum127 X
    (bohrSet (insert χ (Finset.univ.image γ)) ρ') hX hB'ne
  have hαnn : (0 : ℝ) ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  have hαV : ((X.card : ℝ) / (Fintype.card G : ℝ)) *
        (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀)) ≤
      ((X.card : ℝ) / (Fintype.card G : ℝ)) *
        ∑ ψ : AddChar G ℂ, ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hV hαnn
  have heqα : ((X.card : ℝ) / (Fintype.card G : ℝ)) *
        (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀)) =
      ((X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) := by
    field_simp [hGpos.ne', hBpos.ne', hXpos.ne']
  have htrans : dens127 X
        (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ≤
      dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') (x0 + x') :=
    dens127_translate_le267 hmemS hB'ne x'
  refine ⟨x0 + x', ?_⟩
  linarith [heqα.le, hαV, hx', htrans]

/-! ## §E. Corrected lemma 267_v2: no (iii-V), no (iii-Q) -/

/-- **Corrected fibre-conditional-mean lemma (v2).**  Sub310's 267 setup
with (i) activity and (ii) link, but *without* (iii-Q) and (iii-V) as
hypotheses.  Conclusions: `τ := τ₀` satisfies activity bounds; the
`Q`-gain with the explicit setup-dependent constant
`(|X|/|S|)τ₀²/2 ≤ Q_γ(μ_S,χ)/2` (Sub310 §E, unconditional); span-Γ mass
`≥ |G|/|B|` (§B); off-spectrum mass `≥ 8` from `¬dom` (Sub296); and at
every regular `ρ' ∈ [floor,2·floor]`:
*(density gain) ∨ (weighted sum `< (|G|/|B|)(1+c₀)`)*, together with the
diagonal shadow `1 + τ₀²/4 ≤ weightedSum` and `weightedSum ≤ |G|/|X|`.
The density branch is exactly Sub310's density conclusion, proved from
the weighted bound at that radius (§D); where the weighted bound
fails, no density claim is made — that failure is the second branch. -/
def FibreConditionalMeanLemma267_v2 (c₀ : ℝ) : Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ))
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0)),
    ∃ (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧
      (((X.card : ℝ) / (S.card : ℝ)) * τ ^ 2 / 2 ≤
        condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2) ∧
      (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
        ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2) ∧
      ((8 : ℝ) ≤ ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖relCoeff264 X ψ‖),
        ‖relCoeff264 X ψ‖ ^ 2) ∧
      ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
        ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
        IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
        ((∃ x' : G,
            ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
              (1 + c₀) ≤
              dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x') ∨
          (∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
              ‖fourierCoeff (densityOfSubset
                (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 <
            ((Fintype.card G : ℝ) /
              ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀))) ∧
        (1 + τ ^ 2 / 4 ≤ ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset
              (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) ∧
        (∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset
              (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 ≤
          (Fintype.card G : ℝ) / (X.card : ℝ))

/-- **Proof of v2.**  `τ := τ₀`.  `Q`: Sub310 §E.  Span mass: §B.
Off-mass: Sub296 `eight_le_sum_sq_off_rel264`.  Per radius: case-split
on the weighted bound (§D for the density branch); diagonal shadow by
Sub310 `one_add_quarter_le_relSum267` using `ρ' ≤ 1/8 ≤ 1/2` from the
floor bounds; upper bound by `sum_mu_sq127_le`.  No (iii-V)/(iii-Q)
hypothesis is used. -/
theorem fibreConditionalMeanLemma267_v2_proved (c₀ : ℝ) :
    FibreConditionalMeanLemma267_v2 (G := G) c₀ := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB hnd χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink
  classical
  refine ⟨τ0, hχact, hτ0pos, hτ014, hτ0coeff, ?_, ?_, ?_, ?_⟩
  · have hQ := condMeanSq_ge_of_link267 hS hX hlink χ hτ0pos.le hτ0coeff
    linarith [hQ]
  · exact spanMass_ge268 hρ0 hX hXB
  · exact eight_le_sum_sq_off_rel264 hX hnd
  · intro ρ' hρ'ge hρ'le2F hreg'
    have hfloor := floor265_bounds267 hρ0 hdpos hτ0pos hτ014 hX hXB
    have hρ'pos : 0 < ρ' := lt_of_lt_of_le hfloor.1 hρ'ge
    have hρ'half : ρ' ≤ 1 / 2 := by linarith [hfloor.2, hρ'le2F, hρ2]
    have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
      ⟨0, zero_mem_bohrSet hρ'pos.le⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases hV : ((Fintype.card G : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
          ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset
              (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2
      · exact Or.inl (exists_dens_of_weighted_ge268 hX hρ0 hlink hρ'pos hV)
      · push_neg at hV
        exact Or.inr hV
    · exact one_add_quarter_le_relSum267 hX hχact hτ0pos.le hτ0coeff
        hρ'pos.le hρ'half
    · exact sum_mu_sq127_le hX hB'ne

/-- **(iii-V) from a span-restricted weighted bound, feeding Sub310.**
If at a given regular `ρ'` the weighted bound holds summed over
span(Γ∪{χ}) characters (operationally `spanChars268` of the snoc
family) — or over any subset `U` — then Sub310's (iii-V) holds at
`ρ'`, and hence Sub310's density conclusion holds there (§D).  This
is the exact modelling input still needed: a *weighted* span bound.
The *unweighted* span bound (§B) does not supply it, because
`‖μ̂_{B'}ψ‖ ≥ 1/2` fails on span powers in general (report §2). -/
theorem hVrel_of_spanWeighted268 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ} {S X : Finset G} (hX : X.Nonempty) (hρ0 : 0 < ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} {c₀ ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hspan : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) :
    ∃ x' : G,
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' :=
  exists_dens_of_weighted_ge268 hX hρ0 hlink hρ'pos
    (weighted_ge_of_subset268 hspan)

end Erdos787Analytic.Sub314Iiiv
