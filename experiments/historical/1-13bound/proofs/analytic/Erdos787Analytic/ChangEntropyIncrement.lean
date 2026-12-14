import Erdos787Analytic.CoordinateFibers
import Erdos787Analytic.FiniteEntropy

/-!
# One-step entropy increment for coordinate maps

This module specializes the abstract conditional-entropy deficit to
coordinate fibers.  The values of the coordinate map are taken in the
finite subtype of its image, so that the finite entropy lemmas apply.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}

/-- The coordinate map, with codomain restricted to its finite image. -/
noncomputable def coordMapImage (γ : Fin k → AddChar G ℂ) :
    G → (Finset.univ.image (coordMap γ)) :=
  fun x => ⟨coordMap γ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩

omit [DecidableEq G] in
theorem coordMapImage_apply {γ : Fin k → AddChar G ℂ} (x : G) :
    (coordMapImage γ x : Fin k → ℂ) = coordMap γ x := rfl

/-- A character, with codomain restricted to its finite image. -/
noncomputable def charImage (δ : AddChar G ℂ) :
    G → (Finset.univ.image δ) :=
  fun x => ⟨δ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩

omit [DecidableEq G] in
theorem charImage_apply {δ : AddChar G ℂ} (x : G) :
    (charImage δ x : ℂ) = δ x := rfl

omit [DecidableEq G] in
theorem filter_coordMapImage (γ : Fin k → AddChar G ℂ)
    (v : (Finset.univ.image (coordMap γ))) :
    Finset.univ.filter (fun x => coordMapImage γ x = v) =
      Finset.univ.filter (fun x => coordMap γ x = (v : Fin k → ℂ)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordMapImage,
    Subtype.ext_iff]

set_option maxHeartbeats 800000 in
/-- The weighted sum of log fiber sizes over the image of a coordinate map
is constant: every fiber over the image has cardinality `|ker Φ|`. -/
theorem sum_mul_log_card_coordFiber (γ : Fin k → AddChar G ℂ)
    (p : G → ℝ) (_hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ v : (Finset.univ.image (coordMap γ)),
        (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
          Real.log ((Finset.univ.filter
            (fun i => coordMapImage γ i = v)).card)) =
      Real.log ((coordKer γ).card : ℝ) := by
  classical
  have hterm : ∀ v : (Finset.univ.image (coordMap γ)),
      (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
          Real.log ((Finset.univ.filter
            (fun i => coordMapImage γ i = v)).card) =
        (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
          Real.log ((coordKer γ).card : ℝ) := by
    intro v
    rw [filter_coordMapImage, card_fiber_eq_card_ker γ v.property]
  rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_mul]
  have hsum : (∑ v : (Finset.univ.image (coordMap γ)),
      ∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) = 1 := by
    have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ) p
    rwa [hp1] at h
  rw [hsum, one_mul]

set_option maxHeartbeats 1200000 in
/-- One-step entropy increment bound for adjoining a character `δ` that is
nonconstant on `ker Φ`: the joint entropy of `(Φ, δ)` is at most the entropy
of `Φ`, plus `log |ker Φ|`, minus half the squared modulus of the
`p`-mean of `conj δ`. -/
theorem entropy_coordMapImage_charImage_le {γ : Fin k → AddChar G ℂ}
    {δ : AddChar G ℂ} (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1)
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    entropy (fun q : (Finset.univ.image (coordMap γ)) ×
          (Finset.univ.image δ) =>
        ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) ≤
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v), p i) +
        Real.log ((coordKer γ).card : ℝ) -
          ‖∑ i, (p i : ℂ) * (starRingEnd ℂ) (δ i)‖ ^ 2 / 2 := by
  classical
  set U : G → ℂ := fun i => (starRingEnd ℂ) (δ i) with hUdef
  have hU : ∀ i, ‖U i‖ ≤ 1 := by
    intro i
    simp [hUdef, AddChar.norm_apply]
  have hsum : ∀ v : (Finset.univ.image (coordMap γ)),
      (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), U i) = 0 := by
    intro v
    rw [filter_coordMapImage]
    have hconj : (∑ i ∈ Finset.univ.filter
          (fun i => coordMap γ i = (v : Fin k → ℂ)), U i) =
        (starRingEnd ℂ) (∑ i ∈ Finset.univ.filter
          (fun i => coordMap γ i = (v : Fin k → ℂ)), δ i) := by
      rw [map_sum]
    rw [hconj, sum_char_eq_zero_of_exists_mem_ker_ne_one hδ]
    simp
  have hchain := entropy_prod_eq_add_entropy_cond p hp hp1
    (coordMapImage γ) (charImage δ)
  have hcond := sum_mul_entropy_condZ_le p hp hp1
    (coordMapImage γ) (charImage δ) U hU hsum
  have hJensen := sq_abs_sum_le_sum_sq_abs_condMean p hp hp1
    (coordMapImage γ) U
  have hlog := sum_mul_log_card_coordFiber γ p hp hp1
  have hcondle : (∑ v, (∑ i ∈ Finset.univ.filter
        (fun i => coordMapImage γ i = v), p i) *
        entropy (fun z =>
          (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v ∧ charImage δ i = z), p i) /
            (∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i))) ≤
      Real.log ((coordKer γ).card : ℝ) -
        ‖∑ i, (p i : ℂ) * U i‖ ^ 2 / 2 := by
    refine hcond.trans ?_
    have hsplit : (∑ v, ((∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
            Real.log ((Finset.univ.filter
              (fun i => coordMapImage γ i = v)).card) -
          (1 / 2) * (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
            ‖(∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), (p i : ℂ) * U i) /
              ((∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2)) =
        Real.log ((coordKer γ).card : ℝ) -
          (1 / 2) * ∑ v, (∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i) *
            ‖(∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), (p i : ℂ) * U i) /
              ((∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, hlog, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    have hUeq : (∑ i, (p i : ℂ) * U i) =
        ∑ i, (p i : ℂ) * (starRingEnd ℂ) (δ i) := rfl
    linarith [hJensen]
  rw [hchain]
  have hUeq : (∑ i, (p i : ℂ) * U i) =
      ∑ i, (p i : ℂ) * (starRingEnd ℂ) (δ i) := rfl
  rw [hUeq] at hcondle
  linarith [hcondle]

set_option maxHeartbeats 800000 in
/-- The mean of `conj δ` under the uniform distribution on a nonempty
subset `A` is the Fourier coefficient of the normalized subset density. -/
theorem sum_uniformSubset_mul_conj_eq_fourierCoeff {A : Finset G}
    (hA : A.Nonempty) (δ : AddChar G ℂ) :
    (∑ x, (((if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
        (starRingEnd ℂ) (δ x)) =
      fourierCoeff (densityOfSubset A) δ := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hA0 : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold fourierCoeff densityOfSubset
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp only [hx, ite_true]
    push_cast
    field_simp [hN, hA0]
  · simp [hx]

omit [AddCommGroup G] [Fintype G] in
/-- The uniform distribution on a nonempty subset is a probability mass
function. -/
theorem uniformSubset_nonneg {A : Finset G} (x : G) :
    0 ≤ (if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ) := by
  split_ifs <;> positivity

omit [AddCommGroup G] in
theorem sum_uniformSubset_eq_one {A : Finset G} (hA : A.Nonempty) :
    (∑ x, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) = 1 := by
  classical
  have hA0 : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hA0

set_option maxHeartbeats 1200000 in
/-- One-step entropy increment bound for the uniform distribution on a
subset, expressed through the Fourier coefficient of its density. -/
theorem entropy_coordMapImage_charImage_le_uniformSubset
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1) {A : Finset G} (hA : A.Nonempty) :
    entropy (fun q : (Finset.univ.image (coordMap γ)) ×
          (Finset.univ.image δ) =>
        ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
        Real.log ((coordKer γ).card : ℝ) -
          ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 := by
  have h := entropy_coordMapImage_charImage_le (γ := γ) (δ := δ) hδ
    (p := fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else (0 : ℝ))
    (fun i => uniformSubset_nonneg i) (sum_uniformSubset_eq_one hA)
  rwa [sum_uniformSubset_mul_conj_eq_fourierCoeff hA δ] at h

set_option maxHeartbeats 800000 in
omit [Fintype G] [DecidableEq G] in
/-- Pointwise formula for the coordinate map of the family obtained by
adjoining `δ` as the last coordinate. -/
theorem coordMap_snoc (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) (x : G) :
    coordMap (Fin.snoc γ δ) x = Fin.snoc (coordMap γ x) (δ x) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [coordMap, Fin.snoc_last]
  · intro j
    simp [coordMap, Fin.snoc_castSucc]

/-- The finite set of functions obtained by adjoining an arbitrary value
from the image of `δ` to an arbitrary value from the image of `coordMap γ`
as last coordinate. -/
noncomputable def coordPairImage (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    Finset (Fin (k + 1) → ℂ) :=
  Finset.univ.image (fun q : (Finset.univ.image (coordMap γ)) ×
      (Finset.univ.image δ) => Fin.snoc (q.1 : Fin k → ℂ) (q.2 : ℂ))

/-- The map from the product of the two image subtypes to the pair-image
subtype, adjoining the second value as last coordinate. -/
noncomputable def pairSnocMap (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    (Finset.univ.image (coordMap γ)) × (Finset.univ.image δ) →
      (coordPairImage γ δ) :=
  fun q => ⟨Fin.snoc (q.1 : Fin k → ℂ) (q.2 : ℂ),
    Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩⟩

omit [DecidableEq G] in
theorem pairSnocMap_injective (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    Function.Injective (pairSnocMap γ δ) := by
  intro q q' h
  have hval : ((pairSnocMap γ δ q) : Fin (k + 1) → ℂ) =
      ((pairSnocMap γ δ q') : Fin (k + 1) → ℂ) :=
    Subtype.ext_iff.mp h
  simp only [pairSnocMap] at hval
  have h1 : (q.1 : Fin k → ℂ) = (q'.1 : Fin k → ℂ) := by
    funext i
    have hi := congrFun hval (Fin.castSucc i)
    simpa [Fin.snoc_castSucc] using hi
  have h2 : (q.2 : ℂ) = (q'.2 : ℂ) := by
    have hi := congrFun hval (Fin.last k)
    simpa [Fin.snoc_last] using hi
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- The joint coordinate map into the pair-image subtype. -/
noncomputable def coordMapPair (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    G → (coordPairImage γ δ) :=
  fun x => ⟨Fin.snoc (coordMap γ x) (δ x),
    Finset.mem_image.mpr ⟨(coordMapImage γ x, charImage δ x),
      Finset.mem_univ _, rfl⟩⟩

omit [DecidableEq G] in
theorem pairSnocMap_comp_joint (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ)
    (x : G) :
    pairSnocMap γ δ (coordMapImage γ x, charImage δ x) =
      coordMapPair γ δ x := rfl

/-- Inclusion of the extended coordinate image into the pair image. -/
noncomputable def coordNextToPair (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    (Finset.univ.image (coordMap (Fin.snoc γ δ))) → (coordPairImage γ δ) :=
  fun w => ⟨(w : Fin (k + 1) → ℂ), by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp w.property
    rw [← hx, coordMap_snoc]
    exact Finset.mem_image.mpr
      ⟨(coordMapImage γ x, charImage δ x), Finset.mem_univ _, rfl⟩⟩

omit [DecidableEq G] in
theorem coordNextToPair_injective (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    Function.Injective (coordNextToPair γ δ) := by
  intro a b h
  have hval : ((coordNextToPair γ δ a) : Fin (k + 1) → ℂ) =
      ((coordNextToPair γ δ b) : Fin (k + 1) → ℂ) :=
    Subtype.ext_iff.mp h
  exact Subtype.ext hval

omit [DecidableEq G] in
theorem coordNextToPair_comp_coordMapImage (γ : Fin k → AddChar G ℂ)
    (δ : AddChar G ℂ) (x : G) :
    coordNextToPair γ δ (coordMapImage (Fin.snoc γ δ) x) =
      coordMapPair γ δ x := by
  apply Subtype.ext
  show coordMap (Fin.snoc γ δ) x = Fin.snoc (coordMap γ x) (δ x)
  exact coordMap_snoc γ δ x

set_option maxHeartbeats 1200000 in
omit [DecidableEq G] in
/-- The entropy of the joint distribution of the coordinate map and the
next character equals the entropy of the extended coordinate map obtained
by adjoining that character as the last coordinate. -/
theorem entropy_joint_eq_entropy_coordMap_snoc (γ : Fin k → AddChar G ℂ)
    (δ : AddChar G ℂ) (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) :
    entropy (fun q : (Finset.univ.image (coordMap γ)) ×
          (Finset.univ.image δ) =>
        ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) =
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i) := by
  classical
  set J : G → (Finset.univ.image (coordMap γ)) × (Finset.univ.image δ) :=
    fun x => (coordMapImage γ x, charImage δ x) with hJdef
  have h1 := entropy_map_comp_injective J (pairSnocMap γ δ)
    (pairSnocMap_injective γ δ) p hp
  have h2 := entropy_map_comp_injective (coordMapImage (Fin.snoc γ δ))
    (coordNextToPair γ δ) (coordNextToPair_injective γ δ) p hp
  have hcomp1 : (fun q : (Finset.univ.image (coordMap γ)) ×
          (Finset.univ.image δ) =>
        ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) =
      fun q => ∑ i ∈ Finset.univ.filter (fun i => J i = q), p i := by
    funext q
    congr 1
  have hcomp2 : (fun t => ∑ i ∈ Finset.univ.filter
        (fun i => pairSnocMap γ δ (J i) = t), p i) =
      fun t => ∑ i ∈ Finset.univ.filter
        (fun i => coordMapPair γ δ i = t), p i := by
    funext t
    congr 1
  have hcomp3 : (fun t => ∑ i ∈ Finset.univ.filter
        (fun i => coordNextToPair γ δ
          (coordMapImage (Fin.snoc γ δ) i) = t), p i) =
      fun t => ∑ i ∈ Finset.univ.filter
        (fun i => coordMapPair γ δ i = t), p i := by
    funext t
    congr 1
    ext i
    simp [coordNextToPair_comp_coordMapImage]
  rw [hcomp1, ← h1, hcomp2, ← h2, hcomp3]

set_option maxHeartbeats 1200000 in
/-- One-step entropy increment bound for the extended coordinate map
`Fin.snoc γ δ`, for the uniform distribution on a subset. -/
theorem entropy_coordMapImage_snoc_le_uniformSubset
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1) {A : Finset G} (hA : A.Nonempty) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage (Fin.snoc γ δ) i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
        Real.log ((coordKer γ).card : ℝ) -
          ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 := by
  rw [← entropy_joint_eq_entropy_coordMap_snoc γ δ
    (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else (0 : ℝ))
    (fun i => uniformSubset_nonneg i)]
  exact entropy_coordMapImage_charImage_le_uniformSubset hδ hA

set_option maxHeartbeats 800000 in
/-- Logarithmic form of the kernel-cardinality quotient for adjoining a
character. -/
theorem log_card_coordKer_snoc (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    Real.log ((coordKer γ).card : ℝ) =
      Real.log (((coordKer γ).image δ).card : ℝ) +
        Real.log ((coordKer (Fin.snoc γ δ)).card : ℝ) := by
  have hkerpos : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  have himgpos : (0 : ℝ) < (((coordKer γ).image δ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨δ 0, Finset.mem_image.mpr ⟨0, zero_mem_coordKer γ, rfl⟩⟩
  have hsnocpos : (0 : ℝ) < ((coordKer (Fin.snoc γ δ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer _⟩
  have hcard := card_coordKer_eq_card_image_mul_card_coordKer_snoc γ δ
  calc
    Real.log ((coordKer γ).card : ℝ) =
        Real.log ((((coordKer γ).image δ).card : ℝ) *
          ((coordKer (Fin.snoc γ δ)).card : ℝ)) := by
      rw [hcard]
      push_cast
      ring_nf
    _ = Real.log (((coordKer γ).image δ).card : ℝ) +
          Real.log ((coordKer (Fin.snoc γ δ)).card : ℝ) :=
      Real.log_mul himgpos.ne' hsnocpos.ne'

set_option maxHeartbeats 1200000 in
omit [DecidableEq G] in
/-- If `δ` is trivial on `ker Φ`, then adjoining `δ` as last coordinate does
not change the coordinate-map entropy: `δ` is a function of `Φ`. -/
theorem entropy_coordMapImage_snoc_eq_of_forall_mem_ker
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∀ y ∈ coordKer γ, δ y = 1) (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage (Fin.snoc γ δ) i = v), p i) =
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v), p i) := by
  classical
  have hex : ∀ v : (Finset.univ.image (coordMap γ)),
      ∃ x : G, coordMap γ x = (v : Fin k → ℂ) := by
    intro v
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp v.property
    exact ⟨x, hx⟩
  set rep : (Finset.univ.image (coordMap γ)) → G :=
    fun v => Classical.choose (hex v) with hrepdef
  have hrep : ∀ v : (Finset.univ.image (coordMap γ)),
      coordMap γ (rep v) = (v : Fin k → ℂ) :=
    fun v => Classical.choose_spec (hex v)
  set f : (Finset.univ.image (coordMap γ)) → (Finset.univ.image δ) :=
    fun v => ⟨δ (rep v), Finset.mem_image.mpr
      ⟨rep v, Finset.mem_univ _, rfl⟩⟩ with hfdef
  set P : (Finset.univ.image (coordMap γ)) →
      (Finset.univ.image (coordMap γ)) × (Finset.univ.image δ) :=
    fun v => (v, f v) with hPdef
  have hPinj : Function.Injective P := by
    intro a b hab
    exact congrArg Prod.fst hab
  set J : G → (Finset.univ.image (coordMap γ)) × (Finset.univ.image δ) :=
    fun x => (coordMapImage γ x, charImage δ x) with hJdef
  have hmap : ∀ x : G, P (coordMapImage γ x) = J x := by
    intro x
    show (coordMapImage γ x, f (coordMapImage γ x)) =
      (coordMapImage γ x, charImage δ x)
    congr 1
    apply Subtype.ext
    show δ (rep (coordMapImage γ x)) = δ x
    have hrepEq : coordMap γ (rep (coordMapImage γ x)) = coordMap γ x := by
      have := hrep (coordMapImage γ x)
      exact this
    exact char_eq_of_forall_mem_ker_eq_one hδ hrepEq
  have hent := entropy_map_comp_injective (coordMapImage γ) P hPinj p hp
  have hJ : entropy (fun q => ∑ i ∈ Finset.univ.filter
        (fun i => J i = q), p i) =
      entropy (fun v => ∑ i ∈ Finset.univ.filter
        (fun i => coordMapImage γ i = v), p i) := by
    have hfun : (fun t => ∑ i ∈ Finset.univ.filter
          (fun i => P (coordMapImage γ i) = t), p i) =
        fun t => ∑ i ∈ Finset.univ.filter (fun i => J i = t), p i := by
      funext t
      congr 1
      exact Finset.filter_congr (fun i _ => by rw [hmap i])
    rwa [hfun] at hent
  have hcomp : (fun q : (Finset.univ.image (coordMap γ)) ×
          (Finset.univ.image δ) =>
        ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = q.1 ∧ charImage δ i = q.2), p i) =
      fun q => ∑ i ∈ Finset.univ.filter (fun i => J i = q), p i := by
    funext q
    congr 1
  rw [← entropy_joint_eq_entropy_coordMap_snoc γ δ p hp, hcomp]
  exact hJ

set_option maxHeartbeats 2400000 in
omit [DecidableEq G] in
/-- Sharpened per-fiber deficit for the next character: the expected
conditional entropy of `δ` given `Φ` is at most `log |δ(ker Φ)|` minus half
the weighted squared conditional means of `conj δ`. -/
theorem sum_mul_entropy_charValue_le {γ : Fin k → AddChar G ℂ}
    {δ : AddChar G ℂ} (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1)
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
        entropy (fun z : (Finset.univ.image δ) =>
          (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v ∧ charImage δ i = z), p i) /
            (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i))) ≤
      Real.log (((coordKer γ).image δ).card : ℝ) -
        (1 / 2) * ∑ v, (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
          ‖(∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (p i : ℂ) * (starRingEnd ℂ) (δ i)) /
            ((∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2 := by
  classical
  have hsumPv : (∑ v : (Finset.univ.image (coordMap γ)),
      ∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) = 1 := by
    have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ) p
    rwa [hp1] at h
  have hsplit : (∑ v, ((∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
            Real.log (((coordKer γ).image δ).card : ℝ) -
          (1 / 2) * (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
            ‖(∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v),
                (p i : ℂ) * (starRingEnd ℂ) (δ i)) /
              ((∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2)) =
      Real.log (((coordKer γ).image δ).card : ℝ) -
        (1 / 2) * ∑ v, (∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v), p i) *
          ‖(∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (p i : ℂ) * (starRingEnd ℂ) (δ i)) /
            ((∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumPv, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun v _ => by ring
  rw [← hsplit]
  refine Finset.sum_le_sum fun v _ => ?_
  set Pv : ℝ := ∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i
    with hPvdef
  set B : Finset G := Finset.univ.filter (fun i => coordMapImage γ i = v)
    with hBdef
  set qg : (Finset.univ.image δ) → ℝ := fun z =>
    (∑ i ∈ Finset.univ.filter
      (fun i => coordMapImage γ i = v ∧ charImage δ i = z), p i) / Pv with hqgdef
  by_cases hPv : Pv = 0
  · rw [hPv]
    simp
  · have hPpos : 0 < Pv :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hPv)
    obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp v.property
    have hΦx0 : coordMapImage γ x0 = v := Subtype.ext hx0
    set Iv : Finset ℂ := B.image δ with hIvdef
    have hIvcard : Iv.card = ((coordKer γ).image δ).card := by
      rw [hIvdef, hBdef, filter_coordMapImage, ← hx0]
      exact card_image_char_on_fiber γ δ x0
    have hqeq : ∀ z : (Finset.univ.image δ), qg z =
        (∑ i ∈ B.filter (fun i => δ i = (z : ℂ)), p i) / Pv := by
      intro z
      have hfilt : Finset.univ.filter
            (fun i => coordMapImage γ i = v ∧ charImage δ i = z) =
          B.filter (fun i => δ i = (z : ℂ)) := by
        ext i
        simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and,
          charImage, Subtype.ext_iff]
      simp only [hqgdef]
      rw [hfilt]
    set s : Finset (Finset.univ.image δ) :=
      Finset.univ.filter (fun z => (z : ℂ) ∈ Iv) with hsdef
    have hsupp : ∀ z ∉ s, qg z = 0 := by
      intro z hz
      have hzval : (z : ℂ) ∉ Iv := by
        intro hmem
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hmem⟩)
      rw [hqeq z]
      have hempty : B.filter (fun i => δ i = (z : ℂ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi hδi
        exact hzval (Finset.mem_image.mpr ⟨i, hi, hδi⟩)
      rw [hempty]
      simp
    have hx0B : x0 ∈ B := by
      rw [hBdef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hΦx0⟩
    haveI : Nonempty s := ⟨⟨charImage δ x0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨x0, hx0B, rfl⟩⟩⟩⟩
    have himageval : s.image (fun z : (Finset.univ.image δ) => (z : ℂ)) = Iv := by
      ext w
      simp only [hsdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hw
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
        exact ⟨⟨w, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩⟩,
          hw, rfl⟩
    have hsumtest : (∑ z : s, (starRingEnd ℂ) (((z.val :
          (Finset.univ.image δ)) : ℂ))) = 0 := by
      have hsumIv : (∑ w ∈ Iv, w) = 0 := by
        have h1 : Iv = (Finset.univ.filter
            (fun i => coordMap γ i = coordMap γ x0)).image δ := by
          rw [hIvdef, hBdef, filter_coordMapImage, ← hx0]
        rw [h1]
        exact sum_image_char_eq_zero_on_fiber hδ x0
      calc
        (∑ z : s, (starRingEnd ℂ) (((z.val :
            (Finset.univ.image δ)) : ℂ))) =
            ∑ z ∈ s, (starRingEnd ℂ) ((z : ℂ)) :=
          Finset.sum_coe_sort s
            (fun z : (Finset.univ.image δ) => (starRingEnd ℂ) (z : ℂ))
        _ = ∑ w ∈ Iv, (starRingEnd ℂ) w := by
          rw [← himageval, Finset.sum_image]
          intro a _ b _ hab
          exact Subtype.ext hab
        _ = (starRingEnd ℂ) (∑ w ∈ Iv, w) := by rw [map_sum]
        _ = 0 := by rw [hsumIv]; simp
    have hnormtest : ∀ z : s,
        ‖(starRingEnd ℂ) (((z.val : (Finset.univ.image δ)) : ℂ))‖ ≤ 1 := by
      intro z
      have hzmem : ((z.val : (Finset.univ.image δ)) : ℂ) ∈ Iv :=
        (Finset.mem_filter.mp z.property).2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzmem
      rw [← hi]
      simp [AddChar.norm_apply]
    have hmean : (∑ z : s, ((qg z.val : ℝ) : ℂ) *
          (starRingEnd ℂ) (((z.val : (Finset.univ.image δ)) : ℂ))) =
        (∑ i ∈ B, (p i : ℂ) * (starRingEnd ℂ) (δ i)) / (Pv : ℂ) := by
      have htermF : ∀ z : (Finset.univ.image δ),
          ((qg z : ℝ) : ℂ) * (starRingEnd ℂ) (z : ℂ) =
            ((∑ i ∈ B.filter (fun i => δ i = (z : ℂ)), p i : ℝ) : ℂ) *
              (starRingEnd ℂ) (z : ℂ) / (Pv : ℂ) := by
        intro z
        rw [hqeq z]
        push_cast
        rw [div_mul_eq_mul_div]
      calc
        (∑ z : s, ((qg z.val : ℝ) : ℂ) *
            (starRingEnd ℂ) (((z.val : (Finset.univ.image δ)) : ℂ))) =
            ∑ z ∈ s, ((qg z : ℝ) : ℂ) * (starRingEnd ℂ) (z : ℂ) :=
          Finset.sum_coe_sort s
            (fun z : (Finset.univ.image δ) =>
              ((qg z : ℝ) : ℂ) * (starRingEnd ℂ) (z : ℂ))
        _ = ∑ w ∈ Iv, (((∑ i ∈ B.filter (fun i => δ i = w), p i : ℝ) : ℂ) *
              (starRingEnd ℂ) w) / (Pv : ℂ) := by
          rw [← himageval, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun z _ => htermF z
        _ = (∑ i ∈ B, (p i : ℂ) * (starRingEnd ℂ) (δ i)) / (Pv : ℂ) := by
          rw [← Finset.sum_div]
          congr 1
          have hgroup : (∑ w ∈ Iv, ((∑ i ∈ B.filter
                (fun i => δ i = w), p i : ℝ) : ℂ) *
                (starRingEnd ℂ) w) =
              ∑ i ∈ B, (p i : ℂ) * (starRingEnd ℂ) (δ i) := by
            have hfiber := Finset.sum_fiberwise_of_maps_to (s := B) (t := Iv)
              (g := δ) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
              (fun i => (p i : ℂ) * (starRingEnd ℂ) (δ i))
            rw [← hfiber]
            refine Finset.sum_congr rfl fun w _ => ?_
            push_cast
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiδ : δ i = w := (Finset.mem_filter.mp hi).2
            rw [hiδ]
          exact hgroup
    have hsumqs : (∑ z : s, qg z.val) = 1 := by
      have hgroup : (∑ w ∈ Iv, ∑ i ∈ B.filter (fun i => δ i = w), p i) = Pv := by
        have hfiber := Finset.sum_fiberwise_of_maps_to (s := B) (t := Iv)
          (g := δ) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) p
        exact hfiber
      calc
        (∑ z : s, qg z.val) = ∑ z ∈ s, qg z :=
          Finset.sum_coe_sort s _
        _ = ∑ w ∈ Iv, (∑ i ∈ B.filter (fun i => δ i = w), p i) / Pv := by
          rw [← himageval, Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun z _ => hqeq z
        _ = (∑ w ∈ Iv, ∑ i ∈ B.filter (fun i => δ i = w), p i) / Pv := by
          rw [Finset.sum_div]
        _ = 1 := by rw [hgroup]; exact div_self hPpos.ne'
    have hdef := entropy_le_log_card_sub (fun z : s => qg z.val)
      (fun z => by
        rw [hqeq z.val]
        exact div_nonneg (Finset.sum_nonneg fun i _ => hp i) hPpos.le)
      hsumqs
      (fun z : s => (starRingEnd ℂ) (((z.val : (Finset.univ.image δ)) : ℂ)))
      hnormtest hsumtest
    rw [hmean] at hdef
    have hcards : Fintype.card s = ((coordKer γ).image δ).card := by
      calc
        Fintype.card s = s.card := Fintype.card_coe s
        _ = (s.image (fun z : (Finset.univ.image δ) => (z : ℂ))).card := by
          rw [Finset.card_image_of_injective _
            (fun a b hab => Subtype.ext hab)]
        _ = Iv.card := by rw [himageval]
        _ = ((coordKer γ).image δ).card := hIvcard
    rw [hcards] at hdef
    have hentEq : entropy qg = entropy (fun z : s => qg z.val) :=
      entropy_eq_entropy_of_support_subset qg s hsupp
    have hmul := mul_le_mul_of_nonneg_left hdef hPpos.le
    rw [← hentEq] at hmul
    calc
      Pv * entropy qg ≤ Pv * (Real.log (((coordKer γ).image δ).card : ℝ) -
          ‖(∑ i ∈ B, (p i : ℂ) * (starRingEnd ℂ) (δ i)) / (Pv : ℂ)‖ ^ 2 / 2) :=
        hmul
      _ = Pv * Real.log (((coordKer γ).image δ).card : ℝ) -
            (1 / 2) * Pv *
              ‖(∑ i ∈ B, (p i : ℂ) * (starRingEnd ℂ) (δ i)) / (Pv : ℂ)‖ ^ 2 := by
          ring

set_option maxHeartbeats 2400000 in
/-- Sharpened one-step entropy increment bound for the extended coordinate
map `Fin.snoc γ δ`, for the uniform distribution on a subset: the increment
is at most `log |δ(ker Φ)|` minus half the squared Fourier coefficient. -/
theorem entropy_coordMapImage_snoc_le_sharp_uniformSubset
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1) {A : Finset G} (hA : A.Nonempty) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage (Fin.snoc γ δ) i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
        Real.log (((coordKer γ).image δ).card : ℝ) -
          ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 := by
  classical
  set pA : G → ℝ := fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0 with hpAdef
  have hpA : ∀ i, 0 ≤ pA i := fun i => uniformSubset_nonneg i
  have hpA1 : ∑ i, pA i = 1 := sum_uniformSubset_eq_one hA
  have hchain := entropy_prod_eq_add_entropy_cond pA hpA hpA1
    (coordMapImage γ) (charImage δ)
  have hcond := sum_mul_entropy_charValue_le hδ pA hpA hpA1
  have hJensen := sq_abs_sum_le_sum_sq_abs_condMean pA hpA hpA1
    (coordMapImage γ) (fun i => (starRingEnd ℂ) (δ i))
  have hmean : (∑ i, (pA i : ℂ) * (starRingEnd ℂ) (δ i)) =
      fourierCoeff (densityOfSubset A) δ :=
    sum_uniformSubset_mul_conj_eq_fourierCoeff hA δ
  rw [hmean] at hJensen
  rw [← entropy_joint_eq_entropy_coordMap_snoc γ δ pA hpA, hchain]
  linarith [hcond, hJensen]

/-- The prefix of a coordinate family consisting of its first `m`
characters. -/
def prefixFamily {d : ℕ} (γ : Fin d → AddChar G ℂ) (m : ℕ) (hm : m ≤ d) :
    Fin m → AddChar G ℂ :=
  fun j => γ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩

omit [Fintype G] [DecidableEq G] in
theorem prefixFamily_castSucc {d : ℕ} (γ : Fin (d + 1) → AddChar G ℂ)
    (i : Fin d) (hm : (Fin.castSucc i).val ≤ d + 1) (hm' : i.val ≤ d) :
    prefixFamily γ (Fin.castSucc i).val hm =
      prefixFamily (fun j : Fin d => γ (Fin.castSucc j)) i.val hm' := rfl

omit [Fintype G] [DecidableEq G] in
theorem prefixFamily_last {d : ℕ} (γ : Fin (d + 1) → AddChar G ℂ)
    (hm : (Fin.last d).val ≤ d + 1) :
    prefixFamily γ (Fin.last d).val hm =
      fun j : Fin d => γ (Fin.castSucc j) := rfl

/-- The contribution of step `i` in the entropy telescoping: half the
squared Fourier coefficient if the character is nonconstant on the kernel
of the previous coordinates, and zero otherwise. -/
noncomputable def activeFourierTerm {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (A : Finset G) (i : Fin d) : ℝ := by
  classical
  exact if ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1 then
    ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2 else 0

set_option maxHeartbeats 800000 in
omit [DecidableEq G] in
/-- Entropy of the empty coordinate map is zero. -/
theorem entropy_coordMapImage_zero (γ : Fin 0 → AddChar G ℂ)
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter
        (fun i => coordMapImage γ i = v), p i) = 0 := by
  classical
  have himg : (Finset.univ.image (coordMap γ)).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨coordMap γ 0, ?_⟩
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      funext i
      exact absurd i.isLt (Nat.not_lt_zero _)
    · intro hw
      exact ⟨0, hw.symm⟩
  haveI : Nonempty (Finset.univ.image (coordMap γ)) :=
    ⟨⟨coordMap γ 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩⟩
  have hpush_nonneg : ∀ v, 0 ≤ ∑ i ∈ Finset.univ.filter
      (fun i => coordMapImage γ i = v), p i :=
    fun v => Finset.sum_nonneg fun i _ => hp i
  have hpush_sum : (∑ v, ∑ i ∈ Finset.univ.filter
      (fun i => coordMapImage γ i = v), p i) = 1 := by
    have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ) p
    rwa [hp1] at h
  have hnonneg := entropy_nonneg _ hpush_nonneg hpush_sum
  have hle := entropy_le_log_card_sub
    (fun v => ∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i)
    hpush_nonneg hpush_sum (fun _ => 0)
    (fun _ => by simp) (by simp)
  rw [Fintype.card_coe, himg] at hle
  simp at hle
  exact le_antisymm hle hnonneg

omit [DecidableEq G] in
theorem card_image_coordMap_zero (γ : Fin 0 → AddChar G ℂ) :
    (Finset.univ.image (coordMap γ)).card = 1 := by
  refine Finset.card_eq_one.mpr ⟨coordMap γ 0, ?_⟩
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    funext i
    exact absurd i.isLt (Nat.not_lt_zero _)
  · intro hw
    exact ⟨0, hw.symm⟩

omit [Fintype G] [DecidableEq G] in
theorem snoc_castSucc_self {d : ℕ} (γ : Fin (d + 1) → AddChar G ℂ) :
    γ = Fin.snoc (fun j : Fin d => γ (Fin.castSucc j)) (γ (Fin.last d)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc]

set_option maxHeartbeats 800000 in
theorem activeFourierTerm_castSucc {d : ℕ} (γ : Fin (d + 1) → AddChar G ℂ)
    (A : Finset G) (i : Fin d) :
    activeFourierTerm γ A (Fin.castSucc i) =
      activeFourierTerm (fun j : Fin d => γ (Fin.castSucc j)) A i := by
  classical
  unfold activeFourierTerm
  rw [prefixFamily_castSucc γ i (Fin.castSucc i).isLt.le i.isLt.le]

set_option maxHeartbeats 2400000 in
/-- Entropy telescoping for an ordered coordinate family: the coordinate
entropy plus the sum of active-step Fourier contributions is at most the
logarithm of the coordinate image size. -/
theorem entropy_add_sum_activeFourierTerm_le_log_card_image :
    ∀ (d : ℕ) (γ : Fin d → AddChar G ℂ) {A : Finset G}, A.Nonempty →
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) +
        (∑ i, activeFourierTerm γ A i) ≤
          Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) := by
  intro d
  induction d with
  | zero =>
      intro γ A hA
      have hpA : ∀ i, 0 ≤ (if i ∈ A then ((A.card : ℝ))⁻¹ else (0 : ℝ)) :=
        fun i => uniformSubset_nonneg i
      have hpA1 : ∑ i, (if i ∈ A then ((A.card : ℝ))⁻¹ else (0 : ℝ)) = 1 :=
        sum_uniformSubset_eq_one hA
      rw [entropy_coordMapImage_zero γ _ hpA hpA1, card_image_coordMap_zero γ]
      simp
  | succ d ih =>
      intro γ A hA
      classical
      set γpre : Fin d → AddChar G ℂ := fun j => γ (Fin.castSucc j) with hγpredef
      set δ : AddChar G ℂ := γ (Fin.last d) with hδdef
      have hγeq : γ = Fin.snoc γpre δ := snoc_castSucc_self γ
      have ih' := ih γpre hA
      have hH : entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage γ i = v),
            (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) =
          entropy (fun v => ∑ i ∈ Finset.univ.filter
            (fun i => coordMapImage (Fin.snoc γpre δ) i = v),
            (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) := by
        rw [hγeq]
      have hcard : (Finset.univ.image (coordMap γ)).card =
          (Finset.univ.image (coordMap γpre)).card *
            ((coordKer γpre).image δ).card := by
        rw [hγeq]
        exact card_image_coordMap_snoc γpre δ
      have hlogcard : Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) =
          Real.log (((Finset.univ.image (coordMap γpre)).card : ℝ)) +
            Real.log (((coordKer γpre).image δ).card : ℝ) := by
        have hprepos : (0 : ℝ) <
            ((Finset.univ.image (coordMap γpre)).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr
            ⟨coordMap γpre 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
        have hrpos : (0 : ℝ) < (((coordKer γpre).image δ).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr
            ⟨δ 0, Finset.mem_image.mpr ⟨0, zero_mem_coordKer γpre, rfl⟩⟩
        calc
          Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) =
              Real.log (((Finset.univ.image (coordMap γpre)).card : ℝ) *
                (((coordKer γpre).image δ).card : ℝ)) := by
            rw [hcard]
            push_cast
            ring_nf
          _ = Real.log (((Finset.univ.image (coordMap γpre)).card : ℝ)) +
                Real.log (((coordKer γpre).image δ).card : ℝ) :=
            Real.log_mul hprepos.ne' hrpos.ne'
      have hsum : (∑ i, activeFourierTerm γ A i) =
          (∑ i : Fin d, activeFourierTerm γpre A i) +
            activeFourierTerm γ A (Fin.last d) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
      rcases exists_mem_ker_ne_one_or_forall_mem_ker_eq_one
          (γ := γpre) (δ := δ) with hact | hconst
      · have hactlast : ∃ y ∈ coordKer
            (prefixFamily γ (Fin.last d).val (Fin.last d).isLt.le),
            γ (Fin.last d) y ≠ 1 := by
          rw [prefixFamily_last γ (Fin.last d).isLt.le]
          exact hact
        have hlast : activeFourierTerm γ A (Fin.last d) =
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 := by
          unfold activeFourierTerm
          rw [if_pos hactlast]
        have hstep := entropy_coordMapImage_snoc_le_sharp_uniformSubset
          (γ := γpre) (δ := δ) hact hA
        rw [hH, hsum, hlast, hlogcard]
        linarith [ih', hstep]
      · have hnotact : ¬ ∃ y ∈ coordKer
            (prefixFamily γ (Fin.last d).val (Fin.last d).isLt.le),
            γ (Fin.last d) y ≠ 1 := by
          rintro ⟨y, hy, hyne⟩
          rw [prefixFamily_last γ (Fin.last d).isLt.le] at hy
          exact hyne (hconst y hy)
        have hlast : activeFourierTerm γ A (Fin.last d) = 0 := by
          unfold activeFourierTerm
          rw [if_neg hnotact]
        have hstep := entropy_coordMapImage_snoc_eq_of_forall_mem_ker
          (γ := γpre) (δ := δ) hconst
          (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else (0 : ℝ))
          (fun i => uniformSubset_nonneg i)
        have hlogmono : Real.log (((Finset.univ.image (coordMap γpre)).card : ℝ)) ≤
            Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) := by
          have hrpos : 0 < ((coordKer γpre).image δ).card :=
            Finset.card_pos.mpr
              ⟨δ 0, Finset.mem_image.mpr ⟨0, zero_mem_coordKer γpre, rfl⟩⟩
          have hprepos : (0 : ℝ) <
              ((Finset.univ.image (coordMap γpre)).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr
              ⟨coordMap γpre 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
          apply Real.log_le_log hprepos
          rw [hcard]
          exact_mod_cast Nat.le_mul_of_pos_right _ hrpos
        rw [hH, hsum, hlast]
        linarith [ih', hstep, hlogmono]

set_option maxHeartbeats 1200000 in
/-- Data-processing lower bound for the coordinate entropy of a subset:
`log |im Φ| - H(Φ_A) ≤ log (|G| / |A|)`. -/
theorem log_card_image_sub_entropy_coordMapImage_uniformSubset_le
    {γ : Fin k → AddChar G ℂ} {A : Finset G} (hA : A.Nonempty) :
    Real.log (((Finset.univ.image (coordMap γ)).card : ℝ)) -
        entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  classical
  set pA : G → ℝ := fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0 with hpAdef
  set qU : G → ℝ := fun _ => ((Fintype.card G : ℝ))⁻¹ with hqUdef
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hAcard : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hpA : ∀ i, 0 ≤ pA i := fun i => uniformSubset_nonneg i
  have hpA1 : ∑ i, pA i = 1 := sum_uniformSubset_eq_one hA
  have hqU : ∀ i, 0 < qU i := fun _ => inv_pos.mpr hN
  have hqU1 : ∑ i, qU i = 1 := by
    simp only [hqUdef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  have hkerpos : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_coordKer γ⟩
  have himpos : (0 : ℝ) < ((Finset.univ.image (coordMap γ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨coordMap γ 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hprod : ((Finset.univ.image (coordMap γ)).card : ℝ) *
      ((coordKer γ).card : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast card_image_mul_card_ker γ
  have hQ : (fun v => ∑ i ∈ Finset.univ.filter
        (fun i => coordMapImage γ i = v), qU i) =
      fun _ : (Finset.univ.image (coordMap γ)) =>
        ((Fintype.card (Finset.univ.image (coordMap γ)) : ℝ))⁻¹ := by
    funext v
    rw [Fintype.card_coe]
    have hfiber : (∑ i ∈ Finset.univ.filter
        (fun i => coordMapImage γ i = v), qU i) =
        ((coordKer γ).card : ℝ) * ((Fintype.card G : ℝ))⁻¹ := by
      rw [hqUdef, Finset.sum_const, nsmul_eq_mul, filter_coordMapImage,
        card_fiber_eq_card_ker γ v.property]
    rw [hfiber]
    field_simp [hN.ne', himpos.ne', hkerpos.ne']
    rw [mul_comm]
    exact hprod
  have hdata := relEntropy_map_le (coordMapImage γ) pA qU hpA hqU hpA1 hqU1
  rw [hQ] at hdata
  have hPnonneg : ∀ v, 0 ≤ ∑ i ∈ Finset.univ.filter
      (fun i => coordMapImage γ i = v), pA i :=
    fun v => Finset.sum_nonneg fun i _ => hpA i
  have hPsum : (∑ v, ∑ i ∈ Finset.univ.filter
      (fun i => coordMapImage γ i = v), pA i) = 1 := by
    have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ) pA
    rwa [hpA1] at h
  haveI : Nonempty (Finset.univ.image (coordMap γ)) :=
    ⟨⟨coordMap γ 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩⟩
  have hrelP := relEntropy_uniform_eq_log_card_sub_entropy
    (fun v => ∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), pA i)
    hPnonneg hPsum
  rw [hrelP, Fintype.card_coe] at hdata
  have hrelpq : relEntropy pA qU =
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
    have h := relEntropy_subset_uniform hA
    simpa [hpAdef, hqUdef] using h
  rw [hrelpq] at hdata
  linarith [hdata]

set_option maxHeartbeats 1200000 in
/-- Summing the active-step Fourier contributions over an ordered family
is at most `log (|G| / |A|)`. -/
theorem sum_activeFourierTerm_le_log_div {γ : Fin k → AddChar G ℂ}
    {A : Finset G} (hA : A.Nonempty) :
    (∑ i, activeFourierTerm γ A i) ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  have hteles := entropy_add_sum_activeFourierTerm_le_log_card_image k γ hA
  have hlower := log_card_image_sub_entropy_coordMapImage_uniformSubset_le
    (γ := γ) hA
  linarith [hteles, hlower]

/-- Indicator of an active step in the entropy telescoping. -/
noncomputable def activeIndicator {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (i : Fin d) : ℝ := by
  classical
  exact if ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1 then 1 else 0

set_option maxHeartbeats 1200000 in
/-- The number of active indices in an ordered family from the large
spectrum is at most `(2 / η²) · log (|G| / |A|)`. -/
theorem sum_activeIndicator_mul_sq_le_log_div {γ : Fin k → AddChar G ℂ}
    {A : Finset G} (hA : A.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ i, η ≤ ‖fourierCoeff (densityOfSubset A) (γ i)‖) :
    (∑ i, activeIndicator γ i) * (η ^ 2 / 2) ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  classical
  have hterm : ∀ i, activeIndicator γ i * (η ^ 2 / 2) ≤
      activeFourierTerm γ A i := by
    intro i
    unfold activeIndicator activeFourierTerm
    split_ifs with h
    · have hle : η ^ 2 ≤ ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 :=
        pow_le_pow_left₀ hη (hspec i) 2
      simp only [one_mul]
      linarith [hle]
    · simp
  calc
    (∑ i, activeIndicator γ i) * (η ^ 2 / 2) =
        ∑ i, activeIndicator γ i * (η ^ 2 / 2) := by
      rw [Finset.sum_mul]
    _ ≤ ∑ i, activeFourierTerm γ A i :=
        Finset.sum_le_sum fun i _ => hterm i
    _ ≤ Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) :=
        sum_activeFourierTerm_le_log_div hA

set_option maxHeartbeats 800000 in
omit [DecidableEq G] in
/-- Grouping a double sum over pairs `(x, y)` by the common coordinate
fiber of `x` and `y`, for summands vanishing off the diagonal fibers. -/
theorem sum_pair_fiber {γ : Fin k → AddChar G ℂ} {F : G → G → ℝ}
    (hF : ∀ x y, coordMap γ x ≠ coordMap γ y → F x y = 0) :
    (∑ x, ∑ y, F x y) =
      ∑ v : (Finset.univ.image (coordMap γ)),
        ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
          ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v), F x y := by
  classical
  have hinner : ∀ x : G, (∑ y, F x y) =
      ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = coordMapImage γ x),
        F x y := by
    intro x
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro y _ hy
    have hne : coordMap γ y ≠ coordMap γ x := by
      intro hEq
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Subtype.ext hEq⟩)
    exact hF x y (Ne.symm hne)
  calc
    (∑ x, ∑ y, F x y) =
        ∑ x, ∑ y ∈ Finset.univ.filter
          (fun y => coordMapImage γ y = coordMapImage γ x), F x y :=
      Finset.sum_congr rfl fun x _ => hinner x
    _ = ∑ v : (Finset.univ.image (coordMap γ)),
          ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            ∑ y ∈ Finset.univ.filter
              (fun y => coordMapImage γ y = coordMapImage γ x), F x y := by
      rw [Finset.sum_fiberwise Finset.univ (coordMapImage γ) _]
    _ = ∑ v : (Finset.univ.image (coordMap γ)),
          ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v), F x y := by
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxΦ : coordMapImage γ x = v := (Finset.mem_filter.mp hx).2
      congr 1
      ext y
      simp [hxΦ]

/-- Chi-square quantity of a coordinate family for a subset: image size
times the collision probability of two independent uniform points of the
subset having the same coordinate fiber, minus one. -/
noncomputable def chiSq {d : ℕ} (γ : Fin d → AddChar G ℂ) (A : Finset G) : ℝ :=
  ((Finset.univ.image (coordMap γ)).card : ℝ) *
    ∑ x, ∑ y, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
      (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
      (if coordMap γ x = coordMap γ y then 1 else 0) - 1

set_option maxHeartbeats 1200000 in
theorem chiSq_add_one {γ : Fin k → AddChar G ℂ} {A : Finset G} :
    chiSq γ A + 1 =
      ((Finset.univ.image (coordMap γ)).card : ℝ) *
        ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            (if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ^ 2 := by
  classical
  have hS : (∑ x, ∑ y, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if coordMap γ x = coordMap γ y then 1 else 0)) =
      ∑ v : (Finset.univ.image (coordMap γ)),
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
          (if x ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) ^ 2 := by
    have hgroup := sum_pair_fiber (γ := γ)
      (F := fun x y => (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if coordMap γ x = coordMap γ y then 1 else 0))
      (by intro x y hne; simp [hne])
    rw [hgroup]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
        ∀ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
        (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
          (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
          (if coordMap γ x = coordMap γ y then 1 else 0) =
        (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
          (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) := by
      intro x hx y hy
      have hxval : coordMap γ x = (v : Fin k → ℂ) :=
        congrArg Subtype.val (Finset.mem_filter.mp hx).2
      have hyval : coordMap γ y = (v : Fin k → ℂ) :=
        congrArg Subtype.val (Finset.mem_filter.mp hy).2
      rw [hxval, hyval]
      simp
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
    rw [pow_two, Finset.sum_mul_sum]
  unfold chiSq
  rw [hS]
  ring

set_option maxHeartbeats 800000 in
/-- The chi-square quantity is at most `|G| / |A| - 1`: each fiber
probability is at most `|ker Φ| / |A|`, since fibers have cardinality
`|ker Φ|`. -/
theorem chiSq_add_one_le {γ : Fin k → AddChar G ℂ} {A : Finset G} (hA : A.Nonempty) :
    chiSq γ A + 1 ≤ (Fintype.card G : ℝ) / (A.card : ℝ) := by
  classical
  set pA : G → ℝ := fun x => if x ∈ A then ((A.card : ℝ))⁻¹ else 0 with hpAdef
  have hpA : ∀ x, 0 ≤ pA x := fun x => uniformSubset_nonneg x
  have hpA1 : (∑ x, pA x) = 1 := sum_uniformSubset_eq_one hA
  have hAcard : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hfiber_le : ∀ v : (Finset.univ.image (coordMap γ)),
      (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ≤
        ((coordKer γ).card : ℝ) / (A.card : ℝ) := by
    intro v
    have hterm : ∀ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
        pA x ≤ ((A.card : ℝ))⁻¹ := by
      intro x _
      by_cases hx : x ∈ A
      · simp [hpAdef, hx]
      · simp [hpAdef, hx, inv_nonneg.mpr hAcard.le]
    calc
      (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ≤
          ∑ _x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            ((A.card : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
      _ = ((coordKer γ).card : ℝ) / (A.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, filter_coordMapImage,
          card_fiber_eq_card_ker γ v.property, div_eq_mul_inv]
  have hsum_sq_le : (∑ v : (Finset.univ.image (coordMap γ)),
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2) ≤
      ((coordKer γ).card : ℝ) / (A.card : ℝ) := by
    have hterm : ∀ v : (Finset.univ.image (coordMap γ)),
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 ≤
          (((coordKer γ).card : ℝ) / (A.card : ℝ)) *
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) := by
      intro v
      have hv0 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x :=
        Finset.sum_nonneg fun x _ => hpA x
      calc
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 =
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) *
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) := by
          rw [pow_two]
        _ ≤ (((coordKer γ).card : ℝ) / (A.card : ℝ)) *
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) :=
          mul_le_mul_of_nonneg_right (hfiber_le v) hv0
    calc
      (∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2) ≤
          ∑ v : (Finset.univ.image (coordMap γ)),
            (((coordKer γ).card : ℝ) / (A.card : ℝ)) *
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) :=
        Finset.sum_le_sum fun v _ => hterm v
      _ = (((coordKer γ).card : ℝ) / (A.card : ℝ)) := by
        rw [← Finset.mul_sum]
        have hsum1 : (∑ v : (Finset.univ.image (coordMap γ)),
            ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) = 1 := by
          have h := Finset.sum_fiberwise Finset.univ (coordMapImage γ) pA
          rwa [hpA1] at h
        rw [hsum1, mul_one]
  have hprod : ((Finset.univ.image (coordMap γ)).card : ℝ) *
      (((coordKer γ).card : ℝ) / (A.card : ℝ)) =
        (Fintype.card G : ℝ) / (A.card : ℝ) := by
    have h := card_image_mul_card_ker γ
    have hR : ((Finset.univ.image (coordMap γ)).card : ℝ) *
        ((coordKer γ).card : ℝ) = (Fintype.card G : ℝ) := by
      exact_mod_cast h
    field_simp [hAcard.ne']
    linarith [hR]
  calc
    chiSq γ A + 1 =
        ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v : (Finset.univ.image (coordMap γ)),
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 :=
      chiSq_add_one
    _ ≤ ((Finset.univ.image (coordMap γ)).card : ℝ) *
          (((coordKer γ).card : ℝ) / (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _)
    _ = (Fintype.card G : ℝ) / (A.card : ℝ) := hprod

set_option maxHeartbeats 2400000 in
omit [DecidableEq G] in
/-- Per-fiber chi-square increment: for a finset `B` and nonnegative weights
`p`, grouping pairs in `B` by their `δ`-value gives
`r · D_B - P_B² ≥ P_B² · |m_B|²`, where `D_B` is the diagonal pair sum,
`P_B` the total weight, and `m_B` the conditional mean of `conj δ`. -/
theorem fiber_r_mul_sum_sq_sub_ge {δ : AddChar G ℂ} {B : Finset G}
    {p : G → ℝ} (hp : ∀ x, 0 ≤ p x) (hsumz : (∑ z ∈ B.image δ, z) = 0) :
    (∑ x ∈ B, p x) ^ 2 *
        ‖(∑ x ∈ B, (p x : ℂ) * (starRingEnd ℂ) (δ x)) /
          (((∑ x ∈ B, p x : ℝ)) : ℂ)‖ ^ 2 ≤
      ((B.image δ).card : ℝ) *
          (∑ x ∈ B, ∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) -
        (∑ x ∈ B, p x) ^ 2 := by
  classical
  set Pv : ℝ := ∑ x ∈ B, p x with hPvdef
  set Iv : Finset ℂ := B.image δ with hIvdef
  set M : ℂ → ℝ := fun z => ∑ x ∈ B.filter (fun x => δ x = z), p x with hMdef
  set mv : ℂ := (∑ x ∈ B, (p x : ℂ) * (starRingEnd ℂ) (δ x)) / (Pv : ℂ) with hmvdef
  have hD : (∑ x ∈ B, ∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) =
      ∑ z ∈ Iv, (M z) ^ 2 := by
    have hinner : ∀ x ∈ B, (∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) =
        p x * M (δ x) := by
      intro x hx
      have h1 : (∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) =
          ∑ y ∈ B.filter (fun y => δ y = δ x), p x * p y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : δ y = δ x
        · simp [hy]
        · simp [hy, Ne.symm hy]
      rw [h1, ← Finset.mul_sum]
    calc
      (∑ x ∈ B, ∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) =
          ∑ x ∈ B, p x * M (δ x) :=
        Finset.sum_congr rfl fun x hx => hinner x hx
      _ = ∑ z ∈ Iv, ∑ x ∈ B.filter (fun x => δ x = z), p x * M (δ x) := by
        rw [Finset.sum_fiberwise_of_maps_to (s := B) (t := Iv) (g := δ)
          (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) (fun x => p x * M (δ x))]
      _ = ∑ z ∈ Iv, (M z) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hterm : ∀ x ∈ B.filter (fun x => δ x = z), p x * M (δ x) = p x * M z := by
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        simp [pow_two, hMdef]
  by_cases hPv : Pv = 0
  · have hp0 : ∀ x ∈ B, p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp (by rw [← hPvdef]; exact hPv)
    have hD0 : (∑ x ∈ B, ∑ y ∈ B, p x * p y * (if δ x = δ y then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hp0 x hx]
      simp
    rw [hD0, hPv]
    simp
  · have hPpos : 0 < Pv :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hp x) (Ne.symm hPv)
    obtain ⟨x0, hx0B, hx0pos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun x _ => hp x)).mp (by rw [← hPvdef]; exact hPpos)
    set q : (Iv) → ℝ := fun z => M (z : ℂ) / Pv with hqdef
    have hqsum : (∑ z : Iv, q z) = 1 := by
      have hsumM : (∑ z ∈ Iv, M z) = Pv := by
        have h := Finset.sum_fiberwise_of_maps_to (s := B) (t := Iv) (g := δ)
          (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) p
        exact h
      calc
        (∑ z : Iv, q z) = ∑ z ∈ Iv, M z / Pv :=
          Finset.sum_coe_sort Iv (fun z : ℂ => M z / Pv)
        _ = (∑ z ∈ Iv, M z) / Pv := by rw [Finset.sum_div]
        _ = 1 := by rw [hsumM]; exact div_self hPpos.ne'
    have hqnonneg : ∀ z : Iv, 0 ≤ q z := by
      intro z
      rw [hqdef]
      exact div_nonneg (Finset.sum_nonneg fun x _ => hp x) hPpos.le
    have hzmem : ∀ z : Iv, (z : ℂ) ∈ Iv := fun z => z.property
    have hznorm : ∀ z : Iv, ‖(z : ℂ)‖ = 1 := by
      intro z
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hzmem z)
      rw [← hx]
      exact AddChar.norm_apply δ x
    have hsumzsub : (∑ z : Iv, (z : ℂ)) = 0 := by
      rw [Finset.sum_coe_sort Iv (fun z : ℂ => z)]
      exact hsumz
    have hmean : (∑ z : Iv, (q z : ℂ) * (starRingEnd ℂ) (z : ℂ)) = mv := by
      have hgroup : (∑ z ∈ Iv, (M z : ℂ) * (starRingEnd ℂ) z) =
          ∑ x ∈ B, (p x : ℂ) * (starRingEnd ℂ) (δ x) := by
        calc
          (∑ z ∈ Iv, (M z : ℂ) * (starRingEnd ℂ) z) =
              ∑ z ∈ Iv, ∑ x ∈ B.filter (fun x => δ x = z),
                (p x : ℂ) * (starRingEnd ℂ) (δ x) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            have hterm : ∀ x ∈ B.filter (fun x => δ x = z),
                (p x : ℂ) * (starRingEnd ℂ) (δ x) =
                  (p x : ℂ) * (starRingEnd ℂ) z := by
              intro x hx
              rw [(Finset.mem_filter.mp hx).2]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
            congr 1
            rw [← Complex.ofReal_sum]
          _ = ∑ x ∈ B, (p x : ℂ) * (starRingEnd ℂ) (δ x) := by
            rw [Finset.sum_fiberwise_of_maps_to (s := B) (t := Iv) (g := δ)
              (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
              (fun x => (p x : ℂ) * (starRingEnd ℂ) (δ x))]
      calc
        (∑ z : Iv, (q z : ℂ) * (starRingEnd ℂ) (z : ℂ)) =
            ∑ z : Iv, (M (z : ℂ) : ℂ) * (starRingEnd ℂ) (z : ℂ) / (Pv : ℂ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hqdef]
          push_cast
          rw [div_mul_eq_mul_div]
        _ = ∑ z ∈ Iv, (M z : ℂ) * (starRingEnd ℂ) z / (Pv : ℂ) :=
          Finset.sum_coe_sort Iv
            (fun z : ℂ => (M z : ℂ) * (starRingEnd ℂ) z / (Pv : ℂ))
        _ = mv := by
          rw [← Finset.sum_div, hgroup, hmvdef]
    haveI : Nonempty Iv :=
      ⟨⟨δ x0, Finset.mem_image.mpr ⟨x0, hx0B, rfl⟩⟩⟩
    have hBessel := sum_sq_ge_one_add_sq_div_card q hqnonneg hqsum
      (fun z : Iv => (z : ℂ)) hznorm hsumzsub (δ x0) (AddChar.norm_apply δ x0)
    rw [hmean, Fintype.card_coe] at hBessel
    have hrpos : (0 : ℝ) < (Iv.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨δ x0, Finset.mem_image.mpr ⟨x0, hx0B, rfl⟩⟩
    have hBessel' : ‖mv‖ ^ 2 ≤ (Iv.card : ℝ) * (∑ z : Iv, (q z) ^ 2) - 1 := by
      have h := (div_le_iff₀ hrpos).mp hBessel
      linarith [h]
    have hDq : (∑ z ∈ Iv, (M z) ^ 2) = Pv ^ 2 * (∑ z : Iv, (q z) ^ 2) := by
      have h1 : (∑ z : Iv, (q z) ^ 2) = (∑ z ∈ Iv, (M z) ^ 2) / Pv ^ 2 := by
        calc
          (∑ z : Iv, (q z) ^ 2) = ∑ z ∈ Iv, (M z / Pv) ^ 2 :=
            Finset.sum_coe_sort Iv (fun z : ℂ => (M z / Pv) ^ 2)
          _ = (∑ z ∈ Iv, (M z) ^ 2) / Pv ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [div_pow]
      rw [h1]
      field_simp [hPpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hBessel' (sq_nonneg Pv)
    have hfinal : Pv ^ 2 * ‖mv‖ ^ 2 ≤
        (Iv.card : ℝ) * (∑ z ∈ Iv, (M z) ^ 2) - Pv ^ 2 := by
      calc
        Pv ^ 2 * ‖mv‖ ^ 2 ≤ Pv ^ 2 * ((Iv.card : ℝ) * (∑ z : Iv, (q z) ^ 2) - 1) :=
          hmul
        _ = (Iv.card : ℝ) * (Pv ^ 2 * (∑ z : Iv, (q z) ^ 2)) - Pv ^ 2 := by ring
        _ = (Iv.card : ℝ) * (∑ z ∈ Iv, (M z) ^ 2) - Pv ^ 2 := by rw [hDq]
    rw [← hD] at hfinal
    exact hfinal

/-- Uniform probability mass function on a subset. -/
noncomputable def subsetProb (A : Finset G) : G → ℝ :=
  fun x => if x ∈ A then ((A.card : ℝ))⁻¹ else 0

set_option maxHeartbeats 2400000 in
/-- Active chi-square increment: adjoining a character nonconstant on the
previous kernel increases `chiSq` by at least the squared modulus of its
Fourier coefficient. -/
theorem chiSq_snoc_sub_ge {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∃ y ∈ coordKer γ, δ y ≠ 1) {A : Finset G} (hA : A.Nonempty) :
    ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
      chiSq (Fin.snoc γ δ) A - chiSq γ A := by
  classical
  set pA : G → ℝ := subsetProb A with hpAdef
  have hpA : ∀ x, 0 ≤ pA x := fun x => uniformSubset_nonneg x
  have hsnoc_eq : ∀ x y : G,
      (coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y) ↔
        (coordMap γ x = coordMap γ y ∧ δ x = δ y) := by
    intro x y
    rw [coordMap_snoc, coordMap_snoc]
    constructor
    · intro h
      constructor
      · funext j
        have hj := congrFun h (Fin.castSucc j)
        simpa [Fin.snoc_castSucc] using hj
      · have hl := congrFun h (Fin.last k)
        simpa [Fin.snoc_last] using hl
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last, h2]
      · intro j
        simp [Fin.snoc_castSucc, congrFun h1 j]
  have hcardIm : ((Finset.univ.image (coordMap (Fin.snoc γ δ))).card : ℝ) =
      ((Finset.univ.image (coordMap γ)).card : ℝ) *
        (((coordKer γ).image δ).card : ℝ) := by
    exact_mod_cast card_image_coordMap_snoc γ δ
  have hgroup : (∑ x, ∑ y, pA x * pA y *
        (if coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y then 1 else 0)) =
      ∑ v : (Finset.univ.image (coordMap γ)),
        ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
          ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
            pA x * pA y * (if δ x = δ y then 1 else 0) := by
    have h := sum_pair_fiber (γ := γ)
      (F := fun x y => pA x * pA y *
        (if coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y then 1 else 0))
      (by
        intro x y hne
        have hne2 : ¬ (coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y) :=
          fun heq => hne ((hsnoc_eq x y).mp heq).1
        simp [hne2])
    rw [h]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxval : coordMap γ x = (v : Fin k → ℂ) :=
      congrArg Subtype.val (Finset.mem_filter.mp hx).2
    have hyval : coordMap γ y = (v : Fin k → ℂ) :=
      congrArg Subtype.val (Finset.mem_filter.mp hy).2
    by_cases hδeq : δ x = δ y
    · have hsnoc : coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y :=
        (hsnoc_eq x y).mpr ⟨by rw [hxval, hyval], hδeq⟩
      simp [hsnoc, hδeq]
    · have hsnoc : ¬ (coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y) := by
        intro heq
        exact hδeq ((hsnoc_eq x y).mp heq).2
      simp [hsnoc, hδeq]
  have hγadd : chiSq γ A + 1 =
      ((Finset.univ.image (coordMap γ)).card : ℝ) *
        ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 :=
    chiSq_add_one
  have hsnocadd : chiSq (Fin.snoc γ δ) A + 1 =
      ((Finset.univ.image (coordMap (Fin.snoc γ δ))).card : ℝ) *
        ∑ v : (Finset.univ.image (coordMap γ)),
          ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
              pA x * pA y * (if δ x = δ y then 1 else 0) := by
    unfold chiSq
    simp only [hpAdef, subsetProb] at hgroup
    rw [hgroup]
    simp only [hpAdef, subsetProb]
    ring
  have hΔ : chiSq (Fin.snoc γ δ) A - chiSq γ A =
      ((Finset.univ.image (coordMap γ)).card : ℝ) *
        ∑ v : (Finset.univ.image (coordMap γ)),
          ((((coordKer γ).image δ).card : ℝ) *
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
                  pA x * pA y * (if δ x = δ y then 1 else 0)) -
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2) := by
    have h1 : chiSq (Fin.snoc γ δ) A - chiSq γ A =
        ((Finset.univ.image (coordMap (Fin.snoc γ δ))).card : ℝ) *
            ∑ v : (Finset.univ.image (coordMap γ)),
              ∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
                  pA x * pA y * (if δ x = δ y then 1 else 0) -
          ((Finset.univ.image (coordMap γ)).card : ℝ) *
            ∑ v : (Finset.univ.image (coordMap γ)),
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 := by
      linarith [hsnocadd, hγadd]
    rw [h1, hcardIm]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_sub]
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hfiber : ∀ v : (Finset.univ.image (coordMap γ)),
      (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 *
          ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
              (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
            (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ ^ 2 ≤
        (((coordKer γ).image δ).card : ℝ) *
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
              ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
                pA x * pA y * (if δ x = δ y then 1 else 0)) -
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 := by
    intro v
    set Bv : Finset G := Finset.univ.filter (fun x => coordMapImage γ x = v) with hBvdef
    obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp v.property
    have hsumz : (∑ z ∈ Bv.image δ, z) = 0 := by
      have h1 : Bv.image δ =
          (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ := by
        rw [hBvdef, filter_coordMapImage, ← hx0]
      rw [h1]
      exact sum_image_char_eq_zero_on_fiber hδ x0
    have hcardfiber : ((Bv.image δ).card : ℝ) =
        (((coordKer γ).image δ).card : ℝ) := by
      have h1 : Bv.image δ =
          (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ := by
        rw [hBvdef, filter_coordMapImage, ← hx0]
      rw [h1]
      exact_mod_cast card_image_char_on_fiber γ δ x0
    have h := fiber_r_mul_sum_sq_sub_ge (δ := δ) (B := Bv) (p := pA) hpA hsumz
    rwa [hcardfiber] at h
  have hhat : ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
      ((Finset.univ.image (coordMap γ)).card : ℝ) *
        ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 *
            ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
              (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ ^ 2 := by
    have hfourier : fourierCoeff (densityOfSubset A) δ =
        ∑ v : (Finset.univ.image (coordMap γ)),
          ((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ) : ℂ) *
            ((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
              (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)) := by
      have h1 : fourierCoeff (densityOfSubset A) δ =
          ∑ x, (pA x : ℂ) * (starRingEnd ℂ) (δ x) :=
        (sum_uniformSubset_mul_conj_eq_fourierCoeff hA δ).symm
      rw [h1, ← Finset.sum_fiberwise Finset.univ (coordMapImage γ)
        (fun x => (pA x : ℂ) * (starRingEnd ℂ) (δ x))]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hPv : (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) = 0
      · have hp0 : ∀ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hpA x)).mp hPv
        have hsum0 : (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            (pA x : ℂ) * (starRingEnd ℂ) (δ x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hp0 x hx]; simp
        rw [hPv, hsum0]
        simp
      · have hPvC : (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ) ≠ 0 := by
          exact_mod_cast hPv
        rw [mul_div_cancel₀ _ hPvC]
    have hnorm1 : ‖fourierCoeff (densityOfSubset A) δ‖ ≤
        ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) *
            ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
              (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ := by
      rw [hfourier]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun x _ => hpA x)]
    have hCauchy : (∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) *
            ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
              (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖) ^ 2 ≤
        ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v : (Finset.univ.image (coordMap γ)),
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 *
              ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                  (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
                (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : (Finset.univ.image (coordMap γ)) =>
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) *
            ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
              (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖)
        (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_one, mul_pow] at h
      linarith [h]
    calc
      ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
          (∑ v : (Finset.univ.image (coordMap γ)),
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) *
              ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                  (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
                (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      _ ≤ ((Finset.univ.image (coordMap γ)).card : ℝ) *
            ∑ v : (Finset.univ.image (coordMap γ)),
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 *
                ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                    (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
                  (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ ^ 2 :=
        hCauchy
  calc
    ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 ≤
        ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v : (Finset.univ.image (coordMap γ)),
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 *
              ‖(∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                  (pA x : ℂ) * (starRingEnd ℂ) (δ x)) /
                (((∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x : ℝ)) : ℂ)‖ ^ 2 :=
      hhat
    _ ≤ ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v : (Finset.univ.image (coordMap γ)),
            ((((coordKer γ).image δ).card : ℝ) *
                (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
                  ∑ y ∈ Finset.univ.filter (fun y => coordMapImage γ y = v),
                    pA x * pA y * (if δ x = δ y then 1 else 0)) -
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ => hfiber v) (Nat.cast_nonneg _)
    _ = chiSq (Fin.snoc γ δ) A - chiSq γ A := hΔ.symm

/-- The kernel of a coordinate family, as an additive subgroup. -/
def coordKerSubgroup {d : ℕ} (γ : Fin d → AddChar G ℂ) : AddSubgroup G where
  carrier := {x | ∀ i, γ i x = 1}
  add_mem' := by
    intro a b ha hb i
    rw [AddChar.map_add_eq_mul, ha i, hb i, mul_one]
  zero_mem' := by
    intro i
    simp
  neg_mem' := by
    intro a ha i
    rw [AddChar.map_neg_eq_inv, ha i, inv_one]

omit [Fintype G] [DecidableEq G] in
theorem mem_coordKerSubgroup {d : ℕ} {γ : Fin d → AddChar G ℂ} {x : G} :
    x ∈ coordKerSubgroup γ ↔ ∀ i, γ i x = 1 :=
  Iff.rfl

/-- Lift a character trivial on an additive subgroup to the quotient. -/
noncomputable def charQuotLift {K : AddSubgroup G} (χ : AddChar G ℂ)
    (hχ : ∀ x ∈ K, χ x = 1) : AddChar (G ⧸ K) ℂ where
  toFun := Quotient.lift (fun x => χ x) (by
    intro a b hab
    have habK : -a + b ∈ K := QuotientAddGroup.leftRel_apply.mp hab
    have hχab : χ (-a + b) = 1 := hχ (-a + b) habK
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at hχab
    have hχa : χ a ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    have h1 : χ b = χ a := by
      field_simp [hχa] at hχab
      exact hχab
    exact h1.symm)
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        show Quotient.lift _ _ (QuotientAddGroup.mk (x + y)) =
          Quotient.lift _ _ (QuotientAddGroup.mk x) *
            Quotient.lift _ _ (QuotientAddGroup.mk y)
        exact χ.map_add_eq_mul x y

omit [DecidableEq G] in
theorem charQuotLift_mk {K : AddSubgroup G} (χ : AddChar G ℂ)
    (hχ : ∀ x ∈ K, χ x = 1) (x : G) :
    charQuotLift χ hχ (QuotientAddGroup.mk x) = χ x :=
  rfl

omit [DecidableEq G] in
theorem charQuotLift_comp_mk {K : AddSubgroup G} (χ : AddChar G ℂ)
    (hχ : ∀ x ∈ K, χ x = 1) (x : G) :
    charQuotLift χ hχ (QuotientAddGroup.mk' K x) = χ x :=
  rfl

omit [DecidableEq G] in
omit [DecidableEq G] in
theorem exists_coordMap_eq {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (v : (Finset.univ.image (coordMap γ))) :
    ∃ x, coordMap γ x = (v : Fin d → ℂ) := by
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp v.property
  exact ⟨x, hx⟩

/-- A chosen representative in `G` of an element of the coordinate image. -/
noncomputable def coordRep {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (v : (Finset.univ.image (coordMap γ))) : G :=
  Classical.choose (exists_coordMap_eq γ v)

theorem coordRep_spec {d : ℕ} (γ : Fin d → AddChar G ℂ)
    (v : (Finset.univ.image (coordMap γ))) :
    coordMap γ (coordRep γ v) = (v : Fin d → ℂ) :=
  Classical.choose_spec (exists_coordMap_eq γ v)

/-- The quotient of `G` by the kernel of a coordinate family is equivalent
to its coordinate image. -/
noncomputable def quotientEquivImage {d : ℕ} (γ : Fin d → AddChar G ℂ) :
    (G ⧸ coordKerSubgroup γ) ≃ (Finset.univ.image (coordMap γ)) where
  toFun := fun q => Quotient.liftOn q (fun x => (⟨coordMap γ x,
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ :
      (Finset.univ.image (coordMap γ)))) (by
    intro a b hab
    have habK : -a + b ∈ coordKerSubgroup γ :=
      QuotientAddGroup.leftRel_apply.mp hab
    apply Subtype.ext
    funext i
    have hK : γ i (-a + b) = 1 := (mem_coordKerSubgroup.mp habK) i
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at hK
    have hne : γ i a ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    have h2 : γ i b = γ i a := by
      field_simp [hne] at hK
      exact hK
    exact h2.symm)
  invFun := fun v => QuotientAddGroup.mk (coordRep γ v)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      show QuotientAddGroup.mk (coordRep γ
          (⟨coordMap γ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ :
            (Finset.univ.image (coordMap γ)))) =
        QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      rw [mem_coordKerSubgroup]
      intro i
      have hspec : coordMap γ (coordRep γ
          (⟨coordMap γ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ :
            (Finset.univ.image (coordMap γ)))) =
          coordMap γ x := coordRep_spec γ _
      have hi : γ i (coordRep γ
          (⟨coordMap γ x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ :
            (Finset.univ.image (coordMap γ)))) = γ i x :=
        congrFun hspec i
      have hne : γ i x ≠ 0 :=
        norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hi,
        inv_mul_cancel₀ hne]
  right_inv := by
    intro v
    apply Subtype.ext
    show coordMap γ (coordRep γ v) = (v : Fin d → ℂ)
    exact coordRep_spec γ v

noncomputable instance fintypeQuotientCoordKerSubgroup {d : ℕ}
    (γ : Fin d → AddChar G ℂ) : Fintype (G ⧸ coordKerSubgroup γ) :=
  Fintype.ofEquiv _ (quotientEquivImage γ).symm

noncomputable instance decidableEqQuotientCoordKerSubgroup {d : ℕ}
    (γ : Fin d → AddChar G ℂ) : DecidableEq (G ⧸ coordKerSubgroup γ) :=
  Classical.decEq _

theorem quotientEquivImage_mk {d : ℕ} (γ : Fin d → AddChar G ℂ) (x : G) :
    ((quotientEquivImage γ) (QuotientAddGroup.mk x) :
      (Finset.univ.image (coordMap γ))) = ⟨coordMap γ x,
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩ :=
  rfl

theorem quotientEquivImage_val_mk {d : ℕ} (γ : Fin d → AddChar G ℂ) (x : G) :
    (((quotientEquivImage γ) (QuotientAddGroup.mk x)) : Fin d → ℂ) =
      coordMap γ x :=
  rfl

theorem card_quotient_coordKerSubgroup {d : ℕ} (γ : Fin d → AddChar G ℂ) :
    Nat.card (G ⧸ coordKerSubgroup γ) =
      (Finset.univ.image (coordMap γ)).card := by
  rw [Nat.card_congr (quotientEquivImage γ), Nat.card_eq_fintype_card,
    Fintype.card_coe]

set_option maxHeartbeats 1200000 in
/-- Collision sums over the quotient by `ker Φ` and over the coordinate
image agree, via the quotient–image equivalence. -/
theorem sum_sq_quotient_eq {d : ℕ} (γ : Fin d → AddChar G ℂ) (A : Finset G) :
    (∑ q : (G ⧸ coordKerSubgroup γ),
      (∑ x ∈ Finset.univ.filter
        (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
        subsetProb A x) ^ 2) =
      ∑ v : (Finset.univ.image (coordMap γ)),
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
          subsetProb A x) ^ 2 := by
  classical
  have hfiber : ∀ q : (G ⧸ coordKerSubgroup γ),
      (∑ x ∈ Finset.univ.filter
          (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
          subsetProb A x) =
        ∑ x ∈ Finset.univ.filter
          (fun x => coordMapImage γ x = quotientEquivImage γ q),
            subsetProb A x := by
    intro q
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h2 : quotientEquivImage γ (QuotientAddGroup.mk x) =
          quotientEquivImage γ q :=
        congrArg (quotientEquivImage γ) h
      have h3 := congrArg Subtype.val h2
      rw [quotientEquivImage_val_mk] at h3
      exact Subtype.ext h3
    · intro h
      have h2 : quotientEquivImage γ (QuotientAddGroup.mk x) =
          quotientEquivImage γ q := by
        apply Subtype.ext
        rw [quotientEquivImage_val_mk]
        exact congrArg Subtype.val h
      exact (quotientEquivImage γ).injective h2
  calc
    (∑ q : (G ⧸ coordKerSubgroup γ),
        (∑ x ∈ Finset.univ.filter
          (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
          subsetProb A x) ^ 2) =
        ∑ q : (G ⧸ coordKerSubgroup γ),
          (∑ x ∈ Finset.univ.filter
            (fun x => coordMapImage γ x = quotientEquivImage γ q),
            subsetProb A x) ^ 2 :=
      Finset.sum_congr rfl fun q _ => by rw [hfiber q]
    _ = ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
            subsetProb A x) ^ 2 :=
      Equiv.sum_comp (quotientEquivImage γ)
        (fun v => (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v),
          subsetProb A x) ^ 2)

set_option maxHeartbeats 2400000 in
/-- Inactive chi-square step: if `δ` is trivial on `ker Φ_γ` and distinct
from the previous characters, then the sum of half squared Fourier
coefficients over the previous family plus that of `δ` is at most
`chiSq γ / 2`, by Parseval over the quotient `G ⧸ ker Φ_γ`. -/
theorem sum_norm_sq_half_add_le_chiSq_half {d : ℕ} {γ : Fin d → AddChar G ℂ}
    {δ : AddChar G ℂ}
    (hγinj : Function.Injective γ) (hγne : ∀ i, γ i ≠ 0) (hδne : δ ≠ 0)
    (hδnotin : ∀ i, δ ≠ γ i)
    (hδtriv : ∀ y ∈ coordKer γ, δ y = 1) {A : Finset G} (hA : A.Nonempty) :
    (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) +
        ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 ≤
      chiSq γ A / 2 := by
  classical
  set K : AddSubgroup G := coordKerSubgroup γ with hKdef
  set π : G →+ (G ⧸ K) := QuotientAddGroup.mk' K with hπdef
  set pA : G → ℝ := subsetProb A with hpAdef
  have hpA : ∀ x, 0 ≤ pA x := fun x => uniformSubset_nonneg x
  have hpA1 : (∑ x, pA x) = 1 := sum_uniformSubset_eq_one hA
  set PQ : (G ⧸ K) → ℝ := fun q =>
    ∑ x ∈ Finset.univ.filter (fun x => π x = q), pA x with hPQdef
  set fQ : (G ⧸ K) → ℂ := fun q => (PQ q : ℂ) with hfQdef
  have hPQnonneg : ∀ q, 0 ≤ PQ q := fun q =>
    Finset.sum_nonneg fun x _ => hpA x
  have hcardQpos : (0 : ℝ) < (Fintype.card (G ⧸ K) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardQne : ((Fintype.card (G ⧸ K) : ℂ)) ≠ 0 := by
    exact_mod_cast hcardQpos.ne'
  set ψold : Fin d → AddChar (G ⧸ K) ℂ := fun i =>
    charQuotLift (γ i) (fun x hxK => (mem_coordKerSubgroup.mp hxK) i) with hψolddef
  set ψnew : AddChar (G ⧸ K) ℂ :=
    charQuotLift δ (fun x hxK => hδtriv x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK))) with hψnewdef
  have hpull_old : ∀ i, (ψold i).compAddMonoidHom π = γ i := by
    intro i
    ext x
    exact charQuotLift_comp_mk (K := K) (γ i)
      (fun x hxK => (mem_coordKerSubgroup.mp hxK) i) x
  have hpull_new : ψnew.compAddMonoidHom π = δ := by
    ext x
    exact charQuotLift_comp_mk (K := K) δ
      (fun x hxK => hδtriv x (mem_coordKer.mpr (mem_coordKerSubgroup.mp hxK))) x
  have hψold_inj : Function.Injective ψold := by
    intro i j hij
    apply hγinj
    have h := congrArg (fun ψ : AddChar (G ⧸ K) ℂ => ψ.compAddMonoidHom π) hij
    rwa [hpull_old i, hpull_old j] at h
  have hψold_ne_zero : ∀ i, ψold i ≠ 0 := by
    intro i hi
    apply hγne i
    have h := congrArg (fun ψ : AddChar (G ⧸ K) ℂ => ψ.compAddMonoidHom π) hi
    rw [hpull_old i] at h
    rw [h]
    ext x
    simp
  have hψnew_ne_zero : ψnew ≠ 0 := by
    intro hi
    apply hδne
    have h := congrArg (fun ψ : AddChar (G ⧸ K) ℂ => ψ.compAddMonoidHom π) hi
    rw [hpull_new] at h
    rw [h]
    ext x
    simp
  have hψnew_notin : ψnew ∉ Finset.univ.image ψold := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h := congrArg (fun ψ : AddChar (G ⧸ K) ℂ => ψ.compAddMonoidHom π) hi
    rw [hpull_old i, hpull_new] at h
    exact hδnotin i h.symm
  have hE : ∀ ψ : AddChar (G ⧸ K) ℂ,
      (∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)) =
        ∑ x, (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x)) := by
    intro ψ
    calc
      (∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)) =
          ∑ q, ∑ x ∈ Finset.univ.filter (fun x => π x = q),
            (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hterm : ∀ x ∈ Finset.univ.filter (fun x => π x = q),
            (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x)) =
              (pA x : ℂ) * (starRingEnd ℂ) (ψ q) := by
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        calc
          (PQ q : ℂ) * (starRingEnd ℂ) (ψ q) =
              ((∑ x ∈ Finset.univ.filter (fun x => π x = q), pA x : ℝ) : ℂ) *
                (starRingEnd ℂ) (ψ q) := rfl
          _ = ∑ x ∈ Finset.univ.filter (fun x => π x = q),
                (pA x : ℂ) * (starRingEnd ℂ) (ψ q) := by
              rw [Complex.ofReal_sum, Finset.sum_mul]
          _ = ∑ x ∈ Finset.univ.filter (fun x => π x = q),
                (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x)) :=
              Finset.sum_congr rfl fun x hx => (hterm x hx).symm
      _ = ∑ x, (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x)) :=
        Finset.sum_fiberwise Finset.univ π _
  have hEfourier : ∀ (ψ : AddChar (G ⧸ K) ℂ) (χ : AddChar G ℂ),
      ψ.compAddMonoidHom π = χ →
      (∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)) =
        fourierCoeff (densityOfSubset A) χ := by
    intro ψ χ hψ
    rw [hE ψ]
    have hpx : ∀ x, ψ (π x) = χ x := by
      intro x
      have h := DFunLike.ext_iff.mp hψ x
      simpa using h
    calc
      (∑ x, (pA x : ℂ) * (starRingEnd ℂ) (ψ (π x))) =
          ∑ x, (pA x : ℂ) * (starRingEnd ℂ) (χ x) :=
        Finset.sum_congr rfl fun x _ => by rw [hpx x]
      _ = fourierCoeff (densityOfSubset A) χ :=
        sum_uniformSubset_mul_conj_eq_fourierCoeff hA χ
  have htotal : (∑ ψ : AddChar (G ⧸ K) ℂ,
        ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) = chiSq γ A + 1 := by
    have hsumPQ : (∑ q, (PQ q) ^ 2) =
        ∑ v : (Finset.univ.image (coordMap γ)),
          (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 :=
      sum_sq_quotient_eq γ A
    have hcardQ : (Fintype.card (G ⧸ K) : ℝ) =
        ((Finset.univ.image (coordMap γ)).card : ℝ) := by
      have h := card_quotient_coordKerSubgroup γ
      rw [Nat.card_eq_fintype_card] at h
      exact_mod_cast h
    calc
      (∑ ψ : AddChar (G ⧸ K) ℂ, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) =
          ∑ ψ : AddChar (G ⧸ K) ℂ,
            ((Fintype.card (G ⧸ K) : ℝ)) ^ 2 * ‖fourierCoeff fQ ψ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have heq : (∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)) =
            ((Fintype.card (G ⧸ K) : ℂ)) * fourierCoeff fQ ψ := by
          rw [fourierCoeff, ← mul_assoc, mul_inv_cancel₀ hcardQne, one_mul]
        rw [heq, norm_mul, mul_pow]
        congr 1
        simp
      _ = ((Fintype.card (G ⧸ K) : ℝ)) ^ 2 *
            ∑ ψ : AddChar (G ⧸ K) ℂ, ‖fourierCoeff fQ ψ‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ = ((Fintype.card (G ⧸ K) : ℝ)) ^ 2 *
            (((Fintype.card (G ⧸ K) : ℝ))⁻¹ * ∑ q, ‖fQ q‖ ^ 2) := by
        rw [fourier_parseval]
      _ = ((Finset.univ.image (coordMap γ)).card : ℝ) *
            ∑ v : (Finset.univ.image (coordMap γ)),
              (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), pA x) ^ 2 := by
        have hnormf : ∀ q, ‖fQ q‖ ^ 2 = (PQ q) ^ 2 := by
          intro q
          rw [hfQdef]
          simp only [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hPQnonneg q)]
        rw [Finset.sum_congr rfl fun q _ => hnormf q, ← hsumPQ, hcardQ]
        field_simp [hcardQpos.ne']
      _ = chiSq γ A + 1 := chiSq_add_one.symm
  set Sfin : Finset (AddChar (G ⧸ K) ℂ) :=
    insert 0 (insert ψnew (Finset.univ.image ψold)) with hSfindef
  have h0_notin : (0 : AddChar (G ⧸ K) ℂ) ∉ Finset.univ.image ψold := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hψold_ne_zero i hi
  have h0_notin_insert : (0 : AddChar (G ⧸ K) ℂ) ∉ insert ψnew
      (Finset.univ.image ψold) := by
    rw [Finset.mem_insert]
    push_neg
    exact ⟨Ne.symm hψnew_ne_zero, h0_notin⟩
  have hSsum : (∑ ψ ∈ Sfin, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) =
      1 + ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 +
        ∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 := by
    have h0comp : (0 : AddChar (G ⧸ K) ℂ).compAddMonoidHom π = 0 := by
      ext x
      simp
    have hterm0 : ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) ((0 : AddChar (G ⧸ K) ℂ) q)‖ ^ 2 = 1 := by
      rw [hEfourier 0 0 h0comp, fourierCoeff_densityOfSubset_zero hA]
      simp
    have htermnew : ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψnew q)‖ ^ 2 =
        ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 := by
      rw [hEfourier ψnew δ hpull_new]
    have htermold : ∀ i, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψold i q)‖ ^ 2 =
        ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 := by
      intro i
      rw [hEfourier (ψold i) (γ i) (hpull_old i)]
    calc
      (∑ ψ ∈ Sfin, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) =
          ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψnew q)‖ ^ 2 +
            (‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) ((0 : AddChar (G ⧸ K) ℂ) q)‖ ^ 2 +
              ∑ ψ ∈ Finset.univ.image ψold,
                ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) := by
        rw [hSfindef, Finset.sum_insert h0_notin_insert,
          Finset.sum_insert hψnew_notin]
        ring
      _ = 1 + ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 +
            ∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 := by
        rw [htermnew, hterm0, Finset.sum_image
          (fun i _ j _ hij => hψold_inj hij)]
        rw [Finset.sum_congr rfl fun i _ => htermold i]
        ring
  have hsubset : (∑ ψ ∈ Sfin, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) ≤
      ∑ ψ : AddChar (G ⧸ K) ℂ, ‖∑ q, (PQ q : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => sq_nonneg _)
  have hsum2 : (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2) =
      2 * (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [hSsum, hsubset, htotal, hsum2]

set_option maxHeartbeats 1200000 in
/-- Chi-square invariance under an inactive step: if `δ` is trivial on
`ker Φ_γ`, adjoining `δ` does not change `chiSq`. -/
theorem chiSq_snoc_eq_of_forall_mem_ker {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (hδ : ∀ y ∈ coordKer γ, δ y = 1) (A : Finset G) :
    chiSq (Fin.snoc γ δ) A = chiSq γ A := by
  classical
  have hcard : ((Finset.univ.image (coordMap (Fin.snoc γ δ))).card : ℝ) =
      ((Finset.univ.image (coordMap γ)).card : ℝ) := by
    have h1 : (Finset.univ.image (coordMap (Fin.snoc γ δ))).card =
        (Finset.univ.image (coordMap γ)).card * ((coordKer γ).image δ).card :=
      card_image_coordMap_snoc γ δ
    have h2 : ((coordKer γ).image δ).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨1, ?_⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hδ y hy
      · intro hz
        exact ⟨0, zero_mem_coordKer γ, by rw [hz]; simp⟩
    rw [h1, h2]
    simp
  have hsum : (∑ x, ∑ y, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y then 1 else 0)) =
      ∑ x, ∑ y, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
        (if coordMap γ x = coordMap γ y then 1 else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hγeq : coordMap γ x = coordMap γ y
    · have hxyker : x - y ∈ coordKer γ := by
        rw [mem_coordKer]
        intro i
        have hi : γ i x = γ i y := congrFun hγeq i
        rw [AddChar.map_sub_eq_div, hi, div_self
          (norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num))]
      have hδxy : δ x = δ y := by
        have h1 : δ (x - y) = 1 := hδ (x - y) hxyker
        rw [AddChar.map_sub_eq_div] at h1
        have hne : δ y ≠ 0 :=
          norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
        field_simp [hne] at h1
        exact h1
      have hsnoc : coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y := by
        rw [coordMap_snoc, coordMap_snoc, hγeq, hδxy]
      simp [hsnoc, hγeq]
    · have hsnoc : ¬ (coordMap (Fin.snoc γ δ) x = coordMap (Fin.snoc γ δ) y) := by
        intro hs
        apply hγeq
        funext i
        have hi := congrFun hs (Fin.castSucc i)
        simpa [coordMap_snoc, Fin.snoc_castSucc] using hi
      simp [hsnoc, hγeq]
  unfold chiSq
  rw [hcard, hsum]

set_option maxHeartbeats 2400000 in
/-- Chi-square invariant for injective families: the sum of half squared
Fourier coefficients over the family is at most `chiSq / 2`. -/
theorem sum_norm_sq_half_le_chiSq_half :
    ∀ (d : ℕ) (γ : Fin d → AddChar G ℂ), Function.Injective γ →
      (∀ i, γ i ≠ 0) → ∀ {A : Finset G}, A.Nonempty →
        (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
          chiSq γ A / 2 := by
  intro d
  induction d with
  | zero =>
      intro γ _ _ A hA
      have hΦ : ∀ x y : G, coordMap γ x = coordMap γ y := by
        intro x y
        funext i
        exact absurd i.isLt (Nat.not_lt_zero _)
      have hsum : (∑ x, ∑ y, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
            (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
            (if coordMap γ x = coordMap γ y then 1 else 0)) = 1 := by
        have hterm : ∀ x y : G, (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
            (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) *
            (if coordMap γ x = coordMap γ y then 1 else 0) =
            (if x ∈ A then ((A.card : ℝ))⁻¹ else 0) *
              (if y ∈ A then ((A.card : ℝ))⁻¹ else 0) := by
          intro x y
          rw [hΦ x y]
          simp
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y,
          ← Finset.sum_mul_sum, sum_uniformSubset_eq_one hA]
        simp
      have hchi : chiSq γ A = 0 := by
        unfold chiSq
        rw [card_image_coordMap_zero, hsum]
        simp
      rw [hchi]
      simp
  | succ d ih =>
      intro γ hinj hne A hA
      classical
      set γpre : Fin d → AddChar G ℂ := fun j => γ (Fin.castSucc j) with hγpredef
      set δ : AddChar G ℂ := γ (Fin.last d) with hδdef
      have hinjpre : Function.Injective γpre :=
        fun i j hij => Fin.castSucc_inj.mp (hinj hij)
      have hnepre : ∀ i, γpre i ≠ 0 := fun i => hne (Fin.castSucc i)
      have hδne : δ ≠ 0 := hne (Fin.last d)
      have hδnotin : ∀ i, δ ≠ γpre i := by
        intro i hi
        exact Fin.castSucc_ne_last i (hinj hi.symm)
      have hγeq : γ = Fin.snoc γpre δ := snoc_castSucc_self γ
      have ih' := ih γpre hinjpre hnepre hA
      have hsum_split : (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) =
          (∑ i : Fin d, ‖fourierCoeff (densityOfSubset A) (γpre i)‖ ^ 2 / 2) +
            ‖fourierCoeff (densityOfSubset A) δ‖ ^ 2 / 2 := by
        rw [Fin.sum_univ_castSucc]
      rcases exists_mem_ker_ne_one_or_forall_mem_ker_eq_one
          (γ := γpre) (δ := δ) with hact | hconst
      · have hstep := chiSq_snoc_sub_ge (γ := γpre) (δ := δ) hact hA
        have hχ : chiSq γ A = chiSq (Fin.snoc γpre δ) A := by rw [hγeq]
        rw [hsum_split, hχ]
        linarith [ih', hstep]
      · have hstep := sum_norm_sq_half_add_le_chiSq_half hinjpre hnepre hδne
          hδnotin hconst hA
        have hχeq : chiSq γ A = chiSq γpre A := by
          rw [hγeq]
          exact chiSq_snoc_eq_of_forall_mem_ker hconst A
        rw [hsum_split, hχeq]
        exact hstep

set_option maxHeartbeats 1200000 in
/-- Interpolation bound: the total half squared Fourier mass of an
injective family is at most `log (|G| / |A|)` plus half its chi-square
quantity, by splitting into active indices (bounded by the entropy
telescoping) and inactive indices (bounded by the chi-square invariant). -/
theorem sum_norm_sq_half_le_log_add_chiSq_half {d : ℕ} {γ : Fin d → AddChar G ℂ}
    (hinj : Function.Injective γ) (hne : ∀ i, γ i ≠ 0) {A : Finset G} (hA : A.Nonempty) :
    (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) + chiSq γ A / 2 := by
  classical
  have hactive_eq : (∑ i, activeFourierTerm γ A i) =
      ∑ i ∈ Finset.univ.filter
        (fun i => ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1),
        ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2 := by
    unfold activeFourierTerm
    exact (Finset.sum_filter _ _).symm
  have hsplit : (∑ i, ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) =
      (∑ i ∈ Finset.univ.filter
        (fun i => ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1),
        ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) +
      ∑ i ∈ Finset.univ.filter
        (fun i => ¬ ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1),
        ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hinactive_le : (∑ i ∈ Finset.univ.filter
        (fun i => ¬ ∃ y ∈ coordKer (prefixFamily γ i.val i.isLt.le), γ i y ≠ 1),
        ‖fourierCoeff (densityOfSubset A) (γ i)‖ ^ 2 / 2) ≤ chiSq γ A / 2 := by
    refine le_trans ?_ (sum_norm_sq_half_le_chiSq_half d γ hinj hne hA)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by positivity)
  have hentropy := sum_activeFourierTerm_le_log_div (γ := γ) hA
  linarith [hactive_eq, hsplit, hinactive_le, hentropy]

set_option maxHeartbeats 2400000 in
/-- Parseval over the quotient by `ker Φ_γ`: the sum over all characters
of the quotient of squared pushforward Fourier coefficients equals
`chiSq γ A + 1`. -/
theorem sum_sq_quotient_eq_chiSq_add_one {γ : Fin k → AddChar G ℂ} {A : Finset G}
    (hA : A.Nonempty) :
    (∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ,
      ‖∑ q, ((∑ x ∈ Finset.univ.filter
          (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
          subsetProb A x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) =
      chiSq γ A + 1 := by
  classical
  set π : G →+ (G ⧸ coordKerSubgroup γ) :=
    QuotientAddGroup.mk' (coordKerSubgroup γ) with hπdef
  set PQ : (G ⧸ coordKerSubgroup γ) → ℝ := fun q =>
    ∑ x ∈ Finset.univ.filter (fun x => π x = q), subsetProb A x with hPQdef
  set fQ : (G ⧸ coordKerSubgroup γ) → ℂ := fun q => (PQ q : ℂ) with hfQdef
  have hPQnonneg : ∀ q, 0 ≤ PQ q := fun q =>
    Finset.sum_nonneg fun x _ => uniformSubset_nonneg x
  have hcardQpos : (0 : ℝ) < (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardQne : ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℂ)) ≠ 0 := by
    exact_mod_cast hcardQpos.ne'
  have hsumPQ : (∑ q, (PQ q) ^ 2) =
      ∑ v : (Finset.univ.image (coordMap γ)),
        (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), subsetProb A x) ^ 2 :=
    sum_sq_quotient_eq γ A
  have hcardQ : (Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ) =
      ((Finset.univ.image (coordMap γ)).card : ℝ) := by
    have h := card_quotient_coordKerSubgroup γ
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  calc
    (∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ,
        ‖∑ q, ((∑ x ∈ Finset.univ.filter
            (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
            subsetProb A x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)‖ ^ 2) =
        ∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ,
          ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ)) ^ 2 *
            ‖fourierCoeff fQ ψ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have heq : (∑ q, ((∑ x ∈ Finset.univ.filter
            (fun x => QuotientAddGroup.mk' (coordKerSubgroup γ) x = q),
            subsetProb A x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)) =
          ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℂ)) * fourierCoeff fQ ψ := by
        rw [fourierCoeff, ← mul_assoc, mul_inv_cancel₀ hcardQne, one_mul]
      rw [heq, norm_mul, mul_pow]
      congr 1
      simp
    _ = ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ)) ^ 2 *
          ∑ ψ : AddChar (G ⧸ coordKerSubgroup γ) ℂ, ‖fourierCoeff fQ ψ‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = ((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ)) ^ 2 *
          (((Fintype.card (G ⧸ coordKerSubgroup γ) : ℝ))⁻¹ * ∑ q, ‖fQ q‖ ^ 2) := by
      rw [fourier_parseval]
    _ = ((Finset.univ.image (coordMap γ)).card : ℝ) *
          ∑ v : (Finset.univ.image (coordMap γ)),
            (∑ x ∈ Finset.univ.filter (fun x => coordMapImage γ x = v), subsetProb A x) ^ 2 := by
      have hnormf : ∀ q, ‖fQ q‖ ^ 2 = (PQ q) ^ 2 := by
        intro q
        rw [hfQdef]
        simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hPQnonneg q)]
      rw [Finset.sum_congr rfl fun q _ => hnormf q, ← hsumPQ, hcardQ]
      field_simp [hcardQpos.ne']
    _ = chiSq γ A + 1 := chiSq_add_one.symm

end Erdos787Analytic
