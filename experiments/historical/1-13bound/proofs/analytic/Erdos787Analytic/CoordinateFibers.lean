import Erdos787Analytic.FiniteFourier

/-!
# Fiber regularity for coordinate maps

For characters \(\gamma_1,\dots,\gamma_k\) on a finite abelian group \(G\),
the coordinate map \(\Phi_k(x)=(\gamma_1(x),\dots,\gamma_k(x))\) has all
fibers over its image equal in size (they are cosets of \(\ker\Phi_k\)).
Consequently the pushforward of the uniform distribution on \(G\) by
\(\Phi_k\) is the uniform distribution on the image.  This is the fiber
regularity needed for the conditional-entropy telescoping in Chang's
theorem.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}

/-- The coordinate map of a finite family of characters. -/
noncomputable def coordMap (γ : Fin k → AddChar G ℂ) : G → (Fin k → ℂ) :=
  fun x i => γ i x

/-- The kernel of the coordinate map, as a finset. -/
noncomputable def coordKer (γ : Fin k → AddChar G ℂ) : Finset G :=
  Finset.univ.filter (fun x => coordMap γ x = 1)

omit [DecidableEq G] in
theorem mem_coordKer {γ : Fin k → AddChar G ℂ} {x : G} :
    x ∈ coordKer γ ↔ ∀ i, γ i x = 1 := by
  simp [coordKer, coordMap, funext_iff]

omit [Fintype G] [DecidableEq G] in
theorem coordMap_add (γ : Fin k → AddChar G ℂ) (x y : G) :
    coordMap γ (x + y) = coordMap γ x * coordMap γ y := by
  funext i
  simp [coordMap, Pi.mul_apply, AddChar.map_add_eq_mul]

omit [Fintype G] [DecidableEq G] in
theorem coordMap_sub (γ : Fin k → AddChar G ℂ) (x y : G) :
    coordMap γ (x - y) = coordMap γ x / coordMap γ y := by
  funext i
  simp [coordMap, Pi.div_apply, AddChar.map_sub_eq_div]

/-- A fiber of the coordinate map is a coset of its kernel. -/
theorem fiber_eq_image_ker (γ : Fin k → AddChar G ℂ) (x0 : G) :
    Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0) =
      (coordKer γ).image (fun y => x0 + y) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x - x0, ?_, by simp⟩
    rw [mem_coordKer]
    intro i
    have hxi : γ i x = γ i x0 := congrFun hx i
    have hne : γ i x0 ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    show γ i (x - x0) = 1
    rw [AddChar.map_sub_eq_div, hxi, div_self hne]
  · rintro ⟨y, hy, rfl⟩
    funext i
    show γ i (x0 + y) = γ i x0
    rw [AddChar.map_add_eq_mul, (mem_coordKer.mp hy) i, mul_one]

/-- All fibers over the image have the same cardinality as the kernel. -/
theorem card_fiber_eq_card_ker (γ : Fin k → AddChar G ℂ)
    {v : Fin k → ℂ} (hv : v ∈ Finset.univ.image (coordMap γ)) :
    (Finset.univ.filter (fun x => coordMap γ x = v)).card =
      (coordKer γ).card := by
  obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp hv
  rw [← hx0, fiber_eq_image_ker, Finset.card_image_of_injective]
  intro a b hab
  have h := congrArg (fun z : G => -x0 + z) hab
  simpa using h

/-- The image size times the kernel size is the group size. -/
theorem card_image_mul_card_ker (γ : Fin k → AddChar G ℂ) :
    (Finset.univ.image (coordMap γ)).card * (coordKer γ).card =
      Fintype.card G := by
  calc
    (Finset.univ.image (coordMap γ)).card * (coordKer γ).card =
        ∑ _v ∈ Finset.univ.image (coordMap γ), (coordKer γ).card := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ Finset.univ.image (coordMap γ),
          (Finset.univ.filter (fun x => coordMap γ x = v)).card :=
      Finset.sum_congr rfl fun v hv => (card_fiber_eq_card_ker γ hv).symm
    _ = Finset.univ.card :=
      (Finset.card_eq_sum_card_fiberwise (fun x _ =>
        Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)).symm
    _ = Fintype.card G := Finset.card_univ

/-- The pushforward of the uniform distribution under the coordinate map is
uniform on its image. -/
theorem uniform_pushforward_coordMap (γ : Fin k → AddChar G ℂ)
    {v : Fin k → ℂ} (hv : v ∈ Finset.univ.image (coordMap γ)) :
    (∑ _x ∈ Finset.univ.filter (fun x => coordMap γ x = v),
        ((Fintype.card G : ℝ))⁻¹) =
      (((Finset.univ.image (coordMap γ)).card : ℝ))⁻¹ := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hIm : ((Finset.univ.image (coordMap γ)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hv⟩).ne'
  have hprod : ((Finset.univ.image (coordMap γ)).card : ℝ) *
      (coordKer γ).card = (Fintype.card G : ℝ) := by
    exact_mod_cast card_image_mul_card_ker γ
  rw [Finset.sum_const, nsmul_eq_mul, card_fiber_eq_card_ker γ hv]
  field_simp [hN, hIm]
  linarith [hprod]

set_option maxHeartbeats 800000 in
/-- If some kernel element has \(\delta(y)\ne1\), then \(\delta\) sums to
zero over every coordinate fiber. -/
theorem sum_char_eq_zero_of_exists_mem_ker_ne_one
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (h : ∃ y ∈ coordKer γ, δ y ≠ 1) (v : Fin k → ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x = 0 := by
  obtain ⟨y0, hy0, hδ⟩ := h
  have hker : coordMap γ y0 = 1 := (Finset.mem_filter.mp hy0).2
  have himage : (Finset.univ.filter (fun x => coordMap γ x = v)).image
        (fun x => x + y0) =
      Finset.univ.filter (fun x => coordMap γ x = v) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [coordMap_add, hx, hker, mul_one]
    · intro hz
      refine ⟨z - y0, ?_, by simp⟩
      rw [coordMap_sub, hz, hker, div_one]
  have hS : (∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x) =
      δ y0 * ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x := by
    calc
      (∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x) =
          ∑ x ∈ (Finset.univ.filter (fun x => coordMap γ x = v)).image
            (fun x => x + y0), δ x := by
        rw [himage]
      _ = ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ (x + y0) :=
        Finset.sum_image (fun x _ y _ hxy => by
          simpa using congrArg (fun z : G => z - y0) hxy)
      _ = δ y0 * ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AddChar.map_add_eq_mul, mul_comm]
  have hfactor : (1 - δ y0) *
      (∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x) = 0 := by
    calc
      (1 - δ y0) * (∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x) =
          (∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x) -
            δ y0 * ∑ x ∈ Finset.univ.filter (fun x => coordMap γ x = v), δ x := by
        ring
      _ = 0 := by rw [← hS]; simp
  exact (mul_eq_zero.mp hfactor).resolve_left
    (sub_ne_zero.mpr (Ne.symm hδ))

omit [DecidableEq G] in
/-- Dichotomy for a character relative to a coordinate kernel. -/
theorem exists_mem_ker_ne_one_or_forall_mem_ker_eq_one
    {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ} :
    (∃ y ∈ coordKer γ, δ y ≠ 1) ∨ (∀ y ∈ coordKer γ, δ y = 1) := by
  by_cases h : ∃ y ∈ coordKer γ, δ y ≠ 1
  · exact Or.inl h
  · refine Or.inr fun y hy => ?_
    by_contra hne
    exact h ⟨y, hy, hne⟩

omit [DecidableEq G] in
/-- If \(\delta\equiv1\) on the coordinate kernel, then \(\delta\) is
constant on coordinate fibers. -/
theorem char_eq_of_forall_mem_ker_eq_one {γ : Fin k → AddChar G ℂ} {δ : AddChar G ℂ}
    (h : ∀ y ∈ coordKer γ, δ y = 1) {x z : G}
    (hz : coordMap γ z = coordMap γ x) : δ z = δ x := by
  have hmem : z - x ∈ coordKer γ := by
    rw [mem_coordKer]
    intro i
    have hxi : γ i z = γ i x := congrFun hz i
    have hne : γ i x ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    show γ i (z - x) = 1
    rw [AddChar.map_sub_eq_div, hxi, div_self hne]
  have hzx : z = x + (z - x) := by abel
  calc
    δ z = δ (x + (z - x)) := by conv_lhs => rw [hzx]
    _ = δ x * δ (z - x) := AddChar.map_add_eq_mul δ x (z - x)
    _ = δ x := by rw [h _ hmem, mul_one]

set_option maxHeartbeats 800000 in
omit [DecidableEq G] in
/-- The image of a fiber under the next character `δ` is a translate of
`δ(ker Φ)`. -/
theorem image_char_on_fiber (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ)
    (x0 : G) :
    (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ =
      (coordKer γ).image (fun y => δ x0 * δ y) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - x0, ?_, ?_⟩
    · rw [mem_coordKer]
      intro i
      have hxi : γ i x = γ i x0 := congrFun hx i
      have hne : γ i x0 ≠ 0 :=
        norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
      show γ i (x - x0) = 1
      rw [AddChar.map_sub_eq_div, hxi, div_self hne]
    · have h1 : x0 + (x - x0) = x := by abel
      calc
        δ x0 * δ (x - x0) = δ (x0 + (x - x0)) :=
          (AddChar.map_add_eq_mul δ x0 (x - x0)).symm
        _ = δ x := by rw [h1]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨x0 + y, ?_, ?_⟩
    · funext i
      show γ i (x0 + y) = γ i x0
      rw [AddChar.map_add_eq_mul, (mem_coordKer.mp hy) i, mul_one]
    · exact AddChar.map_add_eq_mul δ x0 y

omit [DecidableEq G] in
/-- Every coordinate fiber has the same image size under the next
character, namely `|δ(ker Φ)|`. -/
theorem card_image_char_on_fiber (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ)
    (x0 : G) :
    ((Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ).card =
      ((coordKer γ).image δ).card := by
  have hne : δ x0 ≠ 0 :=
    norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
  calc
    ((Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ).card =
        ((coordKer γ).image (fun y => δ x0 * δ y)).card := by
      rw [image_char_on_fiber]
    _ = (((coordKer γ).image δ).image (fun z => δ x0 * z)).card := by
      rw [Finset.image_image]
      simp only [Function.comp_def]
    _ = ((coordKer γ).image δ).card :=
      Finset.card_image_of_injective _
        (fun a b h => mul_left_cancel₀ hne h)

omit [DecidableEq G] in
/-- If some kernel element has \(\delta(y)\ne1\), then \(\delta\) sums to
zero over its image on every fiber. -/
theorem sum_image_char_eq_zero_on_fiber {γ : Fin k → AddChar G ℂ}
    {δ : AddChar G ℂ} (h : ∃ y ∈ coordKer γ, δ y ≠ 1) (x0 : G) :
    ∑ z ∈ (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ,
      z = 0 := by
  obtain ⟨y0, hy0, hδ⟩ := h
  have hne0 : δ y0 ≠ 0 :=
    norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
  have hnex0 : δ x0 ≠ 0 :=
    norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
  set K : Finset ℂ := (coordKer γ).image δ with hKdef
  have hker_add : ∀ {a b : G}, a ∈ coordKer γ → b ∈ coordKer γ →
      a + b ∈ coordKer γ := by
    intro a b ha hb
    rw [mem_coordKer] at ha hb ⊢
    intro i
    rw [AddChar.map_add_eq_mul, ha i, hb i, mul_one]
  have hker_sub : ∀ {a b : G}, a ∈ coordKer γ → b ∈ coordKer γ →
      a - b ∈ coordKer γ := by
    intro a b ha hb
    rw [mem_coordKer] at ha hb ⊢
    intro i
    rw [AddChar.map_sub_eq_div, ha i, hb i, div_one]
  have hperm : ∀ z ∈ K, δ y0 * z ∈ K := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨y0 + y, hker_add hy0 hy,
      AddChar.map_add_eq_mul δ y0 y⟩
  have hKimage : K.image (fun z => δ y0 * z) = K := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hperm z hz
    · intro hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨δ (y - y0), Finset.mem_image.mpr ⟨y - y0, hker_sub hy hy0, rfl⟩, ?_⟩
      rw [AddChar.map_sub_eq_div]
      field_simp [hne0]
  have hsumK : (∑ z ∈ K, z) = 0 := by
    have hS : (∑ z ∈ K, z) = δ y0 * (∑ z ∈ K, z) := by
      calc
        (∑ z ∈ K, z) = ∑ z ∈ K.image (fun z => δ y0 * z), z := by
          rw [hKimage]
        _ = ∑ z ∈ K, δ y0 * z :=
          Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hne0 hab)
        _ = δ y0 * (∑ z ∈ K, z) := (Finset.mul_sum ..).symm
    have hfactor : (1 - δ y0) * (∑ z ∈ K, z) = 0 := by
      calc
        (1 - δ y0) * (∑ z ∈ K, z) =
            (∑ z ∈ K, z) - δ y0 * (∑ z ∈ K, z) := by ring
        _ = 0 := by rw [← hS]; simp
    exact (mul_eq_zero.mp hfactor).resolve_left
      (sub_ne_zero.mpr (Ne.symm hδ))
  calc
    (∑ z ∈ (Finset.univ.filter (fun x => coordMap γ x = coordMap γ x0)).image δ,
        z) =
        ∑ z ∈ K.image (fun z => δ x0 * z), z := by
      rw [image_char_on_fiber, Finset.image_image]
      simp only [Function.comp_def]
    _ = ∑ z ∈ K, δ x0 * z :=
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hnex0 hab)
    _ = δ x0 * (∑ z ∈ K, z) := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hsumK]; simp

set_option maxHeartbeats 800000 in
omit [DecidableEq G] in
/-- The kernel of the extended coordinate map is the part of the previous
kernel on which the new character is trivial. -/
theorem coordKer_snoc_eq_filter (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    coordKer (Fin.snoc γ δ) = (coordKer γ).filter (fun y => δ y = 1) := by
  ext y
  simp only [mem_coordKer, Finset.mem_filter]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h (Fin.castSucc j)
      simpa [Fin.snoc_castSucc] using hj
    · have hl := h (Fin.last k)
      simpa [Fin.snoc_last] using hl
  · rintro ⟨hγ, hδ⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hδ
    · intro j
      simpa [Fin.snoc_castSucc] using hγ j

omit [DecidableEq G] in
theorem zero_mem_coordKer (γ : Fin k → AddChar G ℂ) :
    (0 : G) ∈ coordKer γ := by
  rw [mem_coordKer]
  intro i
  simp

set_option maxHeartbeats 1200000 in
/-- Cardinality quotient for adjoining a character: the previous kernel
fibers over the image of `δ` all have the size of the extended kernel. -/
theorem card_coordKer_eq_card_image_mul_card_coordKer_snoc
    (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    (coordKer γ).card =
      ((coordKer γ).image δ).card * (coordKer (Fin.snoc γ δ)).card := by
  classical
  have hker_add : ∀ {a b : G}, a ∈ coordKer γ → b ∈ coordKer γ →
      a + b ∈ coordKer γ := by
    intro a b ha hb
    rw [mem_coordKer] at ha hb ⊢
    intro i
    rw [AddChar.map_add_eq_mul, ha i, hb i, mul_one]
  have hker_sub : ∀ {a b : G}, a ∈ coordKer γ → b ∈ coordKer γ →
      a - b ∈ coordKer γ := by
    intro a b ha hb
    rw [mem_coordKer] at ha hb ⊢
    intro i
    rw [AddChar.map_sub_eq_div, ha i, hb i, div_one]
  have hfiber : ∀ z ∈ (coordKer γ).image δ,
      ((coordKer γ).filter (fun y => δ y = z)).card =
        (coordKer (Fin.snoc γ δ)).card := by
    intro z hz
    obtain ⟨x0, hx0, hx0z⟩ := Finset.mem_image.mp hz
    have hset : (coordKer γ).filter (fun y => δ y = z) =
        (coordKer (Fin.snoc γ δ)).image (fun u => x0 + u) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hyγ, hyδ⟩
        refine ⟨y - x0, ?_, by simp⟩
        rw [coordKer_snoc_eq_filter]
        simp only [Finset.mem_filter]
        refine ⟨hker_sub hyγ hx0, ?_⟩
        have hne : δ x0 ≠ 0 :=
          norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
        show δ (y - x0) = 1
        rw [AddChar.map_sub_eq_div, hyδ, ← hx0z, div_self hne]
      · rintro ⟨u, hu, rfl⟩
        rw [coordKer_snoc_eq_filter, Finset.mem_filter] at hu
        refine ⟨hker_add hx0 hu.1, ?_⟩
        show δ (x0 + u) = z
        rw [AddChar.map_add_eq_mul, hu.2, mul_one, hx0z]
    rw [hset, Finset.card_image_of_injective]
    intro a b hab
    have h := congrArg (fun w : G => -x0 + w) hab
    simpa using h
  calc
    (coordKer γ).card =
        ∑ z ∈ (coordKer γ).image δ,
          ((coordKer γ).filter (fun y => δ y = z)).card :=
      Finset.card_eq_sum_card_fiberwise (s := coordKer γ)
        (t := (coordKer γ).image δ) (f := δ)
        (fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    _ = ∑ _z ∈ (coordKer γ).image δ, (coordKer (Fin.snoc γ δ)).card :=
      Finset.sum_congr rfl fun z hz => hfiber z hz
    _ = ((coordKer γ).image δ).card * (coordKer (Fin.snoc γ δ)).card := by
      rw [Finset.sum_const, smul_eq_mul]

/-- The extended coordinate image size is the previous image size times
the size of the image of the new character on the previous kernel. -/
theorem card_image_coordMap_snoc (γ : Fin k → AddChar G ℂ) (δ : AddChar G ℂ) :
    (Finset.univ.image (coordMap (Fin.snoc γ δ))).card =
      (Finset.univ.image (coordMap γ)).card *
        ((coordKer γ).image δ).card := by
  have hdpos : 0 < (coordKer (Fin.snoc γ δ)).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_coordKer _⟩
  have hγ := card_image_mul_card_ker γ
  have hsnoc := card_image_mul_card_ker (Fin.snoc γ δ)
  have hker := card_coordKer_eq_card_image_mul_card_coordKer_snoc γ δ
  apply Nat.mul_right_cancel hdpos (m := (coordKer (Fin.snoc γ δ)).card)
  calc
    (Finset.univ.image (coordMap (Fin.snoc γ δ))).card *
          (coordKer (Fin.snoc γ δ)).card =
        Fintype.card G := hsnoc
    _ = (Finset.univ.image (coordMap γ)).card * (coordKer γ).card := hγ.symm
    _ = (Finset.univ.image (coordMap γ)).card *
          (((coordKer γ).image δ).card *
            (coordKer (Fin.snoc γ δ)).card) := by rw [hker]
    _ = ((Finset.univ.image (coordMap γ)).card *
          ((coordKer γ).image δ).card) *
          (coordKer (Fin.snoc γ δ)).card := by rw [mul_assoc]

end Erdos787Analytic
