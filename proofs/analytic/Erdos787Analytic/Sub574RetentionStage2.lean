import Erdos787Analytic.Sub573Retention
import Erdos787Analytic.Sub569UyarLocal
import Erdos787Analytic.Sub569UyarWindows
import Erdos787Analytic.FiniteFourier

/-!
# R6-E — Retention Stage 2 (η-branches, G2a–G2d) and Stage-3 Fourier tail (G1)

Scratch file in `experiments/next-2026-12-15/round6-retention2/`; imports the
canonical oleans `Sub573Retention` (Round-5 Stage-1/2/3 interfaces, now
canonical), `Sub569UyarLocal` (frozen Bohr API: `Erdos787Beker.AddCharacter`,
`BohrSet.doublingEquiv`, `BohrSet.phase`) and `Sub569UyarWindows`
(`pairedBohr_windows`, `BohrSet.mixing_windows` — read for the frozen-API
survey; the arguments below use interval lifts in `AddCircle 1` directly).
No canonical file is edited. No `sorry`/`admit`/`native_decide`; the only
hypotheses left named in the final theorems are the ones stated there
(box-character data, the Boolean box description, and `alphaMid ≤ A`).

Paper source for the branch construction: `phase4-fourier/FOURIER.md` §1
(Theorem 1(i)–(iii)) and the goal list in
`round5-lowd-formalize/FORMALIZE-RETENTION.md` §3 (G2a–G2d) and §5 (G1).
-/

namespace Erdos787Analytic.RetentionStage2

open Finset
open Erdos787Analytic.RetentionFormalize
open Erdos787Analytic.W1Formalize

/-! ## G2a — square roots of characters on `ZMod M`, `M` odd

For `ξ : ZMod M →+ AddCircle 1` (`Erdos787Beker.AddCharacter`) and odd `M`,
the frozen `BohrSet.doublingEquiv M hM : ZMod M ≃+ ZMod M` is the map
`x ↦ x + x`.  Precomposing with its inverse gives `η` with
`η x + η x = ξ x` for all `x`, i.e. `2 • η = ξ` in the additive group of
characters.  (Equivalently `η x = ξ (c • x)` with `2c = 1`; the
precomposition form is the frozen-API form asked for.) -/

/-- Square root of an `AddCircle`-valued character on `ZMod M` (`M` odd),
by precomposition with the inverse of the frozen doubling equivalence. -/
noncomputable def sqrtCharacter {M : ℕ} (hM : Odd M) (ξ : Erdos787Beker.AddCharacter (ZMod M)) :
    Erdos787Beker.AddCharacter (ZMod M) :=
  ξ.comp (Erdos787Beker.BohrSet.doublingEquiv M hM).symm.toAddMonoidHom

theorem sqrtCharacter_add_self {M : ℕ} (hM : Odd M)
    (ξ : Erdos787Beker.AddCharacter (ZMod M)) (x : ZMod M) :
    sqrtCharacter hM ξ x + sqrtCharacter hM ξ x = ξ x := by
  have h1 : sqrtCharacter hM ξ x + sqrtCharacter hM ξ x
      = ξ (((Erdos787Beker.BohrSet.doublingEquiv M hM).symm x)
        + ((Erdos787Beker.BohrSet.doublingEquiv M hM).symm x)) := by
    simp only [sqrtCharacter, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [← map_add]
  rw [h1, ← Erdos787Beker.BohrSet.doublingEquiv_apply M hM
    ((Erdos787Beker.BohrSet.doublingEquiv M hM).symm x)]
  simp

theorem two_nsmul_sqrtCharacter {M : ℕ} (hM : Odd M)
    (ξ : Erdos787Beker.AddCharacter (ZMod M)) :
    (2 : ℕ) • sqrtCharacter hM ξ = ξ := by
  ext x
  have h : ((2 : ℕ) • sqrtCharacter hM ξ) x
      = sqrtCharacter hM ξ x + sqrtCharacter hM ξ x := by
    simp [two_nsmul]
  rw [h]
  exact sqrtCharacter_add_self hM ξ x

/-- **G2a (tuple form).** For a finite family `ξ = (ξ₁,…,ξ_d)` of characters
on `ZMod M` with `M` odd, there is a family `η = (η₁,…,η_d)` with
`2 • η_j = ξ_j` and `η_j x + η_j x = ξ_j x` for every `j, x`. -/
theorem exists_sqrtCharacters {M d : ℕ} (hM : Odd M)
    (ξ : Fin d → Erdos787Beker.AddCharacter (ZMod M)) :
    ∃ η : Fin d → Erdos787Beker.AddCharacter (ZMod M),
      ∀ j x, η j x + η j x = ξ j x := by
  exact ⟨fun j => sqrtCharacter hM (ξ j), fun j x => sqrtCharacter_add_self hM (ξ j) x⟩

/-! ## Arcs in `AddCircle 1` and their doubling preimages (G2b ingredients)

An arc with left endpoint `a` and length `ℓ` is the image in `AddCircle 1`
of the half-open real interval `[a, a+ℓ)`.  Its two doubling preimages
(the paper's `I_j⁰, I_j¹`, FOURIER §1) are the images of
`[a/2, a/2+ℓ/2)` and `[a/2+1/2, a/2+1/2+ℓ/2)`.  Membership is stated
existentially through real lifts, which is exactly the lift formulation of
FOURIER §1(i). -/

/-- `θ` lies in the arc `[a, a+ℓ)` of `AddCircle 1`. -/
def inArc (a ℓ : ℝ) (θ : AddCircle (1 : ℝ)) : Prop :=
  ∃ r ∈ Set.Ico a (a + ℓ), (r : AddCircle (1 : ℝ)) = θ

/-- Offset `ε/2` of the `ε`-th doubling preimage (`ε : Bool`). -/
noncomputable def branchOffset (ε : Bool) : ℝ := if ε then 1 / 2 else 0

theorem branchOffset_false : branchOffset false = 0 := rfl

theorem branchOffset_true : branchOffset true = 1 / 2 := rfl

/-- `θ` lies in the `ε`-th doubling preimage of the arc `[a, a+ℓ)`. -/
def inBranchArc (a ℓ : ℝ) (ε : Bool) (θ : AddCircle (1 : ℝ)) : Prop :=
  ∃ r ∈ Set.Ico (a / 2 + branchOffset ε) (a / 2 + branchOffset ε + ℓ / 2),
    (r : AddCircle (1 : ℝ)) = θ

/-- The 2-torsion of `AddCircle 1` is `{0, ↑(1/2)}`
(`AddCircle.nsmul_eq_zero_iff` at `n = 2`). -/
theorem eq_zero_or_eq_half_inself_add_self_eq_zero
    {θ : AddCircle (1 : ℝ)} (hθ : θ + θ = 0) :
    θ = 0 ∨ θ = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have h2 : (2 : ℕ) • θ = 0 := by simpa [two_nsmul] using hθ
  obtain ⟨m, hm, hmu⟩ :=
    (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (n := 2) (by norm_num)).mp h2
  interval_cases m
  · left
    have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = θ := by simpa using hmu
    simpa using h0.symm
  · right
    have h1 : (((1 : ℝ) / 2 * 1 : ℝ) : AddCircle (1 : ℝ)) = θ := by simpa using hmu
    simpa using h1.symm

/-- **Doubling preimage cover (one character).** If `2θ` lies in the arc
`[a,a+ℓ)`, then `θ` lies in one of its two doubling preimages.  No hypothesis
on `ℓ` is needed for the inclusion (see `not_inBranchArc_both` for where
`ℓ < 1` is sharp). -/
theorem inBranchArc_of_double_mem_arc {a ℓ : ℝ} {θ : AddCircle (1 : ℝ)}
    (h : inArc a ℓ (θ + θ)) :
    inBranchArc a ℓ false θ ∨ inBranchArc a ℓ true θ := by
  obtain ⟨t, ht, htθ⟩ := h
  set θ0 : AddCircle (1 : ℝ) := ((t / 2 : ℝ) : AddCircle (1 : ℝ)) with hθ0
  have hθ0θ0 : θ0 + θ0 = θ + θ := by
    rw [← htθ]
    unfold θ0
    rw [← AddCircle.coe_add]
    congr 1
    ring
  set δ : AddCircle (1 : ℝ) := θ - θ0 with hδ
  have hδ2 : δ + δ = 0 := by
    have heq : δ + δ = (θ + θ) - (θ0 + θ0) := by
      unfold δ
      abel
    rw [heq, hθ0θ0, sub_self]
  rcases eq_zero_or_eq_half_inself_add_self_eq_zero hδ2 with hδ0 | hδhalf
  · left
    have hθeq : θ = θ0 := by
      have : θ - θ0 = 0 := hδ0
      exact sub_eq_zero.mp this
    refine ⟨t / 2, ⟨?_, ?_⟩, ?_⟩
    · rw [branchOffset_false]
      have := ht.1
      linarith
    · rw [branchOffset_false]
      have := ht.2
      linarith
    · rw [hθeq]
  · right
    have hθeq : θ = θ0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : θ - θ0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := hδhalf
      calc θ = (θ - θ0) + θ0 := by abel
        _ = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + θ0 := by rw [h1]
        _ = θ0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := add_comm _ _
    refine ⟨t / 2 + 1 / 2, ⟨?_, ?_⟩, ?_⟩
    · rw [branchOffset_true]
      have := ht.1
      linarith
    · rw [branchOffset_true]
      have := ht.2
      linarith
    · rw [hθeq]
      unfold θ0
      rw [← AddCircle.coe_add]

/-- **Same-branch sums stay in the arc (one character; the lift heart of
FOURIER §1(i)).** If `θ, φ` lie in the same doubling preimage of
`[a,a+ℓ)`, then `θ + φ` lies in `[a,a+ℓ)`: lifts in the length-`ℓ/2`
interval sum into `[a+ε, a+ε+ℓ)`, whose `AddCircle 1`-image is the arc
(`ε ∈ {0,1}` is an integer). -/
theorem inArc_add_of_inBranchArc {a ℓ : ℝ} {ε : Bool}
    {θ φ : AddCircle (1 : ℝ)}
    (hθ : inBranchArc a ℓ ε θ) (hφ : inBranchArc a ℓ ε φ) :
    inArc a ℓ (θ + φ) := by
  obtain ⟨r, hr, hrθ⟩ := hθ
  obtain ⟨s, hs, hsφ⟩ := hφ
  cases ε with
  | false =>
      rw [branchOffset_false] at hr hs
      refine ⟨r + s, ⟨?_, ?_⟩, ?_⟩
      · linarith [hr.1, hs.1]
      · linarith [hr.2, hs.2]
      · rw [← hrθ, ← hsφ, ← AddCircle.coe_add]
  | true =>
      rw [branchOffset_true] at hr hs
      refine ⟨r + s - 1, ⟨?_, ?_⟩, ?_⟩
      · linarith [hr.1, hs.1]
      · linarith [hr.2, hs.2]
      · have hcoe : (((r + s - 1 : ℝ)) : AddCircle (1 : ℝ)) = θ + φ := by
          rw [AddCircle.coe_sub, AddCircle.coe_add, hrθ, hsφ]
          simp [AddCircle.coe_period]
        exact hcoe

/-- Sharpness of `ℓ < 1`: under `ℓ < 1` the two doubling preimages are
disjoint (unique lifts, FOURIER §1 "Conditions/edge cases").  Not needed
for the covering recurrence, which only needs the union cover. -/
theorem not_inBranchArc_both {a ℓ : ℝ} (hℓ : ℓ < 1)
    {θ : AddCircle (1 : ℝ)} (h0 : inBranchArc a ℓ false θ)
    (h1 : inBranchArc a ℓ true θ) : False := by
  obtain ⟨r, hr, hrθ⟩ := h0
  obtain ⟨s, hs, hsθ⟩ := h1
  rw [branchOffset_false] at hr
  rw [branchOffset_true] at hs
  have hdiff : ((s - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hsθ, hrθ, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hdiff
  simp only [zsmul_one] at hn
  -- `0 < (n : ℝ) < 1` would follow; exhibit the bounds on `s - r`.
  have hpos : (0 : ℝ) < s - r := by linarith [hr.2, hs.1]
  have hlt1 : s - r < 1 := by linarith [hr.1, hs.2]
  rw [← hn] at hpos hlt1
  have hn0 : (0 : ℝ) < (n : ℝ) := hpos
  have hn1 : (n : ℝ) < 1 := hlt1
  have : (0 : ℤ) < n := by exact_mod_cast hn0
  have : n < 1 := by exact_mod_cast hn1
  omega

/-! ## G2b/G2c — boxes and branches for `ξ = (ξ₁,…,ξ_d)`, `η`-roots -/

/-- The (single-coordinate) identity behind the branch midpoint lemma:
`ξ (zmodMid c x y) = η x + η y` when `2η = ξ` pointwise and `2c = 1`. -/
theorem char_apply_zmodMid {M : ℕ} {c : ZMod M} (hc : (2 : ZMod M) * c = 1)
    {ξ η : Erdos787Beker.AddCharacter (ZMod M)}
    (hη : ∀ z, η z + η z = ξ z) (x y : ZMod M) :
    ξ (zmodMid c x y) = η x + η y := by
  have h2 : zmodMid c x y + zmodMid c x y = x + y := by
    have h := two_mul_zmodMid hc x y
    calc zmodMid c x y + zmodMid c x y = 2 * zmodMid c x y := by ring
      _ = x + y := h
  calc ξ (zmodMid c x y) = η (zmodMid c x y) + η (zmodMid c x y) := (hη _).symm
    _ = η (zmodMid c x y + zmodMid c x y) := by rw [map_add]
    _ = η (x + y) := by rw [h2]
    _ = η x + η y := map_add η x y

/-- **G2b (cover).** Every `x` in the `ξ`-box (all `ξ_j x` in their arcs)
lies in some `η`-branch `C_ε`, `ε : Fin d → Bool`. -/
theorem exists_branch_of_mem_box {M d : ℕ}
    {ξ η : Fin d → Erdos787Beker.AddCharacter (ZMod M)}
    (hη : ∀ j z, η j z + η j z = ξ j z)
    {a ℓ : Fin d → ℝ} {x : ZMod M}
    (hx : ∀ j, inArc (a j) (ℓ j) (ξ j x)) :
    ∃ ε : Fin d → Bool, ∀ j, inBranchArc (a j) (ℓ j) (ε j) (η j x) := by
  have hper : ∀ j, ∃ b : Bool, inBranchArc (a j) (ℓ j) b (η j x) := by
    intro j
    have hj : inArc (a j) (ℓ j) (η j x + η j x) := by
      rw [hη j x]
      exact hx j
    rcases inBranchArc_of_double_mem_arc hj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose ε hε using hper
  exact ⟨ε, hε⟩

/-- **G2c (branch midpoint lemma).** `x, y` in the same branch `C_ε` implies
`zmodMid c x y` lies in the `ξ`-box. -/
theorem zmodMid_mem_box_of_same_branch {M d : ℕ} {c : ZMod M}
    (hc : (2 : ZMod M) * c = 1)
    {ξ η : Fin d → Erdos787Beker.AddCharacter (ZMod M)}
    (hη : ∀ j z, η j z + η j z = ξ j z)
    {a ℓ : Fin d → ℝ} {ε : Fin d → Bool} {x y : ZMod M}
    (hx : ∀ j, inBranchArc (a j) (ℓ j) (ε j) (η j x))
    (hy : ∀ j, inBranchArc (a j) (ℓ j) (ε j) (η j y)) :
    ∀ j, inArc (a j) (ℓ j) (ξ j (zmodMid c x y)) := by
  intro j
  rw [char_apply_zmodMid hc (fun z => hη j z) x y]
  exact inArc_add_of_inBranchArc (hx j) (hy j)

/-- The branch finset `C_ε = {x ∈ C | η_j x ∈ I_j^{ε_j} ∀j}` (classical
decidability; membership is the definition's unfolding). -/
noncomputable def branchFinset {M d : ℕ} (C : Finset (ZMod M))
    (η : Fin d → Erdos787Beker.AddCharacter (ZMod M)) (a ℓ : Fin d → ℝ)
    (ε : Fin d → Bool) : Finset (ZMod M) := by
  classical
  exact C.filter (fun x => ∀ j, inBranchArc (a j) (ℓ j) (ε j) (η j x))

theorem mem_branchFinset {M d : ℕ} {C : Finset (ZMod M)}
    {η : Fin d → Erdos787Beker.AddCharacter (ZMod M)} {a ℓ : Fin d → ℝ}
    {ε : Fin d → Bool} {x : ZMod M} :
    x ∈ branchFinset C η a ℓ ε ↔
      x ∈ C ∧ ∀ j, inBranchArc (a j) (ℓ j) (ε j) (η j x) := by
  classical
  simp [branchFinset]

/-! ## G2d — maximal independent sets in a branch

Generic finite maximal-independent-set existence for a symmetric adjacency
relation, then the `alphaMid` bound in the form used by Sub571
(`card_le_alphaMid`: independent = distinct pairs sum outside
`doubleFinset (F (i+1))`, i.e. no `adjG`/`Edge442`-edge with target
`2F_{i+1}`). -/

/-- A maximal independent subset of `C` for a symmetric relation `Adj`
exists in any finite `C`, dominating every non-member. -/
theorem exists_maximal_independent {α : Type*} [DecidableEq α]
    {C : Finset α} {Adj : α → α → Prop}
    (hsymm : ∀ x y : α, Adj x y → Adj y x) :
    ∃ U : Finset α, U ⊆ C ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Adj x y) ∧
      (∀ x ∈ C, x ∈ U ∨ ∃ u ∈ U, Adj u x) := by
  classical
  set 𝒰 : Finset (Finset α) := C.powerset.filter
    (fun U => ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Adj x y) with h𝒰
  have hne : 𝒰.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [h𝒰, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset C, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image 𝒰 Finset.card hne
  have hU : U ⊆ C ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Adj x y) := by
    rw [h𝒰, Finset.mem_filter, Finset.mem_powerset] at hUmem
    exact hUmem
  refine ⟨U, hU.1, hU.2, ?_⟩
  intro x hxC
  by_cases hxU : x ∈ U
  · exact Or.inl hxU
  · right
    by_contra hno
    push Not at hno
    -- `insert x U` is independent and strictly larger, contradicting maximality.
    have hmemIns : insert x U ∈ 𝒰 := by
      rw [h𝒰, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · exact Finset.insert_subset hxC hU.1
      · intro p hp q hq hpq
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hpU
        · rcases hq with rfl | hqU
          · exact absurd rfl hpq
          · intro hadj
            exact hno q hqU (hsymm p q hadj)
        · rcases hq with rfl | hqU
          · intro hadj
            exact hno p hpU hadj
          · exact hU.2 p hpU q hqU hpq
    have hle := hUmax (insert x U) hmemIns
    rw [Finset.card_insert_of_notMem hxU] at hle
    omega

/-- In odd `ZMod M` with `2c = 1`, `u + x ∈ doubleFinset Y` iff the midpoint
`zmodMid c u x` is the witnessing point of `Y`: if `z + z = u + x` with
`z ∈ Y`, then `zmodMid c u x = z` (used for domination membership below). -/
theorem zmodMid_eq_of_add_mem_double {M : ℕ} {c : ZMod M}
    (hc : (2 : ZMod M) * c = 1) {Y : Finset (ZMod M)} {u x z : ZMod M}
    (hzY : z ∈ Y) (hz : z + z = u + x) : zmodMid c u x ∈ Y := by
  have hmid : zmodMid c u x = z := by
    unfold zmodMid
    calc c * (u + x) = c * (z + z) := by rw [← hz]
      _ = (2 * c) * z := by ring
      _ = z := by rw [hc, one_mul]
  rw [hmid]
  exact hzY

/-! ## The discharged one-step recurrence (G2a–G2d assembled)

This is exactly hypothesis `hrec` of `Sub573Retention.capacityW_ge_of_recurrence_osc`
for the `ZMod M` box described by `hQ`, with `m = zmodMid c`, branches
`C_ε = branchFinset (boxFinset F Q i q) η a ℓ ε`, `|{ε}| = 2^d`, and the
domination bound `|U_ε| ≤ A` from `alphaMid (F i) (F (i+1)) ≤ A`. -/

/-- **Stage-2 main theorem (G2a–G2d).** Odds `M`, character roots `η` of
`ξ` (G2a), arcs `a_j, ℓ_j` with boxes described by `hQ` (G2b), the branch
midpoint lemma (G2c, used for domination into the next layer's box), and
maximal independent sets bounded by `alphaMid ≤ A` (G2d) give
`n_i(Q) ≤ (2^d·A)(1 + n_{i+1}(Q))`. -/
theorem boxCard_recurrence_of_eta_branches {M d : ℕ} {c : ZMod M}
    (hc : (2 : ZMod M) * c = 1)
    {F : ℕ → Finset (ZMod M)}
    {ξ η : Fin d → Erdos787Beker.AddCharacter (ZMod M)}
    (hη : ∀ j z, η j z + η j z = ξ j z)
    {a ℓ : Fin d → ℝ}
    {ι : Type*} {Q : ι → ZMod M → Bool} {q : ι}
    (hQ : ∀ x, Q q x = true ↔ ∀ j, inArc (a j) (ℓ j) (ξ j x))
    {A i : ℕ} (hα : alphaMid (F i) (F (i + 1)) ≤ A) :
    boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q) := by
  classical
  apply one_step_boxCard_recurrence_of_branch_data
    (E := (Finset.univ : Finset (Fin d → Bool)))
    (branch := fun ε => branchFinset (boxFinset F Q i q) η a ℓ ε)
    (m := zmodMid c) (A := A) (d := d)
  · -- `|{ε}| = 2^d`
    rw [Finset.card_univ, Fintype.card_fun]
    simp
  · -- cover: `F_i ∩ Q ⊆ ⋃_ε C_ε`
    intro x hx
    rw [mem_boxFinset] at hx
    have hxbox : ∀ j, inArc (a j) (ℓ j) (ξ j x) := (hQ x).mp hx.2
    obtain ⟨ε, hε⟩ := exists_branch_of_mem_box hη hxbox
    rw [Finset.mem_biUnion]
    exact ⟨ε, Finset.mem_univ ε,
      mem_branchFinset.mpr ⟨mem_boxFinset.mpr hx, hε⟩⟩
  · -- G2d per branch, with G2c for domination into the next box
    intro ε _hεuniv
    set Cε : Finset (ZMod M) := branchFinset (boxFinset F Q i q) η a ℓ ε with hCε
    set Adj : ZMod M → ZMod M → Prop := fun u x =>
      u ≠ x ∧ u + x ∈ doubleFinset (F (i + 1)) with hAdj
    have hsymm : ∀ u x : ZMod M, Adj u x → Adj x u := by
      intro u x hux
      rw [hAdj] at hux ⊢
      refine ⟨fun h => hux.1 h.symm, ?_⟩
      rw [add_comm x u]
      exact hux.2
    obtain ⟨U, hUsub, hUindep, hUmax⟩ :=
      exists_maximal_independent (C := Cε) (Adj := Adj) hsymm
    refine ⟨U, hUsub, ?_, ?_, ?_⟩
    · -- `|U| ≤ alphaMid (F i) (F (i+1)) ≤ A`
      have hUsubFi : U ⊆ F i := by
        intro y hy
        have hyC : y ∈ Cε := hUsub hy
        rw [hCε, mem_branchFinset] at hyC
        exact (mem_boxFinset.mp hyC.1).1
      have hindep : ∀ a1 ∈ U, ∀ b1 ∈ U, a1 ≠ b1 →
          a1 + b1 ∉ doubleFinset (F (i + 1)) := by
        intro a1 ha1 b1 hb1 hab1 hsum
        exact hUindep a1 ha1 b1 hb1 hab1 ⟨hab1, hsum⟩
      exact le_trans (card_le_alphaMid hUsubFi hindep) hα
    · -- injectivity of `x ↦ zmodMid c u x`
      intro u _hu x1 _hx1 x2 _hx2 hmid
      exact zmodMid_inj_left hc u x1 x2 hmid
    · -- domination into `boxFinset F Q (i+1) q`
      intro x hxC
      rcases hUmax x hxC with hxU | ⟨u, huU, hadj⟩
      · exact Or.inl hxU
      · right
        refine ⟨u, huU, ?_⟩
        obtain ⟨hune, husum⟩ := hadj
        obtain ⟨z, hzF, hz⟩ := mem_doubleFinset.mp husum
        have hzmem : zmodMid c u x ∈ F (i + 1) :=
          zmodMid_eq_of_add_mem_double hc hzF hz
        rw [mem_boxFinset]
        refine ⟨hzmem, ?_⟩
        rw [hQ]
        have huC : u ∈ Cε := hUsub huU
        rw [hCε, mem_branchFinset] at huC hxC
        exact zmodMid_mem_box_of_same_branch hc hη huC.2 hxC.2

/-- The recurrence in exactly the `hrec` shape of
`Sub573Retention.capacityW_ge_of_recurrence_osc`, for all layers `i < t`
and all `q ∈ 𝒬` (box descriptions `hQ q`, independence bounds `hα i`). -/
theorem hrec_of_eta_branches {M d : ℕ} {c : ZMod M}
    (hc : (2 : ZMod M) * c = 1)
    {F : ℕ → Finset (ZMod M)}
    {ξ η : Fin d → Erdos787Beker.AddCharacter (ZMod M)}
    (hη : ∀ j z, η j z + η j z = ξ j z)
    {a ℓ : Fin d → ℝ}
    {ι : Type*} {Q : ι → ZMod M → Bool} {𝒬 : Finset ι}
    (hQ : ∀ q ∈ 𝒬, ∀ x, Q q x = true ↔ ∀ j, inArc (a j) (ℓ j) (ξ j x))
    {A t : ℕ} (hα : ∀ i < t, alphaMid (F i) (F (i + 1)) ≤ A) :
    ∀ i, i < t → ∀ q ∈ 𝒬,
      boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q) := by
  intro i hi q hq
  exact boxCard_recurrence_of_eta_branches hc hη (hQ q hq) (hα i hi)

/-- Fully discharged form: from odd `M` alone (G2a supplies both the
inverse-of-two coefficient `c` and the character roots `η`), the box
descriptions and `alphaMid ≤ A` give the Stage-1 `hrec`. -/
theorem boxCard_recurrence_of_sqrt_branches {M d : ℕ} (hM : Odd M)
    {F : ℕ → Finset (ZMod M)}
    {ξ : Fin d → Erdos787Beker.AddCharacter (ZMod M)}
    {a ℓ : Fin d → ℝ}
    {ι : Type*} {Q : ι → ZMod M → Bool} {q : ι}
    (hQ : ∀ x, Q q x = true ↔ ∀ j, inArc (a j) (ℓ j) (ξ j x))
    {A i : ℕ} (hα : alphaMid (F i) (F (i + 1)) ≤ A) :
    boxCard F Q i q ≤ (2 ^ d * A) * (1 + boxCard F Q (i + 1) q) := by
  obtain ⟨c, hc⟩ := exists_two_mul_eq_one_zmod_of_odd hM
  obtain ⟨η, hη⟩ := exists_sqrtCharacters hM ξ
  exact boxCard_recurrence_of_eta_branches hc hη hQ hα

/-! ## G1 — Fourier tail bound (Stage-3 spectrum conventions)

Finite-group model `H` with probability `p : H → ℝ`, following the Sub573
(`exists_dissociated_span_and_chang_bound`) convention: the spectrum is
measured by `a γ := fourierCoeff (M • p) γ` with `M = Fintype.card H`
(i.e. `a γ = ∑ x, p x * conj (γ x)`, FOURIER.md §4's unnormalized `p̂`).
The `ψ`-coefficient in the normalized `fourierCoeff` convention is
`ψ̂ γ = ‖a γ‖² a γ / (M E)` (the `1/M` is the inversion normalization of
FOURIER §4, correction F-d), so `‖ψ̂ γ‖ = ‖a γ‖³/(M E)`.  Parseval
(`fourier_parseval` for `M • p`) gives `∑_γ ‖a γ‖² = M · ∑_x p x²`, whence
the tail bound `∑_{γ∉S_τ} ‖ψ̂ γ‖ ≤ τ·D`, `D = (∑ p²)/E`, and pointwise
`|ψ_{S_τ^c} x| ≤ τD`.  At `τ = 1/(8D)` this is `1/8` per point, `1/4` for a
difference — FOURIER §4 correction F-b.

The identification of these coefficients with `fourierCoeff (psiAt …)`
(Sub572 `psiAt` on a finset `F_t ⊆ H`, via convolution Fourier formulas
and the `ℤ → ZMod M` transfer G3) is *not* proved here; it is the named
hypothesis `hrep` in `abs_sub_le_three_eighths_of_fourier_split`.  The
main-term phase bound is reduced to a single explicit hypothesis
`hphase` in `norm_mainFun_sub_le` (discharged from the `Λ₀` representation
in the next subsection). -/

section FourierTail

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- The Sub573/Sub570 spectrum coefficient `a γ = fourierCoeff (M • p) γ`. -/
noncomputable def spectrumCoeff (p : H → ℝ) (γ : AddChar H ℂ) : ℂ :=
  fourierCoeff (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ

omit [DecidableEq H] in
/-- Characters of a finite group take values of norm `1`. -/
theorem norm_addChar_apply_eq_one (γ : AddChar H ℂ) (x : H) : ‖γ x‖ = 1 := by
  have hn : 0 < Fintype.card H := Fintype.card_pos
  have hpow : (γ x) ^ (Fintype.card H) = 1 := by
    have h1 : γ (Fintype.card H • x) = (γ x) ^ (Fintype.card H) :=
      AddChar.map_nsmul_eq_pow γ (Fintype.card H) x
    rw [card_nsmul_eq_zero] at h1
    simpa using h1.symm
  have hnorm : ‖γ x‖ ^ (Fintype.card H) = 1 := by
    rw [← norm_pow]
    simp [hpow]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := pow_lt_pow_left₀ hlt (norm_nonneg (γ x)) hn.ne'
    rw [hnorm] at h
    simp at h
  · have h := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) hn.ne'
    rw [hnorm] at h
    simp at h

omit [DecidableEq H] in
/-- For a probability `p`, every spectrum coefficient has `‖a γ‖ ≤ 1`. -/
theorem norm_spectrumCoeff_le_one {p : H → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (γ : AddChar H ℂ) :
    ‖spectrumCoeff p γ‖ ≤ 1 := by
  unfold spectrumCoeff
  rw [fourierCoeff_measureDensity_apply_general]
  calc ‖∑ x, (p x : ℂ) * (starRingEnd ℂ) (γ x)‖
      ≤ ∑ x, ‖(p x : ℂ) * (starRingEnd ℂ) (γ x)‖ := norm_sum_le _ _
    _ = ∑ x, p x := by
        apply Finset.sum_congr rfl
        intro x _
        simp [abs_of_nonneg (hp0 x)]
    _ = 1 := hp1

/-- Parseval for the spectrum coefficients: `∑_γ ‖a γ‖² = M · ∑_x p x²`. -/
theorem sum_norm_sq_spectrumCoeff (p : H → ℝ) :
    ∑ γ, ‖spectrumCoeff p γ‖ ^ 2
      = (Fintype.card H : ℝ) * ∑ x, p x ^ 2 := by
  have hMne : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := fourier_parseval (fun x => (Fintype.card H : ℂ) * (p x : ℂ))
  have hterm : ∀ x : H,
      ‖(Fintype.card H : ℂ) * (p x : ℂ)‖ ^ 2
        = (Fintype.card H : ℝ) ^ 2 * p x ^ 2 := by
    intro x
    simp [mul_pow, sq_abs]
  calc ∑ γ, ‖spectrumCoeff p γ‖ ^ 2
      = (Fintype.card H : ℝ)⁻¹ *
          ∑ x, ‖(Fintype.card H : ℂ) * (p x : ℂ)‖ ^ 2 := h
    _ = (Fintype.card H : ℝ)⁻¹ *
          ((Fintype.card H : ℝ) ^ 2 * ∑ x, p x ^ 2) := by
        rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
    _ = (Fintype.card H : ℝ) * ∑ x, p x ^ 2 := by
        field_simp

/-- The normalized `ψ`-coefficient `‖a γ‖²·a γ / (M·E)`. -/
noncomputable def psiCoeff (p : H → ℝ) (E : ℝ) (γ : AddChar H ℂ) : ℂ :=
  (((‖spectrumCoeff p γ‖ ^ 2 : ℝ) : ℂ) * spectrumCoeff p γ)
    / (((Fintype.card H : ℝ) * E : ℝ) : ℂ)

omit [DecidableEq H] in
theorem norm_psiCoeff {p : H → ℝ} {E : ℝ} (hE : 0 < E) (γ : AddChar H ℂ) :
    ‖psiCoeff p E γ‖ = ‖spectrumCoeff p γ‖ ^ 3 / ((Fintype.card H : ℝ) * E) := by
  have hME : (0 : ℝ) < (Fintype.card H : ℝ) * E :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hE
  have h3 : ‖spectrumCoeff p γ‖ ^ 3
      = ‖spectrumCoeff p γ‖ ^ 2 * ‖spectrumCoeff p γ‖ := by ring
  unfold psiCoeff
  rw [norm_div, h3]
  simp [abs_of_pos hE]

/-- Total coefficient mass: `∑_γ τ‖a γ‖²/(ME) = τ·(∑p²)/E` by Parseval. -/
theorem sum_tau_norm_sq_div_spectrumCoeff {p : H → ℝ} {E τ : ℝ}
    (hE : 0 < E) :
    ∑ γ, τ * ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E)
      = τ * ((∑ x, p x ^ 2) / E) := by
  have hMne : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hEne : E ≠ 0 := ne_of_gt hE
  have hterm : ∀ γ : AddChar H ℂ,
      τ * ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E)
        = (τ / ((Fintype.card H : ℝ) * E)) * ‖spectrumCoeff p γ‖ ^ 2 := by
    intro γ
    ring
  rw [Finset.sum_congr rfl (fun γ _ => hterm γ), ← Finset.mul_sum,
    sum_norm_sq_spectrumCoeff]
  field_simp

/-- **G1 tail (coefficient form).** For `τ ≥ 0`, `E > 0`:
`∑_{γ : ‖a γ‖ < τ} ‖ψ̂ γ‖ ≤ τ·D`, `D = (∑ p²)/E`. -/
theorem sum_norm_psiCoeff_tail_le {p : H → ℝ} {E τ : ℝ}
    (hE : 0 < E) (hτ : 0 ≤ τ) :
    ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
        ‖psiCoeff p E γ‖
      ≤ τ * ((∑ x, p x ^ 2) / E) := by
  have hME : (0 : ℝ) < (Fintype.card H : ℝ) * E :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hE
  calc ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
          ‖psiCoeff p E γ‖
      ≤ ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
          τ * ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E) := by
        apply Finset.sum_le_sum
        intro γ hγ
        have ha : ‖spectrumCoeff p γ‖ < τ := (Finset.mem_filter.mp hγ).2
        rw [norm_psiCoeff hE]
        have h3 : ‖spectrumCoeff p γ‖ ^ 3
            = ‖spectrumCoeff p γ‖ ^ 2 * ‖spectrumCoeff p γ‖ := by ring
        rw [h3]
        have hmul : ‖spectrumCoeff p γ‖ ^ 2 * ‖spectrumCoeff p γ‖
            ≤ τ * ‖spectrumCoeff p γ‖ ^ 2 := by
          rw [mul_comm τ _]
          exact mul_le_mul_of_nonneg_left ha.le (sq_nonneg _)
        exact div_le_div_of_nonneg_right hmul hME.le
    _ ≤ ∑ γ, τ * ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun γ _ _ => by positivity)
    _ = τ * ((∑ x, p x ^ 2) / E) := sum_tau_norm_sq_div_spectrumCoeff hE

/-- Main-term coefficient mass `∑_{γ∈S_τ} ‖ψ̂ γ‖ ≤ D` (uses `‖a γ‖ ≤ 1`). -/
theorem sum_norm_psiCoeff_main_le {p : H → ℝ} {E τ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hE : 0 < E) :
    ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
        ‖psiCoeff p E γ‖
      ≤ (∑ x, p x ^ 2) / E := by
  have hME : (0 : ℝ) < (Fintype.card H : ℝ) * E :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hE
  calc ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖psiCoeff p E γ‖
      ≤ ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E) := by
        apply Finset.sum_le_sum
        intro γ _hγ
        rw [norm_psiCoeff hE]
        have h3 : ‖spectrumCoeff p γ‖ ^ 3
            = ‖spectrumCoeff p γ‖ ^ 2 * ‖spectrumCoeff p γ‖ := by ring
        rw [h3]
        have hle : ‖spectrumCoeff p γ‖ ^ 2 * ‖spectrumCoeff p γ‖
            ≤ ‖spectrumCoeff p γ‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (norm_spectrumCoeff_le_one hp0 hp1 γ)
            (sq_nonneg _)
        have := div_le_div_of_nonneg_right hle hME.le
        simpa using this
    _ ≤ ∑ γ, ‖spectrumCoeff p γ‖ ^ 2 / ((Fintype.card H : ℝ) * E) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun γ _ _ => by positivity)
    _ = (∑ x, p x ^ 2) / E := by
        have h := sum_tau_norm_sq_div_spectrumCoeff (p := p) (E := E) (τ := 1) hE
        simpa using h

/-- The Fourier tail function `ψ_{S_τ^c} x = ∑_{γ∉S_τ} ψ̂ γ · γ x`. -/
noncomputable def tailFun (p : H → ℝ) (E τ : ℝ) (x : H) : ℂ :=
  ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
    psiCoeff p E γ * γ x

/-- The Fourier main function `ψ_{S_τ} x = ∑_{γ∈S_τ} ψ̂ γ · γ x`. -/
noncomputable def mainFun (p : H → ℝ) (E τ : ℝ) (x : H) : ℂ :=
  ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
    psiCoeff p E γ * γ x

/-- **G1 tail (pointwise form).** `|ψ_{S_τ^c} x| ≤ τ·D` for every `x`. -/
theorem norm_tailFun_le {p : H → ℝ} {E τ : ℝ}
    (hE : 0 < E) (hτ : 0 ≤ τ) (x : H) :
    ‖tailFun p E τ x‖ ≤ τ * ((∑ x, p x ^ 2) / E) := by
  unfold tailFun
  calc ‖∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
          psiCoeff p E γ * γ x‖
      ≤ ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
          ‖psiCoeff p E γ * γ x‖ := norm_sum_le _ _
    _ = ∑ γ ∈ Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ),
          ‖psiCoeff p E γ‖ := by
        apply Finset.sum_congr rfl
        intro γ _
        simp
    _ ≤ τ * ((∑ x, p x ^ 2) / E) := sum_norm_psiCoeff_tail_le hE hτ

/-- **Main-term oscillation bound.** If every `γ ∈ S_τ` has
`‖γ x - γ y‖ ≤ δ`, then `‖ψ_{S_τ} x - ψ_{S_τ} y‖ ≤ δ·D`. -/
theorem norm_mainFun_sub_le {p : H → ℝ} {E τ δ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hE : 0 < E) (hδ : 0 ≤ δ)
    {x y : H}
    (hphase : ∀ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
      ‖γ x - γ y‖ ≤ δ) :
    ‖mainFun p E τ x - mainFun p E τ y‖ ≤ δ * ((∑ x, p x ^ 2) / E) := by
  have hdiff : mainFun p E τ x - mainFun p E τ y
      = ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          psiCoeff p E γ * (γ x - γ y) := by
    unfold mainFun
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [mul_sub]
  rw [hdiff]
  calc ‖∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          psiCoeff p E γ * (γ x - γ y)‖
      ≤ ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖psiCoeff p E γ * (γ x - γ y)‖ := norm_sum_le _ _
    _ = ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖psiCoeff p E γ‖ * ‖γ x - γ y‖ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [norm_mul]
    _ ≤ ∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖psiCoeff p E γ‖ * δ := by
        apply Finset.sum_le_sum
        intro γ hγ
        exact mul_le_mul_of_nonneg_left (hphase γ hγ) (norm_nonneg _)
    _ = (∑ γ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
          ‖psiCoeff p E γ‖) * δ := by rw [Finset.sum_mul]
    _ ≤ ((∑ x, p x ^ 2) / E) * δ :=
        mul_le_mul_of_nonneg_right (sum_norm_psiCoeff_main_le hp0 hp1 hE) hδ
    _ = δ * ((∑ x, p x ^ 2) / E) := mul_comm _ _

/-- **G1 assembly (conditional on the named representation `hrep`).**
If `ψ` has the Fourier expansion with coefficients `psiCoeff p E`
(hypothesis `hrep`: the `psiAt`-identification, cf. G3 transfer) and the
main term oscillates by `≤ 1/8` (`hmain`, reduced in
`norm_mainFun_sub_le` to the phase bound `hphase`), then at
`τ·D = 1/8` every pair has `|ψ x - ψ y| ≤ 3/8`, i.e. the `hoscerr`
interface of Sub573 with `err = 3/8` (hence `c₀ = 5/8` there). -/
theorem abs_sub_le_three_eighths_of_fourier_split
    {p : H → ℝ} {E τ : ℝ} {ψ : H → ℝ}
    (hE : 0 < E) (hτ : 0 ≤ τ)
    (hτD : τ * ((∑ x, p x ^ 2) / E) = 1 / 8)
    (hrep : ∀ x, ((ψ x : ℝ) : ℂ)
      = ∑ γ, psiCoeff p E γ * γ x)
    (hmain : ∀ x y, ‖mainFun p E τ x - mainFun p E τ y‖ ≤ 1 / 8)
    (x y : H) :
    |ψ x - ψ y| ≤ 3 / 8 ∧ ψ y - 3 / 8 ≤ ψ x := by
  have hsplit : ∀ z : H, ((ψ z : ℝ) : ℂ) = mainFun p E τ z + tailFun p E τ z := by
    intro z
    rw [hrep z]
    unfold mainFun tailFun
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun γ => τ ≤ ‖spectrumCoeff p γ‖)
      (fun γ => psiCoeff p E γ * γ z)
    have hfil : Finset.univ.filter (fun γ => ‖spectrumCoeff p γ‖ < τ)
        = Finset.univ.filter (fun γ => ¬ τ ≤ ‖spectrumCoeff p γ‖) := by
      apply Finset.filter_congr
      intro γ _
      simp [not_le]
    rw [hfil]
    exact hpart.symm
  have hdiffC : (((ψ x - ψ y : ℝ)) : ℂ)
      = (mainFun p E τ x - mainFun p E τ y)
        + (tailFun p E τ x - tailFun p E τ y) := by
    push_cast
    rw [hsplit x, hsplit y]
    abel
  have htaill : ‖tailFun p E τ x - tailFun p E τ y‖ ≤ 1 / 4 := by
    calc ‖tailFun p E τ x - tailFun p E τ y‖
        ≤ ‖tailFun p E τ x‖ + ‖tailFun p E τ y‖ := norm_sub_le _ _
      _ ≤ τ * ((∑ x, p x ^ 2) / E) + τ * ((∑ x, p x ^ 2) / E) :=
          add_le_add (norm_tailFun_le hE hτ x) (norm_tailFun_le hE hτ y)
      _ = 1 / 4 := by rw [hτD]; norm_num
  have hnormdiff : ‖(((ψ x - ψ y : ℝ)) : ℂ)‖ ≤ 3 / 8 := by
    rw [hdiffC]
    calc ‖(mainFun p E τ x - mainFun p E τ y)
          + (tailFun p E τ x - tailFun p E τ y)‖
        ≤ ‖mainFun p E τ x - mainFun p E τ y‖
          + ‖tailFun p E τ x - tailFun p E τ y‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 4 := add_le_add (hmain x y) htaill
      _ = 3 / 8 := by norm_num
  have habs : |ψ x - ψ y| ≤ 3 / 8 := by
    have hnormeq : ‖(((ψ x - ψ y : ℝ)) : ℂ)‖ = |ψ x - ψ y| := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [hnormeq] at hnormdiff
    exact hnormdiff
  refine ⟨habs, ?_⟩
  have h2 := (abs_le.mp habs).1
  linarith

/-- G1 assembly at the FOURIER threshold `τ = 1/(8D)`, `D = (∑p²)/E > 0`:
the `hoscerr` conclusion with `err = 3/8`. -/
theorem abs_sub_le_three_eighths_at_threshold
    {p : H → ℝ} {E Dd : ℝ} {ψ : H → ℝ}
    (_hp0 : ∀ x, 0 ≤ p x) (_hp1 : ∑ x, p x = 1) (hE : 0 < E)
    (hDpos : 0 < Dd) (hDd : Dd = (∑ x, p x ^ 2) / E)
    (hrep : ∀ x, ((ψ x : ℝ) : ℂ)
      = ∑ γ, psiCoeff p E γ * γ x)
    (hmain : ∀ x y,
      ‖mainFun p E (1 / (8 * Dd)) x - mainFun p E (1 / (8 * Dd)) y‖ ≤ 1 / 8)
    (x y : H) :
    |ψ x - ψ y| ≤ 3 / 8 ∧ ψ y - 3 / 8 ≤ ψ x := by
  apply abs_sub_le_three_eighths_of_fourier_split hE _ _ hrep hmain x y
  · positivity
  · rw [← hDd]
    field_simp

/-! ### G1 main term from the Stage-3 dissociated representation

The remaining main-term input in `norm_mainFun_sub_le` is the phase bound
`hphase` for `γ ∈ S_τ`.  Stage 3 (`exists_dissociated_span_and_chang_bound`
in Sub573) represents every `γ ∈ S_τ` as a `{-1,0,1}`-combination of a
dissociated `Λ₀`.  The next three lemmas reduce `hphase` to a phase bound
for the base characters of `Λ₀` alone (the complex-norm form of
FOURIER §4.1(b)'s `d_T`-estimate): products of unit-modulus factors differ
by at most the sum of the factor differences, and inversion (`ε = -1`)
preserves the difference norm. -/

/-- Product-difference estimate for unit-modulus factors. -/
theorem norm_prod_sub_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {u v : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hPv : ‖∏ i ∈ s, v i‖ = 1 := by
        rw [norm_prod]
        simp [hv]
      have hdecomp : u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i)
          = u a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)
            + (u a - v a) * (∏ i ∈ s, v i) := by ring
      calc ‖u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i)‖
          = ‖u a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)
              + (u a - v a) * (∏ i ∈ s, v i)‖ := by rw [hdecomp]
        _ ≤ ‖u a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i)‖
              + ‖(u a - v a) * (∏ i ∈ s, v i)‖ := norm_add_le _ _
        _ = ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ + ‖u a - v a‖ := by
            simp [hu, hPv]
        _ ≤ (∑ i ∈ s, ‖u i - v i‖) + ‖u a - v a‖ :=
            add_le_add ih le_rfl
        _ = ‖u a - v a‖ + ∑ i ∈ s, ‖u i - v i‖ := add_comm _ _

/-- Inversion (and trivial powers) preserve difference norms on the unit
circle in `ℂ`. -/
theorem norm_zpow_sub_le {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a ^ ε - b ^ ε‖ ≤ ‖a - b‖ := by
  rcases hε with rfl | rfl | rfl
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      simp at ha
    have hb0 : b ≠ 0 := by
      intro h
      rw [h] at hb
      simp at hb
    have heq : a ^ (-1 : ℤ) - b ^ (-1 : ℤ) = (b - a) / (a * b) := by
      rw [zpow_neg_one, zpow_neg_one]
      field_simp
    rw [heq]
    have hnorm : ‖(b - a) / (a * b)‖ = ‖a - b‖ := by
      rw [norm_div, norm_mul, ha, hb, norm_sub_rev b a]
      simp
    rw [hnorm]
  · simp
  · simp

omit [DecidableEq H] in
/-- Phase bound for a `{-1,0,1}`-combination of base characters:
`‖χ x - χ y‖ ≤ |Λ₀|·δ₀` if `‖γ x - γ y‖ ≤ δ₀` for all `γ ∈ Λ₀`. -/
theorem norm_char_apply_sub_le_of_rep {Λ0 : Finset (AddChar H ℂ)}
    {ε : AddChar H ℂ → ℤ} (hε : ∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1)
    {χ : AddChar H ℂ} (hχ : χ = ∑ γ ∈ Λ0, ε γ • γ)
    {δ0 : ℝ} {x y : H}
    (hbase : ∀ γ ∈ Λ0, ‖γ x - γ y‖ ≤ δ0) :
    ‖χ x - χ y‖ ≤ (Λ0.card : ℝ) * δ0 := by
  have heval : ∀ z : H, χ z = ∏ γ ∈ Λ0, (γ z) ^ (ε γ) := by
    intro z
    rw [hχ, AddChar.sum_apply]
    apply Finset.prod_congr rfl
    intro γ _
    simp
  rw [heval x, heval y]
  calc ‖(∏ γ ∈ Λ0, (γ x) ^ (ε γ)) - ∏ γ ∈ Λ0, (γ y) ^ (ε γ)‖
      ≤ ∑ γ ∈ Λ0, ‖(γ x) ^ (ε γ) - (γ y) ^ (ε γ)‖ :=
        norm_prod_sub_le (fun γ => by simp [norm_zpow])
          (fun γ => by simp [norm_zpow])
    _ ≤ ∑ _γ ∈ Λ0, δ0 := by
        apply Finset.sum_le_sum
        intro γ hγ
        exact le_trans
          (norm_zpow_sub_le (hε γ) (norm_addChar_apply_eq_one γ x)
            (norm_addChar_apply_eq_one γ y))
          (hbase γ hγ)
    _ = (Λ0.card : ℝ) * δ0 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The `Λ₀` from Sub573 Stage 3, in `spectrumCoeff` notation: dissociated,
with every `S_τ`-character a `{-1,0,1}`-combination of `Λ₀`, and the Chang
cardinality bounds. -/
theorem exists_Lambda0_rep_of_spectrum {p : H → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Λ0 : Finset (AddChar H ℂ), DissociatedSet Λ0 ∧
      (∀ χ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
        ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
          χ = ∑ γ ∈ Λ0, ε γ • γ) ∧
      (Λ0.card : ℝ) * τ ^ 2
        ≤ 2 * Real.log ((Fintype.card H : ℝ) * ∑ x, p x ^ 2) := by
  obtain ⟨Λ0, _hsub, hdis, _hmax, hspan, hchang, _hchang2⟩ :=
    exists_dissociated_span_and_chang_bound hp0 hp1 hτ
  refine ⟨Λ0, hdis, ?_, hchang⟩
  intro χ hχ
  have hχ' : χ ∈ Finset.univ.filter
      (fun γ : AddChar H ℂ => τ ≤ ‖fourierCoeff
        (fun x => (Fintype.card H : ℂ) * (p x : ℂ)) γ‖) := hχ
  obtain ⟨ε, _hsupp, hvals, hχeq⟩ := hspan χ hχ'
  exact ⟨ε, hvals, hχeq⟩

/-- **Main-term oscillation from `Λ₀` (FOURIER §4.1(b), reduced).** Given
the dissociated representation of `S_τ` and a base phase bound `δ₀` for
the `Λ₀`-characters at `x, y`, the main term oscillates by at most
`(|Λ₀|·δ₀)·D`. -/
theorem norm_mainFun_sub_le_of_rep {p : H → ℝ} {E τ δ0 : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hE : 0 < E) (hδ0 : 0 ≤ δ0)
    {Λ0 : Finset (AddChar H ℂ)}
    (hrepΛ : ∀ χ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
      ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        χ = ∑ γ ∈ Λ0, ε γ • γ)
    {x y : H} (hbase : ∀ γ ∈ Λ0, ‖γ x - γ y‖ ≤ δ0) :
    ‖mainFun p E τ x - mainFun p E τ y‖
      ≤ ((Λ0.card : ℝ) * δ0) * ((∑ x, p x ^ 2) / E) := by
  apply norm_mainFun_sub_le hp0 hp1 hE _ _
  · exact mul_nonneg (Nat.cast_nonneg _) hδ0
  · intro χ hχ
    obtain ⟨ε, hε, hχeq⟩ := hrepΛ χ hχ
    exact norm_char_apply_sub_le_of_rep hε hχeq hbase

/-- Main-term oscillation `≤ 1/8` when `(|Λ₀|·δ₀)·D ≤ 1/8`
(e.g. `δ₀ = 1/(8·D·|Λ₀|)`). -/
theorem norm_mainFun_sub_le_one_eighth_of_rep {p : H → ℝ} {E τ δ0 : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hE : 0 < E) (hδ0 : 0 ≤ δ0)
    {Λ0 : Finset (AddChar H ℂ)}
    (hrepΛ : ∀ χ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
      ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        χ = ∑ γ ∈ Λ0, ε γ • γ)
    (hsmall : ((Λ0.card : ℝ) * δ0) * ((∑ x, p x ^ 2) / E) ≤ 1 / 8)
    {x y : H} (hbase : ∀ γ ∈ Λ0, ‖γ x - γ y‖ ≤ δ0) :
    ‖mainFun p E τ x - mainFun p E τ y‖ ≤ 1 / 8 :=
  le_trans (norm_mainFun_sub_le_of_rep hp0 hp1 hE hδ0 hrepΛ hbase) hsmall

/-- **G1 hoscerr assembly from `Λ₀`.** Combining the tail (`τ·D = 1/8`),
the main-term bound above, and the named `psiAt`-identification `hrep`:
`|ψ x - ψ y| ≤ 3/8` (so `ψ y - 3/8 ≤ ψ x`, the Sub573 `hoscerr` shape
with `err = 3/8`, `c₀ = 5/8`), for all `x, y` in a common `Λ₀`-box
(`hbase`). -/
theorem abs_sub_le_three_eighths_of_Lambda0_phase
    {p : H → ℝ} {E τ δ0 : ℝ} {ψ : H → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hE : 0 < E) (hτ : 0 ≤ τ)
    (hδ0 : 0 ≤ δ0)
    (hτD : τ * ((∑ x, p x ^ 2) / E) = 1 / 8)
    (hrep : ∀ x, ((ψ x : ℝ) : ℂ)
      = ∑ γ, psiCoeff p E γ * γ x)
    {Λ0 : Finset (AddChar H ℂ)}
    (hrepΛ : ∀ χ ∈ Finset.univ.filter (fun γ => τ ≤ ‖spectrumCoeff p γ‖),
      ∃ ε : AddChar H ℂ → ℤ, (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        χ = ∑ γ ∈ Λ0, ε γ • γ)
    (hsmall : ((Λ0.card : ℝ) * δ0) * ((∑ x, p x ^ 2) / E) ≤ 1 / 8)
    (hbase : ∀ x y : H, ∀ γ ∈ Λ0, ‖γ x - γ y‖ ≤ δ0)
    (x y : H) :
    |ψ x - ψ y| ≤ 3 / 8 ∧ ψ y - 3 / 8 ≤ ψ x := by
  apply abs_sub_le_three_eighths_of_fourier_split hE hτ hτD hrep _ x y
  intro x' y'
  exact norm_mainFun_sub_le_one_eighth_of_rep hp0 hp1 hE hδ0 hrepΛ hsmall
    (hbase x' y')

end FourierTail

end Erdos787Analytic.RetentionStage2

-- Axiom probes (expected: only propext, Classical.choice, Quot.sound).
#print axioms Erdos787Analytic.RetentionStage2.boxCard_recurrence_of_eta_branches
#print axioms Erdos787Analytic.RetentionStage2.boxCard_recurrence_of_sqrt_branches
#print axioms Erdos787Analytic.RetentionStage2.hrec_of_eta_branches
#print axioms Erdos787Analytic.RetentionStage2.exists_sqrtCharacters
#print axioms Erdos787Analytic.RetentionStage2.two_nsmul_sqrtCharacter
#print axioms Erdos787Analytic.RetentionStage2.inBranchArc_of_double_mem_arc
#print axioms Erdos787Analytic.RetentionStage2.inArc_add_of_inBranchArc
#print axioms Erdos787Analytic.RetentionStage2.not_inBranchArc_both
#print axioms Erdos787Analytic.RetentionStage2.zmodMid_mem_box_of_same_branch
#print axioms Erdos787Analytic.RetentionStage2.exists_branch_of_mem_box
#print axioms Erdos787Analytic.RetentionStage2.exists_maximal_independent
#print axioms Erdos787Analytic.RetentionStage2.sum_norm_psiCoeff_tail_le
#print axioms Erdos787Analytic.RetentionStage2.norm_tailFun_le
#print axioms Erdos787Analytic.RetentionStage2.norm_mainFun_sub_le_of_rep
#print axioms Erdos787Analytic.RetentionStage2.exists_Lambda0_rep_of_spectrum
#print axioms Erdos787Analytic.RetentionStage2.abs_sub_le_three_eighths_of_Lambda0_phase
