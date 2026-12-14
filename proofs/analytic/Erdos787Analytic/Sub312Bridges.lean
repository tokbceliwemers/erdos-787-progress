import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub307Prop810
import Erdos787Analytic.Sub284Km411

/-!
# Sub267: bridges B3/B4 of `Sub302KmAssembly.KmInputs265`

Scratch only: `C:\Temp\opencode\sub267_bridges.lean`
(+ report `C:\Temp\opencode\sub267_bridges.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub267_bridges.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Contents:
* B4 (`hNextPack`): the field as stated in `KmInputs265` is **false**
  (no `A' ⊆ A` hypothesis links the conclusion's `midCount261 A` to the
  data): `not_b4Field267`. With `A' ⊆ A` added it is proved:
  `nextPack267` (Ex. 7.12 labelling preimage + triple injection through
  `modMap262 ∘ φ810`, using both Freiman-2 hypotheses).
* Greedy sequence: generic dependent-choice packaging `exists_seq267`,
  instantiated at Sub302's `Cfg265`/`StepProps265`/`TerminalAt265`
  (`seq265_spec267`, via `Sub302KmAssembly.step265`), with density/rank/
  step-count prefix recurrences `seq265_prefix267`
  (Sub294 `density_iter_prefix810`/`dim_iter_prefix810`,
  Sub281 `log_steps_bound261`).
* B3 (`hB3stage3`): CRT transport `ZMod (∏ Nᵢ) → ∏ ZMod Nᵢ`
  (`crtMap267` surjective/injective for distinct primes), GAP →
  `IsProperProg262` transport under an injective additive hom
  (`image_isProperProg267`), primitive `stdAddChar` order lemma,
  and the Prop. 7.7-in-product theorem `exists_properProg_product267`
  consuming Sub302's cyclic `h77` ∀-hypothesis verbatim.
  Stage-2 with Cor. 4.13 ratios retained (`stage2_ratio267`, Sub284
  `cor413_local_witness262` directly), doubling algebra
  (`doubling_of_ratio267`, `eta_ge267`), D263 rank budget
  (`rankBudget267`), record-`sbound` ⟸ Prop. 7.7 size under the
  explicit exponent-domination hypothesis (`record_sbound_le267`),
  and the stage-3 progression core `stage3_prog267`: from the
  Sub298 `h85` ∀-output + Sub296/B1 `hSS51` ∀-output + cyclic `h77`,
  a proper progression `P ⊆ Bohr(Γ₀,ρ₀)` with record rank bound and
  Prop. 7.7 size. The remaining B3 mismatches (translate-inner bound
  from invariance, exponent domination from the `ρ'` floor, parameter
  selection, `C10/Cd2/Cr` lower bounds absent from the record) are
  listed in the report; the literal `hB3stage3` field is *not*
  discharged.
* B2 signature check: `Sub307Prop810.prop810810` (see `#check` at the
  end) exists only for `2 ≤ r` with per-instance `∃ Cprog Csize` and
  inputs `PrimeSupply810`/`SmoothingInput810`/`AlignmentInput810`;
  it does **not** match `KmInputs265.hProp810` (which quantifies over
  `1 ≤ r` at fixed record constants). B2 is therefore kept as the
  hypothesis `hProp810` (via `KmInputs265`); see report.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open scoped Function

namespace Erdos787Analytic.Sub312Bridges

/-! ## §1. B4 verbatim, its falsity, and the corrected packaging -/

/-- B4 field of `Sub302KmAssembly.KmInputs265` verbatim
(`Sub302KmAssembly.lean`, `hNextPack`). -/
def B4Field267 : Prop :=
  ∀ {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
    {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
    {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ},
    A2 = ((A'.image φ810).image (modMap262 Ns')) →
    IsProperProg262 P R →
    Freiman2HomG262 ((A'.image φ810).filter
      (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns') →
    Freiman2Hom261 A' φ810 →
    Set.InjOn (modMap262 Ns') ↑(A'.image φ810) →
    ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
      Anext ⊆ box261 Nsnext ∧
      (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
        = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
      ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ)

/-- The record's `hNextPack` field is that statement definitionally. -/
theorem B4Field267_of_KmInputs265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) : B4Field267 := by
  unfold B4Field267
  intro r r' Ns Ns' A A' φ810 P A2 R h1 h2 h3 h4 h5
  exact h.hNextPack (Ns := Ns) h1 h2 h3 h4 h5

/-- **B4 as stated is false**: nothing links `A'` to `A`. Counterexample:
rank `0`, `A = ∅`, `A' = univ` (a singleton), `φ = id`, `P = A2 = {0}`
(rank-`0` proper progression in the trivial group `∀ i : Fin 0, ZMod 1`).
All hypotheses hold vacuously (every point equality in `Fin 0 → ℤ` is by
`Fin.elim0`), but any conclusion `Anext` has card `1` (hence
`midCount261 Anext ≥ 1 > 0 = midCount261 ∅`). -/
theorem not_b4Field267 : ¬ B4Field267 := by
  intro hB4
  have hA2eq : ({0} : Finset (∀ i : Fin 0, ZMod ((fun _ : Fin 0 => 1) i)))
      = ((Finset.univ.image (id : (Fin 0 → ℤ) → (Fin 0 → ℤ))).image
          (modMap262 (fun _ : Fin 0 => 1))) := by
    ext w
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq]
    constructor
    · intro hw
      exact ⟨0, ⟨0, rfl⟩, by funext i; exact Fin.elim0 i⟩
    · rintro ⟨a, -, -⟩
      funext i
      exact Fin.elim0 i
  have hprog : IsProperProg262
      ({0} : Finset (∀ i : Fin 0, ZMod ((fun _ : Fin 0 => 1) i))) 0 := by
    refine ⟨0, (fun i => Fin.elim0 i), (fun _ => 1), (fun i => Fin.elim0 i), ?_, ?_⟩
    · ext w
      simp only [Finset.mem_singleton, Finset.mem_image, mem_box261]
      constructor
      · intro _
        exact ⟨0, (fun i => Fin.elim0 i), by funext i; exact Fin.elim0 i⟩
      · rintro ⟨x, -, hx⟩
        rw [← hx]
        funext i
        exact Fin.elim0 i
    · intro x _ y _ _
      funext i
      exact Fin.elim0 i
  have hfreeG : Freiman2HomG262
      ((Finset.univ.image (id : (Fin 0 → ℤ) → (Fin 0 → ℤ))).filter
        (fun x => modMap262 (fun _ : Fin 0 => 1) x ∈
          ({0} : Finset (∀ i : Fin 0, ZMod ((fun _ : Fin 0 => 1) i)))))
      (modMap262 (fun _ : Fin 0 => 1)) := by
    intro x _ y _ u _ v _ _
    funext i
    exact Fin.elim0 i
  have hfreeφ : Freiman2Hom261 (Finset.univ : Finset (Fin 0 → ℤ))
      (id : (Fin 0 → ℤ) → (Fin 0 → ℤ)) := by
    intro x _ y _ u _ v _ _
    funext i
    exact Fin.elim0 i
  have hinj : Set.InjOn (modMap262 (fun _ : Fin 0 => 1))
      ↑(Finset.univ.image (id : (Fin 0 → ℤ) → (Fin 0 → ℤ))) := by
    intro x _ y _ _
    funext i
    exact Fin.elim0 i
  obtain ⟨Nsnext, Anext, -, -, hcount, hcardEq⟩ :=
    hB4 (r := 0) (r' := 0) (Ns := fun _ => 1) (Ns' := fun _ => 1)
      (A := ∅) (A' := Finset.univ)
      (φ810 := (id : (Fin 0 → ℤ) → (Fin 0 → ℤ)))
      (P := ({0} : Finset (∀ i : Fin 0, ZMod ((fun _ : Fin 0 => 1) i))))
      (A2 := ({0} : Finset (∀ i : Fin 0, ZMod ((fun _ : Fin 0 => 1) i))))
      (R := 0) hA2eq hprog hfreeG hfreeφ hinj
  have hcard1 : Anext.card = 1 := by
    have h1 : (Anext.card : ℝ) = 1 := by
      rw [hcardEq]
      simp
    exact_mod_cast h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  have hmidNext : 1 ≤ midCount261 Anext := by
    have hmem : (a, a, a) ∈ midTripleSet261 Anext := by
      unfold midTripleSet261
      rw [ha]
      simp
    have hpos : 0 < midCount261 Anext := by
      unfold midCount261
      exact Finset.card_pos.mpr ⟨(a, a, a), hmem⟩
    omega
  have hmidA : midCount261 (∅ : Finset (Fin 0 → ℤ)) = 0 := by
    simp [midCount261, midTripleSet261]
  rw [hmidA] at hcount
  have h1r : (1 : ℝ) ≤ ((midCount261 Anext : ℕ) : ℝ) := by exact_mod_cast hmidNext
  simp only [Nat.cast_zero] at hcount
  linarith

/-- Affine/labelling maps preserve midpoint relations in the progression:
`x + y = z + z` in `ℤ^R` implies `ψ x + ψ y = ψ z + ψ z` for
`ψ x = a + ∑ i, (x i) • c i`. -/
theorem labelling_add267 {G : Type*} [AddCommGroup G] {R : ℕ}
    (a : G) (c : Fin R → G) {x y z : Fin R → ℤ} (hsum : x + y = z + z) :
    (a + ∑ i, (x i) • c i) + (a + ∑ i, (y i) • c i)
      = (a + ∑ i, (z i) • c i) + (a + ∑ i, (z i) • c i) := by
  have hcoord : ∀ i, x i + y i = z i + z i := by
    intro i
    have h := congrFun hsum i
    simpa using h
  have hsumxy : (∑ i, (x i) • c i) + (∑ i, (y i) • c i)
      = ∑ i, (z i) • c i + ∑ i, (z i) • c i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul, hcoord i, add_smul]
  calc (a + ∑ i, (x i) • c i) + (a + ∑ i, (y i) • c i)
      = a + a + ((∑ i, (x i) • c i) + (∑ i, (y i) • c i)) := by abel
    _ = a + a + ((∑ i, (z i) • c i) + (∑ i, (z i) • c i)) := by rw [hsumxy]
    _ = (a + ∑ i, (z i) • c i) + (a + ∑ i, (z i) • c i) := by abel

/-- **B4 corrected** (add the missing `A' ⊆ A`, which holds at the
`step265` call site from Prop. 8.10's output): the Ex. 7.12 labelling
preimage of `A2 ∩ P` is a `ℤ^R`-box configuration of the same card,
with density `|A2 ∩ P| / |P|`, and `midCount` at most that of `A`.
Proof: card/density by the labelling bijection (`IsProperProg262`
injectivity); midpoint count by injecting
`midTripleSet261 Anext` into `midTripleSet261 A` through
`x ↦ (modMap262 ∘ φ810)⁻¹ (ψ x)` (unique preimages by `hinjMod` and
Freiman injectivity), using the two Freiman-2 hypotheses to transport
the midpoint equation backwards. -/
theorem nextPack267 {r r' : ℕ} {Ns : Fin r → ℕ} {Ns' : Fin r' → ℕ}
    {A A' : Finset (Fin r → ℤ)} {φ810 : (Fin r → ℤ) → (Fin r' → ℤ)}
    {P A2 : Finset (∀ i, ZMod (Ns' i))} {R : ℕ}
    (hA'sub : A' ⊆ A)
    (hA2eq : A2 = ((A'.image φ810).image (modMap262 Ns')))
    (hprog : IsProperProg262 P R)
    (hfreeG : Freiman2HomG262 ((A'.image φ810).filter
      (fun x => modMap262 Ns' x ∈ P)) (modMap262 Ns'))
    (hfreeφ : Freiman2Hom261 A' φ810)
    (hinjMod : Set.InjOn (modMap262 Ns') ↑(A'.image φ810)) :
    ∃ (Nsnext : Fin R → ℕ) (Anext : Finset (Fin R → ℤ)),
      Anext ⊆ box261 Nsnext ∧
      (Anext.card : ℝ) / ((box261 Nsnext).card : ℝ)
        = ((A2 ∩ P).card : ℝ) / (P.card : ℝ) ∧
      ((midCount261 Anext : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Anext.card : ℝ) = ((A2 ∩ P).card : ℝ) := by
  classical
  obtain ⟨aP, cP, Nlab, -, hPeq, hinjψ⟩ := hprog
  -- The labelling preimage.
  set Anext : Finset (Fin R → ℤ) := (box261 Nlab).filter
    (fun x => (aP + ∑ i, (x i) • cP i) ∈ A2 ∩ P) with hAnextdef
  have hPcard : P.card = (box261 Nlab).card := by
    rw [hPeq, Finset.card_image_of_injOn hinjψ]
  have hcard : Anext.card = (A2 ∩ P).card := by
    apply Finset.card_bij (fun x _ => aP + ∑ i, (x i) • cP i)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      exact hinjψ (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy
    · intro w hw
      have hwP : w ∈ P := (Finset.mem_inter.mp hw).2
      rw [hPeq] at hwP
      obtain ⟨x, hxbox, hxw⟩ := Finset.mem_image.mp hwP
      exact ⟨x, Finset.mem_filter.mpr ⟨hxbox, by rw [hxw]; exact hw⟩, hxw⟩
  refine ⟨Nlab, Anext, Finset.filter_subset _ _, ?_, ?_, by exact_mod_cast hcard⟩
  · rw [hcard, hPcard]
  · -- Midpoint-count monotonicity by triple injection.
    have hex : ∀ x ∈ Anext, ∃ a ∈ A',
        modMap262 Ns' (φ810 a) = aP + ∑ i, (x i) • cP i := by
      intro x hx
      have hxA2 : (aP + ∑ i, (x i) • cP i) ∈ A2 :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).1
      rw [hA2eq] at hxA2
      obtain ⟨y, hy, hymod⟩ := Finset.mem_image.mp hxA2
      obtain ⟨a, haA', rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, haA', hymod⟩
    set invPt : (Fin R → ℤ) → (Fin r → ℤ) := fun x =>
      if h : ∃ a ∈ A', modMap262 Ns' (φ810 a) = aP + ∑ i, (x i) • cP i
      then Classical.choose h else 0 with hinvdef
    have hinv_spec : ∀ x ∈ Anext, invPt x ∈ A' ∧
        modMap262 Ns' (φ810 (invPt x)) = aP + ∑ i, (x i) • cP i := by
      intro x hx
      have hxx := hex x hx
      have heq : invPt x = Classical.choose hxx := by
        rw [hinvdef]
        exact dif_pos hxx
      rw [heq]
      exact Classical.choose_spec hxx
    have hS_mem : ∀ x ∈ Anext, φ810 (invPt x) ∈
        (A'.image φ810).filter (fun u => modMap262 Ns' u ∈ P) := by
      intro x hx
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨invPt x, (hinv_spec x hx).1, rfl⟩, ?_⟩
      rw [(hinv_spec x hx).2]
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).2
    have hFmaps : ∀ t ∈ midTripleSet261 Anext,
        (invPt t.1, invPt t.2.1, invPt t.2.2) ∈ midTripleSet261 A := by
      intro t ht
      unfold midTripleSet261 at ht ⊢
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
      obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
      have hψ := labelling_add267 aP cP hsum
      have hmodeq : modMap262 Ns' (φ810 (invPt t.1))
            + modMap262 Ns' (φ810 (invPt t.2.1))
          = modMap262 Ns' (φ810 (invPt t.2.2))
            + modMap262 Ns' (φ810 (invPt t.2.2)) := by
        rw [(hinv_spec t.1 h1).2, (hinv_spec t.2.1 h2).2,
          (hinv_spec t.2.2 h3).2]
        exact hψ
      have hyEq := hfreeG _ (hS_mem t.1 h1) _ (hS_mem t.2.1 h2)
        _ (hS_mem t.2.2 h3) _ (hS_mem t.2.2 h3) hmodeq
      have haEq := hfreeφ _ (hinv_spec t.1 h1).1 _ (hinv_spec t.2.1 h2).1
        _ (hinv_spec t.2.2 h3).1 _ (hinv_spec t.2.2 h3).1 hyEq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hA'sub (hinv_spec t.1 h1).1, hA'sub (hinv_spec t.2.1 h2).1,
        hA'sub (hinv_spec t.2.2 h3).1⟩, haEq⟩
    have hFinj : Set.InjOn
        (fun t : (Fin R → ℤ) × (Fin R → ℤ) × (Fin R → ℤ) =>
          (invPt t.1, invPt t.2.1, invPt t.2.2))
        ↑(midTripleSet261 Anext) := by
      intro t ht s hs hts
      have ht' : t ∈ midTripleSet261 Anext := ht
      have hs' : s ∈ midTripleSet261 Anext := hs
      unfold midTripleSet261 at ht' hs'
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht' hs'
      obtain ⟨⟨ht1, ht2, ht3⟩, -⟩ := ht'
      obtain ⟨⟨hs1, hs2, hs3⟩, -⟩ := hs'
      have e1 : invPt t.1 = invPt s.1 := congrArg Prod.fst hts
      have e2 : invPt t.2.1 = invPt s.2.1 :=
        congrArg Prod.fst (congrArg Prod.snd hts)
      have e3 : invPt t.2.2 = invPt s.2.2 :=
        congrArg Prod.snd (congrArg Prod.snd hts)
      have key : ∀ {x y : Fin R → ℤ}, x ∈ Anext → y ∈ Anext →
          invPt x = invPt y → x = y := by
        intro x y hx hy hxy
        have hψxy : (aP + ∑ i, (x i) • cP i) = aP + ∑ i, (y i) • cP i := by
          rw [← (hinv_spec x hx).2, ← (hinv_spec y hy).2, hxy]
        exact hinjψ (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hψxy
      exact Prod.ext (key ht1 hs1 e1) (Prod.ext (key ht2 hs2 e2) (key ht3 hs3 e3))
    have hmid : midCount261 Anext ≤ midCount261 A :=
      Finset.card_le_card_of_injOn _ hFmaps hFinj
    exact_mod_cast hmid

/-! ## §2. Dependent-choice packaging of the greedy sequence -/

/-- Frozen choice step: move to a chosen valid successor off-terminal,
else stay. -/
noncomputable def nextOf267 {α : Type*} {Valid Term : α → Prop} {Step' : α → α → Prop}
    (c : α) : α :=
  @dite α ((∃ c', Step' c c' ∧ Valid c') ∧ ¬ Term c) (Classical.propDecidable _)
    (fun h => Classical.choose h.1) (fun _ => c)

theorem nextOf267_step {α : Type*} {Valid Term : α → Prop} {Step' : α → α → Prop}
    (c : α) (hcond : (∃ c', Step' c c' ∧ Valid c') ∧ ¬ Term c) :
    Step' c (nextOf267 (Valid := Valid) (Term := Term) (Step' := Step') c)
      ∧ Valid (nextOf267 (Valid := Valid) (Term := Term) (Step' := Step') c) := by
  unfold nextOf267
  rw [dif_pos hcond]
  exact Classical.choose_spec hcond.1

theorem nextOf267_of_not {α : Type*} {Valid Term : α → Prop} {Step' : α → α → Prop}
    (c : α) (hcond : ¬ ((∃ c', Step' c c' ∧ Valid c') ∧ ¬ Term c)) :
    nextOf267 (Valid := Valid) (Term := Term) (Step' := Step') c = c := by
  unfold nextOf267
  rw [dif_neg hcond]

/-- **Dependent-choice sequence lemma**: from a step-or-terminal
alternative at every valid configuration, build the frozen greedy
sequence `seq` with `seq 0 = c₀`, validity at all indices, freezing
at terminal indices, and steps at non-terminal indices. -/
theorem exists_seq267 {α : Type*} {Valid Term : α → Prop}
    {Step' : α → α → Prop} (c0 : α) (hc0 : Valid c0)
    (hstep : ∀ c, Valid c → Term c ∨ ∃ c', Step' c c' ∧ Valid c') :
    ∃ seq : ℕ → α, seq 0 = c0 ∧ (∀ n, Valid (seq n))
      ∧ (∀ n, Term (seq n) → seq (n + 1) = seq n)
      ∧ (∀ n, ¬ Term (seq n) → Step' (seq n) (seq (n + 1))) := by
  classical
  have hvalid : ∀ n, Valid
      ((nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[n] c0) := by
    intro n
    induction n with
    | zero => exact hc0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases hcond : (∃ c', Step' ((nextOf267 (Valid := Valid) (Term := Term)
            (Step' := Step'))^[n] c0) c'
          ∧ Valid c') ∧ ¬ Term ((nextOf267 (Valid := Valid) (Term := Term)
            (Step' := Step'))^[n] c0)
      · exact (nextOf267_step _ hcond).2
      · rw [nextOf267_of_not _ hcond]
        exact ih
  refine ⟨fun n => (nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[n] c0,
    rfl, hvalid, ?_, ?_⟩
  · intro n hn
    show (nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[Nat.succ n] c0
      = (nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[n] c0
    rw [Function.iterate_succ_apply']
    exact nextOf267_of_not _ (fun h => h.2 hn)
  · intro n hn
    by_cases hex : ∃ c', Step' ((nextOf267 (Valid := Valid) (Term := Term)
          (Step' := Step'))^[n] c0) c'
        ∧ Valid c'
    · show Step' ((nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[n] c0)
        ((nextOf267 (Valid := Valid) (Term := Term) (Step' := Step'))^[Nat.succ n] c0)
      rw [Function.iterate_succ_apply']
      exact (nextOf267_step _ ⟨hex, hn⟩).1
    · rcases hstep _ (hvalid n) with hT | hex'
      · exact absurd hT hn
      · exact absurd hex' hex
/-- Instantiation at Sub302's configurations: the greedy sequence from
any valid `Cfg265` (subset + density `≥ 2^{-d0}`), using the in-tree
one-step lemma `step265` (which consumes the record, incl. B2 `hProp810`,
B3 `hB3stage3`, and corrected-B4 data upstream). -/
theorem seq265_spec267 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) (c0 : Cfg265)
    (hc0sub : c0.2.2 ⊆ box261 c0.2.1)
    (hc0dens : (2 : ℝ) ^ (-d0) ≤ density265 c0) :
    ∃ seq : ℕ → Cfg265, seq 0 = c0
      ∧ (∀ n, (seq n).2.2 ⊆ box261 (seq n).2.1
          ∧ (2 : ℝ) ^ (-d0) ≤ density265 (seq n))
      ∧ (∀ n, TerminalAt265 h d0 (seq n) → seq (n + 1) = seq n)
      ∧ (∀ n, ¬ TerminalAt265 h d0 (seq n) → StepProps265 h d0 (seq n) (seq (n + 1))) := by
  have hstep : ∀ c : Cfg265, (c.2.2 ⊆ box261 c.2.1 ∧ (2 : ℝ) ^ (-d0) ≤ density265 c) →
      TerminalAt265 h d0 c ∨ ∃ c', StepProps265 h d0 c c'
        ∧ (c'.2.2 ⊆ box261 c'.2.1 ∧ (2 : ℝ) ^ (-d0) ≤ density265 c') := by
    intro c hc
    rcases step265 h hd0 c hc.1 hc.2 with hm | ⟨c', hc'⟩
    · exact Or.inl (Or.inl hm)
    · refine Or.inr ⟨c', hc', hc'.1, ?_⟩
      have hnn : (0 : ℝ) ≤ density265 c := by
        unfold density265
        exact density261_nonneg _ _
      have hge : density265 c ≤ (1 + 1 / 1024) * density265 c := by
        have h1 := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 1 + 1 / 1024 by norm_num) hnn
        simpa using h1
      exact le_trans hc.2 (le_trans hge hc'.2.1)
  obtain ⟨seq, h0, hvalid, hfreeze, hstepseq⟩ :=
    exists_seq267 (Step' := StepProps265 h d0) (Term := TerminalAt265 h d0)
      (Valid := fun c => c.2.2 ⊆ box261 c.2.1 ∧ (2 : ℝ) ^ (-d0) ≤ density265 c)
      c0 ⟨hc0sub, hc0dens⟩ hstep
  exact ⟨seq, h0, hvalid, hfreeze, hstepseq⟩

/-- Prefix recurrences for any such greedy sequence (Sub294 prefix
bounds + Sub281 step bound), with `γ = 1/1024`, rank step `K63·(d0+2)^8`. -/
theorem seq265_prefix267 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {seq : ℕ → Cfg265}
    (hvalid : ∀ n, (seq n).2.2 ⊆ box261 (seq n).2.1
      ∧ (2 : ℝ) ^ (-d0) ≤ density265 (seq n))
    (hstepseq : ∀ n, ¬ TerminalAt265 h d0 (seq n) →
      StepProps265 h d0 (seq n) (seq (n + 1)))
    {i : ℕ} (hi : ∀ j, j < i → ¬ TerminalAt265 h d0 (seq j)) :
    (1 + 1 / 1024) ^ i * density265 (seq 0) ≤ density265 (seq i)
      ∧ ((seq i).1 : ℝ) ≤ ((seq 0).1 : ℝ) + (i : ℝ) * ((K63 : ℝ) * (d0 + 2) ^ 8)
      ∧ (i : ℝ) ≤ Cstep265 * (d0 + 2) := by
  have hsteps : ∀ j, j < i → StepProps265 h d0 (seq j) (seq (j + 1)) :=
    fun j hj => hstepseq j (hi j hj)
  have hdens := density_iter_prefix810 (μ := fun n => density265 (seq n))
    (γ := 1 / 1024) (by norm_num) i (fun j hj => (hsteps j hj).2.1)
  have hdim := dim_iter_prefix810 (rseq := fun n => (seq n).1)
    (K := K63) (c := 8) (d := d0 + 2) i (fun j hj => (hsteps j hj).2.2.1)
  refine ⟨hdens, hdim, ?_⟩
  have hμle : ∀ n, density265 (seq n) ≤ 1 := by
    intro n
    unfold density265
    exact density261_le_one (hvalid n).1
  have hμ0D : (2 : ℝ) ^ (-(d0 + 2)) ≤ density265 (seq 0) := by
    refine le_trans ?_ (hvalid 0).2
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hle1 : density265 (seq 0) * (1 + 1 / 1024) ^ i ≤ 1 := by
    have h1 : (1 + 1 / 1024) ^ i * density265 (seq 0)
        ≤ density265 (seq i) := hdens
    rw [mul_comm] at h1
    exact le_trans h1 (hμle i)
  have hlog := log_steps_bound261 (ε := 1 / 1024) (d := d0 + 2)
    (a := density265 (seq 0)) (n := i) (by norm_num) hμ0D hle1
  have hlogpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
    Real.log_pos (by norm_num)
  have hstep_eq : Cstep265 * (d0 + 2)
      = ((d0 + 2) * Real.log 2) / Real.log (1 + 1 / 1024) := by
    unfold Cstep265
    ring
  rw [hstep_eq, le_div_iff₀ hlogpos]
  exact hlog

/-! ## §3. CRT transport (cyclic `ZMod (∏ Nᵢ)` → product) -/

section CRT

variable {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]

/-- The CRT reduction map `ZMod (∏ Nᵢ) → ∏ ZMod Nᵢ`. -/
noncomputable def crtMap267 : ZMod (∏ i, Ns' i) → (∀ i, ZMod (Ns' i)) :=
  fun x i => ZMod.castHom (Finset.dvd_prod_of_mem Ns' (Finset.mem_univ i))
    (ZMod (Ns' i)) x

/-- `crtMap267` as an additive homomorphism. -/
noncomputable def crtAdd267 : ZMod (∏ i, Ns' i) →+ (∀ i, ZMod (Ns' i)) where
  toFun := crtMap267
  map_zero' := by
    funext i
    simp [crtMap267]
  map_add' := by
    intro x y
    funext i
    simp [crtMap267, map_add]

theorem crtAdd267_apply (x : ZMod (∏ i, Ns' i)) (i : Fin r') :
    crtAdd267 x i = ZMod.castHom
      (Finset.dvd_prod_of_mem Ns' (Finset.mem_univ i)) (ZMod (Ns' i)) x := rfl

/-- CRT surjectivity for pairwise coprime moduli, via Mathlib's
`Nat.chineseRemainderOfFinset`. -/
theorem crtMap267_surjective (hco : Set.Pairwise (Finset.univ : Finset (Fin r'))
    (Nat.Coprime on Ns')) :
    Function.Surjective (crtMap267 (Ns' := Ns')) := by
  intro y
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin r')), Ns' i ≠ 0 :=
    fun i _ => NeZero.ne (Ns' i)
  set k : ℕ := (Nat.chineseRemainderOfFinset (fun i => (y i).val) Ns'
    Finset.univ hne hco).1 with hkdef
  have hk : ∀ i, k ≡ (y i).val [MOD Ns' i] := by
    intro i
    exact (Nat.chineseRemainderOfFinset (fun i => (y i).val) Ns'
      Finset.univ hne hco).2 i (Finset.mem_univ i)
  refine ⟨(k : ZMod (∏ i, Ns' i)), ?_⟩
  funext i
  have hcast : crtMap267 (Ns' := Ns') (k : ZMod (∏ i, Ns' i)) i
      = (k : ZMod (Ns' i)) := by
    simp [crtMap267]
  rw [hcast, (ZMod.natCast_eq_natCast_iff k (y i).val (Ns' i)).mpr (hk i),
    ZMod.natCast_zmod_val]

/-- CRT bijectivity: cardinities agree (`|ZMod (∏ Nᵢ)| = |∏ ZMod Nᵢ|`). -/
theorem crtMap267_bijective (hco : Set.Pairwise (Finset.univ : Finset (Fin r'))
    (Nat.Coprime on Ns')) :
    Function.Bijective (crtMap267 (Ns' := Ns')) := by
  haveI : NeZero (∏ i, Ns' i) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (Ns' i))⟩
  have hcard : Nat.card (ZMod (∏ i, Ns' i)) ≤ Nat.card (∀ i, ZMod (Ns' i)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card,
      Fintype.card_pi]
    simp only [ZMod.card]
    exact le_refl _
  exact (crtMap267_surjective hco).bijective_of_nat_card_le hcard

theorem crtAdd267_injective (hco : Set.Pairwise (Finset.univ : Finset (Fin r'))
    (Nat.Coprime on Ns')) :
    Function.Injective (crtAdd267 (Ns' := Ns')) :=
  (crtMap267_bijective hco).injective

/-- Pairwise coprimality from distinct-prime + injectivity (the
`PrimeSupply810`-style hypothesis of B3). -/
theorem pairwise_coprime_of_prime_inj
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns') :
    Set.Pairwise (Finset.univ : Finset (Fin r')) (Nat.Coprime on Ns') := by
  intro i _ j _ hij
  exact (Nat.coprime_primes (hprime i).1 (hprime j).1).mpr
    (fun h => hij (hinj h))

end CRT

/-! ## §4. GAP → proper progression transport -/

/-- Transport of a proper GAP under an injective additive homomorphism,
as a proper progression in the target group (box `[0,Lᵢ)` reindexed to
KM's box `[1,Lᵢ]` by shifting the base point by `Σ cᵢ`). -/
theorem image_isProperProg267 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] [DecidableEq H]
    (J : G →+ H) (hJ : Function.Injective J)
    {R : ℕ} {a : G} {c : Fin R → G} {L : Fin R → ℕ}
    (hL : ∀ i, 0 < L i) (hproper : IsProperGap262 a c L) :
    IsProperProg262 ((gapSet262 a c L).image J) R := by
  classical
  -- Key identity: shifted box point = image of the gap point.
  have hkey : ∀ y : Fin R → ℤ, (∀ i, (1 : ℤ) ≤ y i) →
      (J a - ∑ i, J (c i)) + ∑ i, (y i) • (J (c i))
        = J (a + ∑ i, ((y i - 1).toNat) • c i) := by
    intro y hy
    have hcast : ∀ i, (((y i - 1).toNat : ℕ) : ℤ) = y i - 1 :=
      fun i => Int.toNat_of_nonneg (by have h := hy i; omega)
    have hterm : ∀ i, (y i) • (J (c i))
        = J (c i) + (((y i - 1).toNat : ℕ) : ℤ) • (J (c i)) := by
      intro i
      rw [hcast i]
      have heq : y i = (y i - 1) + 1 := by ring
      conv_lhs => rw [heq]
      rw [add_zsmul, one_zsmul]
      abel
    have hsum1 : (∑ i, (y i) • (J (c i)))
        = (∑ i, J (c i)) + ∑ i, (((y i - 1).toNat : ℕ) : ℤ) • (J (c i)) := by
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    have hsum2 : (∑ i, (((y i - 1).toNat : ℕ) : ℤ) • (J (c i)))
        = ∑ i, ((y i - 1).toNat) • (J (c i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [natCast_zsmul]
    rw [map_add, map_sum]
    have hsum3 : (∑ i, J (((y i - 1).toNat) • c i))
        = ∑ i, ((y i - 1).toNat) • (J (c i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_nsmul]
    rw [hsum1, hsum2, hsum3]
    abel
  have hgapmem : ∀ y : Fin R → ℤ, y ∈ box261 L →
      (fun i => (y i - 1).toNat) ∈ gapBox262 L := by
    intro y hy
    rw [mem_gapBox262]
    intro i
    have hyi := ((mem_box261 _ _).mp hy) i
    have hcast : (((y i - 1).toNat : ℕ) : ℤ) = y i - 1 :=
      Int.toNat_of_nonneg (by omega)
    have hlt : (((y i - 1).toNat : ℕ) : ℤ) < (L i : ℤ) := by
      rw [hcast]
      omega
    exact_mod_cast hlt
  refine ⟨J a - ∑ i, J (c i), fun i => J (c i), L, hL, ?_, ?_⟩
  · ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, hxgap, hxs⟩ := mem_gapSet262.mp hs
      refine ⟨fun i => (x i : ℤ) + 1, ?_, ?_⟩
      · rw [mem_box261]
        intro i
        have hxi : x i < L i := hxgap i
        constructor <;> omega
      · have hy1 : ∀ i, (1 : ℤ) ≤ (x i : ℤ) + 1 := by
          intro i
          have hnn : (0 : ℤ) ≤ (x i : ℤ) := Int.natCast_nonneg _
          omega
        have htoNat : ∀ i, (((x i : ℤ) + 1 - 1).toNat) = x i := by
          intro i
          simp
        have heq : a + ∑ i, (x i) • c i = s := hxs
        calc (J a - ∑ i, J (c i)) + ∑ i, ((x i : ℤ) + 1) • J (c i)
            = J (a + ∑ i, (((x i : ℤ) + 1 - 1).toNat) • c i) :=
              hkey (fun i => (x i : ℤ) + 1) hy1
          _ = J (a + ∑ i, (x i) • c i) := by
              congr 1
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [htoNat i]
          _ = J s := by rw [heq]
    · rintro ⟨y, hybox, rfl⟩
      have hy1 : ∀ i, (1 : ℤ) ≤ y i := fun i => (((mem_box261 _ _).mp hybox) i).1
      refine ⟨a + ∑ i, ((y i - 1).toNat) • c i, ?_, (hkey y hy1).symm⟩
      exact Finset.mem_image.mpr
        ⟨fun i => (y i - 1).toNat, hgapmem y hybox, rfl⟩
  · intro y hy z hz hyz
    have hy1 : ∀ i, (1 : ℤ) ≤ y i := fun i => (((mem_box261 _ _).mp hy) i).1
    have hz1 : ∀ i, (1 : ℤ) ≤ z i := fun i => (((mem_box261 _ _).mp hz) i).1
    have hJeq : J (a + ∑ i, ((y i - 1).toNat) • c i)
        = J (a + ∑ i, ((z i - 1).toNat) • c i) := by
      rw [← hkey y hy1, ← hkey z hz1]
      exact hyz
    have hgapeq : a + ∑ i, ((y i - 1).toNat) • c i
        = a + ∑ i, ((z i - 1).toNat) • c i := hJ hJeq
    have hx_eq : (fun i => (y i - 1).toNat) = (fun i => (z i - 1).toNat) :=
      hproper (Finset.mem_coe.mpr (hgapmem y hy)) (Finset.mem_coe.mpr (hgapmem z hz))
        hgapeq
    funext i
    have hcasty : (((y i - 1).toNat : ℕ) : ℤ) = y i - 1 :=
      Int.toNat_of_nonneg (by have h := hy1 i; omega)
    have hcastz : (((z i - 1).toNat : ℕ) : ℤ) = z i - 1 :=
      Int.toNat_of_nonneg (by have h := hz1 i; omega)
    have hi := congrFun hx_eq i
    have hcasti : (((y i - 1).toNat : ℕ) : ℤ) = (((z i - 1).toNat : ℕ) : ℤ) := by
      exact_mod_cast hi
    omega

/-! ## §5. Primitive character on `ZMod N` and Prop. 7.7 in the product -/

theorem addChar_nsmul_apply267 {N : ℕ} (ψ : AddChar (ZMod N) ℂ) (n : ℕ)
    (x : ZMod N) : (n • ψ) x = (ψ x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    simp only [AddChar.add_apply, ih, pow_succ]

/-- `ZMod.stdAddChar` has additive order `N` (the primitivity required
by the cyclic Prop. 7.7 hypothesis). -/
theorem addOrderOf_stdAddChar267 {N : ℕ} [NeZero N] :
    addOrderOf (ZMod.stdAddChar (N := N)) = N := by
  have hNpos : 0 < N := NeZero.pos N
  have hψ1 : ZMod.stdAddChar (N := N) (1 : ZMod N)
      = Complex.exp (2 * Real.pi * Complex.I / N) := by
    have h := ZMod.stdAddChar_coe (N := N) (1 : ℤ)
    simpa using h
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (N := N) (1 : ZMod N)) N := by
    rw [hψ1]
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hpowN : (N • ZMod.stdAddChar (N := N)) = 0 := by
    ext x
    rw [addChar_nsmul_apply267]
    have h1 : (ZMod.stdAddChar (N := N) x) ^ N
        = ZMod.stdAddChar (N := N) (N • x) := by
      rw [AddChar.map_nsmul_eq_pow]
    rw [h1]
    have h2 : N • x = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [h2]
    simp
  have hdvd1 : addOrderOf (ZMod.stdAddChar (N := N)) ∣ N :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hpowN
  have hdvd2 : N ∣ addOrderOf (ZMod.stdAddChar (N := N)) := by
    apply (hprim.pow_eq_one_iff_dvd _).mp
    rw [← addChar_nsmul_apply267, addOrderOf_nsmul_eq_zero]
    simp
  exact Nat.dvd_antisymm hdvd1 hdvd2

section Prop77Product

variable {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]

/-- **Prop. 7.7 transported to the product group** (CRT bridge G3b):
from the cyclic ∀-output `h77` (verbatim the second ∀-argument of
`KmInputs265.hB3stage3`, i.e. the conclusion form of Sub297
`prop77_of_succMin264`), produce a proper progression in
`∏ ZMod (Ns' i)` inside `bohrSet Γ' ρ₀`, of rank `Γ'.card + 1` (one
extra rank for the primitive character inserted into the cyclic
frequency set) and with the cyclic Prop. 7.7 size. -/
theorem exists_properProg_product267
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) ≤ (P.card : ℝ))
    {Γ' : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hρ0nn : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      IsProperProg262 P R ∧ P ⊆ bohrSet Γ' ρ0 ∧
      R = Γ'.card + 1 ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * ((∏ i, Ns' i : ℕ) : ℝ)
        ≤ (P.card : ℝ) := by
  classical
  haveI : NeZero (∏ i, Ns' i) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (Ns' i))⟩
  have hco := pairwise_coprime_of_prime_inj hprime hinj
  -- Cyclic frequency set: transported product chars + primitive char.
  set Γc : Finset (AddChar (ZMod (∏ i, Ns' i)) ℂ) :=
    insert ZMod.stdAddChar
      (Γ'.image (fun γ => γ.compAddMonoidHom crtAdd267)) with hΓcdef
  have hΓcne : Γc.Nonempty :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _⟩
  have hprim : ∃ γ ∈ Γc, addOrderOf γ = ∏ i, Ns' i :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _, addOrderOf_stdAddChar267⟩
  have hcardΓc : Γc.card ≤ Γ'.card + 1 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    have h1 : (Γ'.image (fun γ => γ.compAddMonoidHom crtAdd267)).card
        ≤ Γ'.card := Finset.card_image_le
    omega
  obtain ⟨Pcyc, a, c, L, hPeq, hproper, hPsub, hLpos, hsize⟩ :=
    h77 hΓcne hprim hcardΓc hρ0nn hρ1
  refine ⟨Pcyc.image crtAdd267, Γ'.card + 1, ?_, ?_, rfl, ?_⟩
  · rw [hPeq]
    exact image_isProperProg267 crtAdd267 (crtAdd267_injective hco) hLpos hproper
  · intro w hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    have hsbohr : s ∈ bohrSet Γc ρ0 := hPsub hs
    rw [mem_bohrSet] at hsbohr ⊢
    intro γ' hγ'
    have hmem : γ'.compAddMonoidHom crtAdd267 ∈ Γc :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨γ', hγ', rfl⟩)
    have h := hsbohr _ hmem
    simpa using h
  · have hcardeq : (Pcyc.image crtAdd267).card = Pcyc.card :=
      Finset.card_image_of_injective Pcyc (crtAdd267_injective hco)
    rw [hcardeq]
    exact hsize

end Prop77Product

/-! ## §6. D263 budget algebra -/

theorem log_two_le_one267 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- Rank budget: with `D263 := 2·Css·(Dpar+2)^6 + 4·log 2` (the form
forced by `2·Dexp + 4·log 2 ≤ D263` and `Dexp ≤ Css·(Dpar+2)^6`),
`Dpar ≤ d0`, and `K63 ≥ 512·Css + 16` (record `hK63ge`), one has
`4·D263 + 1 ≤ K63·(d0+2)^8` — absorbing both the Lem. 8.5 rank
increment `4·D263` and the `+1` CRT primitive-character rank. -/
theorem rankBudget267 {Css : ℝ} {K63n : ℕ} {d0 : ℝ} {Dpar : ℕ}
    (hCss : 0 ≤ Css) (hK63ge : 512 * Css + 16 ≤ (K63n : ℝ))
    (hd0 : 0 ≤ d0) (hDpar : (Dpar : ℝ) ≤ d0) :
    4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) + 1
      ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
  have hD2 : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hpow1 : ((Dpar : ℝ) + 2) ^ 6 ≤ (d0 + 2) ^ 6 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) Dpar]
  have hpow2 : (d0 + 2) ^ 6 ≤ (d0 + 2) ^ 8 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hXnn : (0 : ℝ) ≤ (d0 + 2) ^ 8 := by positivity
  have hXge : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hD2 8
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one267
  have ha1 : Css * ((Dpar : ℝ) + 2) ^ 6 ≤ Css * (d0 + 2) ^ 8 :=
    mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) hCss
  have ha2 : (512 * Css + 16) * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 :=
    mul_le_mul_of_nonneg_right hK63ge hXnn
  have ha3 : (16 : ℝ) * Real.log 2 + 1 ≤ 16 * (d0 + 2) ^ 8 := by
    linarith [hXge, hlog2]
  have ha4 : (512 : ℝ) * Css * (d0 + 2) ^ 8 ≤ (K63n : ℝ) * (d0 + 2) ^ 8 := by
    have h := ha2
    have h16nn : (0 : ℝ) ≤ 16 * (d0 + 2) ^ 8 := by positivity
    linarith [h, h16nn]
  have hCssXnn : (0 : ℝ) ≤ Css * (d0 + 2) ^ 8 := mul_nonneg hCss hXnn
  have ha5 : 8 * (Css * ((Dpar : ℝ) + 2) ^ 6) ≤ 512 * (Css * (d0 + 2) ^ 8) := by
    have h8 := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ 8 by norm_num)
    linarith [h8, hCssXnn]
  linarith [ha5, ha4, ha3]

/-- Record `sbound` is dominated by the Prop. 7.7 size under the
explicit exponent-domination hypothesis `hE` (which the record does
not supply — `C10, Cd2, Cr` carry no lower bounds; see report). -/
theorem record_sbound_le267 {ρ' : ℝ} {R : ℕ} {N E : ℝ}
    (hρ' : 0 < ρ') (hR : 0 < R) (hN : 0 ≤ N)
    (hE : (R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ E) :
    N * (2 : ℝ) ^ (-E) ≤ (ρ' / (2 * Real.pi * (R : ℝ))) ^ R * N := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have ha : (0 : ℝ) < 2 * Real.pi * (R : ℝ) / ρ' := by
    apply div_pos _ hρ'
    positivity
  have haR : (2 * Real.pi * (R : ℝ) / ρ') ^ R
      = (2 : ℝ) ^ ((R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')) := by
    calc (2 * Real.pi * (R : ℝ) / ρ') ^ R
        = (2 * Real.pi * (R : ℝ) / ρ') ^ ((R : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
      _ = ((2 : ℝ) ^ (Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ'))) ^ ((R : ℕ) : ℝ) := by
          rw [Real.rpow_logb (show (0 : ℝ) < 2 by norm_num)
            (show (2 : ℝ) ≠ 1 by norm_num) ha]
      _ = (2 : ℝ) ^ (Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') * (R : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ ((R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')) := by
          rw [mul_comm]
  have hpowle : (2 : ℝ) ^ (-E)
      ≤ (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ'))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hpowle hN
  have hEq : (ρ' / (2 * Real.pi * (R : ℝ))) ^ R
      = (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ'))) := by
    rw [← inv_div, inv_pow, haR, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hEq]
  calc N * (2 : ℝ) ^ (-E) = (2 : ℝ) ^ (-E) * N := by ring
    _ ≤ (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ'))) * N := hmul

/-! ## §7. Stage 2 with ratios (Sub284 directly) and doubling algebra -/

/-- **Stage 2′**: Sub284 `cor413_local_witness262` in Sub288's stage-2
signature, retaining the relative-density ratios that Sub291's
`stage2_of_cor413263` drops (needed for the doubling/η inputs of
stage 3). -/
theorem stage2_ratio267 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {ε0 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) :
    ∀ {Bδ C : Finset G}, Bδ.Nonempty → C.Nonempty
      → 1 + 2 * (ε0 / 4) ≤ knormLoc261
          (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k
      → ∃ (d : ℝ) (k' : ℕ) (X Y : Finset G),
          X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty
          ∧ k ≤ k'
          ∧ innerExp259 (convR260 (densR259 X) (densR259 Y))
              (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
          ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
              ≤ (Y.card : ℝ) / (Bδ.card : ℝ)
          ∧ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
              ≤ (X.card : ℝ) / (C.card : ℝ) := by
  intro Bδ C hBδ hC hnormstage
  obtain ⟨d, hd⟩ := exists_two_rpow_neg_eq263 hA
  set ε : ℝ := ε0 / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := by
    rw [hadef]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 16 by linarith) ha1
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδ hC hk hk'ge hεpos.le hεle1 hd
      (by exact hnormstage)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδ (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hC (lt_of_lt_of_le hsizepos hsizeC)
  refine ⟨d, k', C', B', hC'sub, hB'sub, hC'ne, hB'ne, hk'ge, ?_, hsizeB, hsizeC⟩
  calc innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (ε0 / 4))
      = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
        rw [subInd_eq_sublevel263]
        congr 1
        funext x
        exact convR260_comm263 _ _ x
    _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
    _ ≤ ε / 8 := hbound
    _ = (ε0 / 4) / 8 := by rw [hεdef]

/-- Doubling from a stage-2 ratio: if `Y + Bη ⊆ S` with
`|S| ≤ 2^{D'}·|Bη|` and `2^{-D}·|Bη| ≤ |Y|`, then
`|Y + Bη| ≤ 2^{D+D'}·|Y|`. (In the paper `S` is a Bohr dilate
containing `Y + Bη` by `add_mem_bohrSet`, and `|S|/|Bη|` is the
regularity loss.) -/
theorem doubling_of_ratio267 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Y Bη S : Finset G} {D D' : ℝ}
    (hsub : ((Y ×ˢ Bη).image (fun p => p.1 + p.2)) ⊆ S)
    (hS : (S.card : ℝ) ≤ (2 : ℝ) ^ D' * (Bη.card : ℝ))
    (hratio : (2 : ℝ) ^ (-D) * (Bη.card : ℝ) ≤ (Y.card : ℝ)) :
    (((Y ×ˢ Bη).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + D') * (Y.card : ℝ) := by
  have hBηle : (Bη.card : ℝ) ≤ (2 : ℝ) ^ D * (Y.card : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hratio hpos.le
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
    simpa using hmul
  have hcardle : (((Y ×ˢ Bη).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hmul := mul_le_mul_of_nonneg_left hBηle
    (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) D').le
  calc (((Y ×ˢ Bη).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (S.card : ℝ) := hcardle
    _ ≤ (2 : ℝ) ^ D' * (Bη.card : ℝ) := hS
    _ ≤ (2 : ℝ) ^ D' * ((2 : ℝ) ^ D * (Y.card : ℝ)) := hmul
    _ = (2 : ℝ) ^ (D + D') * (Y.card : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num), add_comm D' D]

/-- The stage-2 η-ratio: `|X|/|Y| ≥ q` from `|X| ≥ q·|C|`, `Y ⊆ Bδ`,
`|Bδ| ≤ |C|`. -/
theorem eta_ge267 {G : Type*} {X Y Bδ C : Finset G} {q : ℝ}
    (hq : 0 ≤ q) (hYne : Y.Nonempty) (hYsub : Y ⊆ Bδ)
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hX : q * (C.card : ℝ) ≤ (X.card : ℝ)) :
    q ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hYne
  rw [le_div_iff₀ hYpos]
  have hYle : (Y.card : ℝ) ≤ (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hYsub
  calc q * (Y.card : ℝ) ≤ q * (Bδ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hYle hq
    _ ≤ q * (C.card : ℝ) := mul_le_mul_of_nonneg_left hBC hq
    _ ≤ (X.card : ℝ) := hX

theorem stage2_q267 (d : ℝ) (k' : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      = (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1)) := by
  have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    norm_num
  rw [h12, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-! ## §8. Stage-3 progression core (Lem. 8.5 `h85` + CRT Prop. 7.7) -/

/-- **Stage-3 progression assembly (closest form of B3)**: from the
Sub298 `h85` ∀-output and the B1/Ss51 ∀-output (both verbatim the
∀-arguments of `KmInputs265.hB3stage3`) and the cyclic `h77`
∀-output (Sub297 form), produce a proper progression `P` in
`∏ ZMod (Ns' i)` inside the original Bohr set `bohrSet Γ₀ ρ₀`, of
rank at most the record bound `Γ₀.card + K63·(d0+2)^8`, with the
Prop. 7.7 size lower bound at some regular radius `ρ' ≤ ρ₀`.
The record `sbound` bound then follows from `record_sbound_le267`
under exponent domination (not supplied by the record). The
translate-inner conclusion of `Stage3Input810` is *not* claimed
(it needs the invariance-to-inner bridge; see report). -/
theorem stage3_prog267
    {K63 : ℕ} {Css : ℝ} (hCss : 0 ≤ Css)
    (hK63ge : 512 * Css + 16 ≤ (K63 : ℝ))
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hreg0 : IsRegularBohr Γ0 ρ0) (hρ0pos : 0 < ρ0) (hρ0le1 : ρ0 ≤ 1)
    (hΓ0card : 1 ≤ Γ0.card)
    {A2 Mm Ll : Finset (∀ i, ZMod (Ns' i))}
    (hA2 : A2.Nonempty) (hMm : Mm.Nonempty) (hLl : Ll.Nonempty)
    {k : ℕ} {ε1 ν η : ℝ} {Dpar : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hDpar : (Dpar : ℝ) ≤ d0)
    (hε0 : 0 ≤ ε1) (hεge : (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε1)
    (hkle : (k : ℝ) ≤ (Dpar : ℝ) + 2)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (Mm.card : ℝ) / (Ll.card : ℝ))
    (hνle : ν ≤ ε1 * Real.sqrt η)
    (hdecay : 2 * (1 / 2 : ℝ) ^ k ≤ ε1 * Real.sqrt η)
    (hηge : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ η)
    (h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
      {ε ν η Dexp D263 : ℝ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
      η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
      2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
      Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
        k ε Dexp →
      2 * Dexp + 4 * Real.log 2 ≤ D263 →
      ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
        (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
        T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
        0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
        ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
        (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
            (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
        (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
            ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
          ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
        (∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
              ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
        (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
          ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            4 * ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (∀ x,
          ‖convExp (iterConv (densityOfSubset X) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
          2 * Real.log 2 ≤ D263))
    (hSS51 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp)
    (h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) ≤ (P.card : ℝ)) :
    ∃ (ρ' : ℝ) (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsProperProg262 P R ∧
      P ⊆ bohrSet Γ0 ρ0 ∧
      ((R : ℝ) ≤ (Γ0.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
        ∧ (ρ' / (2 * Real.pi * (R : ℝ))) ^ R * ((∏ i, Ns' i : ℕ) : ℝ)
          ≤ (P.card : ℝ)) := by
  classical
  have hΓ0pos : 0 < (Γ0.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ0card)
  have hηge' : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (Mm.card : ℝ) / (Ll.card : ℝ) := by
    rw [← hηdef]
    exact hηge
  have hKex : ∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar :=
    ⟨1, by norm_num, le_refl 1, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)⟩
  obtain ⟨Dexp, hDexp, hSS⟩ :=
    hSS51 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hA2 hMm hLl hε0 hkle hεge hKex hηge'
  set D263 : ℝ := 2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 with hD263def
  have hD263bd : 2 * Dexp + 4 * Real.log 2 ≤ D263 := by
    rw [hD263def]
    linarith [hDexp]
  obtain ⟨Δ, ρ', _T, _X, _z, -, -, -, hρ'pos, hρ'le, hreg',
    hrank', _hfloor, _hsizeB', _hclose, _hinvar, _hcs, _hD263T⟩ :=
    h85 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hMm hLl hε0 hν0 hν1 hηdef hνle hdecay hSS hD263bd
  have hρ'le1 : ρ' ≤ 1 := le_trans hρ'le hρ0le1
  obtain ⟨P, R, hPprog, hPsubB', hR_eq, hPsize⟩ :=
    exists_properProg_product267 (Ns' := Ns') hprime hinj h77
      (Γ' := Γ0 ∪ Δ) hρ'pos.le hρ'le1
  refine ⟨ρ', P, R, hρ'pos, hρ'le, hPprog, ?_, ?_, hPsize⟩
  · -- `P ⊆ Bohr(Γ₀∪Δ, ρ') ⊆ Bohr(Γ₀, ρ₀)`.
    intro x hx
    have hxB' : x ∈ bohrSet (Γ0 ∪ Δ) ρ' := hPsubB' hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le]
  · have hRcast : (R : ℝ) = ((Γ0 ∪ Δ).card : ℝ) + 1 := by
      rw [hR_eq]
      push_cast
      ring
    have hbudget := rankBudget267 (K63n := K63) hCss hK63ge hd0 hDpar
    rw [hRcast]
    rw [hD263def] at hrank'
    linarith [hrank', hbudget]

/-! ## §9. B2 signature check (Sub307 does not discharge `hProp810`) -/

/-- B2 field of `KmInputs265` verbatim (`hProp810`), as a standalone
predicate at fixed record constants. -/
def B2Field267 (Cprog Csize : ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
    1 ≤ r → A ⊆ box261 Ns →
    Prop810Outcome810 Ns A (1 / 512) Cprog Csize

theorem B2Field267_of_KmInputs265 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    B2Field267 Cprog Csize :=
  h.hProp810

end Erdos787Analytic.Sub312Bridges

-- Signature evidence for the B2 mismatch (see report §4):
-- `prop810810` requires `2 ≤ r`, inputs `PrimeSupply810`,
-- `SmoothingInput810`, `AlignmentInput810`, and returns
-- `∃ Cprog Csize` per instance — unlike `B2Field267` above.
#check @Erdos787Analytic.Sub307Prop810.prop810810
#check @Erdos787Analytic.Sub307Prop810.PrimeSupply810
#check @Erdos787Analytic.Sub307Prop810.SmoothingInput810
#check @Erdos787Analytic.Sub307Prop810.AlignmentInput810

#print axioms Erdos787Analytic.Sub312Bridges.not_b4Field267
#print axioms Erdos787Analytic.Sub312Bridges.nextPack267
#print axioms Erdos787Analytic.Sub312Bridges.exists_seq267
#print axioms Erdos787Analytic.Sub312Bridges.seq265_spec267
#print axioms Erdos787Analytic.Sub312Bridges.seq265_prefix267
#print axioms Erdos787Analytic.Sub312Bridges.crtMap267_bijective
#print axioms Erdos787Analytic.Sub312Bridges.image_isProperProg267
#print axioms Erdos787Analytic.Sub312Bridges.exists_properProg_product267
#print axioms Erdos787Analytic.Sub312Bridges.stage2_ratio267
#print axioms Erdos787Analytic.Sub312Bridges.rankBudget267
#print axioms Erdos787Analytic.Sub312Bridges.record_sbound_le267
#print axioms Erdos787Analytic.Sub312Bridges.stage3_prog267
