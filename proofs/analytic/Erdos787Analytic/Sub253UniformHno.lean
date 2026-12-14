import Erdos787Analytic.Sub252MainTerm

/-!
# Sub253: `UniformInt252` at produced tuples via `hno` — Step 1 proved,
Step 2 (Y-pair transfer) is the exact remaining equidistribution input.

Scratch only: `C:\Temp\opencode\sub253_uniformhno.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub253_uniformhno.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict (honest, matched to the Lean below)

Read verbatim: `Sub252MainTerm.UniformInt252 X'' lam :=
∀ A⊆X'', |A|² ≤ lam * intPairCount X'' A` with
`intPairCount X A = #{(a,b)∈A² : a+b∈X.image (·+·)}`;
`ThresholdData kf X Y d` (`TuranConflict.lean:11830-11840`), field 6 `hno`:
`∀ K⊆X, K.card=kf → ∃a∈K,∃b∈K, a≠b∧a+b∈Y`;
`ProducedTuple209` (`Sub209Hp1Prod.lean:598-617`): `Xp⊆Y0∩X`, so
`X''⊆Xp⊆X` and `hno` applies to every `kf`-subset of every `A⊆X''`.

* **Step 1 (proved, §2):** greedy/maximal `Y`-sum-free block induction:
  for `A⊆X`, `(A.card)²/(2kf) − A.card ≤ #{(a,b)∈A²: a≠b, a+b∈Y}`
  (`yPair_lower253`), hence `≥|A|²/(4kf)` once `4kf≤|A|`
  (`yPair_lower_large253`).  Formalised by strong induction on `|A|`
  with a card-maximal `Y`-sum-free `S⊆A` (`|S|<kf` by `hno`), cross
  pairs `S×B`/`B×S` from maximality, and the induction hypothesis on
  `B=A∖S`.  No explicit partition recursion is needed.
* **Exact obstruction to Step 1 ⇒ goal (§3, proved):** at a produced
  tuple the diagonal fields `∀a∈Xp, a+a∉Y` and `X''⊆Xp` imply the
  `Y`-pairs counted in Step 1 are **disjoint** from the pairs counted
  by `intPairCount X'' A`: if `a≠b`, `a+b∈Y` and `a+b=z+z` with
  `z∈X''⊆Xp`, then `z+z∈Y`, contradicting diagonal avoidance
  (`yPair_disjoint_intPair253`).  So Step 1 alone gives *no* lower
  bound on `intPairCount`; a transfer of `Y`-sums to `2X''`-sums is
  indispensable, and the equidistribution loss in that transfer
  cannot come from doubling/covering numbers alone (Sub252
  `uniform_doubling_false252`: for every fixed `C` some `X` with
  `|X+X|≤K|X|` has `K^C·intPairCount X X<|X|²`).
* **Step 2 as an explicit named input (§4):** `YTransfer253 X'' Y L :=
  ∀A⊆X'', yPairCount A Y ≤ L·intPairCount X'' A`.  Proved (§4):
  `YTransfer253` with `L=(Dd kf)^C1` at a produced tuple gives
  `UniformInt252 X'' (4·kf·L)`, hence
  `UniformInt252 X'' ((Dd kf)^(C1+2))` (using `4≤Dd kf≤…` and
  `kf≤Dd kf`, §5), i.e. `lam=(Dd kf)^C0` with `C0=C1+2≤200` whenever
  `C1≤198` — exactly the shape of Sub252 `budgets_produced252`
  (`hbud0/hbud1/hbud2`, `lam=(Dd kf)^C0`, `C0≤200`, `1≤C`).  Small
  `A` (`|A|≤4kf`) is handled by the diagonal pairs
  `(a,a)∈intPairCount` (`card_le_intPairCount253`), large `A` by
  Step 1 + transfer.  **This transfer hypothesis is not proved
  here, and is not claimed to follow from doubling alone.**
* **Composition (§6–§8):** from that `UniformInt252`:
  `MainTerm250/FibrePair250` (Sub252), budgets and `Scale236`
  (Sub252 `Scale236_of_uniform252`); `GapFibre250loss` with the
  explicit (huge, `k`-uniform) loss
  `lamGap253 = 2·lamU^kf·|S|^(2kf)` modulo Sub252's `hBad252`
  (`hNum252` discharged here, §7, from `midRep≤pairSet`
  (`Sub241bRatioKM.midRep_le_pairSet241b`, odd `N`), diagonal
  `|T|≤pairSet`, `|T|≤|S|`, `lamU≥1`); and `AvgPairWeak231`
  (= the `WeightedFibreBound233` conclusion at the tuple) modulo
  `KMInput230 + hBad252 + hlogJ` for that explicit `lamGap`
  (Sub250 `avgPairWeak_produced_of_250inputs`, §8).  The `hlogJ`
  budget for the explicit huge `lamGap` is **not** proved (it would
  need `log lamGap = O(kf·log kf)`-scale, whereas
  `log lamGap253 ≈ 2kf·log|S|`); with `lamGap=(Dd kf)^C` the same
  composition needs instead `hNum252` at that smaller loss.  Both
  forms are stated; neither `hBad252` nor the small-loss `hNum252`
  is discharged here.

Exact remaining for unconditional produced `UniformInt252 ((Dd kf)^C)`:
a proof of `YTransfer253 X'' Y ((Dd kf)^C1)` (equidistribution of
`A`-pair sums between `Y` and `2X''`) from produced structure beyond
doubling, plus (for `WeightedFibreBound233`) `hBad252` and a
`lamGap=(Dd kf)^{O(1)}` with `hNum252`/`hlogJ` at that loss, and
`KMInput230` for level 1.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub252MainTerm
open Erdos787Analytic.Sub250GapFibre
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub241bRatioKM
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub237HFNum
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub253UniformHno

set_option maxRecDepth 8192

/-! ## §1. `Y`-pairs in ℤ and the transfer input -/

/-- `S` is `Y`-sum-free (distinct pairs): no distinct `a,b∈S` have `a+b∈Y`. -/
def SumFreeY253 (Y S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Y

/-- Ordered distinct `Y`-pair count `#{a≠b∈A² : a+b∈Y}` (real cast). -/
noncomputable def yPairCount253 (A Y : Finset ℤ) : ℝ :=
  ((((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℝ))

/-- **Transfer input (Step 2, named)**: `Y`-pair counts are dominated by
`2X''`-pair counts with loss `L`, for every `A⊆X''`. -/
def YTransfer253 (X'' Y : Finset ℤ) (L : ℝ) : Prop :=
  ∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A

theorem intPairCount253_nonneg (X A : Finset ℤ) : 0 ≤ intPairCount X A := by
  unfold intPairCount
  exact Nat.cast_nonneg _

/-- Diagonal pairs: `|A| ≤ intPairCount X'' A` for `A⊆X''` (pairs `(a,a)`). -/
theorem card_le_intPairCount253 {X'' A : Finset ℤ} (hA : A ⊆ X'') :
    (A.card : ℝ) ≤ intPairCount X'' A := by
  classical
  unfold intPairCount
  have hcard : A.card ≤ (((A ×ˢ A).filter
      (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))).card) := by
    apply Finset.card_le_card_of_injOn (f := fun a : ℤ => (a, a))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha, ha⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨a, hA ha, rfl⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  exact_mod_cast hcard

/-! ## §2. Step 1: maximal sum-free block + induction (`hno` averaging) -/

/-- **Card-maximal `Y`-sum-free subset with cross-pair property**:
`S⊆A` sum-free, maximum card among sum-free subsets of `A`, and every
`x∈A∖S` has a `Y`-partner in `S`. -/
theorem exists_maximal_sumfree253 {A Y : Finset ℤ} :
    ∃ S ⊆ A, SumFreeY253 Y S
      ∧ (∀ T ⊆ A, SumFreeY253 Y T → T.card ≤ S.card)
      ∧ ∀ x ∈ A, x ∉ S → ∃ s ∈ S, x + s ∈ Y := by
  classical
  set 𝒮 := A.powerset.filter (SumFreeY253 Y) with h𝒮def
  have hne : 𝒮.Nonempty := ⟨∅, by simp [h𝒮def, SumFreeY253]⟩
  obtain ⟨S, hS𝒮, hSmax⟩ := Finset.exists_max_image 𝒮 (fun T => T.card) hne
  have hS𝒮' := Finset.mem_filter.mp hS𝒮
  have hSsub : S ⊆ A := Finset.mem_powerset.mp hS𝒮'.1
  have hSfree : SumFreeY253 Y S := hS𝒮'.2
  refine ⟨S, hSsub, hSfree, ?_, ?_⟩
  · intro T hTA hTfree
    exact hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTA, hTfree⟩)
  · intro x hxA hxS
    by_contra hcon
    push_neg at hcon
    have hfree2 : SumFreeY253 Y (insert x S) := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact (hab rfl).elim
      · exact hcon b hbS
      · rw [add_comm]
        exact hcon a haS
      · exact hSfree a haS b hbS hab
    have hmem : insert x S ∈ 𝒮 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hxA hSsub), hfree2⟩
    have hle := hSmax _ hmem
    rw [Finset.card_insert_of_notMem hxS] at hle
    omega

/-- **Step 1 (auxiliary, strong induction on `|A|`)**: under `hno`,
`|A|²/(2kf) − |A| ≤ yPairCount A Y` for `A⊆X`. -/
theorem yPair_lower_aux253 {kf : ℕ} (hk : 1 ≤ kf) {X Y : Finset ℤ}
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n → A ⊆ X →
      (A.card : ℝ) ^ 2 / (2 * (kf : ℝ)) - (A.card : ℝ) ≤ yPairCount253 A Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hcard hAX
    by_cases hAne : A.Nonempty
    · obtain ⟨S, hSsub, hSfree, hSmax, hScross⟩ := exists_maximal_sumfree253 (A := A) (Y := Y)
      have hkfR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
      -- `|S| < kf` by `hno` (a `kf`-subset of `S` would give a `Y`-pair in `S`).
      have hSlt : S.card < kf := by
        by_contra hnot
        push_neg at hnot
        obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq hnot
        obtain ⟨a, haK, b, hbK, hab, hsum⟩ :=
          hno K (hKS.trans (hSsub.trans hAX)) hKcard
        exact hSfree a (hKS haK) b (hKS hbK) hab hsum
      have hSpos : 1 ≤ S.card := by
        obtain ⟨x0, hx0A⟩ := hAne
        have hsing : SumFreeY253 Y ({x0} : Finset ℤ) := by
          intro a ha b hb hab
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact (hab rfl).elim
        have hle := hSmax {x0} (Finset.singleton_subset_iff.mpr hx0A) hsing
        simpa using hle
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
      have hSAcard : S.card ≤ A.card := Finset.card_le_card hSsub
      set B : Finset ℤ := A \ S with hBdef
      have hBX : B ⊆ X := Finset.sdiff_subset.trans hAX
      have hBcardNat : B.card = A.card - S.card := Finset.card_sdiff_of_subset hSsub
      have hBlt : B.card < n := by omega
      have hih := ih B.card hBlt B rfl hBX
      -- Cross partners for `x∈B`.
      have hpartner : ∀ x ∈ B, ∃ s ∈ S, x + s ∈ Y := by
        intro x hxB
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hxB).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hxB).2
        exact hScross x hxA hxS
      have hpartner' : ∀ x : ℤ, ∃ s : ℤ, x ∈ B → s ∈ S ∧ x + s ∈ Y := by
        intro x
        by_cases hxB : x ∈ B
        · obtain ⟨s, hsS, hsum⟩ := hpartner x hxB
          exact ⟨s, fun _ => ⟨hsS, hsum⟩⟩
        · exact ⟨0, fun h => absurd h hxB⟩
      choose σ hσ using hpartner'
      have hσS : ∀ x ∈ B, σ x ∈ S := fun x hxB => (hσ x hxB).1
      have hσsum : ∀ x ∈ B, x + σ x ∈ Y := fun x hxB => (hσ x hxB).2
      -- The three disjoint pieces of the filtered pair set of `A`.
      set P1 : Finset (ℤ × ℤ) := (B ×ˢ B).filter
        (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y) with hP1def
      set P2 : Finset (ℤ × ℤ) := B.image (fun x => (x, σ x)) with hP2def
      set P3 : Finset (ℤ × ℤ) := B.image (fun x => (σ x, x)) with hP3def
      set Pf : Finset (ℤ × ℤ) := (A ×ˢ A).filter
        (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y) with hPfdef
      have hP1sub : P1 ⊆ Pf := by
        intro p hp
        rw [hP1def, Finset.mem_filter] at hp
        rw [hPfdef, Finset.mem_filter]
        obtain ⟨hpmem, hpprop⟩ := hp
        rw [Finset.mem_product] at hpmem ⊢
        exact ⟨⟨Finset.sdiff_subset hpmem.1, Finset.sdiff_subset hpmem.2⟩, hpprop⟩
      have hP2sub : P2 ⊆ Pf := by
        intro p hp
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hp
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hxB).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hxB).2
        have hσxS : σ x ∈ S := hσS x hxB
        rw [hPfdef, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hxA, hSsub hσxS⟩, ?_, hσsum x hxB⟩
        intro hEq
        have hxx : x = σ x := hEq
        exact hxS (by rw [hxx]; exact hσxS)
      have hP3sub : P3 ⊆ Pf := by
        intro p hp
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hp
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hxB).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hxB).2
        have hσxS : σ x ∈ S := hσS x hxB
        rw [hPfdef, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hSsub hσxS, hxA⟩, ?_, ?_⟩
        · intro hEq
          have hxx : σ x = x := hEq
          exact hxS (by rw [← hxx]; exact hσxS)
        · rw [add_comm]
          exact hσsum x hxB
      have hdisj12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hp2
        have hp1' := Finset.mem_filter.mp hp1
        have hmem : σ x ∈ B := (Finset.mem_product.mp hp1'.1).2
        exact (Finset.mem_sdiff.mp hmem).2 (hσS x hxB)
      have hdisj123 : Disjoint (P1 ∪ P2) P3 := by
        rw [Finset.disjoint_left]
        intro p hp12 hp3
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hp3
        have hσxS : σ x ∈ S := hσS x hxB
        rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · have hp1' := Finset.mem_filter.mp hp1
          have hmem : σ x ∈ B := (Finset.mem_product.mp hp1'.1).1
          exact (Finset.mem_sdiff.mp hmem).2 hσxS
        · obtain ⟨y, hyB, hyEq⟩ := Finset.mem_image.mp hp2
          have hfst : σ x = y := congrArg Prod.fst hyEq.symm
          rw [← hfst] at hyB
          exact (Finset.mem_sdiff.mp hyB).2 hσxS
      have hcardP2 : P2.card = B.card := by
        apply Finset.card_image_of_injOn
        intro x _ y _ hxy
        exact congrArg Prod.fst hxy
      have hcardP3 : P3.card = B.card := by
        apply Finset.card_image_of_injOn
        intro x _ y _ hxy
        exact congrArg Prod.snd hxy
      have hcardunion : (P1 ∪ P2 ∪ P3).card = P1.card + P2.card + P3.card := by
        rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
      have hlecard : (P1 ∪ P2 ∪ P3).card ≤ Pf.card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset hP1sub hP2sub) hP3sub)
      have hnat : P1.card + 2 * B.card ≤ Pf.card := by
        rw [hcardunion, hcardP2, hcardP3] at hlecard
        omega
      have htotal : yPairCount253 B Y + 2 * (B.card : ℝ) ≤ yPairCount253 A Y := by
        have hcast : ((P1.card : ℝ)) + 2 * (B.card : ℝ) ≤ (Pf.card : ℝ) := by
          exact_mod_cast hnat
        have e1 : ((P1.card : ℝ)) = yPairCount253 B Y := rfl
        have e2 : ((Pf.card : ℝ)) = yPairCount253 A Y := rfl
        rwa [e1, e2] at hcast
      -- Real algebra: `a=b+s`, `s≤2kf`, `a²≤b²+(2b+s)(2kf)`.
      have hsltR : (S.card : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hSlt.le
      have haR : (A.card : ℝ) = (B.card : ℝ) + (S.card : ℝ) := by
        have hnat2 : A.card = B.card + S.card := by omega
        exact_mod_cast hnat2
      set b : ℝ := (B.card : ℝ) with hbdef
      set s : ℝ := (S.card : ℝ) with hsdef
      have hbnn : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have hsnn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have h2bskf : s * (2 * b + s) ≤ (2 * (kf : ℝ)) * (2 * b + s) :=
        mul_le_mul_of_nonneg_right (by linarith [hsltR]) (by linarith)
      have hsq : (A.card : ℝ) ^ 2 ≤ b ^ 2 + (2 * b + s) * (2 * (kf : ℝ)) := by
        have e : (A.card : ℝ) ^ 2 = b ^ 2 + s * (2 * b + s) := by
          rw [haR]; ring
        rw [e]
        linarith [h2bskf]
      have hdiv : (A.card : ℝ) ^ 2 / (2 * (kf : ℝ))
          ≤ b ^ 2 / (2 * (kf : ℝ)) + (2 * b + s) := by
        have hpos2 : (0 : ℝ) < 2 * (kf : ℝ) := by linarith [hkfR]
        have h := (div_le_div_iff_of_pos_right hpos2).mpr hsq
        have e : (b ^ 2 + (2 * b + s) * (2 * (kf : ℝ))) / (2 * (kf : ℝ))
            = b ^ 2 / (2 * (kf : ℝ)) + (2 * b + s) := by
          rw [add_div, mul_div_cancel_right₀ _ hpos2.ne']
        rwa [e] at h
      have hih' : b ^ 2 / (2 * (kf : ℝ)) - b ≤ yPairCount253 B Y := hih
      calc (A.card : ℝ) ^ 2 / (2 * (kf : ℝ)) - (A.card : ℝ)
          ≤ (b ^ 2 / (2 * (kf : ℝ)) + (2 * b + s)) - (b + s) := by
            have hdiv' := hdiv
            rw [haR] at hdiv'
            rw [haR]
            linarith [hdiv']
        _ = b ^ 2 / (2 * (kf : ℝ)) + b := by ring
        _ ≤ yPairCount253 B Y + 2 * b := by linarith [hih']
        _ ≤ yPairCount253 A Y := htotal
    · have hA0 : A.card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp hAne
      have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hAempty
      simp [yPairCount253]

/-- **Step 1**: `hno` greedy bound `|A|²/(2kf) − |A| ≤ #{distinct Y-pairs in A}`
for `A⊆X`. -/
theorem yPair_lower253 {kf : ℕ} (hk : 1 ≤ kf) {X Y A : Finset ℤ} (hAX : A ⊆ X)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    (A.card : ℝ) ^ 2 / (2 * (kf : ℝ)) - (A.card : ℝ) ≤ yPairCount253 A Y :=
  yPair_lower_aux253 hk hno A.card A rfl hAX

/-- **Step 1, large `A` form**: if `4kf≤|A|` then `|A|²/(4kf)≤yPairCount A Y`. -/
theorem yPair_lower_large253 {kf : ℕ} (hk : 1 ≤ kf) {X Y A : Finset ℤ} (hAX : A ⊆ X)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hlarge : 4 * (kf : ℝ) ≤ (A.card : ℝ)) :
    (A.card : ℝ) ^ 2 / (4 * (kf : ℝ)) ≤ yPairCount253 A Y := by
  have hkfR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have ha0 : (0 : ℝ) < (A.card : ℝ) := by
    have h1 : (0 : ℝ) < 4 * (kf : ℝ) := by linarith [hkfR]
    linarith [hlarge, h1]
  have hstep := yPair_lower253 hk hAX hno
  have hge : (A.card : ℝ) ≤ (A.card : ℝ) ^ 2 / (4 * (kf : ℝ)) := by
    rw [le_div_iff₀ (by linarith [hkfR] : (0 : ℝ) < 4 * (kf : ℝ))]
    calc (A.card : ℝ) * (4 * (kf : ℝ))
        ≤ (A.card : ℝ) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hlarge ha0.le
      _ = (A.card : ℝ) ^ 2 := by ring
  have hsplit : (A.card : ℝ) ^ 2 / (2 * (kf : ℝ))
      = 2 * ((A.card : ℝ) ^ 2 / (4 * (kf : ℝ))) := by
    field_simp
    ring
  rw [hsplit] at hstep
  linarith [hstep, hge]

/-! ## §3. Exact obstruction: `Y`-pairs are disjoint from `intPairCount` pairs -/

/-- **Diagonal disjointness**: under `∀a∈Xp, a+a∉Y` and `A,X''⊆Xp`, no
distinct `Y`-pair `(a,b)∈A²` satisfies `a+b=z+z` with `z∈X''`.  Hence the
Step-1 `Y`-pairs contribute nothing directly to `intPairCount X'' A`. -/
theorem yPair_not_intPair253 {Xp X'' A Y : Finset ℤ}
    (_hAXp : A ⊆ Xp) (hX''Xp : X'' ⊆ Xp)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    {a b z : ℤ} (_ha : a ∈ A) (_hb : b ∈ A) (hz : z ∈ X'')
    (hsumY : a + b ∈ Y) : a + b ≠ z + z := by
  intro hEq
  apply hdiag z (hX''Xp hz)
  rw [← hEq]
  exact hsumY

/-- Finset form: the distinct-`Y`-pair filter and the `intPairCount` filter
on `A×ˢA` are disjoint at produced diagonal data. -/
theorem yPair_filter_disjoint_intPair253 {Xp X'' A Y : Finset ℤ}
    (hAXp : A ⊆ Xp) (hX''Xp : X'' ⊆ Xp)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y) :
    Disjoint ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y))
      ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hp1' := Finset.mem_filter.mp hp1
  have hp2' := Finset.mem_filter.mp hp2
  have hpmem := Finset.mem_product.mp hp1'.1
  obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp hp2'.2
  exact yPair_not_intPair253 hAXp hX''Xp hdiag hpmem.1 hpmem.2 hzX hp1'.2.2 hzsum.symm

/-! ## §4. Transfer ⇒ uniform bound (abstract) -/

/-- **Abstract transfer theorem**: from `hno` (Step 1), diagonal pairs, and
`YTransfer253 X'' Y L` with `1≤L`, get `UniformInt252 X'' (4·kf·L)`. -/
theorem UniformInt253_of_yTransfer {kf : ℕ} (hk : 1 ≤ kf) {X X'' Y : Finset ℤ}
    (hX''X : X'' ⊆ X)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    {L : ℝ} (hL1 : 1 ≤ L) (hT : YTransfer253 X'' Y L) :
    UniformInt252 X'' (4 * (kf : ℝ) * L) := by
  intro A hA
  have hkfR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hdiagA : (A.card : ℝ) ≤ intPairCount X'' A := card_le_intPairCount253 hA
  have hintnn : (0 : ℝ) ≤ intPairCount X'' A := intPairCount253_nonneg _ _
  have hAX : A ⊆ X := hA.trans hX''X
  rcases le_total (4 * (kf : ℝ)) (A.card : ℝ) with hlarge | hsmall
  · have hstep := yPair_lower_large253 hk hAX hno hlarge
    have htrans := hT A hA
    have hle : (A.card : ℝ) ^ 2 / (4 * (kf : ℝ)) ≤ L * intPairCount X'' A :=
      le_trans hstep htrans
    have h4 : (0 : ℝ) < 4 * (kf : ℝ) := by linarith [hkfR]
    have hmul := (div_le_iff₀ h4).mp hle
    calc (A.card : ℝ) ^ 2 ≤ (L * intPairCount X'' A) * (4 * (kf : ℝ)) := hmul
      _ = (4 * (kf : ℝ) * L) * intPairCount X'' A := by ring
  · have hsq : (A.card : ℝ) ^ 2 ≤ (4 * (kf : ℝ)) * intPairCount X'' A := by
      calc (A.card : ℝ) ^ 2 = (A.card : ℝ) * (A.card : ℝ) := by ring
        _ ≤ (A.card : ℝ) * (4 * (kf : ℝ)) :=
            mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
        _ = (4 * (kf : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ (4 * (kf : ℝ)) * intPairCount X'' A :=
            mul_le_mul_of_nonneg_left hdiagA (by linarith [hkfR.le])
    refine le_trans hsq ?_
    have hcoef : (4 * (kf : ℝ)) ≤ 4 * (kf : ℝ) * L := by
      calc (4 * (kf : ℝ)) = (4 * (kf : ℝ)) * 1 := by ring
        _ ≤ (4 * (kf : ℝ)) * L :=
            mul_le_mul_of_nonneg_left hL1 (by linarith [hkfR.le])
    exact mul_le_mul_of_nonneg_right hcoef hintnn

/-! ## §5. `Dd` bounds and fitting `lam=(Dd kf)^C0` -/

/-- `kf ≤ Dd kf` for `1≤kf` (from `Dd = 2^30·C2^6·(3kf/2)^13`, other factors `≥1`). -/
theorem kf_le_Dd253 {kf : ℕ} (hk : 1 ≤ kf) :
    (kf : ℝ) ≤ Sub69MdblBound.Dd kf := by
  have hkR : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (kf : ℝ) := by linarith
  have hC2 : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) := Sub69MdblBound.one_le_C2_real hk
  have hbase1 : (1 : ℝ) ≤ 3 * (kf : ℝ) / 2 := by linarith
  have hbase : (kf : ℝ) ≤ (3 * (kf : ℝ) / 2) ^ 13 := by
    calc (kf : ℝ) ≤ 3 * (kf : ℝ) / 2 := by linarith
      _ = (3 * (kf : ℝ) / 2) ^ 1 := (pow_one _).symm
      _ ≤ (3 * (kf : ℝ) / 2) ^ 13 := pow_le_pow_right₀ hbase1 (by norm_num)
  have hfact : (1 : ℝ) ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 30 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) ^ 6 := one_le_pow₀ hC2
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6 :=
          mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
  unfold Sub69MdblBound.Dd
  calc (kf : ℝ) ≤ (3 * (kf : ℝ) / 2) ^ 13 := hbase
    _ = 1 * (3 * (kf : ℝ) / 2) ^ 13 := by ring
    _ ≤ ((2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6)
          * (3 * (kf : ℝ) / 2) ^ 13 :=
        mul_le_mul_of_nonneg_right hfact (pow_nonneg (by linarith) 13)

/-- `4 ≤ Dd kf` for `1≤kf`. -/
theorem four_le_Dd253 {kf : ℕ} (hk : 1 ≤ kf) :
    (4 : ℝ) ≤ Sub69MdblBound.Dd kf := by
  have hkR : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk
  have hC2 : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) := Sub69MdblBound.one_le_C2_real hk
  have hbase1 : (1 : ℝ) ≤ 3 * (kf : ℝ) / 2 := by linarith
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk)
  unfold Sub69MdblBound.Dd
  calc (4 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    _ = (2 : ℝ) ^ 30 * 1 * 1 := by ring
    _ ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6
          * (3 * (kf : ℝ) / 2) ^ 13 := by
        apply mul_le_mul _ (one_le_pow₀ hbase1) zero_le_one (by positivity)
        exact mul_le_mul_of_nonneg_left (one_le_pow₀ hC2) (by positivity)

/-- Fitting: `4·kf·(Dd kf)^C1 ≤ (Dd kf)^(C1+2)`. -/
theorem four_mul_kf_mul_Dd_pow_le253 {kf : ℕ} (hk : 1 ≤ kf) (C1 : ℕ) :
    4 * (kf : ℝ) * (Sub69MdblBound.Dd kf) ^ C1
      ≤ (Sub69MdblBound.Dd kf) ^ (C1 + 2) := by
  have hkRnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hDdnn : (0 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    (Sub69MdblBound.Dd_nonneg kf)
  have h4kf : (4 : ℝ) * (kf : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (four_le_Dd253 hk) (kf_le_Dd253 hk) hkRnn hDdnn
  calc 4 * (kf : ℝ) * (Sub69MdblBound.Dd kf) ^ C1
      ≤ (Sub69MdblBound.Dd kf) ^ 2 * (Sub69MdblBound.Dd kf) ^ C1 :=
        mul_le_mul_of_nonneg_right h4kf (pow_nonneg hDdnn C1)
    _ = (Sub69MdblBound.Dd kf) ^ (C1 + 2) := by
        rw [pow_add]; ring

/-- **Produced `UniformInt252` modulo transfer**: at a produced tuple,
`YTransfer253 X'' Y ((Dd kf)^C1)` gives
`UniformInt252 X'' ((Dd kf)^(C1+2))`.  With `C1+2≤200` this is the
`lam=(Dd kf)^C0` shape of Sub252 budgets. -/
theorem UniformInt253_produced_of_yTransfer {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {C1 : ℕ} (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1)) :
    UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨hkpos, _hXY, _h0Y, _h3k, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  have hk : 1 ≤ kf := hkpos
  have hX''X : X'' ⊆ X :=
    hXsub.trans (hXpsub.trans Finset.inter_subset_right)
  have hL1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ C1 :=
    one_le_pow₀ (Sub69MdblBound.one_le_Dd hk)
  have hU0 := UniformInt253_of_yTransfer hk hX''X hno hL1 hT
  intro A hA
  refine le_trans (hU0 A hA) ?_
  exact mul_le_mul_of_nonneg_right (four_mul_kf_mul_Dd_pow_le253 hk C1)
    (intPairCount253_nonneg _ _)

/-- **Step 1 at produced tuples** (record form): for `A⊆X''`,
`|A|²/(2kf)−|A| ≤ yPairCount A Y`, and the large-`A` form. -/
theorem yPair_lower_produced253 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {A : Finset ℤ} (hA : A ⊆ X'') :
    (A.card : ℝ) ^ 2 / (2 * (kf : ℝ)) - (A.card : ℝ) ≤ yPairCount253 A Y := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨hkpos, _hXY, _h0Y, _h3k, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  have hAX : A ⊆ X :=
    (hA.trans hXsub).trans (hXpsub.trans Finset.inter_subset_right)
  exact yPair_lower253 hkpos hAX hno

/-! ## §6. MainTerm/FibrePair/Scale236 modulo transfer (Sub252 composition) -/

/-- **MainTerm250+FibrePair250 at produced tuples modulo transfer**:
`UniformInt253_produced_of_yTransfer` + Sub252 transfer gives
`MainTerm250 lam (X''.image f) ∧ FibrePair250 lam (X''.image f)` with
`lam=(Dd kf)^(C1+2)`. -/
theorem MainTerm_and_FibrePair253_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {C1 : ℕ} (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1)) :
    MainTerm250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ FibrePair250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) :=
  MainTerm_and_FibrePair_produced252 hprod
    (UniformInt253_produced_of_yTransfer hprod hT)

/-- **Scale236 at produced tuples modulo transfer** (`C1+2≤200`, `1≤C`,
Sub252 budgets + `Scale236_of_uniform252`). -/
theorem Scale236_253_produced_of_yTransfer {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1)) :
    Sub237HFNum.Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C :=
  Scale236_of_uniform252 hC hC1 hC1le hkfBig hprod
    (UniformInt253_produced_of_yTransfer hprod hT)

/-! ## §7. Explicit `lamGap`: discharging `hNum252` -/

/-- Explicit huge `k`-uniform gap loss: `2·lamU^kf·|S|^(2kf)`. -/
noncomputable def lamGap253 {N : ℕ} [NeZero N] (lamU : ℝ) (S : Finset (ZMod N))
    (kf : ℕ) : ℝ :=
  2 * lamU ^ kf * (S.card : ℝ) ^ (2 * kf)

theorem lamGap253_pos253 {N : ℕ} [NeZero N] {lamU : ℝ} (hlamU : 0 < lamU)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (kf : ℕ) :
    0 < lamGap253 lamU S kf := by
  unfold lamGap253
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  positivity

theorem lamGap253_ge_one253 {N : ℕ} [NeZero N] {lamU : ℝ} (hlamU : 1 ≤ lamU)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (kf : ℕ) :
    1 ≤ lamGap253 lamU S kf := by
  unfold lamGap253
  have hs1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
  have h1 : (1 : ℝ) ≤ lamU ^ kf := one_le_pow₀ hlamU
  have h2 : (1 : ℝ) ≤ (S.card : ℝ) ^ (2 * kf) := one_le_pow₀ hs1
  calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
    _ ≤ 2 * lamU ^ kf * (S.card : ℝ) ^ (2 * kf) := by
        apply mul_le_mul _ h2 zero_le_one (by linarith [h1])
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- **Discharge of Sub252's `hNum252`** with `lamGap = lamGap253 lamU S kf`:
from `midRep≤pairSet` (odd `N`), `|T|≤pairSet` (diagonal), `|T|≤|S|`,
`1≤lamU`, `1≤k<kf`, `|S|>0`.  No gap hypothesis is needed beyond
ensuring `T` nonempty (from `midRep>|S|` and `midRep≤pairSet`). -/
theorem hNum253 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) (hNodd : Odd N)
    {lamU : ℝ} (hlamU : 1 ≤ lamU) :
    ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
            * ((S.card : ℝ) * ((Tfin225 S p.1 p.2).card : ℝ) ^ k)
            * (lamU ^ k * ((Tfin225 S p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
          ≤ lamGap253 lamU S kf * (S.card : ℝ)
            * (pairSet241c S (Tfin225 S p.1 p.2)) ^ (2 * k) := by
  classical
  intro p _hp k hk1 hkf hgap
  set T : Finset (ZMod N) := Tfin225 S p.1 p.2 with hTdef
  have hTS : T ⊆ S := fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  set s : ℝ := (S.card : ℝ) with hsdef
  set t : ℝ := (T.card : ℝ) with htdef
  set M : ℝ := Sub44Propagation.midRepSum44 T with hMdef
  set P : ℝ := pairSet241c S T with hPdef
  have hsposR : (0 : ℝ) < s := by
    rw [hsdef]; exact_mod_cast hSpos
  have hs1 : (1 : ℝ) ≤ s := by
    rw [hsdef]; exact_mod_cast hSpos
  have hMleP : M ≤ P := midRep_le_pairSet241b hNodd hTS
  have hTleP : t ≤ P := card_le_pairSet241c hTS
  have hTleS : t ≤ s := by
    rw [htdef, hsdef]; exact_mod_cast Finset.card_le_card hTS
  have hPnn : (0 : ℝ) ≤ P := pairSet241c_nonneg250 S T
  have hMnn : (0 : ℝ) ≤ M := Erdos787Analytic.Sub235CliqueKM.midRepSum44_nonneg235 T
  have hlamnn : (0 : ℝ) ≤ lamU := by linarith [hlamU]
  have htnn : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht1 : (1 : ℝ) ≤ t := by
    by_contra hlt
    push_neg at hlt
    have ht0 : T.card = 0 := by
      have h1 : (T.card : ℝ) < 1 := hlt
      have h2 : T.card < 1 := by exact_mod_cast h1
      omega
    have hTempty : T = ∅ := Finset.card_eq_zero.mp ht0
    have hP0 : P = 0 := by
      rw [hPdef, hTempty]
      unfold pairSet241c
      simp
    rw [hP0] at hMleP
    linarith [hgap, hsposR, hMleP]
  -- Exponent identities for `1≤k`.
  have e1 : k + (3 * k - 2) = 4 * k - 2 := by omega
  have e2 : (2 * k - 1) + (2 * k - 1) = 4 * k - 2 := by omega
  have e3 : 2 * k = (2 * k - 1) + 1 := by omega
  have htpow : t ^ k * t ^ (3 * k - 2) = t ^ (4 * k - 2) := by
    rw [← pow_add, e1]
  have hPpow : P ^ (2 * k) = P ^ (2 * k - 1) * P := by
    conv_lhs => rw [e3]
    rw [pow_succ]
  -- Key numeric bound without the `s` and `P` factors.
  have hlamk : lamU ^ (k + 1) ≤ lamU ^ kf :=
    pow_le_pow_right₀ hlamU (by omega)
  have htpowle : t ^ (2 * k - 1) ≤ s ^ (2 * kf) := by
    calc t ^ (2 * k - 1) ≤ t ^ (2 * kf) :=
          pow_le_pow_right₀ ht1 (by omega)
      _ ≤ s ^ (2 * kf) := pow_le_pow_left₀ htnn hTleS (2 * kf)
  have hfac : 2 * lamU ^ (k + 1) * t ^ (2 * k - 1) ≤ lamGap253 lamU S kf := by
    unfold lamGap253
    have hA : 2 * lamU ^ (k + 1) ≤ 2 * lamU ^ kf := by linarith [hlamk]
    have e : 2 * lamU ^ (k + 1) * t ^ (2 * k - 1)
        = (2 * lamU ^ (k + 1)) * t ^ (2 * k - 1) := by ring
    rw [e]
    have hnn1 : (0 : ℝ) ≤ 2 * lamU ^ (k + 1) := by positivity
    have hnn2 : (0 : ℝ) ≤ t ^ (2 * k - 1) := pow_nonneg htnn _
    have hnn3 : (0 : ℝ) ≤ (2 * lamU ^ kf) := by positivity
    have h := mul_le_mul hA htpowle hnn2 (by linarith [hlamk, hlamnn])
    calc (2 * lamU ^ (k + 1)) * t ^ (2 * k - 1)
        ≤ (2 * lamU ^ kf) * s ^ (2 * kf) := h
      _ = 2 * lamU ^ kf * s ^ (2 * kf) := by ring
  have hkey : 2 * lamU ^ (k + 1) * t ^ (4 * k - 2) * P
      ≤ lamGap253 lamU S kf * P ^ (2 * k) := by
    have ht42 : t ^ (4 * k - 2) = t ^ (2 * k - 1) * t ^ (2 * k - 1) := by
      rw [← pow_add, e2]
    have hPge : t ^ (2 * k - 1) ≤ P ^ (2 * k - 1) :=
      pow_le_pow_left₀ htnn hTleP (2 * k - 1)
    have hgapnn : (0 : ℝ) ≤ lamGap253 lamU S kf :=
      (lamGap253_pos253 (by linarith [hlamU]) hSpos kf).le
    calc 2 * lamU ^ (k + 1) * t ^ (4 * k - 2) * P
        = (2 * lamU ^ (k + 1) * t ^ (2 * k - 1)) * (t ^ (2 * k - 1) * P) := by
          rw [ht42]; ring
      _ ≤ lamGap253 lamU S kf * (P ^ (2 * k - 1) * P) := by
          apply mul_le_mul hfac _
            (mul_nonneg (pow_nonneg htnn _) hPnn) hgapnn
          exact mul_le_mul_of_nonneg_right hPge hPnn
      _ = lamGap253 lamU S kf * P ^ (2 * k) := by
          rw [hPpow]
  -- Assemble: replace `M` by `P`, collect powers, multiply by `s`.
  have hrestnn : (0 : ℝ) ≤ (s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU) := by
    apply mul_nonneg _ (by linarith [hlamnn] : (0 : ℝ) ≤ 2 * lamU)
    exact mul_nonneg (mul_nonneg hsposR.le (pow_nonneg htnn _))
      (mul_nonneg (pow_nonneg hlamnn _) (pow_nonneg htnn _))
  have hstep1 : M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      ≤ P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) :=
    mul_le_mul_of_nonneg_right hMleP hrestnn
  have heqL : P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      = s * (2 * lamU ^ (k + 1) * t ^ (4 * k - 2) * P) := by
    have h1 : P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
        = s * P * (2 * lamU) * lamU ^ k * (t ^ k * t ^ (3 * k - 2)) := by ring
    rw [h1, htpow, pow_succ lamU k]
    ring
  have heqR : lamGap253 lamU S kf * s * P ^ (2 * k)
      = s * (lamGap253 lamU S kf * P ^ (2 * k)) := by ring
  have hgoal_eq1 : M
        * ((S.card : ℝ) * ((Tfin225 S p.1 p.2).card : ℝ) ^ k)
        * (lamU ^ k * ((Tfin225 S p.1 p.2).card : ℝ) ^ (3 * k - 2)) * (2 * lamU)
      = M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) := by
    simp only [hsdef, htdef, hMdef, hTdef]
    ring
  rw [hgoal_eq1]
  calc M * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU))
      ≤ P * ((s * t ^ k) * (lamU ^ k * t ^ (3 * k - 2)) * (2 * lamU)) := hstep1
    _ = s * (2 * lamU ^ (k + 1) * t ^ (4 * k - 2) * P) := heqL
    _ ≤ s * (lamGap253 lamU S kf * P ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hkey hsposR.le
    _ ≤ lamGap253 lamU S kf * (S.card : ℝ)
          * (pairSet241c S (Tfin225 S p.1 p.2)) ^ (2 * k) := by
        rw [heqR]

/-- **GapFibre250loss at produced tuples with explicit loss, modulo `hBad252`**:
transfer gives `UniformInt252`, §7 gives `hNum252` at
`lamGap253 lamU (X''.image f) kf`; Sub252's conditional theorem then gives
`GapFibre250loss` under its explicit `hBad252` hypothesis (copied verbatim). -/
theorem GapFibre253_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {C1 : ℕ} (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1))
    (hBad : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)) →
        2 * BadSq252 (X''.image f) (Tfin225 (X''.image f) p.1 p.2) k
          ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => Tfin225 (X''.image f) p.1 p.2),
              ((Sub38ExtensionEnergy.extSet38 (X''.image f) k y
                ∩ Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ 2) :
    GapFibre250loss (kf := kf)
      (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) kf)
      (X''.image f) := by
  have hprod0 := hprod
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, hNodd⟩ := hprod
  have hk1 : 1 ≤ kf := by
    have hdata := hprod0.1
    exact hdata.1
  have hlamUge1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ (C1 + 2) :=
    one_le_pow₀ (Sub69MdblBound.one_le_Dd hk1)
  have hlamUpos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ (C1 + 2) := by linarith [hlamUge1]
  have hSpos : 0 < (X''.image f).card := (alpha_ge252 hprod0).2
  have hU := UniformInt253_produced_of_yTransfer hprod0 hT
  exact GapFibre250loss_produced252 hprod0 hlamUpos
    (lamGap253_pos253 hlamUpos hSpos kf).le hU hBad
    (hNum253 hSpos hNodd hlamUge1)

/-! ## §8. Composition to `AvgPairWeak231` modulo KM + hBad + hlogJ -/

/-- **`AvgPairWeak231` at produced tuples modulo transfer + `KMInput230` +
`hBad252` + explicit `hlogJ` for `lamGap253`** (Sub250 composition):
budgets from Sub252 `budgets_produced252` at `C0=C1+2≤200`.  The `hlogJ`
hypothesis is stated for the explicit huge `lamGap253`; it is not proved
here (see header). -/
theorem AvgPairWeak253_produced {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1))
    (hBad : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)) →
        2 * BadSq252 (X''.image f) (Tfin225 (X''.image f) p.1 p.2) k
          ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => Tfin225 (X''.image f) p.1 p.2),
              ((Sub38ExtensionEnergy.extSet38 (X''.image f) k y
                ∩ Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ 2)
    (hlogJ : ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ)
          * Real.log 2
        + ((r - 1 : ℕ) : ℝ)
          * Real.log (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
              (X''.image f) kf)
        ≤ -(((r : ℝ) + 2)
            * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ)
            * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  have hprod0 := hprod
  have hk1 : 1 ≤ kf := hprod0.1.1
  have hlamUge1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ (C1 + 2) :=
    one_le_pow₀ (Sub69MdblBound.one_le_Dd hk1)
  have hlamUpos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ (C1 + 2) := by linarith [hlamUge1]
  have hSpos : 0 < (X''.image f).card := (alpha_ge252 hprod0).2
  obtain ⟨hmain, hequid⟩ := MainTerm_and_FibrePair253_produced hprod hT
  obtain ⟨hbud0, hbud1, hbud2⟩ := budgets_produced252 hC1 hC1le hprod0
  exact avgPairWeak_produced_of_250inputs hC hKM
    (lamGap253_pos253 hlamUpos hSpos kf)
    (lamGap253_ge_one253 hlamUge1 hSpos kf) hlamUpos hlamUpos
    hkfBig hprod hmain hequid
    (GapFibre253_produced hprod hT hBad) hbud0 hbud1 hbud2 hlogJ

/-- **Bundled produced composition modulo transfer + `KMInput230` + `hBad252`
+ `hlogJ(lamGap253)`**: `UniformInt252 ((Dd kf)^(C1+2))`, `MainTerm250`,
`FibrePair250`, `Scale236`, `GapFibre250loss (lamGap253 …)`, and
`AvgPairWeak231` at the tuple. -/
theorem produced253_of_yTransfer {C : ℝ} (hC : 0 < C) (hC1 : 1 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hT : YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ C1))
    (hBad : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      ∀ k : ℕ, 1 ≤ k → k < kf →
        (((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)) →
        2 * BadSq252 (X''.image f) (Tfin225 (X''.image f) p.1 p.2) k
          ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => Tfin225 (X''.image f) p.1 p.2),
              ((Sub38ExtensionEnergy.extSet38 (X''.image f) k y
                ∩ Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ 2)
    (hlogJ : ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ)
          * Real.log 2
        + ((r - 1 : ℕ) : ℝ)
          * Real.log (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
              (X''.image f) kf)
        ≤ -(((r : ℝ) + 2)
            * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ)
            * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    UniformInt252 X'' ((Sub69MdblBound.Dd kf) ^ (C1 + 2))
      ∧ MainTerm250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ FibrePair250 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f)
      ∧ Sub237HFNum.Scale236 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) C
      ∧ GapFibre250loss (kf := kf)
          (lamGap253 ((Sub69MdblBound.Dd kf) ^ (C1 + 2)) (X''.image f) kf)
          (X''.image f)
      ∧ Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) := by
  have hU := UniformInt253_produced_of_yTransfer hprod hT
  obtain ⟨hmain, hequid⟩ := MainTerm_and_FibrePair253_produced hprod hT
  exact ⟨hU, hmain, hequid,
    Scale236_253_produced_of_yTransfer hC hC1 hC1le hkfBig hprod hT,
    GapFibre253_produced hprod hT hBad,
    AvgPairWeak253_produced hC hC1 hKM hC1le hkfBig hprod hT hBad hlogJ⟩

end Erdos787Analytic.Sub253UniformHno

#print axioms Erdos787Analytic.Sub253UniformHno.card_le_intPairCount253
#print axioms Erdos787Analytic.Sub253UniformHno.exists_maximal_sumfree253
#print axioms Erdos787Analytic.Sub253UniformHno.yPair_lower253
#print axioms Erdos787Analytic.Sub253UniformHno.yPair_lower_large253
#print axioms Erdos787Analytic.Sub253UniformHno.yPair_not_intPair253
#print axioms Erdos787Analytic.Sub253UniformHno.yPair_filter_disjoint_intPair253
#print axioms Erdos787Analytic.Sub253UniformHno.UniformInt253_of_yTransfer
#print axioms Erdos787Analytic.Sub253UniformHno.kf_le_Dd253
#print axioms Erdos787Analytic.Sub253UniformHno.four_le_Dd253
#print axioms Erdos787Analytic.Sub253UniformHno.four_mul_kf_mul_Dd_pow_le253
#print axioms Erdos787Analytic.Sub253UniformHno.UniformInt253_produced_of_yTransfer
#print axioms Erdos787Analytic.Sub253UniformHno.yPair_lower_produced253
#print axioms Erdos787Analytic.Sub253UniformHno.MainTerm_and_FibrePair253_produced
#print axioms Erdos787Analytic.Sub253UniformHno.Scale236_253_produced_of_yTransfer
#print axioms Erdos787Analytic.Sub253UniformHno.hNum253
#print axioms Erdos787Analytic.Sub253UniformHno.GapFibre253_produced
#print axioms Erdos787Analytic.Sub253UniformHno.AvgPairWeak253_produced
#print axioms Erdos787Analytic.Sub253UniformHno.produced253_of_yTransfer
