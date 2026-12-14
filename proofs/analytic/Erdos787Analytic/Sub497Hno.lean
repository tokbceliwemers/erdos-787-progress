import Erdos787Analytic.Sub490Weighted
import Erdos787Analytic.Sub253UniformHno
import Erdos787Analytic.Sub261GapFibreFix
import Erdos787Analytic.Sub265YTransferBlocks

/-!
# Sub484 (scratch): `hno` versus `GapFibre247` — the counting contrapositive
is formally dead at produced tuples; the corrected sufficient input is
`YTransfer253` with loss `(Dd kf)^198`, giving `WeightedAt` with no KM.

Scratch only: `C:\Temp\opencode\sub484_hno.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub484_hno.lean` (retry once on olean
errors). No `sorry` / `native_decide`.

## Headlines (details in the `.md`)

* `GapFibre247` (Sub247Pairstep:341-351) asserts **no counting bound on
  gap pairs**: it is the per-pair `D2` inequality at loss exactly `1`,
  only where `midRep(T_p) > |S|`. Sub490 consumes it at loss `1`
  (`HF235_produced_of_gap247`); see `gapScaleHNum1_spec484` (§7) for the
  exact package `exists_C_kf0_weightedAt483` needs.
* **Transport obstruction (§2, new):** at every produced tuple, a
  distinct `Y`-pair `a+b∈Y` in `X''` is *never* a good pair in
  `S=X''.image f` (`yPair_not_good484`, via Freiman reversibility
  `add_eq_of_map_add_eq484` + diagonal avoidance). Hence the inclusion
  the gap-counting contrapositive would need (every `Y`-pair is a gap
  pair) is **false** whenever `kf ≤ |X''|`
  (`gap_inclusion_false484`): gap-independent sets can be `Y`-rich.
* **Abstract logic (§3):** `hno` for a `Y`-graph bounds independence
  only for that graph; with complete `Y`-graph / empty gap-graph every
  `kf=2` set has a `Y`-edge while the whole vertex set is gap-independent
  (`complete_empty484`). The valid counting transfer is stated
  (`yPair_le_gapEdgeCount484`, `gapEdgeCount_lower484_of_inclusion`)
  under the inclusion just shown false at produced tuples.
* **Finite models (§§5-6 + `.md`):** powers-of-3 model with `hno` at
  `kf=2` + diagonal avoidance but `¬YTransfer253` for every `L`
  (Sub265, repackaged `powers3_obstruction484`; it violates doubling);
  tautologous `hno` for `Y=X+X` in `ℤ`; and formally
  `S={0,1,2,4} ⊆ ZMod 7` fails `GapFibre247` at `p=(0,0)`, `k=1`
  (`midRep=10>4`, `F₁=10`, `D2`-sum `22`, `100 > 88`,
  `not_gapFibre_S7_484`) — a set not Freiman-isomorphic to any integer
  set (`.md` §3), excluded at produced tuples.
* **Corrected sufficient statement (§4, proved):** at produced tuples,
  `YTransfer253 X'' Y ((Dd kf)^198)` (loss `(Dd)^{C1}`, `C1+2=200`)
  gives `AvgPairWeak231` (termwise Sub261 route, **no KM hypothesis** —
  Sub261's `produced256_of_yTransfer` carries the false `KMInput230`
  unused) and hence `WeightedAt kf` for `kf ≥ kf0(1)`
  (`exists_kf0_weightedAt484`). This replaces Sub490's whole
  `GapScaleHNum1_483` package.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub497Hno

set_option maxRecDepth 8192

/-! ## §1. `hno` extracted at produced tuples (usable form) -/

/-- **`hno` on `X''`**: every `kf`-subset `K ⊆ X''` has distinct
`a ≠ b ∈ K` with `a + b ∈ Y` (via `X'' ⊆ Xp ⊆ Y0 ∩ X ⊆ X` and
`ThresholdData.hno`, extracted by Sub490 `hno_of_threshold483`). -/
theorem hno_on_X''484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ∀ K ⊆ X'', K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  intro K hKX'' hKcard
  exact Sub490Weighted.hno_of_threshold483 hdata K
    ((hKX''.trans hXsub).trans (hXpsub.trans Finset.inter_subset_right))
    hKcard

/-- **`Y`-pair lower bound at produced tuples** (Sub253 Step 1):
`4kf ≤ |A|` gives `|A|²/(4kf) ≤ #{distinct Y-pairs in A}`, `A ⊆ X''`. -/
theorem yPair_lower484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' A : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) (hA : A ⊆ X'')
    (hlarge : 4 * (kf : ℝ) ≤ (A.card : ℝ)) :
    (A.card : ℝ) ^ 2 / (4 * (kf : ℝ))
      ≤ Sub253UniformHno.yPairCount253 A Y := by
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  have hk : 1 ≤ kf := hdata.1
  have hAX : A ⊆ X :=
    ((hA.trans hXsub).trans hXpsub).trans Finset.inter_subset_right
  exact Sub253UniformHno.yPair_lower_large253 hk hAX
    (Sub490Weighted.hno_of_threshold483 hdata) hlarge

/-! ## §2. Freiman reversibility: `Y`-pairs are never good (hence never gap) pairs -/

/-- **Reverse Freiman transport** for doubles (`f a + f b = f z + f z`
in `ZMod N` gives `a + b = z + z` in `ℤ`, `a b z ∈ X''`): the `mp`
direction of `IsAddFreimanIso.map_sum_eq_map_sum` at multisets
`{a,b}`, `{z,z}` (pattern of Sub252 `map_add_eq_of_add_eq252`). -/
theorem add_eq_of_map_add_eq484 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {a b z : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hz : z ∈ X'')
    (h : f a + f b = f z + f z) : a + b = z + z := by
  have hsA : ∀ ⦃x : ℤ⦄, x ∈ ({a, b} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have htA : ∀ ⦃x : ℤ⦄, x ∈ ({z, z} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hz
    · exact hz
  have hcard1 : Multiset.card ({a, b} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
  have hcard2 : Multiset.card ({z, z} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
  have hiff := hf.map_sum_eq_map_sum (s := ({a, b} : Multiset ℤ))
    (t := ({z, z} : Multiset ℤ)) hsA htA hcard1 hcard2
  have hmap : (({a, b} : Multiset ℤ).map f).sum
      = (({z, z} : Multiset ℤ).map f).sum := by
    simpa using h
  have hsum := hiff.mp hmap
  simpa using hsum

/-- **Produced disjointness (main obstruction):** at a produced tuple,
if `a b ∈ X''` and `a + b ∈ Y` (ℤ), then `f a + f b ∉ 2S` in `ZMod N`
(`S = X''.image f`). Proof: a good pair would give `f a + f b = f z + f z`,
Freiman reversibility gives `a + b = z + z ∈ Y` in `ℤ`, contradicting
diagonal avoidance `∀ x ∈ Xp, x + x ∉ Y` for `z ∈ X'' ⊆ Xp`. In
particular a distinct `Y`-pair is never a *gap* pair. -/
theorem yPair_not_good484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {a b : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hY : a + b ∈ Y) :
    f a + f b ∉ Sub38ExtensionEnergy.twoS38 (X''.image f) := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, hXpdiag,
    _hXpne, _hthrXp, hXsub, _hhalf, hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  intro hgood
  obtain ⟨s, hsS, hseq⟩ := Finset.mem_image.mp hgood
  obtain ⟨z, hzX, hzs⟩ := Finset.mem_image.mp hsS
  have h2 : f a + f b = f z + f z := by
    rw [hzs]
    exact hseq.symm
  have hzz : a + b = z + z := add_eq_of_map_add_eq484 hf ha hb hzX h2
  exact hXpdiag z (hXsub hzX) (hzz ▸ hY)

/-- **Counting form of the disjointness**: the distinct-`Y`-pair filter
and the transported good-pair filter on `A ×ˢ A` (`A ⊆ X''`) are
disjoint, so their counts sum to at most `|A|²`. -/
theorem yPair_add_goodPair_le484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' A : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) (hA : A ⊆ X'') :
    Sub253UniformHno.yPairCount253 A Y
      + (((A ×ˢ A).filter (fun p => f p.1 + f p.2
          ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).card : ℝ)
      ≤ (A.card : ℝ) ^ 2 := by
  classical
  set Pf : Finset (ℤ × ℤ) := (A ×ˢ A).filter
    (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y) with hPfdef
  set Pg : Finset (ℤ × ℤ) := (A ×ˢ A).filter
    (fun p => f p.1 + f p.2
      ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)) with hPgdef
  have hdisj : Disjoint Pf Pg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_filter.mp hp1
    have hp2' := Finset.mem_filter.mp hp2
    have hpmem := Finset.mem_product.mp hp1'.1
    exact yPair_not_good484 hprod (hA hpmem.1) (hA hpmem.2) hp1'.2.2
      hp2'.2
  have hle : (Pf ∪ Pg).card ≤ (A ×ˢ A).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product] at hle
  have hcast : ((Pf.card : ℝ)) + ((Pg.card : ℝ)) ≤ (A.card : ℝ) ^ 2 := by
    have h : ((Pf.card + Pg.card : ℕ) : ℝ) ≤ ((A.card * A.card : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h
    rw [pow_two]
    exact h
  have e1 : ((Pf.card : ℝ)) = Sub253UniformHno.yPairCount253 A Y := rfl
  have e2 : ((Pg.card : ℝ))
      = (((A ×ˢ A).filter (fun p => f p.1 + f p.2
          ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).card : ℝ) := rfl
  rwa [e1, e2] at hcast

/-! ## §3. Abstract graph logic: the inclusion direction is everything -/

/-- Independence number language: `U` is `R`-independent if no distinct
pair in `U` is an `R`-edge. -/
def Indep484 (R : ℤ → ℤ → Prop) (U : Finset ℤ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ R a b

/-- More edges, fewer independent sets (anti-monotonicity). -/
theorem indep_of_subset484 {R R' : ℤ → ℤ → Prop}
    (hsub : ∀ a b, R a b → R' a b) {U : Finset ℤ}
    (hI : Indep484 R' U) : Indep484 R U :=
  fun a ha b hb hab hR => hI a ha b hb hab (hsub a b hR)

/-- **Complete/empty obstruction**: on `V = {0,1,2,3}` with
`Y`-graph complete and gap-graph empty, the `hno` shape at `kf = 2`
holds for the `Y`-graph, the gap-graph is a subset of the `Y`-graph,
yet `V` itself (card `4 ≥ 2`) is gap-independent and the `hno` shape
fails for the gap-graph. So `hno` + (gap ⊆ Y) implies no bound on
gap-independence and no positive lower bound on gap edges. -/
theorem complete_empty484 :
    ∃ (V : Finset ℤ) (RY RG : ℤ → ℤ → Prop),
      (∀ K ⊆ V, K.card = 2 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ RY a b)
      ∧ Indep484 RG V ∧ (∀ a b, RG a b → RY a b) ∧ 2 ≤ V.card
      ∧ ¬ (∀ K ⊆ V, K.card = 2 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ RG a b) := by
  refine ⟨{0, 1, 2, 3}, fun a b => a ≠ b, fun _ _ => False, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _hKV hKcard
    have h1 : 1 < K.card := by omega
    obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp h1
    exact ⟨a, haK, b, hbK, hab, hab⟩
  · intro a _ b _ _ab hFalse
    exact False.elim hFalse
  · intro a b hFalse
    exact False.elim hFalse
  · decide
  · intro hcontra
    obtain ⟨a, _ha, b, _hb, _hab, hRG⟩ :=
      hcontra {0, 1} (by decide) (by decide)
    exact False.elim hRG

/-- **No gap-counting inclusion at produced tuples**: under
`kf ≤ |X''|`, it is false that every distinct `Y`-pair in `X''` is a
gap pair (transported). Indeed `hno` produces a distinct `Y`-pair in
some `kf`-subset of `X''`, and §2 says such a pair is not even good. -/
theorem gap_inclusion_false484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) (hkfX'' : kf ≤ X''.card) :
    ¬ ∀ a ∈ X'', ∀ b ∈ X'', a ≠ b → a + b ∈ Y →
      f a + f b ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)
        ∧ ((X''.image f).card : ℝ)
          < Sub44Propagation.midRepSum44
              (Sub225Q1Clique.Tfin225 (X''.image f) (f a) (f b)) := by
  intro hsub
  obtain ⟨K, hKX'', hKcard⟩ := Finset.exists_subset_card_eq hkfX''
  obtain ⟨a, haK, b, hbK, hab, hY⟩ :=
    hno_on_X''484 hprod K hKX'' hKcard
  exact yPair_not_good484 hprod (hKX'' haK) (hKX'' hbK) hY
    (hsub a (hKX'' haK) b (hKX'' hbK) hab hY).1

/-- **Conditional counting bound (correct direction, false hypothesis
at produced tuples)**: transported good-pair count dominates
`|A|²/(4kf)` *if* the inclusion of the previous theorem held on `A`;
combined with `gap_inclusion_false484` this shows the contrapositive
counting route to `GapFibre247` via `hno` cannot close. -/
theorem goodCount_lower_of_inclusion484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' A : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) (hA : A ⊆ X'')
    (hlarge : 4 * (kf : ℝ) ≤ (A.card : ℝ))
    (hsub : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ∈ Y →
      f a + f b ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)) :
    (A.card : ℝ) ^ 2 / (4 * (kf : ℝ))
      ≤ (((A ×ˢ A).filter (fun p => f p.1 + f p.2
          ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).card : ℝ) := by
  classical
  have hle : Sub253UniformHno.yPairCount253 A Y
      ≤ (((A ×ˢ A).filter (fun p => f p.1 + f p.2
          ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).card : ℝ) := by
    unfold Sub253UniformHno.yPairCount253
    exact_mod_cast Finset.card_le_card (s :=
      (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)) (t :=
        (A ×ˢ A).filter (fun p => f p.1 + f p.2
          ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))) (by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpmem, hpprop⟩ := hp
      rw [Finset.mem_product] at hpmem
      exact ⟨Finset.mem_product.mpr hpmem,
        hsub p.1 hpmem.1 p.2 hpmem.2 hpprop.1 hpprop.2⟩)
  exact le_trans (yPair_lower484 hprod hA hlarge) hle

/-! ## §4. Corrected sufficient statement: `YTransfer253` with `(Dd)^198`, no KM -/

/-- **`AvgPairWeak231` at a produced tuple modulo `YTransfer253`** with
loss `(Dd kf)^C1`, `C1 + 2 ≤ 200`, and the `C = 1` budget
`hkfBig` (eventual by Sub237 `exists_kf0_scale237` at `C = 1`):
Sub253 `UniformInt253_produced_of_yTransfer` +
Sub252 `uniformZMod252` + Sub261 `perLevel_of_uniform256` +
Sub261 `Dd_pow_le_K256` + Sub261 termwise
`avgPairWeak256_of_perLevel`. **No `KMInput230` hypothesis** (unlike
Sub261 `produced256_of_yTransfer`, which carries it unused and false)
and no `GapFibre247`/`FirstMoment247`/`HNum1_483`. -/
theorem avgPairWeak484_of_yTransfer {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hT : Sub253UniformHno.YTransfer253 X'' Y
      ((Sub69MdblBound.Dd kf) ^ C1)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf)
      (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  have hk1 : 1 ≤ kf := hdata.1
  have hU := Sub253UniformHno.UniformInt253_produced_of_yTransfer
    hprod0 hT
  have hUnif := Sub252MainTerm.uniformZMod252 hf hU
  have hper := Sub261GapFibreFix.perLevel_of_uniform256 hUnif
  have hlamK : (Sub69MdblBound.Dd kf) ^ (C1 + 2)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    Sub261GapFibreFix.Dd_pow_le_K256 le_rfl hC1le hkfBig hprod0
  have hlampos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ (C1 + 2) :=
    pow_pos (lt_of_lt_of_le zero_lt_one
      (Sub69MdblBound.one_le_Dd hk1)) _
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (X''.image f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image
      (Finset.card_pos.mp hX''pos) f)
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  exact Sub261GapFibreFix.avgPairWeak256_of_perLevel hτpos hKpos
    hlampos hlamK hper

/-- **`WeightedAt kf` modulo `YTransfer253` at every produced tuple**
with loss `(Dd kf)^C1`, `C1 + 2 ≤ 200`, and the `C = 1` budget. -/
theorem weightedAt484_of_yTransfer {C1 : ℕ} (hC1le : C1 + 2 ≤ 200)
    {kf : ℕ}
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hT : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f →
      Sub253UniformHno.YTransfer253 X'' Y
        ((Sub69MdblBound.Dd kf) ^ C1)) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  refine Sub416WeightedCheck.weightedAt_iff_avgPairWeak416.mpr ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  exact avgPairWeak484_of_yTransfer hC1le hkfBig hprod (hT hprod)

/-- **Eventual corrected form**: for all large `kf` (budget at `C = 1`
from Sub237), `YTransfer253 · · ((Dd kf)^198)` at every produced tuple
implies `WeightedAt kf`. This is the exact replacement for Sub490's
`GapScaleHNum1_483` package (quoted in §6): one transfer hypothesis at
loss `(Dd)^198`, no `GapFibre247`, no `FirstMoment247`, no `HNum1_483`,
no KM. -/
theorem exists_kf0_weightedAt484 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
          X Y Y0 Xp X'' d f →
        Sub253UniformHno.YTransfer253 X'' Y
          ((Sub69MdblBound.Dd kf) ^ 198)) →
      Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨kf0, fun kf hkf hT => ?_⟩
  exact weightedAt484_of_yTransfer (by norm_num) (hk0 kf hkf).1 hT

/-- **`hlogJ` budget at the `(Dd)^C0` loss** (Sub261 `hlogJ256_of_Dd`
aliased): the loss `(Dd kf)^C0`, `C0 ≤ 200`, satisfies the Sub250
`hlogJ` margin with enormous slack — in contrast to `lamGap253`,
where it is false (`not_hlogJ256_lamGap253`, Sub261). Recorded here
because the telescope/`GapFibre250loss` route would need it; the
termwise proof above does not. -/
theorem hlogJ484_of_Dd {C0 : ℕ} (hC0 : C0 ≤ 200) {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
        + ((r - 1 : ℕ) : ℝ) * Real.log ((Sub69MdblBound.Dd kf) ^ C0)
        ≤ -(((r : ℝ) + 2)
            * ((1 : ℝ) * (Sub237HFNum.B237 kf
                + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ)
              * ((1 : ℝ) * (Sub237HFNum.B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ)
            * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ)))) :=
  Sub261GapFibreFix.hlogJ256_of_Dd le_rfl hC0 hk88 hk2 hkfBig

/-! ## §5. Finite obstruction models -/

/-- **Powers-of-3 obstruction (Sub265 repackaged):** for every real
`L` there is `n` with `hno` at `kf = 2` on `A257 n = {3^i}` for
`Y = Y257 n` (all distinct pair sums), diagonal avoidance
`a + a ∉ Y`, but `¬YTransfer253 (A257 n) (Y257 n) L`. This model
violates doubling/near-ambient/scale (Sub265 §6: `|A+A|/|A| = (n+1)/2`),
so it does not disprove the produced `YTransfer253 ((Dd)^198)`; it
shows `hno` + diagonal alone cannot give any transfer loss. -/
theorem powers3_obstruction484 (L : ℝ) :
    ∃ n : ℕ, ¬ Sub253UniformHno.YTransfer253
        (Sub265YTransferBlocks.A257 n) (Sub265YTransferBlocks.Y257 n) L
      ∧ (∀ K ⊆ Sub265YTransferBlocks.A257 n, K.card = 2 →
          ∃ a ∈ K, ∃ b ∈ K, a ≠ b
            ∧ a + b ∈ Sub265YTransferBlocks.Y257 n)
      ∧ (∀ a ∈ Sub265YTransferBlocks.A257 n,
          a + a ∉ Sub265YTransferBlocks.Y257 n) := by
  obtain ⟨n, hn⟩ := Sub265YTransferBlocks.not_YTransfer257 L
  refine ⟨n, hn, ?_, ?_⟩
  · intro K hKA hKcard
    have h1 : 1 < K.card := by omega
    obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp h1
    exact ⟨a, haK, b, hbK, hab,
      Sub265YTransferBlocks.add_mem_Y257 (hKA haK) (hKA hbK) hab⟩
  · intro a ha
    exact Sub265YTransferBlocks.add_self_notMem_Y257 ha

/-- **`hno` is tautologous for `Y = X + X` in `ℤ`**: with
`X = {0,1,2,4}`, `Y` = all pair sums (incl. diagonal), `hno` at
`kf = 2` holds trivially. Paired with the `ZMod 7` failure of
`GapFibre247` for the same set (`.md`, python-verified:
`midRep=10`, `F₁=10`, `D2`-sum `22` at `p=(0,0)`), this shows bare
`hno` (without diagonal/Freiman/produced structure) carries no
fibre information. -/
theorem hno_tautology484 :
    ∀ K ⊆ ({0, 1, 2, 4} : Finset ℤ), K.card = 2 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈
        ((({0, 1, 2, 4} : Finset ℤ) ×ˢ ({0, 1, 2, 4} : Finset ℤ)).image
          (fun p => p.1 + p.2)) := by
  intro K hKX hKcard
  have h1 : 1 < K.card := by omega
  obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp h1
  exact ⟨a, haK, b, hbK, hab,
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨hKX haK, hKX hbK⟩, rfl⟩⟩

/-! ## §6. `ZMod 7` finite failure of `GapFibre247` (formal) -/

/-- The tiny set `S7 = {0,1,2,4} ⊆ ZMod 7` (Sub247's counterexample).
Note `2S7 = S7` (doubling permutes it) and `T_{(0,0)} = S7`. -/
def S7 : Finset (ZMod 7) := {0, 1, 2, 4}

theorem card_S7_484 : S7.card = 4 := by decide

theorem twoS_S7_484 : Sub38ExtensionEnergy.twoS38 S7 = S7 := by decide

theorem Tfin_00_484 : Sub225Q1Clique.Tfin225 S7 0 0 = S7 := by
  ext x
  simp [Sub225Q1Clique.mem_Tfin225, twoS_S7_484]

/-- `midRep(S7) = 10 > |S7| = 4`: `S7`’s pairs at `p = (0,0)` are gap pairs. -/
theorem midRep_S7_484 : Sub44Propagation.midRepSum44 S7 = 10 := by
  have h : (∑ z ∈ S7, Sub44Propagation.rep44 S7 (z + z)) = 10 := by decide
  rw [Sub44Propagation.midRepSum44]
  exact_mod_cast h

theorem E0_484 : Sub38ExtensionEnergy.extSet38 S7 1 (fun _ => (0 : ZMod 7)) = S7 := by
  have key : ∀ x : ZMod 7,
      (x ∈ S7 ∧ ∀ j : Fin 1, ∃ z ∈ S7, (0 : ZMod 7) + x = z + z)
        ↔ x ∈ S7 := by decide
  ext x
  simp only [Sub38ExtensionEnergy.mem_extSet38_iff,
    Sub31ZModConfig.midpointGoodPred]
  exact key x

theorem E1_484 : Sub38ExtensionEnergy.extSet38 S7 1 (fun _ => (1 : ZMod 7)) = {0, 1} := by
  have key : ∀ x : ZMod 7,
      (x ∈ S7 ∧ ∀ j : Fin 1, ∃ z ∈ S7, (1 : ZMod 7) + x = z + z)
        ↔ x ∈ ({0, 1} : Finset (ZMod 7)) := by decide
  ext x
  simp only [Sub38ExtensionEnergy.mem_extSet38_iff,
    Sub31ZModConfig.midpointGoodPred]
  exact key x

theorem E2_484 : Sub38ExtensionEnergy.extSet38 S7 1 (fun _ => (2 : ZMod 7)) = {0, 2} := by
  have key : ∀ x : ZMod 7,
      (x ∈ S7 ∧ ∀ j : Fin 1, ∃ z ∈ S7, (2 : ZMod 7) + x = z + z)
        ↔ x ∈ ({0, 2} : Finset (ZMod 7)) := by decide
  ext x
  simp only [Sub38ExtensionEnergy.mem_extSet38_iff,
    Sub31ZModConfig.midpointGoodPred]
  exact key x

theorem E4_484 : Sub38ExtensionEnergy.extSet38 S7 1 (fun _ => (4 : ZMod 7)) = {0, 4} := by
  have key : ∀ x : ZMod 7,
      (x ∈ S7 ∧ ∀ j : Fin 1, ∃ z ∈ S7, (4 : ZMod 7) + x = z + z)
        ↔ x ∈ ({0, 4} : Finset (ZMod 7)) := by decide
  ext x
  simp only [Sub38ExtensionEnergy.mem_extSet38_iff,
    Sub31ZModConfig.midpointGoodPred]
  exact key x

theorem sum_S7_484 (g : ZMod 7 → ℝ) :
    (∑ a ∈ S7, g a) = g 0 + g 1 + g 2 + g 4 := by
  show (∑ a ∈ ({0, 1, 2, 4} : Finset (ZMod 7)), g a) = g 0 + g 1 + g 2 + g 4
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `F₁(S7) = 10` (`|E_0|+|E_1|+|E_2|+|E_4| = 4+2+2+2`). -/
theorem F1_S7_484 : Sub231WeakFibre.Fmass231 S7 1 S7 = 10 := by
  have hc01 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (ZMod 7)).card = 2 := by decide
  have hc04 : ({0, 4} : Finset (ZMod 7)).card = 2 := by decide
  rw [Sub231WeakFibre.Fmass231,
    Sub247Pairstep.sum_GT1_eq_sum_U247 (Finset.Subset.refl S7), sum_S7_484,
    E0_484, E1_484, E2_484, E4_484, card_S7_484, hc01, hc02, hc04]
  norm_num

theorem pairSet_filter_S7_484 :
    ((S7 ×ˢ S7).filter (fun q => q.1 + q.2
      ∈ Sub38ExtensionEnergy.twoS38 S7))
      = {(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (2, 0), (2, 2),
          (4, 0), (4, 4)} := by
  have key : ∀ p : ZMod 7 × ZMod 7,
      (p ∈ S7 ×ˢ S7 ∧ p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
        ↔ p ∈ ({(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (2, 0),
            (2, 2), (4, 0), (4, 4)} : Finset (ZMod 7 × ZMod 7)) := by decide
  ext p
  simp only [Finset.mem_filter]
  exact key p

theorem pairSet_S7_484 : Sub241cPairstep.pairSet241c S7 S7 = 10 := by
  have hcard : ({(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (2, 0),
      (2, 2), (4, 0), (4, 4)} : Finset (ZMod 7 × ZMod 7)).card = 10 := by
    decide
  rw [Sub241cPairstep.pairSet241c, pairSet_filter_S7_484, hcard]
  norm_num

theorem pairSet_01_484 : Sub241cPairstep.pairSet241c S7 {0, 1} = 4 := by
  have hc : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
  have h : (({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
      = ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)) := by
    have key : ∀ p : ZMod 7 × ZMod 7,
        (p ∈ ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))
          ∧ p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
          ↔ p ∈ ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)) := by
      decide
    ext p
    simp only [Finset.mem_filter]
    exact key p
  rw [Sub241cPairstep.pairSet241c, h, Finset.card_product, hc]
  norm_num

theorem pairSet_02_484 : Sub241cPairstep.pairSet241c S7 {0, 2} = 4 := by
  have hc : ({0, 2} : Finset (ZMod 7)).card = 2 := by decide
  have h : (({0, 2} : Finset (ZMod 7)) ×ˢ ({0, 2} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
      = ({0, 2} : Finset (ZMod 7)) ×ˢ ({0, 2} : Finset (ZMod 7)) := by
    have key : ∀ p : ZMod 7 × ZMod 7,
        (p ∈ ({0, 2} : Finset (ZMod 7)) ×ˢ ({0, 2} : Finset (ZMod 7))
          ∧ p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
          ↔ p ∈ ({0, 2} : Finset (ZMod 7)) ×ˢ ({0, 2} : Finset (ZMod 7)) := by
      decide
    ext p
    simp only [Finset.mem_filter]
    exact key p
  rw [Sub241cPairstep.pairSet241c, h, Finset.card_product, hc]
  norm_num

theorem pairSet_04_484 : Sub241cPairstep.pairSet241c S7 {0, 4} = 4 := by
  have hc : ({0, 4} : Finset (ZMod 7)).card = 2 := by decide
  have h : (({0, 4} : Finset (ZMod 7)) ×ˢ ({0, 4} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
      = ({0, 4} : Finset (ZMod 7)) ×ˢ ({0, 4} : Finset (ZMod 7)) := by
    have key : ∀ p : ZMod 7 × ZMod 7,
        (p ∈ ({0, 4} : Finset (ZMod 7)) ×ˢ ({0, 4} : Finset (ZMod 7))
          ∧ p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S7)
          ↔ p ∈ ({0, 4} : Finset (ZMod 7)) ×ˢ ({0, 4} : Finset (ZMod 7)) := by
      decide
    ext p
    simp only [Finset.mem_filter]
    exact key p
  rw [Sub241cPairstep.pairSet241c, h, Finset.card_product, hc]
  norm_num

/-- The `D2` sum at `k = 1`, `U = S7`: `22 = 10+4+4+4`. -/
theorem D2_S7_484 :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S7) 1).filter
        (fun y => ∀ j, y j ∈ S7),
      Sub241cPairstep.pairSet241c S7
        (Sub38ExtensionEnergy.extSet38 S7 1 y ∩ S7)) = 22 := by
  have hi01 : ({0, 1} : Finset (ZMod 7)) ∩ S7 = {0, 1} := by decide
  have hi02 : ({0, 2} : Finset (ZMod 7)) ∩ S7 = {0, 2} := by decide
  have hi04 : ({0, 4} : Finset (ZMod 7)) ∩ S7 = {0, 4} := by decide
  rw [Sub247Pairstep.sum_GT1_eq_sum_U247 (Finset.Subset.refl S7), sum_S7_484,
    E0_484, E1_484, E2_484, E4_484, Finset.inter_self, hi01, hi02, hi04,
    pairSet_S7_484, pairSet_01_484, pairSet_02_484, pairSet_04_484]
  norm_num

/-- **`GapFibre247` is false for `S7 ⊆ ZMod 7` at `kf = 2`**: the pair
`p = (0,0)` is good and gap (`midRep(T_p) = 10 > 4 = |S7|`), and at
`k = 1` the `D2` inequality reads `10·10 ≤ 4·22`, i.e. `100 ≤ 88`. -/
theorem not_gapFibre_S7_484 : ¬ Sub247Pairstep.GapFibre247 (kf := 2) S7 := by
  intro hGap
  have hp : ((0, 0) : ZMod 7 × ZMod 7) ∈ (S7 ×ˢ S7).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S7) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨by decide, by decide⟩, ?_⟩
    show (0 : ZMod 7) + (0 : ZMod 7)
      ∈ Sub38ExtensionEnergy.twoS38 S7
    rw [twoS_S7_484]
    decide
  have hgap : (S7.card : ℝ)
      < Sub44Propagation.midRepSum44 (Sub225Q1Clique.Tfin225 S7 0 0) := by
    rw [Tfin_00_484, midRep_S7_484, card_S7_484]
    norm_num
  have h := hGap (0, 0) hp 1 le_rfl (by norm_num) hgap
  dsimp only at h
  rw [Tfin_00_484, midRep_S7_484, F1_S7_484, D2_S7_484, card_S7_484] at h
  norm_num at h

/-! ## §7. What Sub490 actually needs (verbatim specs) -/

/-- **Sub490's package, verbatim** (`GapScaleHNum1_483`, Sub490:498-503):
at every produced tuple, `GapFibre247` (loss `1`) ∧ `FirstMoment247 C`
∧ `HNum1_483 C`. This — not a gap-pair counting bound — is what
`exists_C_kf0_weightedAt483` consumes (plus unconditional
`KMInput230le265 C` from Sub412 and the `exists_kf0_scale237` budget).
`GapFibre247` itself (Sub490 `gapFibre247_spec483`, Sub247:341-351) is
the per-pair `D2` inequality at gap pairs for all `1 ≤ k < kf`, loss
exactly `1`. -/
theorem gapScaleHNum1_spec484 (C : ℝ) (kf : ℕ) :
    Sub490Weighted.GapScaleHNum1_483 C kf ↔
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
          X Y Y0 Xp X'' d f →
        Sub247Pairstep.GapFibre247 (kf := kf) (X''.image f)
          ∧ Sub247Pairstep.FirstMoment247 (C := C) (kf := kf)
              (X''.image f)
          ∧ Sub490Weighted.HNum1_483 (kf := kf) C (X''.image f) :=
  Iff.rfl

/-- **Sub490's eventual theorem, verbatim**
(`exists_C_kf0_weightedAt483`, Sub490:573-580): `∃ C > 0` with
`KMInput230le265 C` and `kf0` such that the package above at
`kf ≥ kf0` gives `WeightedAt kf`. Our §4 replaces the package by the
single `YTransfer253 ((Dd)^198)` hypothesis (no KM, no
`FirstMoment247`, no `HNum1_483`, no loss-`1` `GapFibre247`). -/
theorem exists_C_kf0_weightedAt483_spec484 :
    ∃ C : ℝ, ∃ kf0 : ℕ, 0 < C
      ∧ Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C ∧
      ∀ kf : ℕ, kf0 ≤ kf → Sub490Weighted.GapScaleHNum1_483 C kf →
        Erdos787Analytic.Sub366Bridge.WeightedAt kf :=
  Sub490Weighted.exists_C_kf0_weightedAt483

end Erdos787Analytic.Sub497Hno

#print axioms Erdos787Analytic.Sub497Hno.hno_on_X''484
#print axioms Erdos787Analytic.Sub497Hno.yPair_lower484
#print axioms Erdos787Analytic.Sub497Hno.add_eq_of_map_add_eq484
#print axioms Erdos787Analytic.Sub497Hno.yPair_not_good484
#print axioms Erdos787Analytic.Sub497Hno.yPair_add_goodPair_le484
#print axioms Erdos787Analytic.Sub497Hno.complete_empty484
#print axioms Erdos787Analytic.Sub497Hno.gap_inclusion_false484
#print axioms Erdos787Analytic.Sub497Hno.goodCount_lower_of_inclusion484
#print axioms Erdos787Analytic.Sub497Hno.avgPairWeak484_of_yTransfer
#print axioms Erdos787Analytic.Sub497Hno.weightedAt484_of_yTransfer
#print axioms Erdos787Analytic.Sub497Hno.exists_kf0_weightedAt484
#print axioms Erdos787Analytic.Sub497Hno.hlogJ484_of_Dd
#print axioms Erdos787Analytic.Sub497Hno.powers3_obstruction484
#print axioms Erdos787Analytic.Sub497Hno.hno_tautology484
#print axioms Erdos787Analytic.Sub497Hno.not_gapFibre_S7_484
#print axioms Erdos787Analytic.Sub497Hno.gapScaleHNum1_spec484
#print axioms Erdos787Analytic.Sub497Hno.exists_C_kf0_weightedAt483_spec484
