import Erdos787Analytic.Sub565Weighteddef
import Erdos787Analytic.Sub563Endpoint
import Erdos787Analytic.Sub426Window425
import Erdos787Analytic.Sub414WeightedRge2
import Erdos787Analytic.Sub535Dens490km
import Erdos787Analytic.Sub503Transfer

/-! # Sub568 greedy — the bad-clique lemma, its ℤ transfer, and the
precise missing estimate for `ResidualRows`.

Scratch: RootFilter568 definitions (`K, frac, cut, G, countRow, largeRows,
rowShare, score, sparse, ResidualRows`) are replicated verbatim below so
this file is self-contained against the tree.  What is new:

* §1 `greedy_badClique`: greedy independent set in the *good* graph on
  `E` (edges = compatible pairs) is a bad clique; size `≥ |B|/(T+1)`.
* §2 `exists_badClique_fibre`: in an extension fibre `E_y` with
  `rowShare ≤ 1/2`, a bad clique of size `≥ k` exists.
* §3 `no_goodTuple_k`: a distinct-entry good tuple of length `k` in
  `S = X''.image f` is impossible at a produced tuple (hno + diag).
* §4 `badClique_lifts`: bad cliques transfer to `ℤ` (pair sums miss
  every double of `X''`).
* §5 `shift_loss568`, `fibre_periodic_empty`: periodic fibres are empty
  (RootBoundary568, reproduced).
* §6 `badClique_consistent568`: finite countermodel — a bad clique of
  size `k` together with diag + hno is *consistent*, so §1–§4 do **not**
  close `ResidualRows`.  Simultaneous translates are essential.
* §7 `SparseScoreLower` / `ExtensionAlternative`: the precise missing
  additive estimate, and the reduction `ResidualRows` from it.

No assembly wrapper beyond §7's short reduction is claimed. -/
open Erdos787Analytic Erdos787Analytic.Sub565Weighteddef
open Erdos787Analytic.Sub31ZModConfig Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation Erdos787Analytic.Sub57FinalAssembly
open Erdos787Analytic.Sub233Assembly Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub426Window425
open Classical

namespace Erdos787Analytic.Sub568Greedy
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Greedy bad clique (general finite graph) -/

section GreedyGeneral
variable {α : Type*} [DecidableEq α] {good : α → α → Prop} [DecidableRel good]

theorem greedy_badClique_aux (T : ℕ) :
    ∀ (n : ℕ) (E B : Finset α), B.card = n → B ⊆ E →
      (∀ a ∈ E, good a a) → (∀ a b, good a b ↔ good b a) →
      (∀ a ∈ B, (E.filter (good a)).card ≤ T) →
      ∃ U ⊆ B, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ good a b) ∧
        B.card ≤ (T + 1) * U.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E B hcard hBE hdiag hsymm hdeg
    by_cases hB0 : B.Nonempty
    · obtain ⟨a, haB⟩ := hB0
      classical
      set B' := B.filter (fun b => b ≠ a ∧ ¬ good a b) with hB'def
      have hB'sub : B' ⊆ B := Finset.filter_subset _ _
      have haB' : a ∉ B' := by simp [B']
      have hcardlt : B'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hB'sub, fun h => haB' (by rw [h]; exact haB)⟩)
      obtain ⟨U', hU'sub, hclique', hcard'⟩ := ih B'.card hcardlt E B' rfl
        (hB'sub.trans hBE) hdiag hsymm (fun b hb => hdeg b (hB'sub hb))
      have hcompl : (B.filter (fun b => ¬ (b ≠ a ∧ ¬ good a b))).card ≤ T := by
        apply le_trans _ (hdeg a haB)
        apply Finset.card_le_card
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        obtain ⟨hbB, hbnot⟩ := hb
        refine ⟨hBE hbB, ?_⟩
        by_cases hba : b = a
        · rw [hba]; exact hdiag a (hBE haB)
        · by_contra hg; exact hbnot ⟨hba, hg⟩
      have hcardEq := Finset.card_filter_add_card_filter_not (s := B)
        (p := fun b => b ≠ a ∧ ¬ good a b)
      rw [← hB'def] at hcardEq
      refine ⟨insert a U', Finset.insert_subset haB (hU'sub.trans hB'sub), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxU' <;> rcases hy with rfl | hyU'
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hU'sub hyU')).2.2
        · exact fun hg => (Finset.mem_filter.mp (hU'sub hxU')).2.2 ((hsymm x y).mp hg)
        · exact hclique' x hxU' y hyU' hxy
      · have haU' : a ∉ U' := fun h => haB' (hU'sub h)
        have hcardU : (insert a U').card = U'.card + 1 := Finset.card_insert_of_notMem haU'
        have hsum : B.card = B'.card + (B.filter (fun b => ¬ (b ≠ a ∧ ¬ good a b))).card :=
          hcardEq.symm
        calc B.card = B'.card + (B.filter (fun b => ¬ (b ≠ a ∧ ¬ good a b))).card := hsum
          _ ≤ (T + 1) * U'.card + T := Nat.add_le_add hcard' hcompl
          _ ≤ (T + 1) * (insert a U').card := by
              rw [hcardU, Nat.mul_succ]; omega
    · have hBeq : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0
      subst hBeq
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩

theorem greedy_badClique (T : ℕ) (E B : Finset α) (hBE : B ⊆ E)
    (hdiag : ∀ a ∈ E, good a a) (hsymm : ∀ a b, good a b ↔ good b a)
    (hdeg : ∀ a ∈ B, (E.filter (good a)).card ≤ T) :
    ∃ U ⊆ B, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ good a b) ∧
      B.card ≤ (T + 1) * U.card :=
  greedy_badClique_aux T B.card E B rfl hBE hdiag hsymm hdeg

end GreedyGeneral

/-! ## §2. RootFilter568 definitions (replicated verbatim) and the
fibre bad-clique corollary -/

variable {k N r : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N} {C : ℝ}

def K (k : ℕ) := 8 * Real.exp (363 * (k:ℝ))
def frac (k : ℕ) := Real.exp (-(121 * (k:ℝ)))
def cut (k : ℕ) (S : Finset (ZMod N)) := tau44 (tau1Canon S) (K k)
def G (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) := goodPrefixes S (cut k S) r

theorem kpos (k : ℕ) : 0 < K k := by unfold K; positivity

def countRow (S : Finset (ZMod N)) (y : Fin r → ZMod N) (a : ZMod N) : ℝ :=
  ((extSet38 S r y).filter (fun b => ∃ z ∈ S, a + b = z + z)).card

def rows (k : ℕ) (S : Finset (ZMod N)) (y : Fin r → ZMod N) :=
  (extSet38 S r y).filter fun a => frac k * e S y ≤ countRow S y a

def largeRows (k : ℕ) (S : Finset (ZMod N)) (y : Fin r → ZMod N) :=
  (extSet38 S r y).filter fun a => frac k * cut k S r ≤ countRow S y a

def rowShare (k : ℕ) (S : Finset (ZMod N)) (y : Fin r → ZMod N) : ℝ :=
  ((largeRows k S y).card : ℝ) / e S y

def score (C : ℝ) (k : ℕ) (S : Finset (ZMod N)) (y : Fin r → ZMod N) : ℝ :=
  max (rowShare k S y)
    (L C (Real.log (2 * (N:ℝ) / e S y)) * e S y / (frac k * cut k S r))

def sparse (C : ℝ) (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  (G k S r).filter (fun y =>
    Real.exp ((k:ℝ)^13/4096) ≤ e S y ∧
    (S.card:ℝ) / (2*K k)^r ≤ e S y ∧
    242*(k:ℝ) < C * (Real.log (2*(N:ℝ) / e S y))^12 ∧
    ((rows k S y).card:ℝ) < frac k * e S y)

theorem exists_badClique_fibre (hs : 0 < S.card) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (y : Fin r → ZMod N) (hy : y ∈ G k S r) (hrow : rowShare k S y ≤ 1 / 2)
    (hρτ : (1:ℝ) ≤ frac k * cut k S r) :
    ∃ U ⊆ extSet38 S r y, k ≤ U.card ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ ∃ z ∈ S, a + b = z + z := by
  classical
  have hfpos : 0 < frac k := Real.exp_pos _
  have htτ : 0 < cut k S r := tau44_pos (tau1Canon_pos hs) (kpos _) _
  have heτ : cut k S r ≤ e S y := tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
  have hepos : 0 < e S y := htτ.trans_le heτ
  set E := extSet38 S r y with hEdef
  set T := ⌊frac k * cut k S r⌋₊ with hTdef
  set B := E.filter (fun a => countRow S y a < frac k * cut k S r) with hBdef
  have hBsub : B ⊆ E := Finset.filter_subset _ _
  have hdiagE : ∀ a ∈ E, ∃ z ∈ S, a + a = z + z :=
    fun a ha => ⟨a, (extSet38_subset _ _ _) ha, rfl⟩
  have hsymm : ∀ a b : ZMod N, (∃ z ∈ S, a + b = z + z) ↔ (∃ z ∈ S, b + a = z + z) :=
    fun a b => by
      constructor <;> rintro ⟨z, hz, h⟩ <;> exact ⟨z, hz, by rw [add_comm]; exact h⟩
  have hdegB : ∀ a ∈ B, (E.filter (fun b => ∃ z ∈ S, a + b = z + z)).card ≤ T := by
    intro a ha
    have haB : countRow S y a < frac k * cut k S r := by
      rw [hBdef] at ha; exact (Finset.mem_filter.mp ha).2
    have hcast : ((E.filter (fun b => ∃ z ∈ S, a + b = z + z)).card : ℝ)
        = countRow S y a := rfl
    have hle : ((E.filter (fun b => ∃ z ∈ S, a + b = z + z)).card : ℝ)
        ≤ frac k * cut k S r := by rw [hcast]; exact haB.le
    exact Nat.le_floor hle
  obtain ⟨U, hUB, hclique, hcardB⟩ := greedy_badClique T E B hBsub hdiagE hsymm hdegB
  have hlarge : ((largeRows k S y).card : ℝ) ≤ e S y / 2 := by
    have h := (div_le_iff₀ hepos).mp hrow
    linarith [h]
  have hBeq : B = E.filter (fun a => ¬ (frac k * cut k S r ≤ countRow S y a)) := by
    ext a
    constructor
    · intro h
      rw [hBdef] at h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, not_le.mpr h2⟩
    · intro h
      rw [hBdef]
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, not_le.mp h2⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun a => frac k * cut k S r ≤ countRow S y a)
  have hsumR : (B.card : ℝ) + ((largeRows k S y).card : ℝ) = e S y := by
    have hlr : largeRows k S y
        = E.filter (fun a => frac k * cut k S r ≤ countRow S y a) := rfl
    rw [← hBeq, ← hlr] at hsum
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum
    push_cast at h
    have heE : e S y = ((E.card : ℝ)) := rfl
    rw [heE]
    linarith [h]
  have hBge : cut k S r / 2 ≤ (B.card : ℝ) := by linarith [hsumR, hlarge, heτ]
  have hTle : (T : ℝ) ≤ frac k * cut k S r :=
    Nat.floor_le (mul_nonneg hfpos.le htτ.le)
  have hbound : (B.card : ℝ) ≤ (frac k * cut k S r + 1) * (U.card : ℝ) := by
    have hcast : (B.card : ℝ) ≤ ((T + 1) * U.card : ℕ) := by exact_mod_cast hcardB
    push_cast at hcast
    refine hcast.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    linarith [hTle]
  have hUge : (1:ℝ) / (4 * frac k) ≤ (U.card : ℝ) := by
    have hpos1 : (0:ℝ) < frac k * cut k S r + 1 := by
      have := mul_pos hfpos htτ; linarith
    have hstep1 : (cut k S r / 2) / (frac k * cut k S r + 1) ≤ (U.card : ℝ) :=
      (div_le_iff₀ hpos1).mpr (by rw [mul_comm]; linarith [hBge, hbound])
    have hstep2 : (1:ℝ) / (4 * frac k) ≤ (cut k S r / 2) / (frac k * cut k S r + 1) :=
      (div_le_div_iff₀ (mul_pos (by norm_num) hfpos) hpos1).mpr (by nlinarith [hρτ])
    exact hstep2.trans hstep1
  have hkU : (k : ℝ) ≤ (U.card : ℝ) := by
    have hkR : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp121 : (1:ℝ) / (4 * frac k) = Real.exp (121 * (k:ℝ)) / 4 := by
      rw [frac, Real.exp_neg, one_div, mul_inv_rev, inv_inv]; ring
    have hkle : (k : ℝ) ≤ Real.exp (121 * (k:ℝ)) / 4 := by
      linarith [Real.add_one_le_exp (121 * (k:ℝ)), hkR, show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k]
    rw [hexp121] at hUge
    linarith [hkle, hUge]
  exact ⟨U, hUB.trans hBsub, by exact_mod_cast hkU, hclique⟩

/-! ## §3. The production constraint in usable form: no distinct-entry
good tuple of length `k` -/

theorem no_goodTuple_k
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f)
    {z : Fin k → ZMod N} (hzS : ∀ i, z i ∈ Xpp.image f)
    (hinj : Function.Injective z)
    (hgood : ∀ i j, i ≠ j → ∃ w ∈ Xpp.image f, z i + z j = w + w) : False := by
  classical
  obtain ⟨hthr, _, _, _, hXpw, _, hdiag, _, _, hXXp, _, hfiso, _, _, _, _⟩ := ht
  obtain ⟨_, _, _, _, _, hhno, _, _, _, _, _⟩ := hthr
  have hXX : Xpp ⊆ X := fun a ha => (Finset.mem_inter.mp (hXpw (hXXp ha))).2
  choose γ hγmem hγeq using (fun i => Finset.mem_image.mp (hzS i))
  have hinjγ : Function.Injective γ := by
    intro i j hij
    apply hinj
    calc z i = f (γ i) := (hγeq i).symm
      _ = f (γ j) := congrArg f hij
      _ = z j := hγeq j
  set Kfin := Finset.univ.image γ with hKdef
  have hKcard : Kfin.card = k := by
    rw [hKdef, Finset.card_image_of_injective _ hinjγ, Finset.card_univ, Fintype.card_fin]
  have hKsub : Kfin ⊆ X := by
    intro a ha
    rw [hKdef, Finset.mem_image] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact hXX (hγmem i)
  obtain ⟨a, haK, b, hbK, hab, habsum⟩ := hhno Kfin hKsub hKcard
  rw [hKdef, Finset.mem_image] at haK hbK
  obtain ⟨i, _, rfl⟩ := haK
  obtain ⟨j, _, rfl⟩ := hbK
  have hij : i ≠ j := fun h => hab (congrArg γ h)
  obtain ⟨w, hwS, hw⟩ := hgood i j hij
  obtain ⟨δ, hδmem, hδeq⟩ := Finset.mem_image.mp hwS
  have hff : f (γ i) + f (γ j) = f δ + f δ := by rw [hγeq i, hγeq j, hw, hδeq]
  have hsum : γ i + γ j = δ + δ :=
    (Erdos787Analytic.Sub503Transfer.midpoint_iff486 hfiso (hγmem i) (hγmem j) hδmem).mp hff
  have hδY : δ + δ ∈ Y := by rw [← hsum]; exact habsum
  exact hdiag δ (hXXp hδmem) hδY

/-! ## §4. Bad cliques transfer to `ℤ` -/

theorem badClique_lifts
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f)
    {y : Fin r → ZMod N} {U : Finset (ZMod N)}
    (hU : U ⊆ extSet38 (Xpp.image f) r y)
    (hbad : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ ∃ z ∈ Xpp.image f, a + b = z + z) :
    ∃ Ū ⊆ Xpp, Ū.card = U.card ∧
      ∀ α ∈ Ū, ∀ β ∈ Ū, ∀ γ ∈ Xpp, α ≠ β → α + β ≠ γ + γ := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfiso, _, _, _, _⟩ := ht
  have hinjX : ∀ a ∈ Xpp, ∀ b ∈ Xpp, f a = f b → a = b := by
    intro a ha b hb h
    have h1 : f a + f b = f a + f a := by rw [h]
    have h2 := (Erdos787Analytic.Sub503Transfer.midpoint_iff486 hfiso ha hb ha).mp h1
    omega
  set Ū := Xpp.filter (fun α => f α ∈ U) with hŪdef
  have hŪsub : Ū ⊆ Xpp := Finset.filter_subset _ _
  have himg : Ū.image f = U := by
    apply Finset.Subset.antisymm
    · intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨α, hα, rfl⟩ := hw
      exact (Finset.mem_filter.mp hα).2
    · intro w hw
      have hwS : w ∈ Xpp.image f :=
        (extSet38_subset _ _ _) (hU hw)
      obtain ⟨α, hαmem, hαeq⟩ := Finset.mem_image.mp hwS
      rw [Finset.mem_image]
      refine ⟨α, Finset.mem_filter.mpr ⟨hαmem, ?_⟩, hαeq⟩
      rw [hαeq]; exact hw
  have hinjŪ : Set.InjOn f ↑Ū := by
    intro a ha b hb h
    exact hinjX a (hŪsub (Finset.mem_coe.mp ha)) b (hŪsub (Finset.mem_coe.mp hb)) h
  refine ⟨Ū, hŪsub, ?_, ?_⟩
  · calc Ū.card = (Ū.image f).card := (Finset.card_image_of_injOn hinjŪ).symm
      _ = U.card := by rw [himg]
  · intro α hα β hβ γ hγ hαβ hsum
    have hαU : f α ∈ U := (Finset.mem_filter.mp hα).2
    have hβU : f β ∈ U := (Finset.mem_filter.mp hβ).2
    have hαX : α ∈ Xpp := hŪsub hα
    have hβX : β ∈ Xpp := hŪsub hβ
    have hff : f α + f β = f γ + f γ :=
      (Erdos787Analytic.Sub503Transfer.midpoint_iff486 hfiso hαX hβX hγ).mpr hsum
    exact hbad (f α) hαU (f β) hβU
      (fun h => hαβ (hinjX α hαX β hβX h))
      ⟨f γ, Finset.mem_image.mpr ⟨γ, hγ, rfl⟩, hff⟩

/-! ## §5. Shift loss (RootBoundary568, reproduced) and periodic fibres -/

def boundary568 (A : Finset (ZMod N)) (v : ZMod N) :=
  A.filter fun x => x + v ∉ A

theorem shift_loss568
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f)
    {v : ZMod N} {A : Finset (ZMod N)} (hA : A ⊆ Xpp.image f) (hv : v ≠ 0) :
    A.card ≤ (2 * k - 1) * (boundary568 A v).card := by
  classical
  have hfiso := ht.2.2.2.2.2.2.2.2.2.2.2.1
  have hcover : A ⊆ ((boundary568 A v) ×ˢ Finset.range (2 * k - 1)).image
      (fun p => p.1 - p.2 • v) := by
    intro x hx
    by_contra hn
    apply Sub535Dens490km.false_of_zmodAP492 ht hfiso (a := x) hv
    intro j hj
    apply hA
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      have h := ih (by omega)
      rw [succ_nsmul, ← add_assoc]
      by_contra ho
      apply hn
      refine Finset.mem_image.mpr ⟨(x + j • v, j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨h, ho⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact add_sub_cancel_right x (j • v)
  have hl := (Finset.card_le_card hcover).trans Finset.card_image_le
  rwa [Finset.card_product, Finset.card_range, mul_comm] at hl

theorem fibre_periodic_empty
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f)
    {v : ZMod N} (hv : v ≠ 0) {y : Fin r → ZMod N}
    (hper : ∀ a ∈ extSet38 (Xpp.image f) r y, a + v ∈ extSet38 (Xpp.image f) r y) :
    (extSet38 (Xpp.image f) r y).card = 0 := by
  have hb : boundary568 (extSet38 (Xpp.image f) r y) v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact (Finset.mem_filter.mp ha).2 (hper a (Finset.mem_filter.mp ha).1)
  have h := shift_loss568 (A := extSet38 (Xpp.image f) r y) ht (extSet38_subset _ _ _) hv
  rw [hb] at h
  simp only [Finset.card_empty, mul_zero] at h
  exact Nat.eq_zero_of_le_zero h

/-! ## §6. Countermodel: a bad clique + diag + hno is consistent.
So §§1–4 alone cannot close `ResidualRows`; the simultaneous
translate structure (or the previous-level/Mean hypotheses) is essential. -/

theorem badClique_consistent568 :
    ∃ X'' Y : Finset ℤ, X'' ⊆ Y ∧ (∀ a ∈ X'', a + a ∉ Y) ∧
      (∀ K ⊆ X'', K.card = 3 →
        ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
      ∃ U ⊆ X'', U.card = 3 ∧
        ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ z ∈ X'', a + b ≠ z + z := by
  refine ⟨{3, 5, 9}, {3, 5, 8, 9}, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · intro K hsub hcard
    have hK : K = {3, 5, 9} := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard]; decide
    subst hK
    exact ⟨3, by simp, 5, by simp, by norm_num, by decide⟩
  · refine ⟨{3, 5, 9}, Finset.Subset.refl _, by decide, ?_⟩
    intro a ha b hb hab z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hz
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> omega

/-! ## §7. The precise missing estimate and the reduction -/

def ResidualRows (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f →
    ∀ r : ℕ, 1 ≤ r → r < k →
    (∀ i : ℕ, 1 ≤ i → i < r → Level (Xpp.image f) (K k) i) →
    363 * (k:ℝ) * (r:ℝ) < H C k (r+1) →
    (∀ h : ℝ, h + C * h^12 ≤ 363 * (k:ℝ) * (r:ℝ) → ¬ Mean (Xpp.image f) r h) →
    Real.exp ((k:ℝ)^13/4096) ≤ cut k (Xpp.image f) r →
    (1-frac k) * ((G k (Xpp.image f) r).card:ℝ) <
        ((sparse C k (Xpp.image f) r).card:ℝ) →
    frac k^2 / 8 * ((G k (Xpp.image f) r).card:ℝ) ≤
      ∑ y ∈ G k (Xpp.image f) r, score C k (Xpp.image f) y

/-- **The genuine missing additive inequality.**  Pointwise on sparse
prefixes at a first unresolved level.  The alternative in
`ExtensionAlternative` below is impossible by `no_goodTuple_k`, so
this is exactly the content that simultaneous-translate + `shift_loss`
+ hno must supply; `exists_badClique_fibre` alone does not (see
`badClique_consistent568`). -/
def SparseScoreLower (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f →
    ∀ r : ℕ, 1 ≤ r → r < k →
    (∀ i : ℕ, 1 ≤ i → i < r → Level (Xpp.image f) (K k) i) →
    363 * (k:ℝ) * (r:ℝ) < H C k (r+1) →
    (∀ h : ℝ, h + C * h^12 ≤ 363 * (k:ℝ) * (r:ℝ) → ¬ Mean (Xpp.image f) r h) →
    Real.exp ((k:ℝ)^13/4096) ≤ cut k (Xpp.image f) r →
    (1-frac k) * ((G k (Xpp.image f) r).card:ℝ) <
        ((sparse C k (Xpp.image f) r).card:ℝ) →
    ∀ y ∈ sparse C k (Xpp.image f) r,
      (frac k)^2 / 4 ≤ score C k (Xpp.image f) y

/-- The extension alternative: a distinct-entry good tuple of length
`k` extending `y`.  Impossible at produced tuples by `no_goodTuple_k`;
listed to make explicit where the no-`k`-set constraint enters. -/
def ExtensionAlternative (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp Xpp d f →
    ∀ r : ℕ, 1 ≤ r → ∀ hrk : r < k,
    (∀ i : ℕ, 1 ≤ i → i < r → Level (Xpp.image f) (K k) i) →
    363 * (k:ℝ) * (r:ℝ) < H C k (r+1) →
    (∀ h : ℝ, h + C * h^12 ≤ 363 * (k:ℝ) * (r:ℝ) → ¬ Mean (Xpp.image f) r h) →
    Real.exp ((k:ℝ)^13/4096) ≤ cut k (Xpp.image f) r →
    (1-frac k) * ((G k (Xpp.image f) r).card:ℝ) <
        ((sparse C k (Xpp.image f) r).card:ℝ) →
    ∀ y ∈ sparse C k (Xpp.image f) r,
      (frac k)^2 / 4 ≤ score C k (Xpp.image f) y ∨
      ∃ z : Fin k → ZMod N, (∀ i, z i ∈ Xpp.image f) ∧ Function.Injective z ∧
        (∀ i j, i ≠ j → ∃ w ∈ Xpp.image f, z i + z j = w + w) ∧
        (∀ i : Fin r, z (Fin.castLT i (i.2.trans hrk)) = y i)

theorem sparseScoreLower_of_extensionAlternative
    (hExt : ∀ k, ExtensionAlternative C k) (k : ℕ) : SparseScoreLower C k := by
  intro N _ X Y Y0 Xp Xpp d f ht r hr hrk hprev hbud hmean hcut hsparse y hy
  rcases hExt k ht r hr hrk hprev hbud hmean hcut hsparse y hy with h | h
  · exact h
  · obtain ⟨z, hzS, hinj, hgood, _⟩ := h
    exact False.elim (no_goodTuple_k ht hzS hinj hgood)

theorem residualRows_of_sparseScoreLower
    (hSSL : ∀ k, SparseScoreLower C k) (k : ℕ) : ResidualRows C k := by
  intro N _ X Y Y0 Xp Xpp d f ht r hr hrk hprev hbud hmean hcut hsparse
  have hfpos : 0 < frac k := Real.exp_pos _
  have hk1N : 1 ≤ k := by omega
  have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1N
  have hρle : frac k ≤ 1 / 2 := by
    have h121 : (121:ℝ) ≤ 121 * (k:ℝ) := by
      have := mul_le_mul_of_nonneg_left hk1 (show (0:ℝ) ≤ 121 by norm_num)
      linarith [this]
    have hexp : (2:ℝ) ≤ Real.exp 121 := by linarith [Real.add_one_le_exp (121:ℝ)]
    calc frac k = Real.exp (-(121 * (k:ℝ))) := rfl
      _ ≤ Real.exp (-121) := Real.exp_le_exp.mpr (by linarith [h121])
      _ = (Real.exp 121)⁻¹ := Real.exp_neg 121
      _ ≤ 1 / 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          linarith [hexp]
  have hscore_nonneg : ∀ y : Fin r → ZMod N, 0 ≤ score C k (Xpp.image f) y := by
    intro y
    apply le_trans _ (le_max_left _ _)
    apply div_nonneg (Nat.cast_nonneg _)
    show (0:ℝ) ≤ ((extSet38 (Xpp.image f) r y).card : ℝ)
    positivity
  have hsum_sparse : ((sparse C k (Xpp.image f) r).card : ℝ) * ((frac k)^2 / 4)
      ≤ ∑ y ∈ sparse C k (Xpp.image f) r, score C k (Xpp.image f) y := by
    calc ((sparse C k (Xpp.image f) r).card : ℝ) * ((frac k)^2 / 4)
        = ∑ _y ∈ sparse C k (Xpp.image f) r, (frac k)^2 / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun y hy =>
          hSSL k ht r hr hrk hprev hbud hmean hcut hsparse y hy
  have hsum_mono : (∑ y ∈ sparse C k (Xpp.image f) r, score C k (Xpp.image f) y)
      ≤ ∑ y ∈ G k (Xpp.image f) r, score C k (Xpp.image f) y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => hscore_nonneg y)
  have hρ2pos : (0:ℝ) < (frac k)^2 / 4 := by positivity
  have hsparse_mul : ((1 - frac k) * ((G k (Xpp.image f) r).card : ℝ)) * ((frac k)^2 / 4)
      < ((sparse C k (Xpp.image f) r).card : ℝ) * ((frac k)^2 / 4) :=
    mul_lt_mul_of_pos_right hsparse hρ2pos
  have hcoef : (0:ℝ) ≤ (frac k)^2 * (1 - 2 * frac k) * ((G k (Xpp.image f) r).card : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [hρle])) (Nat.cast_nonneg _)
  have hlt : (frac k)^2 / 8 * ((G k (Xpp.image f) r).card : ℝ)
      < ∑ y ∈ G k (Xpp.image f) r, score C k (Xpp.image f) y :=
    calc (frac k)^2 / 8 * ((G k (Xpp.image f) r).card : ℝ)
        ≤ ((1 - frac k) * ((G k (Xpp.image f) r).card : ℝ)) * ((frac k)^2 / 4) := by
          linarith [hcoef]
      _ < ((sparse C k (Xpp.image f) r).card : ℝ) * ((frac k)^2 / 4) := hsparse_mul
      _ ≤ ∑ y ∈ sparse C k (Xpp.image f) r, score C k (Xpp.image f) y := hsum_sparse
      _ ≤ ∑ y ∈ G k (Xpp.image f) r, score C k (Xpp.image f) y := hsum_mono
  exact hlt.le

#print axioms greedy_badClique
#print axioms exists_badClique_fibre
#print axioms no_goodTuple_k
#print axioms badClique_lifts
#print axioms shift_loss568
#print axioms fibre_periodic_empty
#print axioms badClique_consistent568
#print axioms residualRows_of_sparseScoreLower

end
end Erdos787Analytic.Sub568Greedy
