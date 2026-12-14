import Erdos787Analytic.BohrCovering

/-!
# Minimal interval covers and multiplicity

This module begins the formalization of Bourgain's covering argument
for the existence of regular Bohr dilates (Beker Lemma B.10): intervals
covering `[A, B]` are reduced to a minimal subcover, in which every
point lies in at most two intervals.  The alternating disjoint
subcollection and the telescope/product estimate are in the next part
of the argument.
-/

namespace Erdos787Analytic

open Finset List MeasureTheory

/-- A finset of closed intervals covers `[A, B]`. -/
def CoversIcc (s : Finset (ℝ × ℝ)) (A B : ℝ) : Prop :=
  ∀ x ∈ Set.Icc A B, ∃ p ∈ s, p.1 ≤ x ∧ x ≤ p.2

theorem coversIcc_erase_of_subset_union {s : Finset (ℝ × ℝ)} {A B : ℝ}
    {c a b : ℝ × ℝ} (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hsub : ∀ y : ℝ, c.1 ≤ y ∧ y ≤ c.2 →
      (a.1 ≤ y ∧ y ≤ a.2) ∨ (b.1 ≤ y ∧ y ≤ b.2))
    (hcov : CoversIcc s A B) : CoversIcc (s.erase c) A B := by
  intro x hx
  obtain ⟨p, hp, hp1, hp2⟩ := hcov x hx
  by_cases hpc : p = c
  · subst hpc
    rcases hsub x ⟨hp1, hp2⟩ with h | h
    · exact ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hca, ha⟩, h.1, h.2⟩
    · exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hcb, hb⟩, h.1, h.2⟩
  · exact ⟨p, Finset.mem_erase.mpr ⟨hpc, hp⟩, hp1, hp2⟩

theorem coversIcc_erase_of_not_mem {s : Finset (ℝ × ℝ)} {A B : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ s) (hcov : CoversIcc s A B)
    (hnot : ∀ x ∈ Set.Icc A B, ¬ (p.1 ≤ x ∧ x ≤ p.2)) :
    CoversIcc (s.erase p) A B := by
  intro x hx
  obtain ⟨q, hq, hq1, hq2⟩ := hcov x hx
  have hqp : q ≠ p := by
    intro h
    apply hnot x hx
    rw [← h]
    exact ⟨hq1, hq2⟩
  exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hq1, hq2⟩

/-- A finite cover of `[A, B]` by closed intervals has an
inclusion-minimal subcover. -/
theorem exists_minimal_cover : ∀ (n : ℕ) (s : Finset (ℝ × ℝ)), s.card = n →
    (∀ p ∈ s, p.1 ≤ p.2) → ∀ {A B : ℝ}, CoversIcc s A B →
      ∃ s' ⊆ s, CoversIcc s' A B ∧
        ∀ p ∈ s', ¬ CoversIcc (s'.erase p) A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro s hscard hvalid A B hcov
      by_cases hred : ∃ p ∈ s, CoversIcc (s.erase p) A B
      · obtain ⟨p, hp, hpcov⟩ := hred
        have hcardlt : (s.erase p).card < n := by
          rw [Finset.card_erase_of_mem hp, ← hscard]
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hp⟩
          omega
        obtain ⟨s', hs'sub, hcov', hmin'⟩ := ih (s.erase p).card hcardlt
          (s.erase p) rfl (fun q hq => hvalid q (Finset.mem_of_mem_erase hq)) hpcov
        exact ⟨s', hs'sub.trans (Finset.erase_subset p s), hcov', hmin'⟩
      · refine ⟨s, Subset.refl s, hcov, ?_⟩
        intro p hp hpcov
        exact hred ⟨p, hp, hpcov⟩

/-- In a minimal cover, no interval is contained in another. -/
theorem not_interval_subset_of_minimal {s : Finset (ℝ × ℝ)} {A B : ℝ}
    (hmin : ∀ p ∈ s, ¬ CoversIcc (s.erase p) A B)
    (hcov : CoversIcc s A B) {p q : ℝ × ℝ} (hp : p ∈ s) (hq : q ∈ s)
    (hne : p ≠ q) : ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) := by
  intro hsub
  apply hmin q hq
  refine coversIcc_erase_of_subset_union hq hp hp (Ne.symm hne) (Ne.symm hne) ?_ hcov
  intro y hy
  left
  constructor
  · linarith [hsub.1, hy.1]
  · linarith [hsub.2, hy.2]

/-- In a minimal cover, every interval meets `[A, B]`. -/
theorem interval_meets_of_minimal {s : Finset (ℝ × ℝ)} {A B : ℝ}
    (hmin : ∀ p ∈ s, ¬ CoversIcc (s.erase p) A B)
    (hcov : CoversIcc s A B) {p : ℝ × ℝ} (hp : p ∈ s) :
    p.1 ≤ B ∧ A ≤ p.2 := by
  by_contra hcon
  apply hmin p hp
  refine coversIcc_erase_of_not_mem hp hcov ?_
  intro x hx hxp
  by_cases h1 : p.1 ≤ B
  · have h2 : ¬ A ≤ p.2 := fun h => hcon ⟨h1, h⟩
    have h2' : p.2 < A := not_le.mp h2
    linarith [hxp.2, hx.1, h2']
  · have h1' : B < p.1 := not_le.mp h1
    linarith [hxp.1, hx.2, h1']

/-- Multiplicity bound for minimal covers: every point of `[A, B]` lies
in at most two intervals of a minimal cover. -/
theorem multiplicity_le_two_of_minimal {s : Finset (ℝ × ℝ)} {A B : ℝ}
    (hvalid : ∀ p ∈ s, p.1 ≤ p.2)
    (hmin : ∀ p ∈ s, ¬ CoversIcc (s.erase p) A B)
    (hcov : CoversIcc s A B) :
    ∀ x ∈ Set.Icc A B, (s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card ≤ 2 := by
  classical
  intro x hx
  by_contra hlt
  push_neg at hlt
  have hcard : 2 < (s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card := hlt
  obtain ⟨p1, hp1f, p2, hp2f, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card)
  have hp1s : p1 ∈ s := Finset.mem_of_mem_filter p1 hp1f
  have hp2s : p2 ∈ s := Finset.mem_of_mem_filter p2 hp2f
  have hcard2 : 1 < ((s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).erase p1).card := by
    rw [Finset.card_erase_of_mem hp1f]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard2
  obtain ⟨p3, hp3e, hp3ne⟩ : ∃ p3 ∈ (s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).erase p1,
      p3 ≠ p2 := by
    by_cases hu2 : u = p2
    · exact ⟨v, hv, fun h => huv (hu2.trans h.symm)⟩
    · exact ⟨u, hu, hu2⟩
  have hp3f : p3 ∈ s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2) :=
    Finset.mem_of_mem_erase hp3e
  have hp3s : p3 ∈ s := Finset.mem_of_mem_filter p3 hp3f
  have hp31 : p3 ≠ p1 := (Finset.mem_erase.mp hp3e).1
  have hp32 : p3 ≠ p2 := hp3ne
  set T : Finset (ℝ × ℝ) := {p1, p2, p3} with hTdef
  have hTcard : T.card = 3 := by
    rw [hTdef, Finset.card_insert_of_notMem (by simp [hp12, hp31.symm]),
      Finset.card_insert_of_notMem (by simp [hp32.symm]), Finset.card_singleton]
  have hTsub : ∀ p ∈ T, p ∈ s.filter (fun p => p.1 ≤ x ∧ x ≤ p.2) := by
    intro p hp
    rw [hTdef] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hp1f
    · exact hp2f
    · exact hp3f
  obtain ⟨a, haT, hale⟩ := Finset.exists_min_image T (fun p => p.1)
    ⟨p1, by simp [hTdef]⟩
  obtain ⟨b, hbT, hbge⟩ := Finset.exists_max_image T (fun p => p.2)
    ⟨p1, by simp [hTdef]⟩
  have haS : a ∈ s := Finset.mem_of_mem_filter a (hTsub a haT)
  have hbS : b ∈ s := Finset.mem_of_mem_filter b (hTsub b hbT)
  have hax : a.1 ≤ x ∧ x ≤ a.2 := (Finset.mem_filter.mp (hTsub a haT)).2
  have hbx : b.1 ≤ x ∧ x ≤ b.2 := (Finset.mem_filter.mp (hTsub b hbT)).2
  by_cases hab : a = b
  · -- The third interval is contained in `a`.
    obtain ⟨c, hcT, hca⟩ : ∃ c ∈ T, c ≠ a := by
      by_contra hc
      push_neg at hc
      have hsub : T ⊆ {a} := by
        intro p hp
        rw [Finset.mem_singleton]
        exact hc p hp
      have hcardle : T.card ≤ ({a} : Finset (ℝ × ℝ)).card :=
        Finset.card_le_card hsub
      rw [hTcard] at hcardle
      simp at hcardle
    have hcS : c ∈ s := Finset.mem_of_mem_filter c (hTsub c hcT)
    have hcx : c.1 ≤ x ∧ x ≤ c.2 := (Finset.mem_filter.mp (hTsub c hcT)).2
    have hcle : a.1 ≤ c.1 := hale c hcT
    have hcle2 : c.2 ≤ a.2 := by
      have h := hbge c hcT
      rw [← hab] at h
      exact h
    apply hmin c hcS
    refine coversIcc_erase_of_subset_union hcS haS haS hca hca ?_ hcov
    intro y hy
    left
    constructor
    · linarith [hcle, hy.1]
    · linarith [hcle2, hy.2]
  · -- The third interval is covered by the union of `a` and `b`.
    obtain ⟨c, hcT, hca, hcb⟩ : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
      by_contra hc
      push_neg at hc
      have hsub : T ⊆ {a, b} := by
        intro p hp
        by_cases hpa : p = a
        · simp [hpa]
        · have hpb : p = b := hc p hp hpa
          simp [hpb]
      have hcardle : T.card ≤ ({a, b} : Finset (ℝ × ℝ)).card :=
        Finset.card_le_card hsub
      rw [hTcard] at hcardle
      have h2 : ({a, b} : Finset (ℝ × ℝ)).card ≤ 2 := by
        calc ({a, b} : Finset (ℝ × ℝ)).card ≤ ({b} : Finset (ℝ × ℝ)).card + 1 :=
              Finset.card_insert_le a {b}
          _ = 2 := by simp
      omega
    have hcS : c ∈ s := Finset.mem_of_mem_filter c (hTsub c hcT)
    have hcle : a.1 ≤ c.1 := hale c hcT
    have hcle2 : c.2 ≤ b.2 := hbge c hcT
    apply hmin c hcS
    refine coversIcc_erase_of_subset_union hcS haS hbS hca hcb ?_ hcov
    intro y hy
    rcases le_total y x with hyx | hyx
    · left
      constructor
      · linarith [hcle, hy.1]
      · linarith [hyx, hax.2]
    · right
      constructor
      · linarith [hyx, hbx.1]
      · linarith [hcle2, hy.2]

/-- Split a list into its even-positioned and odd-positioned elements. -/
def evenOddList : List (ℝ × ℝ) → List (ℝ × ℝ) × List (ℝ × ℝ)
  | [] => ([], [])
  | [p] => ([p], [])
  | p :: q :: l =>
      let r := evenOddList l
      (p :: r.1, q :: r.2)

theorem evenOddList_fst_cons_cons {a b : ℝ × ℝ} {l : List (ℝ × ℝ)} :
    (evenOddList (a :: b :: l)).1 = a :: (evenOddList l).1 := rfl

theorem evenOddList_snd_cons_cons {a b : ℝ × ℝ} {l : List (ℝ × ℝ)} :
    (evenOddList (a :: b :: l)).2 = b :: (evenOddList l).2 := rfl

theorem mem_evenOddList {p : ℝ × ℝ} : ∀ {L : List (ℝ × ℝ)}, p ∈ L →
    p ∈ (evenOddList L).1 ∨ p ∈ (evenOddList L).2 := by
  intro L
  induction L using List.twoStepInduction with
  | nil =>
      intro hp
      simp at hp
  | singleton a =>
      intro hp
      rw [List.mem_singleton] at hp
      subst hp
      left
      simp [evenOddList]
  | cons_cons a b l ihl _ =>
      intro hp
      rw [evenOddList_fst_cons_cons, evenOddList_snd_cons_cons]
      rcases List.mem_cons.mp hp with rfl | hp
      · left
        exact List.mem_cons_self
      rcases List.mem_cons.mp hp with rfl | hp
      · right
        exact List.mem_cons_self
      · rcases ihl hp with h | h
        · left
          exact List.mem_cons_of_mem _ h
        · right
          exact List.mem_cons_of_mem _ h

theorem mem_of_mem_evenOddList {p : ℝ × ℝ} {L : List (ℝ × ℝ)} :
    p ∈ (evenOddList L).1 ∨ p ∈ (evenOddList L).2 → p ∈ L := by
  induction L using List.twoStepInduction with
  | nil =>
      intro hp
      simp [evenOddList] at hp
  | singleton a =>
      intro hp
      simp only [evenOddList, List.mem_cons, List.mem_singleton] at hp ⊢
      rcases hp with h | h
      · exact h
      · simp at h
  | cons_cons a b l ihl _ =>
      intro hp
      rw [evenOddList_fst_cons_cons, evenOddList_snd_cons_cons] at hp
      rcases hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihl (Or.inl hp1)))
      · rcases List.mem_cons.mp hp with rfl | hp2
        · exact List.mem_cons_of_mem _ (List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihl (Or.inr hp2)))

theorem sublist_evenOddList : ∀ L : List (ℝ × ℝ),
    (evenOddList L).1 <+ L ∧ (evenOddList L).2 <+ L := by
  intro L
  induction L using List.twoStepInduction with
  | nil => exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | singleton a =>
      constructor
      · simp [evenOddList]
      · simp [evenOddList]
  | cons_cons a b l ihl _ =>
      rw [evenOddList_fst_cons_cons, evenOddList_snd_cons_cons]
      constructor
      · exact List.Sublist.cons_cons a (List.Sublist.cons b ihl.1)
      · exact List.Sublist.cons a (List.Sublist.cons_cons b ihl.2)

theorem sum_evenOddList : ∀ L : List (ℝ × ℝ),
    ((evenOddList L).1.map (fun p => p.2 - p.1)).sum +
      ((evenOddList L).2.map (fun p => p.2 - p.1)).sum =
      (L.map (fun p => p.2 - p.1)).sum := by
  intro L
  induction L using List.twoStepInduction with
  | nil => simp [evenOddList]
  | singleton a => simp [evenOddList]
  | cons_cons a b l ihl _ =>
      rw [evenOddList_fst_cons_cons, evenOddList_snd_cons_cons]
      simp only [List.map_cons, List.sum_cons]
      linarith [ihl]

/-- If three distinct entries of a list all lie in the interval around
`x`, then the filter has length at least three. -/
theorem three_le_length_filter {L : List (ℝ × ℝ)} {a b c : ℝ × ℝ} {x : ℝ}
    (ha : a ∈ L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2))
    (hb : b ∈ L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2))
    (hc : c ∈ L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length := by
  classical
  have hsub : ({a, b, c} : Finset (ℝ × ℝ)) ⊆
      (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).toFinset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [List.mem_toFinset]
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard3 : ({a, b, c} : Finset (ℝ × ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  calc 3 = ({a, b, c} : Finset (ℝ × ℝ)).card := hcard3.symm
    _ ≤ ((L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length :=
        List.toFinset_card_le _

/-- Head-disjointness in a two-step list: in a sorted list with
multiplicity at most two and no containment, the first interval is
strictly disjoint from every interval at position `≥ 2`. -/
theorem head_disjoint {a b p' : ℝ × ℝ} {l : List (ℝ × ℝ)} {A B : ℝ}
    (hAB : A ≤ B)
    (hsorted : (a :: b :: l).Pairwise (fun p q => p.1 ≤ q.1))
    (hnodup : (a :: b :: l).Nodup)
    (hvalid : ∀ p ∈ a :: b :: l, p.1 ≤ p.2)
    (hmeet : ∀ p ∈ a :: b :: l, p.1 ≤ B ∧ A ≤ p.2)
    (hno : ∀ p ∈ a :: b :: l, ∀ q ∈ a :: b :: l, p ≠ q →
      ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2))
    (hmult : ∀ x ∈ Set.Icc A B,
      ((a :: b :: l).filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length ≤ 2)
    (hp' : p' ∈ l) : a.2 < p'.1 := by
  classical
  by_contra hlt
  push_neg at hlt
  have hsorted_tail : (b :: l).Pairwise (fun p q => p.1 ≤ q.1) :=
    (List.pairwise_cons.mp hsorted).2
  have hab : a.1 ≤ b.1 :=
    (List.pairwise_cons.mp hsorted).1 b (List.mem_cons_self)
  have hbp' : b.1 ≤ p'.1 :=
    (List.pairwise_cons.mp hsorted_tail).1 p' hp'
  have hnodup_cons : a ∉ b :: l ∧ (b :: l).Nodup := List.nodup_cons.mp hnodup
  have hnodup_tail : b ∉ l ∧ l.Nodup := List.nodup_cons.mp hnodup_cons.2
  have hne_ab : a ≠ b := fun h => hnodup_cons.1 (h ▸ List.mem_cons_self)
  have hne_ap' : a ≠ p' := fun h => hnodup_cons.1 (h ▸ List.mem_cons_of_mem b hp')
  have hne_bp' : b ≠ p' := fun h => hnodup_tail.1 (h ▸ hp')
  have hnot_ba : ¬ (a.1 ≤ b.1 ∧ b.2 ≤ a.2) :=
    hno a (List.mem_cons_self) b (List.mem_cons_of_mem a (List.mem_cons_self)) hne_ab
  have hab2 : a.2 < b.2 := by
    by_contra hc
    push_neg at hc
    exact hnot_ba ⟨hab, hc⟩
  have hmeet_a := hmeet a (List.mem_cons_self)
  have hmeet_b := hmeet b (List.mem_cons_of_mem a (List.mem_cons_self))
  have hmeet_p' := hmeet p' (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp'))
  have hvalid_p' := hvalid p' (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp'))
  by_cases hA : A ≤ p'.1
  · -- Take `x = p'.1`.
    have hxIcc : p'.1 ∈ Set.Icc A B := ⟨hA, hmeet_p'.1⟩
    have hax : a.1 ≤ p'.1 ∧ p'.1 ≤ a.2 := by
      constructor
      · linarith [hab, hbp']
      · exact hlt
    have hbx : b.1 ≤ p'.1 ∧ p'.1 ≤ b.2 := by
      constructor
      · exact hbp'
      · linarith [hlt, hab2]
    have hp'x : p'.1 ≤ p'.1 ∧ p'.1 ≤ p'.2 := ⟨le_refl _, hvalid_p'⟩
    have h3 := three_le_length_filter
      (L := a :: b :: l) (a := a) (b := b) (c := p') (x := p'.1)
      (List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hax⟩)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem a (List.mem_cons_self), by simpa using hbx⟩)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b hp'), by simpa using hp'x⟩)
      hne_ab hne_ap' hne_bp'
    have h2 := hmult p'.1 hxIcc
    omega
  · push_neg at hA
    have hxIcc : A ∈ Set.Icc A B := ⟨le_refl _, hAB⟩
    have hax : a.1 ≤ A ∧ A ≤ a.2 := by
      constructor
      · linarith [hab, hbp', hA]
      · exact hmeet_a.2
    have hbx : b.1 ≤ A ∧ A ≤ b.2 := by
      constructor
      · linarith [hbp', hA]
      · exact hmeet_b.2
    have hp'x : p'.1 ≤ A ∧ A ≤ p'.2 :=
      ⟨le_of_lt hA, hmeet_p'.2⟩
    have h3 := three_le_length_filter
      (L := a :: b :: l) (a := a) (b := b) (c := p') (x := A)
      (List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hax⟩)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem a (List.mem_cons_self), by simpa using hbx⟩)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b hp'), by simpa using hp'x⟩)
      hne_ab hne_ap' hne_bp'
    have h2 := hmult A hxIcc
    omega

/-- Within each parity class of a sorted list with multiplicity at most
two and no containment, intervals are pairwise strictly separated. -/
theorem disjoint_evenOddList : ∀ {L : List (ℝ × ℝ)} {A B : ℝ}, A ≤ B →
    L.Pairwise (fun p q => p.1 ≤ q.1) → L.Nodup →
    (∀ p ∈ L, p.1 ≤ p.2) →
    (∀ p ∈ L, p.1 ≤ B ∧ A ≤ p.2) →
    (∀ p ∈ L, ∀ q ∈ L, p ≠ q → ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2)) →
    (∀ x ∈ Set.Icc A B, (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length ≤ 2) →
    (∀ p ∈ (evenOddList L).1, ∀ q ∈ (evenOddList L).1, p ≠ q →
      p.2 < q.1 ∨ q.2 < p.1) ∧
    (∀ p ∈ (evenOddList L).2, ∀ q ∈ (evenOddList L).2, p ≠ q →
      p.2 < q.1 ∨ q.2 < p.1) := by
  intro L
  induction L using List.twoStepInduction with
  | nil =>
      intro _ _ _ _ _ _ _ _ _
      constructor <;> simp [evenOddList]
  | singleton a =>
      intro _ _ _ _ _ _ _ _ _
      constructor
      · intro p hp q hq hpq
        simp [evenOddList] at hp hq
        subst hp
        subst hq
        exact absurd rfl hpq
      · simp [evenOddList]
  | cons_cons a b l ihl ihl2 =>
      intro A B hAB hsorted hnodup hvalid hmeet hno hmult
      have hsorted_tail : (b :: l).Pairwise (fun p q => p.1 ≤ q.1) :=
        (List.pairwise_cons.mp hsorted).2
      have hnodup_tail : (b :: l).Nodup := (List.nodup_cons.mp hnodup).2
      have hvalid_l : ∀ p ∈ l, p.1 ≤ p.2 :=
        fun p hp => hvalid p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp))
      have hmeet_l : ∀ p ∈ l, p.1 ≤ B ∧ A ≤ p.2 :=
        fun p hp => hmeet p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp))
      have hno_l : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) :=
        fun p hp q hq hpq =>
          hno p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp)) q
            (List.mem_cons_of_mem a (List.mem_cons_of_mem b hq)) hpq
      have hmult_l : ∀ x ∈ Set.Icc A B,
          (l.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length ≤ 2 := by
        intro x hx
        have hsub : (l.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)) <+
            ((a :: b :: l).filter (fun p => p.1 ≤ x ∧ x ≤ p.2)) := by
          apply List.Sublist.filter
          exact List.Sublist.cons a (List.Sublist.cons b (List.Sublist.refl l))
        exact le_trans (List.Sublist.length_le hsub) (hmult x hx)
      have hnodup_l : l.Nodup := (List.nodup_cons.mp hnodup_tail).2
      have hsorted_l : l.Pairwise (fun p q => p.1 ≤ q.1) :=
        (List.pairwise_cons.mp hsorted_tail).2
      obtain ⟨ihE, ihO⟩ := ihl hAB hsorted_l hnodup_l hvalid_l hmeet_l hno_l hmult_l
      rw [evenOddList_fst_cons_cons, evenOddList_snd_cons_cons]
      constructor
      · -- Even class: `a :: (evenOddList l).1`.
        intro p hp q hq hpq
        rcases List.mem_cons.mp hp with rfl | hp'
        · -- `p = a`, `q ∈ (evenOddList l).1 ⊆ l`.
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · have hq_mem : q ∈ l := mem_of_mem_evenOddList (Or.inl hq')
            have hlt : p.2 < q.1 := head_disjoint hAB hsorted hnodup hvalid hmeet hno hmult hq_mem
            exact Or.inl hlt
        · rcases List.mem_cons.mp hq with rfl | hq
          · have hp_mem : p ∈ l := mem_of_mem_evenOddList (Or.inl hp')
            have hlt : q.2 < p.1 :=
              head_disjoint hAB hsorted hnodup hvalid hmeet hno hmult hp_mem
            exact Or.inr hlt
          · exact ihE p hp' q hq hpq
      · -- Odd class: `b :: (evenOddList l).2`.
        intro p hp q hq hpq
        rcases List.mem_cons.mp hp with rfl | hp'
        · -- `p = b`.
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd rfl hpq
          have hlt : p.2 < q.1 := by
            rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
            · have hq_mem : q ∈ ([] : List (ℝ × ℝ)) :=
                mem_of_mem_evenOddList (Or.inr hq')
              simp at hq_mem
            · simp [evenOddList] at hq'
            · have hev2 : evenOddList (c :: d :: l') =
                  (c :: (evenOddList l').1, d :: (evenOddList l').2) := rfl
              rw [hev2] at hq'
              have hq2 : q ∈ d :: l' := by
                rcases List.mem_cons.mp hq' with rfl | hq''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (mem_of_mem_evenOddList (Or.inr hq''))
              exact head_disjoint hAB hsorted_tail hnodup_tail
                (fun p hp => hvalid p (List.mem_cons_of_mem a hp))
                (fun p hp => hmeet p (List.mem_cons_of_mem a hp))
                (fun p hp q hq hpq =>
                  hno p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq) hpq)
                (fun x hx => le_trans (List.Sublist.length_le
                  (List.Sublist.filter _ (List.Sublist.cons a (List.Sublist.refl _)))) (hmult x hx))
                hq2
          exact Or.inl hlt
        · rcases List.mem_cons.mp hq with rfl | hq
          · -- `q = b`.
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact absurd rfl hpq
            have hlt : q.2 < p.1 := by
              rcases l with _ | ⟨c, _ | ⟨d, l'⟩⟩
              · have hp_mem : p ∈ ([] : List (ℝ × ℝ)) :=
                  mem_of_mem_evenOddList (Or.inr hp')
                simp at hp_mem
              · simp [evenOddList] at hp'
              · have hev2 : evenOddList (c :: d :: l') =
                    (c :: (evenOddList l').1, d :: (evenOddList l').2) := rfl
                rw [hev2] at hp'
                have hp2 : p ∈ d :: l' := by
                  rcases List.mem_cons.mp hp' with rfl | hp''
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (mem_of_mem_evenOddList (Or.inr hp''))
                exact head_disjoint hAB hsorted_tail hnodup_tail
                  (fun p hp => hvalid p (List.mem_cons_of_mem a hp))
                  (fun p hp => hmeet p (List.mem_cons_of_mem a hp))
                  (fun p hp q hq hpq =>
                    hno p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq) hpq)
                  (fun x hx => le_trans (List.Sublist.length_le
                    (List.Sublist.filter _ (List.Sublist.cons a (List.Sublist.refl _)))) (hmult x hx))
                  hp2
            exact Or.inr hlt
          · exact ihO p hp' q hq hpq

/-- The total length of a cover of `[A, B]` by closed intervals is at
least `B - A` (measure subadditivity). -/
theorem sub_le_sum_length_of_cover {s : Finset (ℝ × ℝ)} {A B : ℝ}
    (hvalid : ∀ p ∈ s, p.1 ≤ p.2) (hcov : CoversIcc s A B) :
    B - A ≤ ∑ p ∈ s, (p.2 - p.1) := by
  classical
  have hsub : Set.Icc A B ⊆ ⋃ p ∈ s, Set.Icc p.1 p.2 := by
    intro x hx
    obtain ⟨p, hp, hp1, hp2⟩ := hcov x hx
    exact Set.mem_biUnion hp ⟨hp1, hp2⟩
  have hμle : MeasureTheory.volume (Set.Icc A B) ≤
      ∑ p ∈ s, MeasureTheory.volume (Set.Icc p.1 p.2) :=
    le_trans (MeasureTheory.measure_mono hsub)
      (measure_biUnion_finset_le s _)
  simp only [Real.volume_Icc] at hμle
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun p hp => sub_nonneg.mpr (hvalid p hp))] at hμle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun p hp => sub_nonneg.mpr (hvalid p hp))).mp hμle

/-- Bloom's interval selection: a finite cover of `[A, B]` by closed
intervals has a pairwise strictly separated subcollection whose total
length is at least `(B - A) / 2`. -/
theorem exists_disjoint_subfamily_total_ge_half {s : Finset (ℝ × ℝ)} {A B : ℝ}
    (hAB : A ≤ B) (hvalid : ∀ p ∈ s, p.1 ≤ p.2) (hcov : CoversIcc s A B) :
    ∃ u ⊆ s, (∀ p ∈ u, ∀ q ∈ u, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧
      (B - A) / 2 ≤ ∑ p ∈ u, (p.2 - p.1) := by
  classical
  obtain ⟨s', hs'sub, hcov', hmin'⟩ :=
    exists_minimal_cover s.card s rfl hvalid hcov
  have hvalid' : ∀ p ∈ s', p.1 ≤ p.2 := fun p hp => hvalid p (hs'sub hp)
  have hmult_fin := multiplicity_le_two_of_minimal hvalid' hmin' hcov'
  have hno_fin : ∀ p ∈ s', ∀ q ∈ s', p ≠ q → ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2) :=
    fun p hp q hq hpq => not_interval_subset_of_minimal hmin' hcov' hp hq hpq
  have hmeet_fin : ∀ p ∈ s', p.1 ≤ B ∧ A ≤ p.2 :=
    fun p hp => interval_meets_of_minimal hmin' hcov' hp
  haveI : IsTrans (ℝ × ℝ) (fun p q => p.1 ≤ q.1) :=
    ⟨fun a b c hab hbc => le_trans hab hbc⟩
  haveI : Std.Total (fun p q : ℝ × ℝ => p.1 ≤ q.1) :=
    ⟨fun a b => le_total a.1 b.1⟩
  set L : List (ℝ × ℝ) := s'.toList.insertionSort (fun p q => p.1 ≤ q.1) with hLdef
  have hsorted : L.Pairwise (fun p q => p.1 ≤ q.1) :=
    List.pairwise_insertionSort _ _
  have hperm : L.Perm s'.toList := List.perm_insertionSort _ _
  have hnodupL : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList s')
  have hmemL : ∀ p, p ∈ L ↔ p ∈ s' := by
    intro p
    rw [hperm.mem_iff]
    exact Finset.mem_toList
  have hmult_list : ∀ x ∈ Set.Icc A B,
      (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length ≤ 2 := by
    intro x hx
    have htofin : (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).toFinset =
        s'.filter (fun p => p.1 ≤ x ∧ x ≤ p.2) := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, hmemL p,
        decide_eq_true_eq]
    have hlen : (L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).length =
        ((L.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).toFinset).card :=
      (List.toFinset_card_of_nodup (hnodupL.filter _)).symm
    rw [hlen, htofin]
    exact hmult_fin x hx
  obtain ⟨hdisjE, hdisjO⟩ := disjoint_evenOddList hAB hsorted hnodupL
    (fun p hp => hvalid' p ((hmemL p).mp hp))
    (fun p hp => hmeet_fin p ((hmemL p).mp hp))
    (fun p hp q hq hpq =>
      hno_fin p ((hmemL p).mp hp) q ((hmemL q).mp hq) hpq)
    hmult_list
  have htofinL : L.toFinset = s' := by
    ext p
    rw [List.mem_toFinset]
    exact hmemL p
  have hsumL : (L.map (fun p => p.2 - p.1)).sum = ∑ p ∈ s', (p.2 - p.1) := by
    have h := List.sum_toFinset (fun p => p.2 - p.1) hnodupL
    rw [← h, htofinL]
  have hsumge : B - A ≤ (L.map (fun p => p.2 - p.1)).sum := by
    rw [hsumL]
    exact sub_le_sum_length_of_cover hvalid' hcov'
  have hsumEO := sum_evenOddList L
  rcases le_total (((evenOddList L).1.map (fun p => p.2 - p.1)).sum)
      (((evenOddList L).2.map (fun p => p.2 - p.1)).sum) with hle | hge
  · refine ⟨(evenOddList L).2.toFinset, ?_, ?_, ?_⟩
    · intro p hp
      exact hs'sub ((hmemL p).mp (mem_of_mem_evenOddList (Or.inr (List.mem_toFinset.mp hp))))
    · intro p hp q hq hpq
      exact hdisjO p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq
    · have hnodupO : ((evenOddList L).2).Nodup :=
        (sublist_evenOddList L).2.nodup hnodupL
      rw [List.sum_toFinset _ hnodupO]
      linarith [hsumEO, hsumge, hle]
  · refine ⟨(evenOddList L).1.toFinset, ?_, ?_, ?_⟩
    · intro p hp
      exact hs'sub ((hmemL p).mp (mem_of_mem_evenOddList (Or.inl (List.mem_toFinset.mp hp))))
    · intro p hp q hq hpq
      exact hdisjE p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq
    · have hnodupE : ((evenOddList L).1).Nodup :=
        (sublist_evenOddList L).1.nodup hnodupL
      rw [List.sum_toFinset _ hnodupE]
      linarith [hsumEO, hsumge, hge]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Telescope estimate over a finite family of pairwise strictly
separated intervals: the product of per-interval growth factors is at
most the ratio of Bohr-set cardinalities at the extreme endpoints. -/
theorem prod_le_ratio_of_disjoint {Γ : Finset (AddChar G ℂ)} {κ : ℝ × ℝ → ℝ} :
    ∀ (s : Finset (ℝ × ℝ)) (hs : s.Nonempty),
      (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ p.2) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) →
      (∀ p ∈ s, 0 ≤ κ p) →
      (∀ p ∈ s, κ p ≤ ((bohrSet Γ p.2).card : ℝ) / ((bohrSet Γ p.1).card : ℝ)) →
      ∏ p ∈ s, κ p ≤
        ((bohrSet Γ ((s.image Prod.snd).max' (hs.image Prod.snd))).card : ℝ) /
          ((bohrSet Γ ((s.image Prod.fst).min' (hs.image Prod.fst))).card : ℝ) := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
      intro hsne hvalid hdisj hκnn hgrowth
      classical
      have hcardpos : ∀ t : ℝ, 0 ≤ t → (0 : ℝ) < ((bohrSet Γ t).card : ℝ) := by
        intro t ht
        exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet ht⟩
      set R : ℝ := (s.image Prod.snd).max' (hsne.image Prod.snd) with hRdef
      set L : ℝ := (s.image Prod.fst).min' (hsne.image Prod.fst) with hLdef
      obtain ⟨bmax, hbmaxs, hbmax⟩ :=
        Finset.exists_max_image s Prod.snd hsne
      have hR : R = bmax.2 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ ?_
          intro y hy
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
          exact hbmax c hc
        · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨bmax, hbmaxs, rfl⟩)
      have hLnn : 0 ≤ L := by
        obtain ⟨c, hc, hcL⟩ : ∃ c ∈ s, c.1 = L := by
          have hmem := Finset.min'_mem (s.image Prod.fst) (hsne.image Prod.fst)
          obtain ⟨c, hc, hcL⟩ := Finset.mem_image.mp hmem
          exact ⟨c, hc, hcL⟩
        rw [← hcL]
        exact (hvalid c hc).1
      by_cases hs1 : s = {bmax}
      · subst hs1
        simp only [hRdef, hLdef, Finset.prod_singleton, Finset.image_singleton,
          Finset.max'_singleton, Finset.min'_singleton]
        exact hgrowth bmax (Finset.mem_singleton_self bmax)
      · set s' : Finset (ℝ × ℝ) := s.erase bmax with hs'def
        have hs'ne : s'.Nonempty := by
          obtain ⟨c, hc, hcne⟩ : ∃ c ∈ s, c ≠ bmax := by
            by_contra hcon
            push_neg at hcon
            apply hs1
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              exact hcon x hx
            · intro hx
              rw [hx]
              exact hbmaxs
          exact ⟨c, Finset.mem_erase.mpr ⟨hcne, hc⟩⟩
        have hvalid' : ∀ p ∈ s', 0 ≤ p.1 ∧ p.1 ≤ p.2 :=
          fun p hp => hvalid p (Finset.mem_of_mem_erase hp)
        have hdisj' : ∀ p ∈ s', ∀ q ∈ s', p ≠ q → p.2 < q.1 ∨ q.2 < p.1 :=
          fun p hp q hq hpq =>
            hdisj p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
        have hκnn' : ∀ p ∈ s', 0 ≤ κ p :=
          fun p hp => hκnn p (Finset.mem_of_mem_erase hp)
        have hgrowth' : ∀ p ∈ s', κ p ≤
            ((bohrSet Γ p.2).card : ℝ) / ((bohrSet Γ p.1).card : ℝ) :=
          fun p hp => hgrowth p (Finset.mem_of_mem_erase hp)
        have hIH := ih s' (Finset.erase_ssubset hbmaxs) hs'ne hvalid' hdisj' hκnn' hgrowth'
        set R' : ℝ := (s'.image Prod.snd).max' (hs'ne.image Prod.snd) with hR'def
        set L' : ℝ := (s'.image Prod.fst).min' (hs'ne.image Prod.fst) with hL'def
        have hR'le : R' ≤ bmax.1 := by
          obtain ⟨c, hc, hcR⟩ : ∃ c ∈ s', c.2 = R' := by
            have hmem := Finset.max'_mem (s'.image Prod.snd) (hs'ne.image Prod.snd)
            obtain ⟨c, hc, hcR⟩ := Finset.mem_image.mp hmem
            exact ⟨c, hc, hcR⟩
          rw [← hcR]
          have hcs : c ∈ s := Finset.mem_of_mem_erase hc
          have hcne : c ≠ bmax := (Finset.mem_erase.mp hc).1
          rcases hdisj bmax hbmaxs c hcs (Ne.symm hcne) with h | h
          · exfalso
            have hvalid_c := hvalid c hcs
            have hmax : c.2 ≤ bmax.2 := hbmax c hcs
            linarith [h, hvalid_c.1, hvalid_c.2, hmax]
          · exact le_of_lt h
        have hL'ge : L ≤ L' := by
          obtain ⟨c, hc, hcL⟩ : ∃ c ∈ s', c.1 = L' := by
            have hmem := Finset.min'_mem (s'.image Prod.fst) (hs'ne.image Prod.fst)
            obtain ⟨c, hc, hcL⟩ := Finset.mem_image.mp hmem
            exact ⟨c, hc, hcL⟩
          rw [← hcL]
          exact Finset.min'_le _ _ (Finset.mem_image.mpr
            ⟨c, Finset.mem_of_mem_erase hc, rfl⟩)
        have hdivle : ((bohrSet Γ R').card : ℝ) / ((bohrSet Γ L').card : ℝ) ≤
            ((bohrSet Γ bmax.1).card : ℝ) / ((bohrSet Γ L).card : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _)
            (by exact_mod_cast Finset.card_le_card (bohrSet_mono hR'le))
            (hcardpos L hLnn)
            (by exact_mod_cast Finset.card_le_card (bohrSet_mono hL'ge))
        have hprodnn : (0 : ℝ) ≤ ∏ p ∈ s', κ p :=
          Finset.prod_nonneg fun p hp => hκnn' p hp
        have hratio_nn : (0 : ℝ) ≤
            ((bohrSet Γ bmax.2).card : ℝ) / ((bohrSet Γ bmax.1).card : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc ∏ p ∈ s, κ p = κ bmax * ∏ p ∈ s', κ p :=
              (Finset.mul_prod_erase s κ hbmaxs).symm
          _ ≤ (((bohrSet Γ bmax.2).card : ℝ) / ((bohrSet Γ bmax.1).card : ℝ)) *
              (((bohrSet Γ bmax.1).card : ℝ) / ((bohrSet Γ L).card : ℝ)) :=
              mul_le_mul (hgrowth bmax hbmaxs) (le_trans hIH hdivle) hprodnn hratio_nn
          _ = ((bohrSet Γ R).card : ℝ) / ((bohrSet Γ L).card : ℝ) := by
              rw [hR]
              have hxne : ((bohrSet Γ bmax.1).card : ℝ) ≠ 0 :=
                (hcardpos bmax.1 (hvalid bmax hbmaxs).1).ne'
              field_simp

/-- `log (1 + κ) ≥ (2/3)κ` for `κ ∈ [0, 1]`, via `2 ^ κ ≤ 1 + κ`
(two-point convexity of `exp`) and `log 2 ≥ 2/3`. -/
theorem two_thirds_mul_le_log_one_add {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (2 / 3) * κ ≤ Real.log (1 + κ) := by
  have h2pow : (2 : ℝ) ^ κ ≤ 1 + κ := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (sub_nonneg.mpr hκ1) hκ0 (by ring : (1 - κ) + κ = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)] at hconv
    have heq : (2 : ℝ) ^ κ = Real.exp (κ * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [heq]
    linarith [hconv]
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith [h]
  have hκlog : κ * Real.log 2 ≤ Real.log (1 + κ) := by
    refine (Real.le_log_iff_exp_le (by linarith [hκ0])).mpr ?_
    have heq : Real.exp (κ * Real.log 2) = (2 : ℝ) ^ κ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [heq]
    exact h2pow
  calc (2 / 3) * κ ≤ Real.log 2 * κ :=
        mul_le_mul_of_nonneg_right hlog2 hκ0
    _ = κ * Real.log 2 := by ring
    _ ≤ Real.log (1 + κ) := hκlog

/-- `log 10 < 5 / 2`, by the Taylor lower bound for `exp (5/2)`. -/
theorem log_ten_lt : Real.log 10 < 5 / 2 := by
  have hsum : (10 : ℝ) < ∑ i ∈ Finset.range 6, (5 / 2 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (10 : ℝ) < Real.exp (5 / 2) :=
    lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  by_contra h
  push_neg at h
  have h2 : Real.exp (5 / 2) ≤ 10 := by
    have h3 := Real.exp_le_exp.mpr h
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 10)] at h3
  linarith [hexp, h2]

/-- Existence of regular Bohr dilates (Beker Lemma B.10): for
`0 < ρ ≤ 2` there is a width `ρ' ∈ [ρ/2, ρ]` whose Bohr set is
regular.  The proof is Bourgain's covering argument: if every width
in `[ρ/2, ρ]` were irregular, the witness intervals
`[(1-δ_t)t, (1+δ_t)t]` would cover `[ρ/2, ρ]`; Bloom's selection
gives a disjoint subfamily of total length `≥ ρ/4`; the product of
growth factors `1 + 100δ_t d` over it is at least `exp (8d)`, but
telescopes to at most `10^{3d}` by the covering bound — contradiction
since `8 > 3 log 10`. -/
theorem exists_isRegularBohr_dilate {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ ρ' : ℝ, ρ / 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr Γ ρ' := by
  classical
  rcases Nat.eq_zero_or_pos Γ.card with hd | hd
  · have hΓ : Γ = ∅ := Finset.card_eq_zero.mp hd
    refine ⟨ρ, by linarith [hρ0], le_refl _, ?_⟩
    intro δ hδ0 hδle
    simp only [hd, Nat.cast_zero, mul_zero, div_zero] at hδle
    exact absurd hδle (not_le.mpr hδ0)
  · have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hd
    have hεle12 : (1 : ℝ) / (100 * (Γ.card : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (Γ.card : ℝ))]
      linarith [hd1]
    have hεle1 : (1 : ℝ) / (100 * (Γ.card : ℝ)) ≤ 1 := le_trans hεle12 (by norm_num)
    by_contra hcon
    push_neg at hcon
    -- Growth across a witness interval at every irregular scale.
    have hgrowth : ∀ t ∈ Set.Icc (ρ / 2) ρ, ∃ δ : ℝ, 0 < δ ∧
        δ ≤ 1 / (100 * (Γ.card : ℝ)) ∧
        (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ((1 - δ) * t)).card : ℝ) <
          ((bohrSet Γ ((1 + δ) * t)).card : ℝ) := by
      intro t ht
      have hnotreg : ¬ IsRegularBohr Γ t := hcon t ht.1 ht.2
      unfold IsRegularBohr at hnotreg
      push_neg at hnotreg
      obtain ⟨δ, hδ0, hδle, hnot⟩ := hnotreg
      have htpos : (0 : ℝ) < t := by linarith [ht.1, hρ0]
      have hcardnn : ∀ s : ℝ, (0 : ℝ) ≤ ((bohrSet Γ s).card : ℝ) :=
        fun s => Nat.cast_nonneg _
      have hκnn : (0 : ℝ) ≤ 100 * δ * (Γ.card : ℝ) := by positivity
      by_cases hlower : (1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ) ≤
          ((bohrSet Γ ((1 - δ) * t)).card : ℝ)
      · -- Lower bound holds, so the upper bound fails.
        have hgt : (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ) <
            ((bohrSet Γ ((1 + δ) * t)).card : ℝ) := hnot hlower
        have hmono : ((bohrSet Γ ((1 - δ) * t)).card : ℝ) ≤
            ((bohrSet Γ t).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (bohrSet_mono (by
            have hnn : (0 : ℝ) ≤ δ * t := mul_nonneg hδ0.le htpos.le
            linarith [hnn]))
        refine ⟨δ, hδ0, hδle, ?_⟩
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hmono (by linarith [hκnn])) hgt
      · -- Lower bound fails: growth across the interval.
        have hviol : ((bohrSet Γ ((1 - δ) * t)).card : ℝ) <
            (1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ) :=
          not_le.mp hlower
        have hκ1 : 100 * δ * (Γ.card : ℝ) < 1 := by
          by_contra hc
          push_neg at hc
          have hle : (1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hc]) (hcardnn t)
          linarith [hviol, hle, hcardnn ((1 - δ) * t)]
        refine ⟨δ, hδ0, hδle, ?_⟩
        have hstep1 : (1 + 100 * δ * (Γ.card : ℝ)) *
            ((bohrSet Γ ((1 - δ) * t)).card : ℝ) <
            (1 + 100 * δ * (Γ.card : ℝ)) *
              ((1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ)) :=
          mul_lt_mul_of_pos_left hviol (by linarith [hκnn])
        have hstep2 : (1 + 100 * δ * (Γ.card : ℝ)) *
            ((1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ)) ≤
            ((bohrSet Γ t).card : ℝ) := by
          have heq : (1 + 100 * δ * (Γ.card : ℝ)) *
              ((1 - 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ t).card : ℝ)) =
              (1 - (100 * δ * (Γ.card : ℝ)) ^ 2) * ((bohrSet Γ t).card : ℝ) := by ring
          rw [heq]
          have hle : (1 : ℝ) - (100 * δ * (Γ.card : ℝ)) ^ 2 ≤ 1 := by
            nlinarith [sq_nonneg (100 * δ * (Γ.card : ℝ))]
          calc (1 - (100 * δ * (Γ.card : ℝ)) ^ 2) * ((bohrSet Γ t).card : ℝ)
              ≤ 1 * ((bohrSet Γ t).card : ℝ) :=
                mul_le_mul_of_nonneg_right hle (hcardnn t)
            _ = ((bohrSet Γ t).card : ℝ) := one_mul _
        have hstep3 : ((bohrSet Γ t).card : ℝ) ≤
            ((bohrSet Γ ((1 + δ) * t)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (bohrSet_mono (by
            have hnn : (0 : ℝ) ≤ δ * t := mul_nonneg hδ0.le htpos.le
            linarith [hnn]))
        exact lt_of_lt_of_le hstep1 (le_trans hstep2 hstep3)
    -- Choose a witness radius function.
    have hδchoice : ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (100 * (Γ.card : ℝ)) ∧
        (t ∈ Set.Icc (ρ / 2) ρ →
          (1 + 100 * δ * (Γ.card : ℝ)) * ((bohrSet Γ ((1 - δ) * t)).card : ℝ) <
            ((bohrSet Γ ((1 + δ) * t)).card : ℝ)) := by
      intro t
      by_cases ht : t ∈ Set.Icc (ρ / 2) ρ
      · obtain ⟨δ, h1, h2, h3⟩ := hgrowth t ht
        exact ⟨δ, h1, h2, fun _ => h3⟩
      · refine ⟨1 / (200 * (Γ.card : ℝ)), by positivity, ?_, fun h => absurd h ht⟩
        rw [one_div, one_div]
        refine inv_anti₀ (by positivity) ?_
        have hnn : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
        linarith [hnn]
    choose δf hδpos hδle hgrowthf using hδchoice
    -- Finite subcover of `[ρ/2, ρ]` by witness balls.
    obtain ⟨s0, hs0cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : {t : ℝ // t ∈ Set.Icc (ρ / 2) ρ} =>
        Metric.ball t.1 (δf t.1 * t.1))
      (fun t => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
        Metric.mem_ball_self (mul_pos (hδpos x) (by linarith [hx.1, hρ0]))⟩)
    -- The interval finset from the finite subcover.
    set Simg : Finset (ℝ × ℝ) := s0.image
      (fun t => ((1 - δf t.1) * t.1, (1 + δf t.1) * t.1)) with hSimgdef
    have hvalid_img : ∀ p ∈ Simg, p.1 ≤ p.2 := by
      intro p hp
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
      have ht0 : (0 : ℝ) ≤ t.1 := by linarith [t.2.1, hρ0]
      have hnn : (0 : ℝ) ≤ δf t.1 * t.1 := mul_nonneg (hδpos t.1).le ht0
      linarith [hnn]
    have hcov_img : CoversIcc Simg (ρ / 2) ρ := by
      intro x hx
      have hxU : x ∈ ⋃ t ∈ s0, Metric.ball t.1 (δf t.1 * t.1) := hs0cov hx
      obtain ⟨t0, ht0s0, hxt0⟩ := Set.mem_iUnion₂.mp hxU
      refine ⟨((1 - δf t0.1) * t0.1, (1 + δf t0.1) * t0.1),
        Finset.mem_image.mpr ⟨t0, ht0s0, rfl⟩, ?_, ?_⟩
      · have hdist : |x - t0.1| < δf t0.1 * t0.1 := by
          have h := Metric.mem_ball.mp hxt0
          rwa [Real.dist_eq] at h
        have h1 := (abs_lt.mp hdist).1
        linarith [h1]
      · have hdist : |x - t0.1| < δf t0.1 * t0.1 := by
          have h := Metric.mem_ball.mp hxt0
          rwa [Real.dist_eq] at h
        have h2 := (abs_lt.mp hdist).2
        linarith [h2]
    obtain ⟨u, hu_sub, hdisj_u, hlen_u⟩ :=
      exists_disjoint_subfamily_total_ge_half (by linarith [hρ0]) hvalid_img hcov_img
    -- Centre choice for each selected interval.
    have hcenter' : ∀ p : ℝ × ℝ, p ∈ u → ∃ t : {t : ℝ // t ∈ Set.Icc (ρ / 2) ρ},
        p = ((1 - δf t.1) * t.1, (1 + δf t.1) * t.1) ∧ t ∈ s0 := by
      intro p hp
      obtain ⟨t, ht, hpeq⟩ := Finset.mem_image.mp (hu_sub hp)
      exact ⟨t, hpeq.symm, ht⟩
    choose tf htf using hcenter'
    have htf1 : ∀ p (hp : p ∈ u), p.1 = (1 - δf (tf p hp).1) * (tf p hp).1 :=
      fun p hp => congrArg Prod.fst (htf p hp).1
    have htf2 : ∀ p (hp : p ∈ u), p.2 = (1 + δf (tf p hp).1) * (tf p hp).1 :=
      fun p hp => congrArg Prod.snd (htf p hp).1
    have htpos : ∀ p (hp : p ∈ u), (0 : ℝ) < (tf p hp).1 := by
      intro p hp
      have h1 := (tf p hp).2.1
      linarith [h1, hρ0]
    have hlen_eq : ∀ p (hp : p ∈ u), p.2 - p.1 =
        2 * (δf (tf p hp).1 * (tf p hp).1) := by
      intro p hp
      rw [htf1 p hp, htf2 p hp]
      ring
    have hsum_eq : ∀ p (hp : p ∈ u), p.2 + p.1 = 2 * (tf p hp).1 := by
      intro p hp
      rw [htf1 p hp, htf2 p hp]
      ring
    have hfrac_eq : ∀ p (hp : p ∈ u),
        (p.2 - p.1) / (p.2 + p.1) = δf (tf p hp).1 := by
      intro p hp
      rw [hlen_eq p hp, hsum_eq p hp,
        mul_div_mul_left _ _ (two_ne_zero),
        mul_comm (δf (tf p hp).1) ((tf p hp).1),
        mul_div_cancel_left₀ _ (htpos p hp).ne']
    have hδle1 : ∀ t : ℝ, δf t ≤ 1 := by
      intro t
      refine le_trans (hδle t) ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (Γ.card : ℝ))]
      nlinarith [hd1]
    have hκ'_range : ∀ p ∈ u, 0 ≤ 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) ∧
        100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) ≤ 1 := by
      intro p hp
      have hδle_p : δf (tf p hp).1 ≤ 1 / (100 * (Γ.card : ℝ)) := hδle _
      have hκeq : 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) =
          100 * δf (tf p hp).1 * (Γ.card : ℝ) := by rw [hfrac_eq p hp]
      rw [hκeq]
      constructor
      · exact mul_nonneg (mul_nonneg (by norm_num) (hδpos _).le) (Nat.cast_nonneg _)
      · have h1 : δf (tf p hp).1 * (100 * (Γ.card : ℝ)) ≤
            (1 / (100 * (Γ.card : ℝ))) * (100 * (Γ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hδle_p
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        have heq : (1 / (100 * (Γ.card : ℝ))) * (100 * (Γ.card : ℝ)) = 1 :=
          one_div_mul_cancel (mul_ne_zero (by norm_num) hdpos.ne')
        rw [heq] at h1
        linarith [h1]
    have hκgrowth : ∀ p ∈ u,
        (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ)) ≤
          ((bohrSet Γ p.2).card : ℝ) / ((bohrSet Γ p.1).card : ℝ) := by
      intro p hp
      have hcardpos : (0 : ℝ) < ((bohrSet Γ p.1).card : ℝ) := by
        rw [htf1 p hp]
        have hnn : (0 : ℝ) ≤ (1 - δf (tf p hp).1) * (tf p hp).1 :=
          mul_nonneg (by linarith [hδle1 (tf p hp).1]) (htpos p hp).le
        exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hnn⟩
      rw [hfrac_eq p hp]
      refine (le_div_iff₀ hcardpos).mpr ?_
      rw [htf1 p hp, htf2 p hp]
      exact le_of_lt (hgrowthf (tf p hp).1 (tf p hp).2)
    have hκnn : ∀ p ∈ u, (0 : ℝ) ≤
        (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ)) := by
      intro p hp
      have h := (hκ'_range p hp).1
      linarith [h]
    have hvalid_u : ∀ p ∈ u, (0 : ℝ) ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      constructor
      · rw [htf1 p hp]
        exact mul_nonneg (by linarith [hδle1 (tf p hp).1]) (htpos p hp).le
      · exact hvalid_img p (hu_sub hp)
    have hu_ne : u.Nonempty := by
      by_contra hu
      rw [Finset.not_nonempty_iff_eq_empty] at hu
      rw [hu] at hlen_u
      simp at hlen_u
      linarith [hlen_u, hρ0]
    have htelescope := prod_le_ratio_of_disjoint (Γ := Γ)
      (κ := fun p => 1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ))
      u hu_ne hvalid_u hdisj_u hκnn hκgrowth
    -- Endpoint bounds for the telescope ratio.
    have hRle : (u.image Prod.snd).max' (hu_ne.image Prod.snd) ≤
        (1 + 1 / (100 * (Γ.card : ℝ))) * ρ := by
      refine Finset.max'_le _ _ _ ?_
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      rw [htf2 p hp]
      exact mul_le_mul (by linarith [hδle (tf p hp).1])
        (tf p hp).2.2 (htpos p hp).le
        (by linarith [show (0 : ℝ) ≤ 1 / (100 * (Γ.card : ℝ)) from
          div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))])
    have hLge : (1 - 1 / (100 * (Γ.card : ℝ))) * (ρ / 2) ≤
        (u.image Prod.fst).min' (hu_ne.image Prod.fst) := by
      refine Finset.le_min' _ _ _ ?_
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      rw [htf1 p hp]
      exact mul_le_mul (by linarith [hδle (tf p hp).1]) (tf p hp).2.1
        (by linarith [hρ0]) (by have h1 := hδle (tf p hp).1; linarith [h1, hεle12])
    have hcardpos : ∀ t : ℝ, 0 ≤ t → (0 : ℝ) < ((bohrSet Γ t).card : ℝ) := by
      intro t ht
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet ht⟩
    have hbound : ((bohrSet Γ ((u.image Prod.snd).max' (hu_ne.image Prod.snd))).card : ℝ) ≤
        (10 : ℝ) ^ (3 * Γ.card) *
          ((bohrSet Γ ((u.image Prod.fst).min' (hu_ne.image Prod.fst))).card : ℝ) := by
      set R : ℝ := (u.image Prod.snd).max' (hu_ne.image Prod.snd) with hRdef
      set L : ℝ := (u.image Prod.fst).min' (hu_ne.image Prod.fst) with hLdef
      have hLnn : (0 : ℝ) ≤ L := by
        obtain ⟨c, hc, hcL⟩ : ∃ c ∈ u, c.1 = L := by
          have hmem := Finset.min'_mem (u.image Prod.fst) (hu_ne.image Prod.fst)
          obtain ⟨c, hc, hcL⟩ := Finset.mem_image.mp hmem
          exact ⟨c, hc, hcL⟩
        rw [← hcL]
        exact (hvalid_u c hc).1
      have hρ4L : ρ / 4 ≤ L := by
        refine le_trans ?_ hLge
        have hnn : (0 : ℝ) ≤ ρ * (1 / 2 - 1 / (100 * (Γ.card : ℝ))) :=
          mul_nonneg hρ0.le (by linarith [hεle12])
        nlinarith [hnn]
      rcases le_total ρ 1 with hρ1 | hρ1
      · calc ((bohrSet Γ R).card : ℝ)
            ≤ ((bohrSet Γ (2 * ρ)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (bohrSet_mono (by
                refine le_trans hRle ?_
                have h := mul_le_mul_of_nonneg_right
                  (show (1 : ℝ) + 1 / (100 * (Γ.card : ℝ)) ≤ 2 by linarith [hεle1]) hρ0.le
                linarith [h]))
          _ ≤ (10 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) :=
              card_bohrSet_two_mul_le hρ0 hρ1
          _ ≤ (10 : ℝ) ^ Γ.card * ((10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 2)).card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
              have h := card_bohrSet_two_mul_le (Γ := Γ) (ρ := ρ / 2)
                (by linarith [hρ0]) (by linarith [hρ1])
              rwa [show (2 : ℝ) * (ρ / 2) = ρ by ring] at h
          _ ≤ (10 : ℝ) ^ Γ.card * ((10 : ℝ) ^ Γ.card *
                ((10 : ℝ) ^ Γ.card * ((bohrSet Γ (ρ / 4)).card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _))
                (pow_nonneg (by norm_num) _)
              have h := card_bohrSet_two_mul_le (Γ := Γ) (ρ := ρ / 4)
                (by linarith [hρ0]) (by linarith [hρ1])
              rwa [show (2 : ℝ) * (ρ / 4) = ρ / 2 by ring] at h
          _ = ((10 : ℝ) ^ Γ.card) ^ 3 * ((bohrSet Γ (ρ / 4)).card : ℝ) := by ring
          _ ≤ ((10 : ℝ) ^ Γ.card) ^ 3 * ((bohrSet Γ L).card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (by exact_mod_cast Finset.card_le_card (bohrSet_mono hρ4L))
                (pow_nonneg (pow_nonneg (by norm_num) _) _)
          _ = (10 : ℝ) ^ (3 * Γ.card) * ((bohrSet Γ L).card : ℝ) := by
              rw [← pow_mul, mul_comm Γ.card 3]
      · -- Case `ρ > 1`: bound by `|G|` and the size bound at `ρ / 4`.
        have hsize : ((ρ / 40) ^ Γ.card) * (Fintype.card G : ℝ) ≤
            ((bohrSet Γ L).card : ℝ) := by
          have h0 := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := ρ / 4)
            (by linarith [hρ0]) (by linarith [hρ2])
          rw [show ((ρ / 4) / 10 : ℝ) = ρ / 40 by ring] at h0
          refine le_trans h0 ?_
          exact_mod_cast Finset.card_le_card (bohrSet_mono hρ4L)
        have heq : (10 : ℝ) ^ (3 * Γ.card) * (((ρ / 40) ^ Γ.card) *
            (Fintype.card G : ℝ)) =
            ((25 * ρ) ^ Γ.card) * (Fintype.card G : ℝ) := by
          rw [pow_mul, ← mul_assoc, ← mul_pow,
            show (10 : ℝ) ^ 3 * (ρ / 40) = 25 * ρ by ring]
        calc ((bohrSet Γ R).card : ℝ) ≤ (Fintype.card G : ℝ) := by
              have h := Finset.card_le_univ (bohrSet Γ R)
              exact_mod_cast h
          _ ≤ ((25 * ρ) ^ Γ.card) * (Fintype.card G : ℝ) := by
              calc (Fintype.card G : ℝ) = 1 * (Fintype.card G : ℝ) := by ring
                _ ≤ ((25 * ρ) ^ Γ.card) * (Fintype.card G : ℝ) :=
                    mul_le_mul_of_nonneg_right
                      (one_le_pow₀ (by linarith [hρ0, hρ1])) (Nat.cast_nonneg _)
          _ = (10 : ℝ) ^ (3 * Γ.card) * (((ρ / 40) ^ Γ.card) *
                (Fintype.card G : ℝ)) := heq.symm
          _ ≤ (10 : ℝ) ^ (3 * Γ.card) * ((bohrSet Γ L).card : ℝ) :=
              mul_le_mul_of_nonneg_left hsize (pow_nonneg (by norm_num) _)
    have hratio_bound : ((bohrSet Γ ((u.image Prod.snd).max' (hu_ne.image Prod.snd))).card : ℝ) /
        ((bohrSet Γ ((u.image Prod.fst).min' (hu_ne.image Prod.fst))).card : ℝ) ≤
        (10 : ℝ) ^ (3 * Γ.card) := by
      have hLnn : (0 : ℝ) ≤ (u.image Prod.fst).min' (hu_ne.image Prod.fst) := by
        obtain ⟨c, hc, hcL⟩ : ∃ c ∈ u, c.1 =
            (u.image Prod.fst).min' (hu_ne.image Prod.fst) := by
          have hmem := Finset.min'_mem (u.image Prod.fst) (hu_ne.image Prod.fst)
          obtain ⟨c, hc, hcL⟩ := Finset.mem_image.mp hmem
          exact ⟨c, hc, hcL⟩
        rw [← hcL]
        exact (hvalid_u c hc).1
      exact (div_le_iff₀ (hcardpos _ hLnn)).mpr hbound
    -- Product lower bound from the selection total length.
    have hSumKappa : 12 * (Γ.card : ℝ) ≤
        ∑ p ∈ u, 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) := by
      have hterm : ∀ p ∈ u, (100 * (Γ.card : ℝ) / (2 * ρ)) * (p.2 - p.1) ≤
          100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) := by
        intro p hp
        have htρ : (tf p hp).1 ≤ ρ := (tf p hp).2.2
        have hden : p.2 + p.1 ≤ 2 * ρ := by
          rw [hsum_eq p hp]
          linarith [htρ]
        have hfrac : (p.2 - p.1) / (2 * ρ) ≤ (p.2 - p.1) / (p.2 + p.1) := by
          refine div_le_div_of_nonneg_left ?_ ?_ hden
          · exact sub_nonneg.mpr (hvalid_u p hp).2
          · rw [hsum_eq p hp]
            have := htpos p hp
            linarith [this]
        calc (100 * (Γ.card : ℝ) / (2 * ρ)) * (p.2 - p.1)
            = (100 * (Γ.card : ℝ)) * ((p.2 - p.1) / (2 * ρ)) := by ring
          _ ≤ (100 * (Γ.card : ℝ)) * ((p.2 - p.1) / (p.2 + p.1)) :=
              mul_le_mul_of_nonneg_left hfrac
                (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          _ = 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) := by ring
      have hlen_u' : ρ / 4 ≤ ∑ p ∈ u, (p.2 - p.1) := by linarith [hlen_u]
      calc 12 * (Γ.card : ℝ)
          ≤ (100 * (Γ.card : ℝ) / (2 * ρ)) * (ρ / 4) := by
            have heq : (100 * (Γ.card : ℝ) / (2 * ρ)) * (ρ / 4) =
                25 * (Γ.card : ℝ) / 2 := by
              field_simp
              ring
            rw [heq]
            have hnn : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
            linarith [hnn]
        _ ≤ (100 * (Γ.card : ℝ) / (2 * ρ)) * (∑ p ∈ u, (p.2 - p.1)) :=
            mul_le_mul_of_nonneg_left hlen_u'
              (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                (mul_nonneg (by norm_num) hρ0.le))
        _ = ∑ p ∈ u, (100 * (Γ.card : ℝ) / (2 * ρ)) * (p.2 - p.1) :=
            Finset.mul_sum ..
        _ ≤ ∑ p ∈ u, 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ) :=
            Finset.sum_le_sum hterm
    have hprod_lower : Real.exp (8 * (Γ.card : ℝ)) ≤
        ∏ p ∈ u, (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ)) := by
      calc Real.exp (8 * (Γ.card : ℝ))
          ≤ Real.exp ((2 / 3) *
              (∑ p ∈ u, 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith [hSumKappa])
        _ ≤ Real.exp (∑ p ∈ u,
              Real.log (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun p hp =>
              two_thirds_mul_le_log_one_add (hκ'_range p hp).1 (hκ'_range p hp).2
        _ = ∏ p ∈ u, (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ)) := by
            rw [Real.exp_sum]
            exact Finset.prod_congr rfl fun p hp =>
              Real.exp_log (by linarith [(hκ'_range p hp).1])
    have hprod_upper : ∏ p ∈ u,
        (1 + 100 * ((p.2 - p.1) / (p.2 + p.1)) * (Γ.card : ℝ)) ≤
        (10 : ℝ) ^ (3 * Γ.card) :=
      le_trans htelescope hratio_bound
    have hle : Real.exp (8 * (Γ.card : ℝ)) ≤ (10 : ℝ) ^ (3 * Γ.card) :=
      le_trans hprod_lower hprod_upper
    have hlogle : 8 * (Γ.card : ℝ) ≤ 3 * (Γ.card : ℝ) * Real.log 10 := by
      have h := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp, Real.log_pow] at h
      push_cast at h
      linarith [h]
    have h8le : (8 : ℝ) ≤ 3 * Real.log 10 := by
      have h' : (8 : ℝ) * (Γ.card : ℝ) ≤ (3 * Real.log 10) * (Γ.card : ℝ) := by
        linarith [hlogle]
      exact le_of_mul_le_mul_right h' hdpos
    have hlog10 := log_ten_lt
    linarith [h8le, hlog10]

end Erdos787Analytic
