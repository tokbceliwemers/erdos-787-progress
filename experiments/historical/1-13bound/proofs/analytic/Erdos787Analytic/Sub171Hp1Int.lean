import Erdos787Analytic.TuranConflict

/-!
# Sub171: interval/stage route to `hp1` — corrected forms and obstructions

Scratch file only: `C:\Temp\opencode\sub171_hp1_int.lean`.

**Build note.** This file imports only `Erdos787Analytic.TuranConflict`.
`MidpointCount.lean` currently does not build: its spliced Sub166 section
references `Sub160AlignedIteration.E160`/`budget160`, but
`Sub160AlignedIteration.lean` imports `MidpointCount` (circular), and
`MidpointCount` does not import it (`lake build
Erdos787Analytic.Sub169Hp1Midpoint` fails with `Unknown identifier
Sub160AlignedIteration.E160` at MidpointCount.lean:30266ff).  The needed
sub170 interval lemmas and sub166 Freiman transfer are therefore copied
below (identical bodies, `171` suffix); `repInt171`/`PInt171` are the
local copies of `Sub71Midpoint.repInt`/`PInt` (= `Sub170Midpoint.*`).

Readings that forced corrections to the assignment text (verified in-tree):

* `Sub71Midpoint.PInt T = ∑ z ∈ T, repInt T (z+z)` is the **linear**
  ordered midpoint triple count (not cubed).
* The sub80 card formula is `(Z i).card = 2 * D63 kf * Q63 kf x ^ i`,
  i.e. `2 * D * (Q ^ i)`; the stage ratio is `Q63 kf x`, **not** `x`.
* `Sub87IntervalFinal.final_interval_bound`'s `hP1` is quantified over
  arbitrary tuples `(Xp, Dr, N, X'', f)` with only `X'' ⊆ Xp`,
  `|Xp|/2 ≤ |X''|`, doubling on `Xp`, Freiman iso, `N` bound and
  `Odd N`.  There is **no** stage-union structure on `X''` and no
  interval-density hypothesis available.  Hence the density route
  proves `hp1` for **stage unions** (`hp1_171` below), and cannot, as
  stated, discharge `hP1` for arbitrary sub87 tuples
  (obstructions `not_stage_density_i1_171`, `density_obstruction171`).
* Stage density at `i = 1` is not implied by the sub80 components
  (the card formula there starts at `0 < i`, so `Z 0` is unconstrained
  beyond `PrefixFamily`); the proved form is for `2 ≤ i ≤ t` and uses
  `Q ≥ 30`, available since `4k^29 ≤ Q` in the bundle.
* Denominators: for **stage unions** the interval route gives
  `|S|²/(5t) ≤ midRepSum44 S`; the `Mdbl²` form follows from
  `5t ≤ (Mdbl kf)²` (`five_mul_le_Mdbl_sq171` discharges it from
  `(t:ℝ) ≤ kf^300`), and the `exp` form then follows because
  `(Mdbl kf)² ≤ 8·exp(363kf)` (`Mdbl_sq_le_eight_exp171`, from
  `log_Mdbl_le_181`), i.e. the `Mdbl²` bound is the stronger one.
* `final_conditional171` is `Sub87IntervalFinal.final_interval_bound`
  with its two per-tuple inputs named `hP1_171` (Mdbl² form, verbatim)
  and `hRep171` (verbatim).  Neither is discharged by the interval
  route for arbitrary tuples: `hP1_171` needs the sub169
  iteration162/`hMid167` route (blocked above by the MidpointCount
  circular-import build failure), and `hRep171` (`MidAvgExtRep44`)
  would need the sub117 density floor for extension sets, which
  good-prefix `τ`-bounds do not provide.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub171Hp1Int

/-! ## Part 0: local copies (sub71/sub170 bodies) and sub170 interval helpers -/

/-- Local copy of `Sub71Midpoint.repInt` (identical body). -/
def repInt171 (T : Finset ℤ) (s : ℤ) : ℕ :=
  ((T ×ˢ T).filter fun q => q.1 + q.2 = s).card

/-- Local copy of `Sub71Midpoint.PInt` (identical body): the ordered
midpoint triple count `∑ z ∈ T, repInt T (z+z)`. -/
def PInt171 (T : Finset ℤ) : ℕ :=
  ∑ z ∈ T, repInt171 T (z + z)

theorem eq_two_mul_ediv_two_of_even171 {s : ℤ} (hs : Even s) :
    s = 2 * (s / 2) := by
  obtain ⟨k, hk⟩ := hs
  omega

theorem midpoint_mem_Icc171 {L : ℕ} {x y : ℤ}
    (hx : x ∈ Finset.Icc 0 (L : ℤ)) (hy : y ∈ Finset.Icc 0 (L : ℤ))
    (hs : Even (x + y)) : (x + y) / 2 ∈ Finset.Icc 0 (L : ℤ) := by
  obtain ⟨k, hk⟩ := hs
  rw [Finset.mem_Icc] at hx hy ⊢
  constructor <;> omega

theorem card_Icc_zero171 (L : ℕ) :
    (Finset.Icc (0 : ℤ) (L : ℤ)).card = L + 1 := by
  simp [Int.card_Icc]

/-- Even-sum pairs in `[0,L]²` number at least `(L+1)²/2`
(copy of sub170's `even_pairs_card_ge170`). -/
theorem even_pairs_card_ge171 (L : ℕ) :
    (((L + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
      ((((Finset.Icc (0 : ℤ) (L : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (L : ℤ))).filter
        fun q => Even (q.1 + q.2)).card : ℝ) := by
  classical
  set I := Finset.Icc (0 : ℤ) (L : ℤ) with hIdef
  set E := I.filter (fun x => Even x) with hEdef
  set O := I.filter (fun x => ¬ Even x) with hOdef
  have hEO : E.card + O.card = I.card :=
    Finset.card_filter_add_card_filter_not (fun x => Even x)
  have hIcard : I.card = L + 1 := card_Icc_zero171 L
  have hsub : (E ×ˢ E) ∪ (O ×ˢ O) ⊆
      (I ×ˢ I).filter (fun q => Even (q.1 + q.2)) := by
    intro q hq
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hq
    rw [Finset.mem_filter, Finset.mem_product]
    rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · rw [hEdef, Finset.mem_filter] at hq1 hq2
      exact ⟨⟨hq1.1, hq2.1⟩, hq1.2.add hq2.2⟩
    · rw [hOdef, Finset.mem_filter] at hq1 hq2
      refine ⟨⟨hq1.1, hq2.1⟩, ?_⟩
      rw [Int.even_add]
      exact iff_of_false hq1.2 hq2.2
  have hdisj : Disjoint (E ×ˢ E) (O ×ˢ O) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_product] at hq1 hq2
    rw [hEdef, Finset.mem_filter] at hq1
    rw [hOdef, Finset.mem_filter] at hq2
    exact hq2.1.2 hq1.1.2
  have hunion : ((E ×ˢ E) ∪ (O ×ˢ O)).card = E.card ^ 2 + O.card ^ 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product,
      Finset.card_product]
    ring
  have hleNat : E.card ^ 2 + O.card ^ 2 ≤
      ((I ×ˢ I).filter (fun q => Even (q.1 + q.2))).card := by
    rw [← hunion]
    exact Finset.card_le_card hsub
  have hleR : ((E.card : ℝ)) ^ 2 + ((O.card : ℝ)) ^ 2 ≤
      ((((Finset.Icc (0 : ℤ) (L : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (L : ℤ))).filter
        fun q => Even (q.1 + q.2)).card : ℝ) := by
    have h := hleNat
    rw [hIdef] at h
    exact_mod_cast h
  have hsumR : ((E.card : ℝ)) + ((O.card : ℝ)) = (((L + 1 : ℕ) : ℝ)) := by
    have h : E.card + O.card = L + 1 := by rw [hEO, hIcard]
    exact_mod_cast h
  nlinarith [hleR, hsumR, sq_nonneg ((E.card : ℝ) - (O.card : ℝ))]

/-! ## Part 1: Freiman transfer (copy of sub166's lemma, over TuranConflict) -/

/-- **Transfer:** `midRepSum44` of a Freiman-order-2 image equals the
integer triple count sum `PInt171 X` (copy of sub166's
`midRepSum44_image_freiman_166`, conclusions identified). -/
theorem midRepSum44_eq_PInt171 {N : ℕ} [NeZero N] {X : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X : Set ℤ) (↑(X.image f) : Set (ZMod N)) f) :
    Sub44Propagation.midRepSum44 (X.image f)
      = ((PInt171 X : ℕ) : ℝ) := by
  classical
  have hinj : Set.InjOn f (↑X : Set ℤ) :=
    Set.InjOn.mono (Set.Subset.refl _) hf.bijOn.injOn
  have hrep : ∀ z ∈ X, Sub44Propagation.rep44 (X.image f) (f z + f z)
      = ((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card := by
    intro z hz
    unfold Sub44Propagation.rep44
    symm
    apply Finset.card_bij (fun p _ => (f p.1, f p.2))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpXX, hpsum⟩ := hp
      rw [Finset.mem_product] at hpXX
      constructor
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_image.mpr ⟨p.1, hpXX.1, rfl⟩,
          Finset.mem_image.mpr ⟨p.2, hpXX.2, rfl⟩⟩
      · exact (Sub13Freiman.freimanIso_map_add_iff hf
          (Finset.mem_coe.mpr hpXX.1) (Finset.mem_coe.mpr hpXX.2)
          (Finset.mem_coe.mpr hz)).mpr hpsum
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      rw [Finset.mem_product] at hp hq
      simp only [Prod.mk.injEq] at heq
      have h1 : p.1 = q.1 := hinj (Finset.mem_coe.mpr hp.1.1)
        (Finset.mem_coe.mpr hq.1.1) heq.1
      have h2 : p.2 = q.2 := hinj (Finset.mem_coe.mpr hp.1.2)
        (Finset.mem_coe.mpr hq.1.2) heq.2
      exact Prod.ext h1 h2
    · intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwXX, hwsum⟩ := hw
      rw [Finset.mem_product] at hwXX
      obtain ⟨x, hxX, hxeq⟩ := Finset.mem_image.mp hwXX.1
      obtain ⟨y, hyX, hyeq⟩ := Finset.mem_image.mp hwXX.2
      refine ⟨(x, y), ?_, Prod.ext hxeq hyeq⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hxX, hyX⟩, ?_⟩
      exact (Sub13Freiman.freimanIso_map_add_iff hf
        (Finset.mem_coe.mpr hxX) (Finset.mem_coe.mpr hyX)
        (Finset.mem_coe.mpr hz)).mp (by rw [hxeq, hyeq]; exact hwsum)
  have hsum : Sub44Propagation.midRepSum44 (X.image f)
      = ∑ z ∈ X, (((X ×ˢ X).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
    unfold Sub44Propagation.midRepSum44
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [hrep z hz]
    · intro x hx y hy hxy
      exact hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
  rw [hsum]
  simp [PInt171, repInt171, Nat.cast_sum]

/-! ## Part 2: generalized interval midpoint (`interval_midpoint_general171`)

Adaptation of sub170's `interval_midpoint170` proof with the `(L+1)/10`
hypothesis replaced by a general real density `c`. -/

/-- **General-density interval midpoint.** For `A ⊆ [0,L]` with
`((Icc 0 L) \ A).card ≤ c * (L+1)` (real), `(1/2 - 3c)(L+1)² ≤ PInt171 A`. -/
theorem interval_midpoint_general171 {L : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 0 (L : ℤ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : (((Finset.Icc 0 (L : ℤ)) \ A).card : ℝ)
      ≤ c * (((L + 1 : ℕ) : ℝ))) :
    (1 / 2 - 3 * c) * (((L + 1 : ℕ) : ℝ)) ^ 2
      ≤ ((PInt171 A : ℕ) : ℝ) := by
  classical
  set I := Finset.Icc (0 : ℤ) (L : ℤ) with hIdef
  set C := I \ A with hCdef
  set EvenI := (I ×ˢ I).filter (fun q => Even (q.1 + q.2)) with hEvenIdef
  set Good := (A ×ˢ A).filter (fun q => Even (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ A)
    with hGooddef
  set BadX := (I ×ˢ I).filter (fun q => q.1 ∉ A) with hBadXdef
  set BadY := (I ×ˢ I).filter (fun q => q.2 ∉ A) with hBadYdef
  set BadM := (I ×ˢ I).filter
    (fun q => Even (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ C) with hBadMdef
  have hcover : EvenI ⊆ Good ∪ BadX ∪ BadY ∪ BadM := by
    intro q hq
    rw [hEvenIdef, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1I, hq2I⟩, heven⟩ := hq
    by_cases hxA : q.1 ∈ A
    · by_cases hyA : q.2 ∈ A
      · by_cases hmidA : (q.1 + q.2) / 2 ∈ A
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ ?_))
          rw [hGooddef, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hxA, hyA⟩, heven, hmidA⟩
        · refine Finset.mem_union_right _ ?_
          rw [hBadMdef, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hq1I, hq2I⟩, heven, ?_⟩
          rw [hCdef, Finset.mem_sdiff]
          exact ⟨midpoint_mem_Icc171 hq1I hq2I heven, hmidA⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [hBadYdef, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq1I, hq2I⟩, hyA⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_))
      rw [hBadXdef, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq1I, hq2I⟩, hxA⟩
  have hcardcover : EvenI.card ≤ Good.card + BadX.card + BadY.card + BadM.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Good ∪ BadX ∪ BadY) BadM
    have h3 := Finset.card_union_le (Good ∪ BadX) BadY
    have h4 := Finset.card_union_le Good BadX
    omega
  have hBadX : BadX.card ≤ C.card * I.card := by
    calc BadX.card ≤ (C ×ˢ I).card := by
          refine Finset.card_le_card (fun q hq => ?_)
          rw [hBadXdef, Finset.mem_filter, Finset.mem_product] at hq
          rw [Finset.mem_product]
          refine ⟨?_, hq.1.2⟩
          rw [hCdef, Finset.mem_sdiff]
          exact ⟨hq.1.1, hq.2⟩
      _ = C.card * I.card := Finset.card_product C I
  have hBadY : BadY.card ≤ C.card * I.card := by
    calc BadY.card ≤ (I ×ˢ C).card := by
          refine Finset.card_le_card (fun q hq => ?_)
          rw [hBadYdef, Finset.mem_filter, Finset.mem_product] at hq
          rw [Finset.mem_product]
          refine ⟨hq.1.1, ?_⟩
          rw [hCdef, Finset.mem_sdiff]
          exact ⟨hq.1.2, hq.2⟩
      _ = C.card * I.card := by rw [Finset.card_product, mul_comm]
  have hBadM : BadM.card ≤ I.card * C.card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun q : ℤ × ℤ => (q.1 + q.2) / 2) ?_ I.card ?_
    · intro q hq
      rw [hBadMdef, Finset.mem_filter] at hq
      exact hq.2.2
    · intro b _
      refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        rw [hBadMdef, Finset.mem_filter, Finset.mem_product] at hq
        exact hq.1.1.1
      · intro q hq r hr hqr
        rw [Finset.mem_coe, Finset.mem_filter] at hq hr
        obtain ⟨hqM, hqfb⟩ := hq
        obtain ⟨hrM, hrfb⟩ := hr
        rw [hBadMdef, Finset.mem_filter] at hqM hrM
        have eq1 : q.1 + q.2 = 2 * b := by
          have h := eq_two_mul_ediv_two_of_even171 hqM.2.1
          rw [hqfb] at h
          exact h
        have eq2 : r.1 + r.2 = 2 * b := by
          have h := eq_two_mul_ediv_two_of_even171 hrM.2.1
          rw [hrfb] at h
          exact h
        have hqr1 : q.1 = r.1 := hqr
        exact Prod.ext hqr1 (by omega)
  have hGoodP : Good.card ≤ PInt171 A := by
    have hsig : (A.sigma (fun z => (A ×ˢ A).filter
        (fun q => q.1 + q.2 = z + z))).card = PInt171 A := by
      simp [PInt171, repInt171, Finset.card_sigma]
    rw [← hsig]
    refine Finset.card_le_card_of_injOn (fun q => ⟨(q.1 + q.2) / 2, q⟩) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, hGooddef, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, heven, hmid⟩ := hq
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨hmid, ?_⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hq1, hq2⟩, ?_⟩
      obtain ⟨k, hk⟩ := heven
      have hmidk : (q.1 + q.2) / 2 = k := by omega
      show q.1 + q.2 = (q.1 + q.2) / 2 + (q.1 + q.2) / 2
      rw [hmidk]
      omega
    · intro q _ r _ h
      have h2 := congrArg Sigma.snd h
      simpa using h2
  have hIcard : I.card = L + 1 := card_Icc_zero171 L
  have hEvenR : (((L + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ (EvenI.card : ℝ) := by
    rw [hEvenIdef, hIdef]
    exact even_pairs_card_ge171 L
  have hcoverR : (EvenI.card : ℝ) ≤ (Good.card : ℝ) + (BadX.card : ℝ) +
      (BadY.card : ℝ) + (BadM.card : ℝ) := by
    exact_mod_cast hcardcover
  have hBadXR : (BadX.card : ℝ) ≤ (C.card : ℝ) * (((L + 1 : ℕ) : ℝ)) := by
    have h := hBadX
    rw [hIcard] at h
    exact_mod_cast h
  have hBadYR : (BadY.card : ℝ) ≤ (C.card : ℝ) * (((L + 1 : ℕ) : ℝ)) := by
    have h := hBadY
    rw [hIcard] at h
    exact_mod_cast h
  have hBadMR : (BadM.card : ℝ) ≤ (((L + 1 : ℕ) : ℝ)) * (C.card : ℝ) := by
    have h := hBadM
    rw [hIcard] at h
    exact_mod_cast h
  have hCcard : (C.card : ℝ) ≤ c * (((L + 1 : ℕ) : ℝ)) := hc
  have hMnn : (0 : ℝ) ≤ (((L + 1 : ℕ) : ℝ)) := by positivity
  have hmul1 : (C.card : ℝ) * (((L + 1 : ℕ) : ℝ))
      ≤ c * (((L + 1 : ℕ) : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hCcard hMnn
    calc (C.card : ℝ) * (((L + 1 : ℕ) : ℝ))
        ≤ (c * (((L + 1 : ℕ) : ℝ))) * (((L + 1 : ℕ) : ℝ)) := h
      _ = c * (((L + 1 : ℕ) : ℝ)) ^ 2 := by ring
  have hmul2 : (((L + 1 : ℕ) : ℝ)) * (C.card : ℝ)
      ≤ c * (((L + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [mul_comm (((L + 1 : ℕ) : ℝ)) (C.card : ℝ)]
    exact hmul1
  have hGoodR : (Good.card : ℝ) ≤ ((PInt171 A : ℕ) : ℝ) := by
    exact_mod_cast hGoodP
  nlinarith [hEvenR, hcoverR, hBadXR, hBadYR, hBadMR, hGoodR, hmul1, hmul2]

/-- Cardinal form: if `3c ≤ 1/2`, then `|A|²(1/2 - 3c) ≤ PInt171 A`. -/
theorem interval_midpoint_card_general171 {L : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 0 (L : ℤ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : (((Finset.Icc 0 (L : ℤ)) \ A).card : ℝ)
      ≤ c * (((L + 1 : ℕ) : ℝ)))
    (hc1 : 3 * c ≤ 1 / 2) :
    ((A.card : ℝ)) ^ 2 * (1 / 2 - 3 * c)
      ≤ ((PInt171 A : ℕ) : ℝ) := by
  have h1 := interval_midpoint_general171 hA c hc0 hc
  have hAcard : A.card ≤ L + 1 := by
    have h := Finset.card_le_card hA
    rw [card_Icc_zero171] at h
    exact h
  have hsq : ((A.card : ℝ)) ^ 2 ≤ (((L + 1 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hAcard) 2
  have hfac : (0 : ℝ) ≤ 1 / 2 - 3 * c := by linarith
  have h2 := mul_le_mul_of_nonneg_left hsq hfac
  calc ((A.card : ℝ)) ^ 2 * (1 / 2 - 3 * c)
      = (1 / 2 - 3 * c) * ((A.card : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 2 - 3 * c) * (((L + 1 : ℕ) : ℝ)) ^ 2 := h2
    _ ≤ ((PInt171 A : ℕ) : ℝ) := h1

/-- The `c = 1/10` specialization: `|A|²/5 ≤ PInt171 A`. -/
theorem interval_midpoint_tenth171 {L : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 0 (L : ℤ))
    (hc : (((Finset.Icc 0 (L : ℤ)) \ A).card : ℝ)
      ≤ (1 / 10) * (((L + 1 : ℕ) : ℝ))) :
    ((A.card : ℝ)) ^ 2 / 5 ≤ ((PInt171 A : ℕ) : ℝ) := by
  have h := interval_midpoint_card_general171 hA (1 / 10) (by norm_num) hc
    (by norm_num)
  have e : ((A.card : ℝ)) ^ 2 * (1 / 2 - 3 * (1 / 10 : ℝ))
      = ((A.card : ℝ)) ^ 2 / 5 := by ring
  rwa [e] at h

/-! ## Part 3: translation invariance of `repInt171`/`PInt171` -/

/-- Representation counts are translation invariant. -/
theorem repInt171_image_add (A : Finset ℤ) (t s : ℤ) :
    repInt171 (A.image (fun x => x + t)) (s + (t + t))
      = repInt171 A s := by
  unfold repInt171
  apply Finset.card_bij (fun q _ => (q.1 - t, q.2 - t))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hqsum⟩ := hq
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hq1
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hq2
    have e1 : q.1 - t = a := by rw [← haeq]; ring
    have e2 : q.2 - t = b := by rw [← hbeq]; ring
    refine ⟨⟨by rw [e1]; exact ha, by rw [e2]; exact hb⟩, ?_⟩
    linarith [hqsum]
  · intro q _ r _ hqr
    have h1 : q.1 - t = r.1 - t := by
      have := congrArg Prod.fst hqr; simpa using this
    have h2 : q.2 - t = r.2 - t := by
      have := congrArg Prod.snd hqr; simpa using this
    exact Prod.ext (by linarith) (by linarith)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, hqsum⟩ := hq
    refine ⟨(q.1 + t, q.2 + t), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem _ hq1, Finset.mem_image_of_mem _ hq2⟩, ?_⟩
      linarith [hqsum]
    · exact Prod.ext (by ring) (by ring)

/-- `PInt171` is invariant under translation by `+t`. -/
theorem PInt171_image_add (A : Finset ℤ) (t : ℤ) :
    PInt171 (A.image (fun x => x + t)) = PInt171 A := by
  unfold PInt171
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z _
    have h := repInt171_image_add A t (z + z)
    rwa [show (z + z) + (t + t) = (z + t) + (z + t) by ring] at h
  · intro x _ y _ hxy
    change x + t = y + t at hxy
    linarith

/-- `PInt171` is invariant under translation by `-t`. -/
theorem PInt171_image_sub (A : Finset ℤ) (t : ℤ) :
    PInt171 (A.image (fun x => x - t)) = PInt171 A := by
  have e : (fun x : ℤ => x - t) = (fun x : ℤ => x + (-t)) := by
    funext x; ring
  rw [e]
  exact PInt171_image_add A (-t)

/-- Cardinal of a translate by `-lo`. -/
theorem card_image_sub171 (A : Finset ℤ) (lo : ℤ) :
    (A.image (fun x => x - lo)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x _ y _ hxy
  change x - lo = y - lo at hxy
  linarith

/-- Complement cardinality is preserved by the shift `x ↦ x - lo`. -/
theorem card_sdiff_image_sub171 {A : Finset ℤ} {lo : ℤ} {L : ℕ} :
    (((Finset.Icc 0 (L : ℤ)) \ A.image (fun x => x - lo)).card)
      = (((Finset.Icc lo (lo + (L : ℤ))) \ A).card) := by
  apply Finset.card_bij (fun x _ => x + lo)
  · intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    obtain ⟨hxI, hxA⟩ := hx
    rw [Finset.mem_Icc] at hxI ⊢
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro hxA'
    apply hxA
    exact Finset.mem_image.mpr ⟨x + lo, hxA', by ring⟩
  · intro x _ y _ hxy
    linarith
  · intro y hy
    rw [Finset.mem_sdiff] at hy
    obtain ⟨hyI, hyA⟩ := hy
    rw [Finset.mem_Icc] at hyI
    refine ⟨y - lo, ?_, by ring⟩
    rw [Finset.mem_sdiff]
    constructor
    · rw [Finset.mem_Icc]
      constructor <;> linarith [hyI.1, hyI.2]
    · intro hmem
      obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
      apply hyA
      change a - lo = y - lo at haeq
      have : a = y := by linarith [haeq]
      rwa [this] at ha

/-! ## Part 4: upward-closed tails and the difference bound -/

/-- An upward-closed nonempty `T ⊆ [1,n]` is the tail interval
`Icc (min' T) n`. -/
theorem eq_Icc_min'_of_upward171 {T : Finset ℤ} {n : ℕ}
    (hT : T ⊆ Finset.Icc 1 (n : ℤ))
    (hup : ∀ t ∈ T, ∀ y ∈ Finset.Icc 1 (n : ℤ), t ≤ y → y ∈ T)
    (hne : T.Nonempty) :
    T = Finset.Icc (T.min' hne) (n : ℤ) := by
  ext y
  simp only [Finset.mem_Icc]
  constructor
  · intro hy
    exact ⟨Finset.min'_le _ _ hy, (Finset.mem_Icc.mp (hT hy)).2⟩
  · intro ⟨h1, h2⟩
    have hmin_mem : T.min' hne ∈ T := Finset.min'_mem _ _
    have hmin_ge : (1 : ℤ) ≤ T.min' hne :=
      (Finset.mem_Icc.mp (hT hmin_mem)).1
    exact hup _ hmin_mem y (Finset.mem_Icc.mpr ⟨le_trans hmin_ge h1, h2⟩) h1

/-- Two elements of an upward-closed `T ⊆ [1,n]` differ by less than
`|T|`: the interval between them lies in `T`. -/
theorem abs_sub_lt_card171 {T : Finset ℤ} {n : ℕ}
    (hT : T ⊆ Finset.Icc 1 (n : ℤ))
    (hup : ∀ t ∈ T, ∀ y ∈ Finset.Icc 1 (n : ℤ), t ≤ y → y ∈ T)
    {a b : ℤ} (ha : a ∈ T) (hb : b ∈ T) :
    |a - b| < ((T.card : ℕ) : ℤ) := by
  have hsub : ∀ {u v : ℤ}, u ∈ T → v ∈ T → u ≤ v → Finset.Icc u v ⊆ T := by
    intro u v hu hv huv y hy
    rw [Finset.mem_Icc] at hy
    have hu1 : (1 : ℤ) ≤ u := (Finset.mem_Icc.mp (hT hu)).1
    have hvn : v ≤ (n : ℤ) := (Finset.mem_Icc.mp (hT hv)).2
    exact hup u hu y (Finset.mem_Icc.mpr ⟨le_trans hu1 hy.1, le_trans hy.2 hvn⟩) hy.1
  rcases le_total a b with hab | hab
  · have hcard := Finset.card_le_card (hsub ha hb hab)
    rw [Int.card_Icc] at hcard
    have hcast : (((b + 1 - a).toNat : ℕ) : ℤ) = b + 1 - a :=
      Int.toNat_of_nonneg (by linarith)
    have h2 : (b + 1 - a : ℤ) ≤ ((T.card : ℕ) : ℤ) := by
      have h3 : (((b + 1 - a).toNat : ℕ) : ℤ) ≤ ((T.card : ℕ) : ℤ) := by
        exact_mod_cast hcard
      rwa [hcast] at h3
    rw [show |a - b| = b - a by
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)]; ring]
    omega
  · have hcard := Finset.card_le_card (hsub hb ha hab)
    rw [Int.card_Icc] at hcard
    have hcast : (((a + 1 - b).toNat : ℕ) : ℤ) = a + 1 - b :=
      Int.toNat_of_nonneg (by linarith)
    have h2 : (a + 1 - b : ℤ) ≤ ((T.card : ℕ) : ℤ) := by
      have h3 : (((a + 1 - b).toNat : ℕ) : ℤ) ≤ ((T.card : ℕ) : ℤ) := by
        exact_mod_cast hcard
      rwa [hcast] at h3
    rw [abs_of_nonneg (by linarith : (0 : ℤ) ≤ a - b)]
    omega

/-! ## Part 5: stage density (`stage_density171`)

`stageCandidate Z i S = Z i \ (Z (i-1) ∪ (Z (i-1) - S))`.  The removed
set lies in `Z (i-1) ∪ ((Z (i-1) - S) ∩ Z i)`; the second piece lies in
the difference interval of `Z (i-1)`, of cardinality `≤ 2|Z (i-1)|`
by `abs_sub_lt_card171`.  Hence `removed ≤ 3|Z (i-1)|`, i.e. removed
fraction `≤ 3/Q` where `Q` is the stage ratio.  This needs `i ≥ 2`
(so the card formula applies at `i-1`) — see `not_stage_density_i1_171`. -/

/-- **Stage density (ratio form).** For `2 ≤ i ≤ t`, with the sub80 card
formula `(Z j).card = 2 * D * Q ^ j` and `S ⊆ Z (i-1)`:
`removed * Q ≤ 3 * |Z i|` (ℕ) and `removed ≤ (3/Q) * |Z i|` (ℝ). -/
theorem stage_density171 {n D Q t i : ℕ} {Z : ℕ → Finset ℤ} {S : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hi : 2 ≤ i) (hit : i ≤ t)
    (hS : S ⊆ Z (i - 1)) :
    ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * Q
        ≤ 3 * (Z i).card
      ∧ (((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card : ℝ))
        ≤ (3 / (Q : ℝ)) * (((Z i).card : ℝ)) := by
  classical
  set m : ℕ := (Z (i - 1)).card with hmdef
  have hi1 : 0 < i - 1 := by omega
  have hcard_i : (Z i).card = 2 * D * Q ^ i := hcard i (by omega) hit
  have hcard_im1 : (Z (i - 1)).card = 2 * D * Q ^ (i - 1) :=
    hcard (i - 1) hi1 (by omega)
  have hZi_eq : (Z i).card = Q * m := by
    have hpow : Q ^ i = Q * Q ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    calc (Z i).card = 2 * D * Q ^ i := hcard_i
      _ = Q * (2 * D * Q ^ (i - 1)) := by rw [hpow]; ring
      _ = Q * m := by rw [← hcard_im1]
  have hsubR : Z i \ Sub42PrefixBridge.stageCandidate Z i S
      ⊆ Z (i - 1) ∪ ((Z (i - 1) - S) ∩ Z i) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    obtain ⟨hyZi, hystage⟩ := hy
    by_cases hy1 : y ∈ Z (i - 1)
    · exact Finset.mem_union_left _ hy1
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hyZi⟩)
      by_contra hnot
      exact hystage (Sub42PrefixBridge.mem_stageCandidate.mpr
        ⟨hyZi, hy1, hnot⟩)
  have hdiff : (Z (i - 1) - S) ∩ Z i
      ⊆ Finset.Icc (-((m : ℤ)) + 1) (((m : ℤ)) - 1) := by
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨z, hz, s, hs, hws⟩ := Finset.mem_sub.mp hw.1
    have hsZ : s ∈ Z (i - 1) := hS hs
    have habs := abs_sub_lt_card171 (T := Z (i - 1)) (n := n)
      (hZ.1 (i - 1)) (hZ.2.2 (i - 1)) hz hsZ
    rw [← hmdef] at habs
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hcardIcc : (Finset.Icc (-((m : ℤ)) + 1) (((m : ℤ)) - 1)).card ≤ 2 * m := by
    rw [Int.card_Icc]
    have e : ((m : ℤ) - 1) + 1 - (-((m : ℤ)) + 1) = 2 * (m : ℤ) - 1 := by ring
    rw [e]
    omega
  have hRnat : (Z i \ Sub42PrefixBridge.stageCandidate Z i S).card ≤ 3 * m := by
    have h1 := Finset.card_le_card hsubR
    have h2 := Finset.card_union_le (Z (i - 1)) ((Z (i - 1) - S) ∩ Z i)
    have h3 : ((Z (i - 1) - S) ∩ Z i).card ≤ 2 * m :=
      le_trans (Finset.card_le_card hdiff) hcardIcc
    omega
  constructor
  · calc ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * Q
        ≤ (3 * m) * Q := Nat.mul_le_mul_right Q hRnat
      _ = 3 * (Q * m) := by ring
      _ = 3 * (Z i).card := by rw [hZi_eq]
  · have hnat : ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * Q
        ≤ 3 * (Z i).card := by
      calc ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * Q
          ≤ (3 * m) * Q := Nat.mul_le_mul_right Q hRnat
        _ = 3 * (Q * m) := by ring
        _ = 3 * (Z i).card := by rw [hZi_eq]
    have hcast : (((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card : ℝ))
        * (Q : ℝ) ≤ 3 * (((Z i).card : ℝ)) := by
      exact_mod_cast hnat
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith [hcast]

/-- **Stage density (tenth form).** With `30 ≤ Q`:
`removed * 10 ≤ |Z i|` (ℕ) and `removed ≤ |Z i| / 10` (ℝ). -/
theorem stage_density_tenth171 {n D Q t i : ℕ} {Z : ℕ → Finset ℤ} {S : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (hi : 2 ≤ i) (hit : i ≤ t)
    (hS : S ⊆ Z (i - 1)) :
    ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * 10
        ≤ (Z i).card
      ∧ (((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card : ℝ))
        ≤ (1 / 10) * (((Z i).card : ℝ)) := by
  have h := (stage_density171 hZ hcard hD (by omega) hi hit hS).1
  have h30 : ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * 30
      ≤ ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * Q :=
    Nat.mul_le_mul_left _ hQ
  constructor
  · omega
  · have hcast : (((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card : ℝ))
        * 10 ≤ (((Z i).card : ℝ)) := by
      have hnat : ((Z i \ Sub42PrefixBridge.stageCandidate Z i S).card) * 10
          ≤ (Z i).card := by omega
      exact_mod_cast hnat
    linarith [hcast]

/-! ## Part 6: single-stage midpoint bound -/

/-- **Single-stage bound:** for `2 ≤ i ≤ t` and `30 ≤ Q`,
`|stageCandidate Z i S|² / 5 ≤ PInt171 (stageCandidate Z i S)`.
Proof: `Z i` is the tail interval `Icc lo n`; shifting by `-lo` and
applying `interval_midpoint_card_general171` at `c = 3/Q ≤ 3/30`. -/
theorem stage_PInt171 {n D Q t i : ℕ} {Z : ℕ → Finset ℤ} {S : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (hi : 2 ≤ i) (hit : i ≤ t)
    (hS : S ⊆ Z (i - 1)) :
    (((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ^ 2 / 5
      ≤ ((PInt171
          (Sub42PrefixBridge.stageCandidate Z i S) : ℕ) : ℝ) := by
  classical
  set A : Finset ℤ := Sub42PrefixBridge.stageCandidate Z i S with hAdef
  have hAzi : A ⊆ Z i := Finset.sdiff_subset
  have hcard_i : (Z i).card = 2 * D * Q ^ i := hcard i (by omega) hit
  have hZi_pos : 0 < (Z i).card := by
    rw [hcard_i]
    have hD0 : 0 < D := by omega
    have hQ0 : 0 < Q := by omega
    positivity
  have hZne : (Z i).Nonempty := Finset.card_pos.mp hZi_pos
  set lo : ℤ := (Z i).min' hZne with hlodef
  have hZeq : Z i = Finset.Icc lo (n : ℤ) :=
    eq_Icc_min'_of_upward171 (hZ.1 i) (hZ.2.2 i) hZne
  have hlo_mem : lo ∈ Z i := Finset.min'_mem _ _
  have hlo_n : lo ≤ (n : ℤ) := (Finset.mem_Icc.mp ((hZ.1 i) hlo_mem)).2
  set L : ℕ := ((n : ℤ) - lo).toNat with hLdef
  have hLcast : ((L : ℕ) : ℤ) = (n : ℤ) - lo :=
    Int.toNat_of_nonneg (by linarith)
  have hA'sub : A.image (fun x => x - lo) ⊆ Finset.Icc 0 (L : ℤ) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have haZi : a ∈ Z i := hAzi ha
    rw [hZeq, Finset.mem_Icc] at haZi
    rw [Finset.mem_Icc]
    constructor
    · linarith [haZi.1]
    · rw [hLcast]; linarith [haZi.2]
  have hcomp : (((Finset.Icc 0 (L : ℤ)) \
        A.image (fun x => x - lo)).card)
      = ((Z i \ A).card) := by
    have hLo : lo + ((L : ℕ) : ℤ) = (n : ℤ) := by
      rw [hLcast]; ring
    calc (((Finset.Icc 0 (L : ℤ)) \ A.image (fun x => x - lo)).card)
        = (((Finset.Icc lo (lo + (L : ℤ))) \ A).card) :=
          card_sdiff_image_sub171
      _ = (((Finset.Icc lo (n : ℤ)) \ A).card) := by rw [hLo]
      _ = ((Z i \ A).card) := by rw [hZeq]
  have hLcard : ((L + 1 : ℕ) : ℝ) = (((Z i).card : ℕ) : ℝ) := by
    have hnat : L + 1 = (Z i).card := by
      rw [hZeq, Int.card_Icc]
      have e : (n : ℤ) + 1 - lo = (((L + 1 : ℕ)) : ℤ) := by
        push_cast
        rw [hLcast]; ring
      rw [e, Int.toNat_natCast]
    exact_mod_cast hnat
  have hcompR : ((((Finset.Icc 0 (L : ℤ)) \
        A.image (fun x => x - lo)).card : ℝ))
      ≤ (3 / (Q : ℝ)) * (((L + 1 : ℕ) : ℝ)) := by
    rw [hcomp, hLcard]
    exact (stage_density171 hZ hcard hD (by omega) hi hit hS).2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hc1 : 3 * (3 / (Q : ℝ)) ≤ 1 / 2 := by
    rw [show 3 * (3 / (Q : ℝ)) = 9 / (Q : ℝ) by ring, div_le_iff₀ hQpos]
    have hQ30 : (30 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hgen := interval_midpoint_card_general171 hA'sub (3 / (Q : ℝ))
    (by positivity) hcompR hc1
  have hfactor : (1 / 5 : ℝ) ≤ 1 / 2 - 3 * (3 / (Q : ℝ)) := by
    have hQ30 : (30 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h9 : (9 : ℝ) / (Q : ℝ) ≤ 9 / 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ30
    rw [show 3 * (3 / (Q : ℝ)) = 9 / (Q : ℝ) by ring]
    norm_num at h9 ⊢
    linarith [h9]
  have hPintEq : PInt171 (A.image (fun x => x - lo))
      = PInt171 A := PInt171_image_sub A lo
  have hcardEq : (A.image (fun x => x - lo)).card = A.card :=
    card_image_sub171 A lo
  calc (((A).card : ℝ)) ^ 2 / 5
      = (((A.image (fun x => x - lo)).card : ℝ)) ^ 2 * (1 / 5) := by
        rw [hcardEq]; ring
    _ ≤ (((A.image (fun x => x - lo)).card : ℝ)) ^ 2
          * (1 / 2 - 3 * (3 / (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hfactor (sq_nonneg _)
    _ ≤ ((PInt171 (A.image (fun x => x - lo)) : ℕ) : ℝ) := hgen
    _ = ((PInt171 A : ℕ) : ℝ) := by rw [hPintEq]

/-! ## Part 7: monotonicity, disjointness, partition -/

/-- `repInt171` is monotone in the set. -/
theorem repInt171_mono {A B : Finset ℤ} (hAB : A ⊆ B) (s : ℤ) :
    repInt171 A s ≤ repInt171 B s := by
  unfold repInt171
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.product_subset_product hAB hAB))

/-- `PInt171` is monotone in the set. -/
theorem PInt171_mono {A B : Finset ℤ} (hAB : A ⊆ B) :
    PInt171 A ≤ PInt171 B := by
  unfold PInt171
  refine le_trans (Finset.sum_le_sum fun z _ => repInt171_mono hAB _) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB
    (fun _ _ _ => Nat.zero_le _)

/-- Sum of `PInt171` over a pairwise-disjoint family is at most
`PInt171` of the union (partition; no factor loss). -/
theorem sum_PInt171_le {ι : Type*} {s : Finset ι} {F : ι → Finset ℤ}
    (hdisj : (s : Set ι).PairwiseDisjoint F) :
    (∑ i ∈ s, PInt171 (F i)) ≤ PInt171 (s.biUnion F) := by
  have h1 : (∑ i ∈ s, PInt171 (F i))
      ≤ ∑ i ∈ s, ∑ z ∈ F i, repInt171 (s.biUnion F) (z + z) := by
    apply Finset.sum_le_sum
    intro i hi
    unfold PInt171
    apply Finset.sum_le_sum
    intro z _
    exact repInt171_mono (Finset.subset_biUnion_of_mem F hi) _
  have h2 : (∑ i ∈ s, ∑ z ∈ F i, repInt171 (s.biUnion F) (z + z))
      = PInt171 (s.biUnion F) :=
    (Finset.sum_biUnion hdisj).symm
  exact le_trans h1 (le_of_eq h2)

/-- Monotonicity of a prefix family from its step inclusions. -/
theorem subset_of_le_of_step171 {Z : ℕ → Finset ℤ}
    (hstep : ∀ i, Z i ⊆ Z (i + 1)) {a b : ℕ} (hab : a ≤ b) :
    Z a ⊆ Z b :=
  monotone_nat_of_le_succ hstep hab

/-- Pairwise disjointness of stages `i ∈ [2,t]` (any `Sseq`). -/
theorem pairwise_disjoint_stage171 {n t : ℕ} {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z) :
    ((Finset.Icc 2 t : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)) := by
  intro i _ j _ hij
  have hmono : ∀ {a b : ℕ}, a ≤ b → Z a ⊆ Z b :=
    fun hab => subset_of_le_of_step171 (hZ.2.1) hab
  simp only [Function.onFun]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [Finset.disjoint_left]
    intro a ha hb
    have haZi : a ∈ Z i := Finset.sdiff_subset ha
    have hb2 := (Sub42PrefixBridge.mem_stageCandidate.mp hb).2.1
    exact hb2 (hmono (show i ≤ j - 1 by omega) haZi)
  · rw [Finset.disjoint_left]
    intro a ha hb
    have hbZj : a ∈ Z j := Finset.sdiff_subset hb
    have ha2 := (Sub42PrefixBridge.mem_stageCandidate.mp ha).2.1
    exact ha2 (hmono (show j ≤ i - 1 by omega) hbZj)

/-! ## Part 8: `hp1` for stage unions (both denominators) -/

/-- **Stage-union midpoint bound:** if `X''` is the disjoint union of
the stages `stageCandidate Z i (Sseq i)`, `2 ≤ i ≤ t`, then
`|X''|²/(5t) ≤ PInt171 X''` (partition + single-stage + Cauchy). -/
theorem stage_union_PInt_ge171 {n D Q t : ℕ} {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i))) :
    ((X''.card : ℝ)) ^ 2 / (5 * (t : ℝ))
      ≤ ((PInt171 X'' : ℕ) : ℝ) := by
  classical
  set s : Finset ℕ := Finset.Icc 2 t with hsdef
  set F : ℕ → Finset ℤ :=
    fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i) with hFdef
  have hdisj : (s : Set ℕ).PairwiseDisjoint F :=
    pairwise_disjoint_stage171 hZ
  have hsumP : (∑ i ∈ s, PInt171 (F i)) ≤ PInt171 X'' := by
    rw [hXeq]
    exact sum_PInt171_le hdisj
  have hstage : ∀ i ∈ s, (((F i).card : ℝ)) ^ 2 / 5
      ≤ ((PInt171 (F i) : ℕ) : ℝ) := by
    intro i hi
    rw [hsdef, Finset.mem_Icc] at hi
    exact stage_PInt171 hZ hcard hD hQ hi.1 hi.2 (hSsub i (by
      rw [Finset.mem_Icc]; exact hi))
  have hsum1 : (∑ i ∈ s, (((F i).card : ℝ)) ^ 2 / 5)
      ≤ ((PInt171 X'' : ℕ) : ℝ) := by
    refine le_trans (Finset.sum_le_sum hstage) ?_
    have hcast : ((∑ i ∈ s, PInt171 (F i) : ℕ) : ℝ)
        ≤ ((PInt171 X'' : ℕ) : ℝ) := by exact_mod_cast hsumP
    rwa [Nat.cast_sum] at hcast
  have hsum2 : (∑ i ∈ s, (((F i).card : ℝ)) ^ 2)
      ≤ 5 * ((PInt171 X'' : ℕ) : ℝ) := by
    rw [← Finset.sum_div] at hsum1
    linarith [hsum1]
  have hcardX : (∑ i ∈ s, (((F i).card : ℝ))) = ((X''.card : ℝ)) := by
    have hnat : (∑ i ∈ s, (F i).card) = X''.card := by
      rw [hXeq]
      exact (Finset.card_biUnion hdisj).symm
    exact_mod_cast hnat
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun i => (((F i).card : ℝ)))
  have hcardle : ((s.card : ℝ)) ≤ (t : ℝ) := by
    have h : s.card = t - 1 := by
      rw [hsdef, Nat.card_Icc]; omega
    rw [h]
    have hle : t - 1 ≤ t := by omega
    exact_mod_cast hle
  have hsumnn : (0 : ℝ) ≤ ∑ i ∈ s, (((F i).card : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htpos : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hXsq : ((X''.card : ℝ)) ^ 2
      ≤ (t : ℝ) * (5 * ((PInt171 X'' : ℕ) : ℝ)) := by
    calc ((X''.card : ℝ)) ^ 2
        = (∑ i ∈ s, (((F i).card : ℝ))) ^ 2 := by rw [hcardX]
      _ ≤ ((s.card : ℝ)) * (∑ i ∈ s, (((F i).card : ℝ)) ^ 2) := hcauchy
      _ ≤ (t : ℝ) * (5 * ((PInt171 X'' : ℕ) : ℝ)) :=
          mul_le_mul hcardle hsum2 hsumnn htpos
  have htpos' : (0 : ℝ) < 5 * (t : ℝ) := by
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    positivity
  rw [div_le_iff₀ htpos']
  nlinarith [hXsq]

/-- `(Mdbl kf)² ≤ 8·exp(363·kf)` from `log_Mdbl_le_181`. -/
theorem Mdbl_sq_le_eight_exp171 {kf : ℕ} (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ)) :
    (Sub69MdblBound.Mdbl kf) ^ 2 ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  have hlog := Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig
  have hpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Mdbl (by omega))
  have h1 : (Sub69MdblBound.Mdbl kf) ^ 2 ≤ Real.exp (362 * (kf : ℝ)) := by
    rw [← Real.log_le_iff_le_exp (pow_pos hpos 2), Real.log_pow]
    push_cast
    linarith [hlog]
  have h2 : Real.exp (362 * (kf : ℝ)) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have e : Real.exp (363 * (kf : ℝ))
        = Real.exp (362 * (kf : ℝ)) * Real.exp (kf : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hke : (1 : ℝ) ≤ Real.exp (kf : ℝ) :=
      Real.one_le_exp (Nat.cast_nonneg _)
    have hE := Real.exp_pos (362 * (kf : ℝ))
    rw [e]
    have h3 : Real.exp (362 * (kf : ℝ))
        ≤ Real.exp (362 * (kf : ℝ)) * Real.exp (kf : ℝ) :=
      le_mul_of_one_le_right hE.le hke
    nlinarith [h3, hE]
  exact le_trans h1 h2

set_option maxRecDepth 10000 in
/-- `5t ≤ (Mdbl kf)²` from `(t:ℝ) ≤ kf^300` and `kf^181 < Mdbl kf`. -/
theorem five_mul_le_Mdbl_sq171 {kf t : ℕ} (hk2 : 2 ≤ kf)
    (ht300 : (t : ℝ) ≤ (kf : ℝ) ^ 300) :
    5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2 := by
  have h181 := Sub69MdblBound.pow181_lt_Mdbl (show 1 ≤ kf by omega)
  have hsq : ((kf : ℝ) ^ 181) ^ 2 ≤ (Sub69MdblBound.Mdbl kf) ^ 2 := by
    have h := pow_lt_pow_left₀ h181 (pow_nonneg (Nat.cast_nonneg _) 181)
      (show (2 : ℕ) ≠ 0 by norm_num)
    exact h.le
  have hk62 : (5 : ℝ) ≤ (kf : ℝ) ^ 62 := by
    have h2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 62
    norm_num at h ⊢
    linarith [h]
  calc 5 * (t : ℝ) ≤ 5 * (kf : ℝ) ^ 300 :=
        mul_le_mul_of_nonneg_left ht300 (by norm_num)
    _ ≤ (kf : ℝ) ^ 62 * (kf : ℝ) ^ 300 :=
        mul_le_mul_of_nonneg_right hk62 (by positivity)
    _ = (kf : ℝ) ^ 362 := by rw [← pow_add]
    _ = ((kf : ℝ) ^ 181) ^ 2 := by rw [← pow_mul]
    _ ≤ (Sub69MdblBound.Mdbl kf) ^ 2 := hsq

/-- **Deliverable `hp1_171` (Mdbl² form, stage-union tuples).**
For `X''` a union of stages `2 ≤ i ≤ t`, `S = X''.image f` a
Freiman-order-2 image, and `5t ≤ (Mdbl kf)²`:
`|S|²/(Mdbl kf)² ≤ midRepSum44 S`. -/
theorem hp1_171 {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2) :
    (((X''.image f).card : ℝ)) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  have hcardImg : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  have hmid := midRepSum44_eq_PInt171 hf
  have hcore := stage_union_PInt_ge171 hZ hcard hD hQ ht2 hSsub hXeq
  have htpos : (0 : ℝ) < 5 * (t : ℝ) := by
    have h0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    positivity
  rw [hmid, hcardImg]
  exact le_trans
    (div_le_div_of_nonneg_left (sq_nonneg _) htpos htMdbl) hcore

/-- **Deliverable `hp1_171_exp` (8·exp(363kf) form, stage-union tuples).**
Follows from `hp1_171` since `(Mdbl kf)² ≤ 8·exp(363kf)`. -/
theorem hp1_171_exp {N kf n D Q t : ℕ} [NeZero N] {Z : ℕ → Finset ℤ}
    {Sseq : ℕ → Finset ℤ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hZ : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z)
    (hcard : ∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j)
    (hD : 1 ≤ D) (hQ : 30 ≤ Q) (ht2 : 2 ≤ t)
    (hSsub : ∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1))
    (hXeq : X'' = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ)
      (↑(X''.image f) : Set (ZMod N)) f)
    (htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ)) :
    (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  have hMdbl := hp1_171 hZ hcard hD hQ ht2 hSsub hXeq hf htMdbl
  have hle := Mdbl_sq_le_eight_exp171 hk2 hkbig
  have hpos : (0 : ℝ) < (Sub69MdblBound.Mdbl kf) ^ 2 :=
    pow_pos (lt_of_lt_of_le zero_lt_one
      (Sub69MdblBound.one_le_Mdbl (by omega))) 2
  exact le_trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hpos hle) hMdbl

/-! ## Part 9: obstructions -/

set_option maxRecDepth 10000 in
/-- **Obstruction (i = 1 density).** The sub80 components (PrefixFamily,
card formula for `0 < i ≤ t`, `t = 1`) do not imply stage density at
`i = 1`: the constant family `Z i = [1,100]` satisfies them with
`D = 25`, `Q = 2`, but `stageCandidate Z 1 ∅ = ∅`, so the removed set
is everything.  Hence `stage_density171` must start at `i = 2`. -/
theorem not_stage_density_i1_171 :
    ¬ ∀ (Z : ℕ → Finset ℤ),
      Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (100 : ℤ)) Z →
      (∀ i, 0 < i → i ≤ 1 → (Z i).card = 2 * 25 * 2 ^ i) →
      ∀ S : Finset ℤ, S ⊆ Z 0 →
        ((Z 1 \ Sub42PrefixBridge.stageCandidate Z 1 S).card) * 10
          ≤ (Z 1).card := by
  intro h
  have hZpref : Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (100 : ℤ))
      (fun _ => Finset.Icc 1 100) := by
    refine ⟨fun _ => Finset.Subset.refl _, fun _ => Finset.Subset.refl _,
      fun _ _ _ y hy _ => hy⟩
  have hcard : ∀ i, 0 < i → i ≤ 1 →
      ((fun _ => Finset.Icc (1 : ℤ) 100) i).card = 2 * 25 * 2 ^ i := by
    intro i hi0 hi1
    interval_cases i
    simp [Int.card_Icc]
  have hstage : Sub42PrefixBridge.stageCandidate
      (fun _ => Finset.Icc (1 : ℤ) 100) 1 ∅ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hmem := Sub42PrefixBridge.mem_stageCandidate.mp hx
    exact hmem.2.1 hmem.1
  have hle := h _ hZpref hcard ∅ (Finset.empty_subset _)
  rw [hstage] at hle
  simp [Int.card_Icc] at hle

/-- **Obstruction (arbitrary-tuple density).** The set
`A = {2^i : i < 21}` lies in `[0, 2^20]`, has card `21`, doubling
`|A+A| ≤ 441 ≤ 2^30 * |A|`, yet fails the interval density hypothesis
at every subset `X'' ⊆ A` (in particular it cannot serve as the dense
ℤ-lift of an arbitrary sub87 tuple `X''`).  So `hp1` for arbitrary
sub87 tuples cannot be proved by interval density alone. -/
theorem density_obstruction171 :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)
      ∧ A.card = 21
      ∧ A.Nonempty
      ∧ ((A + A).card : ℝ) ≤ (2 ^ 30 : ℝ) * (A.card : ℝ)
      ∧ ∀ X'' : Finset ℤ, X'' ⊆ A →
        ¬ ((((Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)) \ X'').card) * 10
          ≤ 2 ^ 20 + 1) := by
  classical
  set A : Finset ℤ :=
    (Finset.range 21).image (fun i : ℕ => (((2 ^ i : ℕ)) : ℤ)) with hAdef
  have hAcard : A.card = 21 := by
    rw [hAdef, Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      change (((2 ^ a : ℕ)) : ℤ) = (((2 ^ b : ℕ)) : ℤ) at hab
      have hnat : 2 ^ a = 2 ^ b := by exact_mod_cast hab
      exact Nat.pow_right_injective (show 2 ≤ 2 by norm_num) hnat
  have hAsub : A ⊆ Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ) := by
    intro y hy
    rw [hAdef, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    constructor
    · positivity
    · have hle : 2 ^ i ≤ 2 ^ 20 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hle
  have hIcccard : (Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)).card = 2 ^ 20 + 1 := by
    have e : (((2 ^ 20 : ℕ)) : ℤ) + 1 - 0 = (((2 ^ 20 + 1 : ℕ)) : ℤ) := by
      push_cast
    rw [Int.card_Icc, e, Int.toNat_natCast]
  have hcompA : (((Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)) \ A).card)
      = 2 ^ 20 + 1 - 21 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hAcard, hIcccard]
  have hdouble : ((A + A).card : ℝ) ≤ (2 ^ 30 : ℝ) * (A.card : ℝ) := by
    have hle : (A + A).card ≤ A.card * A.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_surjOn (fun p : ℤ × ℤ => p.1 + p.2) ?_
      intro y hy
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hy
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    rw [hAcard] at hle ⊢
    have hleR : (((A + A).card : ℕ) : ℝ) ≤ 441 := by
      have h441 : (A + A).card ≤ 441 := by
        calc (A + A).card ≤ 21 * 21 := hle
          _ = 441 := by norm_num
      exact_mod_cast h441
    exact le_trans hleR (by norm_num)
  refine ⟨A, hAsub, hAcard, ?_, hdouble, ?_⟩
  · exact Finset.card_pos.mp (by rw [hAcard]; norm_num)
  · intro X'' hX''
    intro hle
    have hsub : ((Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)) \ A)
        ⊆ ((Finset.Icc 0 (((2 ^ 20 : ℕ)) : ℤ)) \ X'') :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hX''
    have hcardle := Finset.card_le_card hsub
    rw [hcompA] at hcardle
    omega

/-! ## Part 10: final conditional (`final_conditional171`)

`Sub87IntervalFinal.final_interval_bound` (in TuranConflict) with its
two per-tuple inputs named `hP1_171`/`hRep171` (statements verbatim).
The interval `hp1_171` above does **not** discharge `hP1_171` for
arbitrary tuples (see obstructions); that input is the sub169
iteration162/`hMid167` route, currently blocked by the MidpointCount
circular-import build failure noted in the header. -/

/-- **Deliverable (`final_conditional171`).** Same hyps as sub87's
`final_interval_bound`, with `hP1`/`hRep` renamed `hP1_171`/`hRep171`
(statements verbatim), conclusion
`(c/4)·x^(14/13)·(log x)^(−(22/13)) ≤ Mr`. -/
theorem final_conditional171 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1_171 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRep171 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
        (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
  Sub87IntervalFinal.final_interval_bound hx hx61 hc0 hc hMboundReal
    hP1_171 hRep171

end Erdos787Analytic.Sub171Hp1Int
