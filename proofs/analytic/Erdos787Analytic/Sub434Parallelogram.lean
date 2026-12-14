import Erdos787Analytic.Sub431Faces429

/- Sub432: the two-coordinate-deletion link graph, its ordered 4-cycles,
   centres (parallelograms), and the resulting necessary condition at a
   drop. Root length is `m` (in the handoff notation `m = t-2`, `t = r+1`
   for the drop index `r` of Sub427).

   IMPORTANT corrections to the naive parallelogram suggestion:
   (a) Centres do NOT determine a 4-cycle: shifting
       (a,b,a',b') -> (a+t, b-t, a'+t, b'-t) preserves every edge sum.
       Hence a centre quadruple has a whole shift fibre over a link, and
       `sum_y C4_y <= q_m * Par` is false. The correct bound proved here is
       `sum_y C4_y <= Par * q_{m+1} <= q_m * Par * |S|`, by injecting
       (y, cycle) into (centres, snoc y a). An explicit ZMod 7
       counterexample to centre-injectivity is formalized.
   (b) The drop gives only an UPPER bound `nu < delta^3 * M` for
       `nu = mu S (m+2)`. The valid necessary condition is
       `nu^2 * M <= Par`. Replacing `nu` by its upper bound yields
       `delta^6 * M^3 <= Par` only under the extra sharpness hypothesis
       `delta^3 * M <= nu` (formalized and shown insufficient anyway).

   Everything is in the link graph on `V_y = extSet38 S m y` with
   `a ~ b iff a + b ∈ twoS38 S`. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425
open Erdos787Analytic.Sub427Drop425 Erdos787Analytic.Sub428Delete425
open Erdos787Analytic.Sub38ExtensionEnergy Erdos787Analytic.Sub418TripleTau
open Erdos787Analytic.Sub31ZModConfig
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub434Parallelogram
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {m : ℕ} {y : Fin m → ZMod N}

/-- Adjacency in the link graph: `a + b ∈ 2S`. -/
def adj (S : Finset (ZMod N)) (a b : ZMod N) : Prop := a + b ∈ twoS38 S

theorem adj_iff_exists {a b : ZMod N} :
    adj S a b ↔ ∃ z ∈ S, a + b = z + z := by
  unfold adj twoS38
  constructor
  · intro h
    obtain ⟨z, hz, hz2⟩ := Finset.mem_image.mp h
    exact ⟨z, hz, hz2.symm⟩
  · rintro ⟨z, hz, hz2⟩
    exact Finset.mem_image.mpr ⟨z, hz, hz2.symm⟩

theorem adj_symm {a b : ZMod N} (h : adj S a b) : adj S b a := by
  unfold adj at h ⊢
  rwa [add_comm] at h

theorem adj_self {a : ZMod N} (ha : a ∈ S) : adj S a a :=
  adj_iff_exists.mpr ⟨a, ha, rfl⟩

/-- Ordered edges of the link graph on `V_y`. -/
def edgeSet (S : Finset (ZMod N)) (y : Fin m → ZMod N) :
    Finset (ZMod N × ZMod N) :=
  ((extSet38 S m y) ×ˢ (extSet38 S m y)).filter (fun p => adj S p.1 p.2)

/-- Common neighbours of `a, b` inside `V_y`. -/
def commonSet (S : Finset (ZMod N)) (y : Fin m → ZMod N) (a b : ZMod N) :
    Finset (ZMod N) :=
  (extSet38 S m y).filter (fun c => adj S a c ∧ adj S b c)

/-- `P_y`: ordered edge count (= `p S y`). -/
def Pc (S : Finset (ZMod N)) (y : Fin m → ZMod N) : ℝ := (edgeSet S y).card

/-- `T_y`: ordered triangles, as a sum over ordered edges of common
    neighbours. -/
def Tc (S : Finset (ZMod N)) (y : Fin m → ZMod N) : ℝ :=
  ∑ p ∈ edgeSet S y, ((commonSet S y p.1 p.2).card : ℝ)

theorem mem_edgeSet {p : ZMod N × ZMod N} :
    p ∈ edgeSet S y ↔ p.1 ∈ extSet38 S m y ∧ p.2 ∈ extSet38 S m y ∧ adj S p.1 p.2 := by
  simp [edgeSet, Finset.mem_product, and_assoc]

theorem mem_commonSet {a b c : ZMod N} :
    c ∈ commonSet S y a b ↔ c ∈ extSet38 S m y ∧ adj S a c ∧ adj S b c := by
  simp [commonSet]

theorem Pc_eq_p : Pc S y = p S y := by
  unfold Pc p pairEnergy38 edgeSet
  have hset : ((extSet38 S m y) ×ˢ (extSet38 S m y)).filter (fun p => adj S p.1 p.2) =
      ((extSet38 S m y) ×ˢ (extSet38 S m y)).filter
        (fun p => ∃ z ∈ S, p.1 + p.2 = z + z) :=
    Finset.filter_congr (fun q _ => adj_iff_exists)
  rw [hset]

theorem extSet_snoc (a : ZMod N) :
    extSet38 S (m + 1) (Fin.snoc y a) = (extSet38 S m y).filter (adj S a) := by
  ext c
  simp only [mem_extSet38_iff, Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨hc, hex⟩ := Sub36Hext.sub36_midpointGoodPred_snoc_iff.mp h
    exact ⟨hc, adj_iff_exists.mpr hex⟩
  · rintro ⟨hc, hadj⟩
    exact Sub36Hext.sub36_midpointGoodPred_snoc_iff.mpr ⟨hc, adj_iff_exists.mp hadj⟩

/-- Common neighbours of `a, b` in `V_y` are exactly the level-`(m+2)`
    fibre over `snoc (snoc y a) b`. -/
theorem commonSet_eq_ext_snoc_snoc (a b : ZMod N) :
    commonSet S y a b = extSet38 S (m + 2) (Fin.snoc (Fin.snoc y a) b) := by
  rw [extSet_snoc, extSet_snoc]
  ext c
  rw [mem_commonSet]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨⟨hc, h1⟩, h2⟩
  · rintro ⟨⟨hc, h1⟩, h2⟩
    exact ⟨hc, h1, h2⟩

theorem p_snoc_eq_sum_common (a : ZMod N) :
    p S (Fin.snoc y a) =
      ∑ b ∈ extSet38 S (m + 1) (Fin.snoc y a), ((commonSet S y a b).card : ℝ) := by
  have hpair : ∀ b : ZMod N,
      (extSet38 S (m + 1) (Fin.snoc y a)).filter (adj S b) = commonSet S y a b := by
    intro b
    rw [extSet_snoc]
    ext c
    rw [mem_commonSet]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hc, h1⟩, h2⟩
      exact ⟨hc, h1, h2⟩
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨hc, h1⟩, h2⟩
  have hnat : pairEnergy38 S (m + 1) (Fin.snoc y a) =
      ∑ b ∈ extSet38 S (m + 1) (Fin.snoc y a),
        ((extSet38 S (m + 1) (Fin.snoc y a)).filter (adj S b)).card := by
    unfold pairEnergy38
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : adj S b c
    · rw [if_pos (adj_iff_exists.mp h), if_pos h]
    · rw [if_neg (fun hex => h (adj_iff_exists.mpr hex)), if_neg h]
  unfold p
  rw [hnat]
  push_cast
  exact Finset.sum_congr rfl (fun b _ => by rw [hpair b])

theorem Tc_eq_sum_p :
    Tc S y = ∑ a ∈ extSet38 S m y, p S (Fin.snoc y a) := by
  have h1 : Tc S y = ∑ a ∈ extSet38 S m y,
      ∑ b ∈ extSet38 S (m + 1) (Fin.snoc y a), ((commonSet S y a b).card : ℝ) := by
    unfold Tc edgeSet
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [extSet_snoc a]
    exact (Finset.sum_filter (fun b => adj S a b)
      (fun b => ((commonSet S y a b).card : ℝ))).symm
  rw [h1]
  exact Finset.sum_congr rfl
    (fun a _ => (p_snoc_eq_sum_common (S := S) (m := m) (y := y) a).symm)

/-- Summing `T_y` over roots gives `q_{m+3}`: triangles are exactly the
    good `(m+3)`-tuples. -/
theorem sum_Tc :
    (∑ y ∈ goodTuples (midpointGoodPred S) m, Tc S y) = q S (m + 3) := by
  have hnat := sum_goodTuples_succ416 S m (fun w => pairEnergy38 S (m + 1) w)
  calc (∑ y ∈ goodTuples (midpointGoodPred S) m, Tc S y)
      = ∑ y ∈ goodTuples (midpointGoodPred S) m,
          ∑ a ∈ extSet38 S m y, p S (Fin.snoc y a) :=
        Finset.sum_congr rfl (fun y _ => Tc_eq_sum_p)
    _ = ∑ w ∈ goodTuples (midpointGoodPred S) (m + 1), p S w := by
        unfold p
        simp only [← Nat.cast_sum]
        rw [hnat]
    _ = q S (m + 3) := sum_p S (m + 1)

theorem sum_Pc :
    (∑ y ∈ goodTuples (midpointGoodPred S) m, Pc S y) = q S (m + 2) := by
  simp_rw [Pc_eq_p]
  exact sum_p S m

/-- Ordered 4-cycles `(a,b,a',b')` in `V_y` (repetitions allowed):
    `a~b, b~a', a'~b', b'~a`. -/
def cycleSet (S : Finset (ZMod N)) (y : Fin m → ZMod N) :
    Finset (ZMod N × ZMod N × ZMod N × ZMod N) :=
  (((extSet38 S m y) ×ˢ (extSet38 S m y) ×ˢ (extSet38 S m y) ×ˢ
      (extSet38 S m y))).filter (fun q =>
    adj S q.1 q.2.1 ∧ adj S q.2.1 q.2.2.1 ∧ adj S q.2.2.1 q.2.2.2 ∧
      adj S q.2.2.2 q.1)

/-- `C4_y`: ordered 4-cycle count. -/
def C4c (S : Finset (ZMod N)) (y : Fin m → ZMod N) : ℝ := (cycleSet S y).card

theorem mem_cycleSet {q : ZMod N × ZMod N × ZMod N × ZMod N} :
    q ∈ cycleSet S y ↔
      q.1 ∈ extSet38 S m y ∧ q.2.1 ∈ extSet38 S m y ∧ q.2.2.1 ∈ extSet38 S m y ∧
      q.2.2.2 ∈ extSet38 S m y ∧ adj S q.1 q.2.1 ∧ adj S q.2.1 q.2.2.1 ∧
      adj S q.2.2.1 q.2.2.2 ∧ adj S q.2.2.2 q.1 := by
  simp [cycleSet, Finset.mem_product, and_assoc]

/-- The all-pairs common-neighbour square sum. Fixing the opposite pair
    `(a,a')`, the two remaining vertices range independently over
    `N(a) ∩ N(a')`. -/
def C4all (S : Finset (ZMod N)) (y : Fin m → ZMod N) : ℝ :=
  ∑ e ∈ (extSet38 S m y) ×ˢ (extSet38 S m y),
    ((commonSet S y e.1 e.2).card : ℝ) ^ 2

theorem C4c_eq_C4all : C4c S y = C4all S y := by
  have hfiber : ∀ e : ZMod N × ZMod N, e.1 ∈ extSet38 S m y → e.2 ∈ extSet38 S m y →
      ((cycleSet S y).filter (fun q => (q.1, q.2.2.1) = e)).card =
        (commonSet S y e.1 e.2).card ^ 2 := by
    intro e he1 he2
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_bij (fun q _ => (q.2.1, q.2.2.2))
    · intro q hq
      obtain ⟨hqcycle, hqeq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqa, hqb, hqa', hqb', h1, h2, h3, h4⟩ := mem_cycleSet.mp hqcycle
      have hqeq1 : q.1 = e.1 := congrArg Prod.fst hqeq
      have hqeq2 : q.2.2.1 = e.2 := congrArg Prod.snd hqeq
      apply Finset.mem_product.mpr
      constructor
      · rw [mem_commonSet]
        refine ⟨hqb, ?_, ?_⟩
        · rw [← hqeq1]; exact h1
        · rw [← hqeq2]; exact adj_symm h2
      · rw [mem_commonSet]
        refine ⟨hqb', ?_, ?_⟩
        · rw [← hqeq1]; exact adj_symm h4
        · rw [← hqeq2]; exact h3
    · intro q₁ hq₁ q₂ hq₂ himg
      obtain ⟨_, hqeq₁⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨_, hqeq₂⟩ := Finset.mem_filter.mp hq₂
      obtain ⟨a₁, b₁, a₁', b₁'⟩ := q₁
      obtain ⟨a₂, b₂, a₂', b₂'⟩ := q₂
      simp only [Prod.mk.injEq] at hqeq₁ hqeq₂ himg
      obtain ⟨rfl, rfl⟩ := hqeq₁
      obtain ⟨rfl, rfl⟩ := hqeq₂
      obtain ⟨rfl, rfl⟩ := himg
      rfl
    · intro p hp
      obtain ⟨hb, hb'⟩ := p
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      rw [mem_commonSet] at hp1 hp2
      obtain ⟨hbV, hb1, hb2⟩ := hp1
      obtain ⟨hb'V, hb'1, hb'2⟩ := hp2
      refine ⟨(e.1, hb, e.2, hb'), ?_, rfl⟩
      rw [Finset.mem_filter]
      constructor
      · rw [mem_cycleSet]
        exact ⟨he1, hbV, he2, hb'V, hb1, adj_symm hb2, hb'2, adj_symm hb'1⟩
      · simp
  have hnat : (cycleSet S y).card =
      ∑ e ∈ (extSet38 S m y) ×ˢ (extSet38 S m y), (commonSet S y e.1 e.2).card ^ 2 := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := cycleSet S y) (t := (extSet38 S m y) ×ˢ (extSet38 S m y))
      (g := fun q : ZMod N × ZMod N × ZMod N × ZMod N => (q.1, q.2.2.1))
      (by
        intro q hq
        obtain ⟨hqa, _, hqa', _, _, _, _, _⟩ := mem_cycleSet.mp hq
        exact Finset.mem_product.mpr ⟨hqa, hqa'⟩)
      (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp he
    exact hfiber e he1 he2
  unfold C4c C4all
  rw [hnat]
  push_cast
  rfl

theorem Pc_nonneg : 0 ≤ Pc S y := by unfold Pc; positivity

theorem C4c_nonneg : 0 ≤ C4c S y := by unfold C4c; positivity

theorem Tc_nonneg : 0 ≤ Tc S y := by
  unfold Tc
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- Local Cauchy--Schwarz over ordered edges: `T_y^2 <= P_y * C4_y`. -/
theorem Tc_sq_le : Tc S y ^ 2 ≤ Pc S y * C4c S y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (edgeSet S y) (fun _ => (1 : ℝ))
    (fun p => (commonSet S y p.1 p.2).card)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hedge : (∑ p ∈ edgeSet S y, ((commonSet S y p.1 p.2).card : ℝ) ^ 2) ≤ C4all S y := by
    unfold C4all edgeSet
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => by positivity)
  calc Tc S y ^ 2 ≤ Pc S y *
        (∑ p ∈ edgeSet S y, ((commonSet S y p.1 p.2).card : ℝ) ^ 2) := hcs
    _ ≤ Pc S y * C4all S y := mul_le_mul_of_nonneg_left hedge Pc_nonneg
    _ = Pc S y * C4c S y := by rw [C4c_eq_C4all]

theorem Tc_sq_div_le {hy : 0 < Pc S y} : Tc S y ^ 2 / Pc S y ≤ C4c S y := by
  rw [div_le_iff₀ hy]
  have h := Tc_sq_le (S := S) (y := y)
  linarith only [h]

theorem ext_nonempty_of_good (hs : 0 < S.card)
    (hy : y ∈ goodTuples (midpointGoodPred S) m) : (extSet38 S m y).Nonempty := by
  cases m with
  | zero =>
      rw [extSet38_zero]
      exact Finset.card_pos.mp hs
  | succ m =>
      obtain ⟨hsS, hpair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy
      refine ⟨y 0, ?_⟩
      rw [mem_extSet38_iff_mem_and_mem_twoS]
      refine ⟨hsS 0, fun j => ?_⟩
      by_cases hj : j = 0
      · subst hj
        unfold twoS38
        exact Finset.mem_image.mpr ⟨y 0, hsS 0, rfl⟩
      · have hlt : (0 : Fin (m + 1)) < j := by
          have hv0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
          have : (0 : Fin (m + 1)).val < j.val := by
            simp only [Fin.val_zero]
            omega
          exact this
        obtain ⟨z, hz, hsum⟩ := hpair 0 j hlt
        unfold twoS38
        refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
        show z + z = y j + y 0
        rw [add_comm (y j) (y 0)]
        exact hsum.symm

theorem Pc_pos_of_good (hs : 0 < S.card)
    (hy : y ∈ goodTuples (midpointGoodPred S) m) : 0 < Pc S y := by
  obtain ⟨a, ha⟩ := ext_nonempty_of_good hs hy
  unfold Pc
  have hmem : (a, a) ∈ edgeSet S y := by
    rw [mem_edgeSet]
    exact ⟨ha, ha, adj_self (extSet38_subset S m y ha)⟩
  exact_mod_cast Finset.card_pos.mpr ⟨(a, a), hmem⟩

/-- Global Cauchy--Schwarz over roots: `(Σ T_y)^2 ≤ (Σ P_y)(Σ C4_y)`. -/
theorem sum_Tc_sq_le :
    (∑ y ∈ goodTuples (midpointGoodPred S) m, Tc S y) ^ 2 ≤
      (∑ y ∈ goodTuples (midpointGoodPred S) m, Pc S y) *
        (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) := by
  have hterm : ∀ y ∈ goodTuples (midpointGoodPred S) m,
      Tc S y ≤ Real.sqrt (Pc S y) * Real.sqrt (C4c S y) := by
    intro y _
    have hsqrt : Tc S y ≤ Real.sqrt (Pc S y * C4c S y) :=
      (Real.le_sqrt Tc_nonneg (mul_nonneg Pc_nonneg C4c_nonneg)).mpr Tc_sq_le
    rwa [Real.sqrt_mul Pc_nonneg] at hsqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (goodTuples (midpointGoodPred S) m)
    (fun y => Real.sqrt (Pc S y)) (fun y => Real.sqrt (C4c S y))
  have eP : (∑ y ∈ goodTuples (midpointGoodPred S) m, Real.sqrt (Pc S y) ^ 2) =
      ∑ y ∈ goodTuples (midpointGoodPred S) m, Pc S y :=
    Finset.sum_congr rfl (fun y _ => Real.sq_sqrt Pc_nonneg)
  have eC : (∑ y ∈ goodTuples (midpointGoodPred S) m, Real.sqrt (C4c S y) ^ 2) =
      ∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y :=
    Finset.sum_congr rfl (fun y _ => Real.sq_sqrt C4c_nonneg)
  calc (∑ y ∈ goodTuples (midpointGoodPred S) m, Tc S y) ^ 2
      ≤ (∑ y ∈ goodTuples (midpointGoodPred S) m,
          Real.sqrt (Pc S y) * Real.sqrt (C4c S y)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun y _ => Tc_nonneg))
          (Finset.sum_le_sum hterm) 2
    _ ≤ (∑ y ∈ goodTuples (midpointGoodPred S) m, Pc S y) *
          (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) := by
        rw [← eP, ← eC]
        exact hcs

/-! ## Centres and parallelograms -/

/-- A chosen midpoint witness in `S` for `a + b` (0 if none). -/
def mid (S : Finset (ZMod N)) (a b : ZMod N) : ZMod N :=
  if h : ∃ z ∈ S, a + b = z + z then Classical.choose h else 0

theorem mid_spec {a b : ZMod N} (h : ∃ z ∈ S, a + b = z + z) :
    mid S a b ∈ S ∧ a + b = mid S a b + mid S a b := by
  unfold mid
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem two_cancel (ho : Odd N) {x y : ZMod N} (h : x + x = y + y) : x = y := by
  have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.mpr ho
  have hunit : IsUnit (2 : ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).mpr hcop
  have h2 : (2 : ZMod N) * x = (2 : ZMod N) * y := by linear_combination h
  exact IsUnit.mul_left_cancel hunit h2

theorem mid_eq_of (ho : Odd N) {a b z : ZMod N} (hz : z ∈ S)
    (hsum : a + b = z + z) : mid S a b = z :=
  two_cancel ho ((mid_spec ⟨z, hz, hsum⟩).2.symm.trans hsum)

/-- Centre quadruple of a 4-cycle. -/
def centresOf (S : Finset (ZMod N)) (q : ZMod N × ZMod N × ZMod N × ZMod N) :
    ZMod N × ZMod N × ZMod N × ZMod N :=
  (mid S q.1 q.2.1, mid S q.2.1 q.2.2.1, mid S q.2.2.1 q.2.2.2, mid S q.2.2.2 q.1)

/-- Parallelograms in `S`: centre quadruples `(z1,z2,z3,z4)` with
    `z1 + z3 = z2 + z4`. -/
def parSet (S : Finset (ZMod N)) : Finset (ZMod N × ZMod N × ZMod N × ZMod N) :=
  ((S ×ˢ S ×ˢ S ×ˢ S)).filter (fun z => z.1 + z.2.2.1 = z.2.1 + z.2.2.2)

/-- `Par(S)`: the parallelogram count. -/
def Par (S : Finset (ZMod N)) : ℝ := (parSet S).card

theorem centre_parallelogram (ho : Odd N) {a b a' b' : ZMod N}
    (h1 : adj S a b) (h2 : adj S b a') (h3 : adj S a' b') (h4 : adj S b' a) :
    mid S a b + mid S a' b' = mid S b a' + mid S b' a := by
  have e1 := (mid_spec (adj_iff_exists.mp h1)).2
  have e2 := (mid_spec (adj_iff_exists.mp h2)).2
  have e3 := (mid_spec (adj_iff_exists.mp h3)).2
  have e4 := (mid_spec (adj_iff_exists.mp h4)).2
  apply two_cancel ho
  linear_combination -e1 + e2 - e3 + e4

/-- Converse, corrected: centres plus the first vertex `a` determine the
    cycle — `b = 2z1-a`, `a' = 2z2-b`, `b' = 2z4-a` — and the adjacencies
    hold iff (with the centres in `S`) the parallelogram identity holds.
    Centres alone do NOT determine the cycle (shift family). -/
theorem exists_cycle_of_centres {z1 z2 z3 z4 a : ZMod N}
    (hz1 : z1 ∈ S) (hz2 : z2 ∈ S) (hz3 : z3 ∈ S) (hz4 : z4 ∈ S)
    (hpar : z1 + z3 = z2 + z4) :
    ∃ b a' b', adj S a b ∧ adj S b a' ∧ adj S a' b' ∧ adj S b' a ∧
      b = z1 + z1 - a ∧ a' = z2 + z2 - b ∧ b' = z4 + z4 - a := by
  refine ⟨z1 + z1 - a, z2 + z2 - (z1 + z1 - a), z4 + z4 - a, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl⟩
  · exact adj_iff_exists.mpr ⟨z1, hz1, by ring⟩
  · exact adj_iff_exists.mpr ⟨z2, hz2, by ring⟩
  · refine adj_iff_exists.mpr ⟨z3, hz3, ?_⟩
    linear_combination -2 * hpar
  · exact adj_iff_exists.mpr ⟨z4, hz4, by ring⟩

/-- Explicit disproof of centre injectivity (and of the formulas
    `a = z1+z4-z2`, `a' = z2+z3-z1`): in `ZMod 7` with `S = univ`, the
    cycles `(0,2,4,6)` and `(1,1,5,5)` are both 4-cycles with the same
    centres `(1,3,5,3)`. -/
theorem centre_not_injective :
    ∃ q₁ q₂, q₁ ∈ cycleSet (S := (Finset.univ : Finset (ZMod 7))) (fun i : Fin 0 => (0 : ZMod 7)) ∧
      q₂ ∈ cycleSet (S := (Finset.univ : Finset (ZMod 7))) (fun i : Fin 0 => (0 : ZMod 7)) ∧
      centresOf (Finset.univ : Finset (ZMod 7)) q₁ =
        centresOf (Finset.univ : Finset (ZMod 7)) q₂ ∧ q₁ ≠ q₂ := by
  have hodd : Odd 7 := ⟨3, rfl⟩
  have mem1 : (0, 2, 4, 6) ∈ cycleSet (S := (Finset.univ : Finset (ZMod 7)))
      (fun i : Fin 0 => (0 : ZMod 7)) := by
    rw [mem_cycleSet]
    refine ⟨by simp [extSet38_zero], by simp [extSet38_zero], by simp [extSet38_zero],
      by simp [extSet38_zero], ?_, ?_, ?_, ?_⟩
    · exact adj_iff_exists.mpr ⟨1, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨3, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨5, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨3, Finset.mem_univ _, by decide⟩
  have mem2 : (1, 1, 5, 5) ∈ cycleSet (S := (Finset.univ : Finset (ZMod 7)))
      (fun i : Fin 0 => (0 : ZMod 7)) := by
    rw [mem_cycleSet]
    refine ⟨by simp [extSet38_zero], by simp [extSet38_zero], by simp [extSet38_zero],
      by simp [extSet38_zero], ?_, ?_, ?_, ?_⟩
    · exact adj_iff_exists.mpr ⟨1, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨3, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨5, Finset.mem_univ _, by decide⟩
    · exact adj_iff_exists.mpr ⟨3, Finset.mem_univ _, by decide⟩
  have hc1 : centresOf (Finset.univ : Finset (ZMod 7)) (0, 2, 4, 6) = (1, 3, 5, 3) := by
    have g1 : mid (Finset.univ : Finset (ZMod 7)) 0 2 = 1 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g2 : mid (Finset.univ : Finset (ZMod 7)) 2 4 = 3 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g3 : mid (Finset.univ : Finset (ZMod 7)) 4 6 = 5 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g4 : mid (Finset.univ : Finset (ZMod 7)) 6 0 = 3 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    simp [centresOf, g1, g2, g3, g4]
  have hc2 : centresOf (Finset.univ : Finset (ZMod 7)) (1, 1, 5, 5) = (1, 3, 5, 3) := by
    have g1 : mid (Finset.univ : Finset (ZMod 7)) 1 1 = 1 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g2 : mid (Finset.univ : Finset (ZMod 7)) 1 5 = 3 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g3 : mid (Finset.univ : Finset (ZMod 7)) 5 5 = 5 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    have g4 : mid (Finset.univ : Finset (ZMod 7)) 5 1 = 3 :=
      mid_eq_of hodd (Finset.mem_univ _) (by decide)
    simp [centresOf, g1, g2, g3, g4]
  refine ⟨(0, 2, 4, 6), (1, 1, 5, 5), mem1, mem2, by rw [hc1, hc2], by decide⟩

/-- The suggested recovery formulas fail on the same example: correct
    centres are `(1,3,5,3)`, the formula `z1+z4-z2` gives `1 ≠ 0 = a`,
    and `z2+z3-z1` gives `0 ≠ 4 = a'`. -/
theorem prompt_formulas_fail :
    ((1 : ZMod 7) + 3 - 3 ≠ 0) ∧ ((3 : ZMod 7) + 5 - 1 ≠ 4) := by
  constructor
  · decide
  · decide

/-! ## The corrected sum bound -/

/-- Corrected centre bound: `(y, cycle) ↦ (centres, snoc y a)` is injective,
    so `Σ_y C4_y ≤ Par(S) * q_{m+1}`. -/
theorem sum_C4_le (ho : Odd N) :
    (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) ≤ Par S * q S (m + 1) := by
  have hcard : ((goodTuples (midpointGoodPred S) m).sigma
        (fun y => cycleSet S y)).card ≤
      (parSet S ×ˢ goodTuples (midpointGoodPred S) (m + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun w => (centresOf S w.2, Fin.snoc w.1 w.2.1)) ?_ ?_
    · intro w hw
      obtain ⟨y, q⟩ := w
      obtain ⟨hy, hq⟩ := Finset.mem_sigma.mp hw
      obtain ⟨haV, hbV, ha'V, hb'V, h1, h2, h3, h4⟩ := mem_cycleSet.mp hq
      apply Finset.mem_product.mpr
      constructor
      · unfold parSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩, ?_⟩
        · exact (mid_spec (adj_iff_exists.mp h1)).1
        · exact (mid_spec (adj_iff_exists.mp h2)).1
        · exact (mid_spec (adj_iff_exists.mp h3)).1
        · exact (mid_spec (adj_iff_exists.mp h4)).1
        · exact centre_parallelogram ho h1 h2 h3 h4
      · exact Sub36Hext.sub36_snoc_mem_goodTuples hy (mem_extSet38_iff.mp haV)
    · intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨y₁, a₁, b₁, a₁', b₁'⟩ := w₁
      obtain ⟨y₂, a₂, b₂, a₂', b₂'⟩ := w₂
      obtain ⟨hy₁, hq₁⟩ := Finset.mem_sigma.mp hw₁
      obtain ⟨hy₂, hq₂⟩ := Finset.mem_sigma.mp hw₂
      obtain ⟨_, _, _, _, h11, h12, h13, h14⟩ := mem_cycleSet.mp hq₁
      obtain ⟨_, _, _, _, h21, h22, h23, h24⟩ := mem_cycleSet.mp hq₂
      change adj S a₁ b₁ at h11
      change adj S b₁ a₁' at h12
      change adj S a₁' b₁' at h13
      change adj S b₁' a₁ at h14
      change adj S a₂ b₂ at h21
      change adj S b₂ a₂' at h22
      change adj S a₂' b₂' at h23
      change adj S b₂' a₂ at h24
      simp only [Prod.mk.injEq, centresOf] at hEq
      have hz1 : mid S a₁ b₁ = mid S a₂ b₂ := hEq.1.1
      have hz2 : mid S b₁ a₁' = mid S b₂ a₂' := hEq.1.2.1
      have hz3 : mid S a₁' b₁' = mid S a₂' b₂' := hEq.1.2.2.1
      have hz4 : mid S b₁' a₁ = mid S b₂' a₂ := hEq.1.2.2.2
      have hsnoc := hEq.2
      have hy : y₁ = y₂ := by
        funext i
        have hh := congrFun hsnoc i.castSucc
        simpa [Fin.snoc_castSucc] using hh
      have ha : a₁ = a₂ := by
        have hh := congrFun hsnoc (Fin.last m)
        simpa [Fin.snoc_last] using hh
      have hb : b₁ = b₂ := by
        have e1 := (mid_spec (adj_iff_exists.mp h11)).2
        have e1' := (mid_spec (adj_iff_exists.mp h21)).2
        rw [← hz1, ← ha] at e1'
        exact add_left_cancel (e1.trans e1'.symm)
      have ha' : a₁' = a₂' := by
        have e2 := (mid_spec (adj_iff_exists.mp h12)).2
        have e2' := (mid_spec (adj_iff_exists.mp h22)).2
        rw [← hz2, ← hb] at e2'
        exact add_left_cancel (e2.trans e2'.symm)
      have hb' : b₁' = b₂' := by
        have e4 := (mid_spec (adj_iff_exists.mp h14)).2
        have e4' := (mid_spec (adj_iff_exists.mp h24)).2
        rw [← hz4, ← ha] at e4'
        exact add_right_cancel (e4.trans e4'.symm)
      subst hy
      subst ha
      subst hb
      subst ha'
      subst hb'
      rfl
  rw [Finset.card_sigma, Finset.card_product] at hcard
  unfold C4c Par q
  simp only [← Nat.cast_sum]
  exact_mod_cast hcard

theorem q_succ_le : q S (m + 1) ≤ q S m * (S.card : ℝ) := by
  rw [← sum_e S m]
  calc (∑ y ∈ goodTuples (midpointGoodPred S) m, e S y)
      ≤ ∑ _y ∈ goodTuples (midpointGoodPred S) m, (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        unfold e
        exact_mod_cast Finset.card_le_card (extSet38_subset S m y)
    _ = q S m * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl

theorem sum_C4_le' (ho : Odd N) :
    (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) ≤
      q S m * Par S * (S.card : ℝ) := by
  refine (sum_C4_le ho).trans ?_
  have h := mul_le_mul_of_nonneg_left (q_succ_le (N := N) (S := S) (m := m))
    (show (0 : ℝ) ≤ Par S by unfold Par; positivity)
  calc Par S * q S (m + 1) ≤ Par S * (q S m * (S.card : ℝ)) := h
    _ = q S m * Par S * (S.card : ℝ) := by ring

/-! ## Parallelogram count: energy form and bounds -/

/-- Representation counts `r(u) = #{(x,y) ∈ S² : x + y = u}`. -/
def repSS (S : Finset (ZMod N)) (u : ZMod N) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 + p.2 = u)).card

theorem repSS_le_card (u : ZMod N) : repSS S u ≤ S.card := by
  unfold repSS
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp p' hp' hfst
    obtain ⟨hpS, hpsum⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp'S, hp'sum⟩ := Finset.mem_filter.mp hp'
    apply Prod.ext hfst
    have : p.1 + p.2 = p'.1 + p'.2 := by rw [hpsum, hp'sum]
    rw [hfst] at this
    exact add_left_cancel this

theorem sum_repSS_nat : (∑ u : ZMod N, repSS S u) = S.card ^ 2 := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := S ×ˢ S) (t := (Finset.univ : Finset (ZMod N)))
    (g := fun p : ZMod N × ZMod N => p.1 + p.2)
    (fun p _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  unfold repSS
  rw [h, Finset.card_product, pow_two]

theorem sum_repSS_real : (∑ u : ZMod N, (repSS S u : ℝ)) = (S.card : ℝ) ^ 2 := by
  exact_mod_cast sum_repSS_nat (S := S)

theorem repSS_eq_zero_of_notMem {u : ZMod N} (hu : u ∉ S + S) : repSS S u = 0 := by
  unfold repSS
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro p hp hsum
  exact hu (Finset.mem_add.mpr
    ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, hsum⟩)

/-- `Par(S) = Σ_u r(u)^2`. -/
theorem parSet_card_eq_sum_repSS_sq :
    (parSet S).card = ∑ u : ZMod N, repSS S u ^ 2 := by
  have hfiber : ∀ u : ZMod N,
      ((parSet S).filter (fun z => z.1 + z.2.2.1 = u)).card = repSS S u ^ 2 := by
    intro u
    have htarget : ((S ×ˢ S).filter (fun p => p.1 + p.2 = u) ×ˢ
        (S ×ˢ S).filter (fun p => p.1 + p.2 = u)).card = repSS S u ^ 2 := by
      unfold repSS
      rw [Finset.card_product, pow_two]
    rw [← htarget]
    apply Finset.card_bij (fun z _ => ((z.1, z.2.2.1), (z.2.1, z.2.2.2)))
    · intro z hz
      obtain ⟨hzpar, hzsum⟩ := Finset.mem_filter.mp hz
      unfold parSet at hzpar
      obtain ⟨hzS, hzpar'⟩ := Finset.mem_filter.mp hzpar
      simp only [Finset.mem_product] at hzS
      obtain ⟨hz1, hz2, hz3, hz4⟩ := hzS
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz1, hz3⟩, hzsum⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2, hz4⟩, ?_⟩
        rw [← hzsum]
        exact hzpar'.symm
    · intro z₁ hz₁ z₂ hz₂ himg
      obtain ⟨a₁, b₁, a₁', b₁'⟩ := z₁
      obtain ⟨a₂, b₂, a₂', b₂'⟩ := z₂
      simp only [Prod.mk.injEq] at himg
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := himg
      rfl
    · intro p hp
      obtain ⟨⟨a, c⟩, ⟨b, d⟩⟩ := p
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hacS, hac⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hbdS, hbd⟩ := Finset.mem_filter.mp hp2
      obtain ⟨ha, hc⟩ := Finset.mem_product.mp hacS
      obtain ⟨hb, hd⟩ := Finset.mem_product.mp hbdS
      refine ⟨(a, b, c, d), ?_, rfl⟩
      rw [Finset.mem_filter]
      constructor
      · unfold parSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb,
          Finset.mem_product.mpr ⟨hc, hd⟩⟩⟩, ?_⟩
        show a + c = b + d
        rw [hac, hbd]
      · exact hac
  have h := Finset.sum_fiberwise_of_maps_to
    (s := parSet S) (t := (Finset.univ : Finset (ZMod N)))
    (g := fun z : ZMod N × ZMod N × ZMod N × ZMod N => z.1 + z.2.2.1)
    (fun z _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun u _ => hfiber u)

theorem Par_eq_sum_repSS_sq :
    Par S = ∑ u : ZMod N, (repSS S u : ℝ) ^ 2 := by
  unfold Par
  exact_mod_cast parSet_card_eq_sum_repSS_sq (S := S)

theorem Par_le_cube : Par S ≤ (S.card : ℝ) ^ 3 := by
  calc Par S = ∑ u : ZMod N, (repSS S u : ℝ) ^ 2 := Par_eq_sum_repSS_sq
    _ ≤ ∑ u : ZMod N, (S.card : ℝ) * (repSS S u : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hle : (repSS S u : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast repSS_le_card u
        calc (repSS S u : ℝ) ^ 2 = (repSS S u : ℝ) * (repSS S u : ℝ) := by ring
          _ ≤ (S.card : ℝ) * (repSS S u : ℝ) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (S.card : ℝ) ^ 3 := by
        rw [← Finset.mul_sum, sum_repSS_real]
        ring

/-- Cauchy lower bound: `|S|^4 ≤ |S+S| * Par(S)`. -/
theorem par_lower : (S.card : ℝ) ^ 4 ≤ ((S + S).card : ℝ) * Par S := by
  have hsumSS : (∑ u ∈ S + S, (repSS S u : ℝ)) = (S.card : ℝ) ^ 2 := by
    rw [← sum_repSS_real]
    exact Finset.sum_subset (Finset.subset_univ _)
      (fun u _ hu => by rw [repSS_eq_zero_of_notMem hu]; simp)
  have hsqSS : (∑ u ∈ S + S, (repSS S u : ℝ) ^ 2) = Par S := by
    rw [Par_eq_sum_repSS_sq]
    exact Finset.sum_subset (Finset.subset_univ _)
      (fun u _ hu => by rw [repSS_eq_zero_of_notMem hu]; simp)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S + S) (fun _ => (1 : ℝ))
    (fun u => (repSS S u : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsumSS, hsqSS] at hcs
  calc (S.card : ℝ) ^ 4 = ((S.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ ((S + S).card : ℝ) * Par S := hcs

theorem card_le_card_sum (hs : 0 < S.card) : S.card ≤ (S + S).card := by
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hs
  refine Finset.card_le_card_of_injOn (fun x => x + z₀) ?_ ?_
  · intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, z₀, hz₀, rfl⟩
  · intro x _ x' _ h
    exact add_right_cancel h

theorem repSS_le_card_sum (hs : 0 < S.card) (u : ZMod N) :
    repSS S u ≤ (S + S).card :=
  (repSS_le_card u).trans (card_le_card_sum hs)

/-- Trivial max-representation bound: `Par ≤ |S+S| * |S|^2`. -/
theorem Par_le_mul_sumcard (hs : 0 < S.card) :
    Par S ≤ ((S + S).card : ℝ) * (S.card : ℝ) ^ 2 := by
  calc Par S = ∑ u : ZMod N, (repSS S u : ℝ) ^ 2 := Par_eq_sum_repSS_sq
    _ ≤ ∑ u : ZMod N, (repSS S u : ℝ) * ((S + S).card : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hle : (repSS S u : ℝ) ≤ ((S + S).card : ℝ) := by
          exact_mod_cast repSS_le_card_sum hs u
        calc (repSS S u : ℝ) ^ 2 = (repSS S u : ℝ) * (repSS S u : ℝ) := by ring
          _ ≤ (repSS S u : ℝ) * ((S + S).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((S + S).card : ℝ) * (S.card : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, sum_repSS_real]
        ring

theorem Par_le_doubling {Dd : ℝ} (hs : 0 < S.card)
    (hdouble : ((S + S).card : ℝ) ≤ Dd * (S.card : ℝ)) :
    Par S ≤ Dd * (S.card : ℝ) ^ 3 := by
  refine (Par_le_mul_sumcard hs).trans ?_
  calc ((S + S).card : ℝ) * (S.card : ℝ) ^ 2
      ≤ (Dd * (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hdouble (by positivity)
    _ = Dd * (S.card : ℝ) ^ 3 := by ring

/-- Any improvement `Par * Δ ≤ |S|^3` has `Δ * |S| ≤ |S+S|`: the factor
    cannot beat the actual doubling ratio (Cauchy lower bound). -/
theorem improvement_factor_le (hs : 0 < S.card) {Δ : ℝ} (hΔ : 0 < Δ)
    (himp : Par S * Δ ≤ (S.card : ℝ) ^ 3) :
    Δ * (S.card : ℝ) ≤ ((S + S).card : ℝ) := by
  have hsR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hs
  refine le_of_mul_le_mul_right ?_ (pow_pos hsR 3)
  calc (Δ * (S.card : ℝ)) * (S.card : ℝ) ^ 3 = Δ * (S.card : ℝ) ^ 4 := by ring
    _ ≤ Δ * (((S + S).card : ℝ) * Par S) :=
        mul_le_mul_of_nonneg_left par_lower hΔ.le
    _ = ((S + S).card : ℝ) * (Par S * Δ) := by ring
    _ ≤ ((S + S).card : ℝ) * (S.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left himp (by positivity)

/-- Conditional uniform bound: if `r(u) * |S+S| ≤ C * |S|^2` for all `u`
    (the Freiman-inverse uniformity), then `Par * |S+S| ≤ C * |S|^4`, i.e.
    `Par ≤ C * |S|^3 / Δ` for `Δ = |S+S| / |S|`. Doubling alone gives no
    such uniformity. -/
theorem Par_mul_sumcard_le_of_uniform {C : ℝ}
    (huni : ∀ u : ZMod N, (repSS S u : ℝ) * ((S + S).card : ℝ) ≤
      C * (S.card : ℝ) ^ 2) :
    Par S * ((S + S).card : ℝ) ≤ C * (S.card : ℝ) ^ 4 := by
  calc Par S * ((S + S).card : ℝ)
      = ∑ u : ZMod N, (repSS S u : ℝ) ^ 2 * ((S + S).card : ℝ) := by
        rw [Par_eq_sum_repSS_sq, Finset.sum_mul]
    _ ≤ ∑ u : ZMod N, (repSS S u : ℝ) * (C * (S.card : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro u _
        calc (repSS S u : ℝ) ^ 2 * ((S + S).card : ℝ)
            = (repSS S u : ℝ) * ((repSS S u : ℝ) * ((S + S).card : ℝ)) := by ring
          _ ≤ (repSS S u : ℝ) * (C * (S.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (huni u) (by positivity)
    _ = C * (S.card : ℝ) ^ 4 := by
        rw [← Finset.sum_mul, sum_repSS_real]
        ring

/-! ## Combined necessary condition -/

theorem combined_sq_le (ho : Odd N) (hs : 0 < S.card) :
    (q S (m + 3)) ^ 2 ≤ q S (m + 2) * (Par S * q S (m + 1)) := by
  calc (q S (m + 3)) ^ 2
      = (∑ y ∈ goodTuples (midpointGoodPred S) m, Tc S y) ^ 2 := by rw [sum_Tc]
    _ ≤ (∑ y ∈ goodTuples (midpointGoodPred S) m, Pc S y) *
          (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) := sum_Tc_sq_le
    _ = q S (m + 2) * (∑ y ∈ goodTuples (midpointGoodPred S) m, C4c S y) := by
        rw [sum_Pc]
    _ ≤ q S (m + 2) * (Par S * q S (m + 1)) :=
        mul_le_mul_of_nonneg_left (sum_C4_le ho) (qnn S (m + 2))

theorem combined_cube_le (ho : Odd N) (hs : 0 < S.card) :
    (q S (m + 3)) ^ 2 ≤ q S (m + 2) * q S m * (S.card : ℝ) ^ 4 := by
  refine (combined_sq_le ho hs).trans ?_
  have h1 : Par S * q S (m + 1) ≤ (S.card : ℝ) ^ 3 * (q S m * (S.card : ℝ)) :=
    mul_le_mul Par_le_cube q_succ_le (qnn S (m + 1)) (by positivity)
  calc q S (m + 2) * (Par S * q S (m + 1))
      ≤ q S (m + 2) * ((S.card : ℝ) ^ 3 * (q S m * (S.card : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (qnn S (m + 2))
    _ = q S (m + 2) * q S m * (S.card : ℝ) ^ 4 := by ring

/-- Valid necessary condition in `mu` form: with `M = mu S (m+1)` and
    `nu = mu S (m+2)`, `nu^2 * M ≤ Par(S) ≤ |S|^3`. -/
theorem mu_cube_le_par (ho : Odd N) (hs : 0 < S.card) :
    (mu S (m + 2)) ^ 2 * mu S (m + 1) ≤ Par S := by
  have hpos1 : (0 : ℝ) < q S (m + 2) := q_pos hs _
  have hpos2 : (0 : ℝ) < q S (m + 1) := q_pos hs _
  have key : (mu S (m + 2)) ^ 2 * mu S (m + 1) * (q S (m + 2) * q S (m + 1)) =
      (q S (m + 3)) ^ 2 := by
    unfold mu
    field_simp
  refine le_of_mul_le_mul_right ?_ (mul_pos hpos1 hpos2)
  calc (mu S (m + 2)) ^ 2 * mu S (m + 1) * (q S (m + 2) * q S (m + 1))
      = (q S (m + 3)) ^ 2 := key
    _ ≤ q S (m + 2) * (Par S * q S (m + 1)) := combined_sq_le ho hs
    _ = Par S * (q S (m + 2) * q S (m + 1)) := by ring

/-- The `delta^6 * M^3 ≤ Par` version needs sharpness from below
    (`delta^3 * M ≤ nu`), which is the opposite direction from the drop. -/
theorem sharp_le_par {k : ℕ} (ho : Odd N) (hs : 0 < S.card)
    (hsharp : δ k S ^ 3 * mu S (m + 1) ≤ mu S (m + 2)) :
    δ k S ^ 6 * (mu S (m + 1)) ^ 3 ≤ Par S := by
  have hδnn : (0 : ℝ) ≤ δ k S := (Real.exp_pos _).le
  have hMnn : (0 : ℝ) ≤ mu S (m + 1) := (mu_pos hs _).le
  calc δ k S ^ 6 * (mu S (m + 1)) ^ 3
      = (δ k S ^ 3 * mu S (m + 1)) ^ 2 * mu S (m + 1) := by ring
    _ ≤ (mu S (m + 2)) ^ 2 * mu S (m + 1) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hδnn 3) hMnn) hsharp 2) hMnn
    _ ≤ Par S := mu_cube_le_par ho hs

/-- The upper-bound-only drop does not imply the sharp inequality:
    abstract counterexample `delta = 1/2, M = 16, nu = 1/100, Par = 1`
    satisfies `nu < delta^3 M` and `nu^2 M ≤ Par` but not
    `delta^6 M^3 ≤ Par`. -/
theorem drop_alone_insufficient :
    ∃ δ M ν ParR : ℝ, 0 < δ ∧ 0 < M ∧ 0 < ν ∧ ν < δ ^ 3 * M ∧
      ν ^ 2 * M ≤ ParR ∧ ¬ δ ^ 6 * M ^ 3 ≤ ParR := by
  exact ⟨1 / 2, 16, 1 / 100, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- `sqrt |S| ≤ delta * mu` at a critical drop (Sub428 `sqrt_size`). -/
theorem sqrt_size_at {C : ℝ} {k r : ℕ} (hs : 0 < S.card) (hB : 0 ≤ budget k S)
    (hc : Critical C k S r) : Real.sqrt (S.card : ℝ) ≤ δ k S * mu S r :=
  Sub428Delete425.sqrt_size hs hB hc

/-! ## Deficit computation -/

/-- From `√n ≤ δ * M` (the `sqrt_size` output): the lower bound
    `δ^3 * n^{3/2} * μ ≤ δ^6 * M^3 * μ`. -/
theorem deficit_lower {n δ M μprev : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hμ : 0 ≤ μprev) (h : Real.sqrt n ≤ δ * M) :
    δ ^ 3 * (n * Real.sqrt n) * μprev ≤ δ ^ 6 * M ^ 3 * μprev := by
  have h3 : (Real.sqrt n) ^ 3 = n * Real.sqrt n := by
    rw [pow_succ, Real.sq_sqrt hn]
  calc δ ^ 3 * (n * Real.sqrt n) * μprev
      = δ ^ 3 * (Real.sqrt n) ^ 3 * μprev := by rw [h3]
    _ ≤ δ ^ 3 * (δ * M) ^ 3 * μprev :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg n) h 3) (pow_nonneg hδ.le 3)) hμ
    _ = δ ^ 6 * M ^ 3 * μprev := by ring

/-- The would-be contradiction needs `δ^3 * μ > n^{3/2}`; at critical
    scalings `δ ≤ 1`, `μ ≤ n`, `n ≥ 1` give `δ^3 * μ ≤ n * √n`. -/
theorem deficit_needed_false {n δ μprev : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ0 : 0 ≤ μprev) (hμn : μprev ≤ n) :
    δ ^ 3 * μprev ≤ n * Real.sqrt n := by
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  calc δ ^ 3 * μprev ≤ 1 * n := mul_le_mul hδ3 hμn hμ0 zero_le_one
    _ = n := one_mul n
    _ ≤ n * Real.sqrt n := le_mul_of_one_le_right (by linarith) hsqrt1

/-- Even the (hypothetical, sharpness-only) inequality
    `δ^6 M^3 μ ≤ n^3` is consistent with `√n ≤ δM`, `μ ≤ n`, `n ≥ 1`:
    it yields only `δ^3 n^{3/2} μ ≤ n^3`, which also follows directly. -/
theorem deficit_consistent {n δ M μprev : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hμ : 0 ≤ μprev) (h : Real.sqrt n ≤ δ * M)
    (hsharpμ : δ ^ 6 * M ^ 3 * μprev ≤ n ^ 3) :
    δ ^ 3 * (n * Real.sqrt n) * μprev ≤ n ^ 3 :=
  (deficit_lower (by linarith) hδ hμ h).trans hsharpμ

/-- A numerical critical-scale regime satisfying every valid inequality
    (and even the sharpness-only ones): `n = 64`, `δ = 1/2`, `M = μ = 16`,
    `ν = 1`, `Par = n^3`. Here `√n = δM`, `ν < δ^3 M`, `ν^2 M ≤ Par`,
    `δ^6 M^3 μ ≤ Par`, `μ ≤ n`. So no contradiction is derivable. -/
theorem deficit_regime :
    ∃ n δ M ν μprev ParR : ℝ, 0 < n ∧ 0 < δ ∧ δ ≤ 1 ∧ Real.sqrt n = δ * M ∧
      μprev = M ∧ μprev ≤ n ∧ ν < δ ^ 3 * M ∧ ν ^ 2 * M ≤ ParR ∧
      δ ^ 6 * M ^ 3 * μprev ≤ ParR ∧ ParR ≤ n ^ 3 := by
  have hsqrt : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨64, 1 / 2, 16, 1, 16, (64 : ℝ) ^ 3, by norm_num, by norm_num,
    by norm_num, ?_, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  rw [hsqrt]
  norm_num

#print axioms centre_not_injective
#print axioms sum_C4_le
#print axioms Tc_sq_le
#print axioms mu_cube_le_par
#print axioms sharp_le_par
#print axioms Par_le_cube
#print axioms par_lower
#print axioms improvement_factor_le
#print axioms deficit_regime

end
end Erdos787Analytic.Sub434Parallelogram
