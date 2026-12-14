module

public import Mathlib

public section

/-!
  Finite deterministic components of the two-moment graph-count argument.

  This Mathlib-backed library is kept separate from the repository's
  `Init`-only arithmetic modules so they remain quick to check individually.
  It proves finite weighted sink splitting, moment-tail and product-tilt
  estimates, count bookkeeping, finite expectation tensorization, normalized
  `U(2,p)`/`U(4,p)` block-moment identities, and finite two-moment
  interpolation from `U(2,p)`/`U(4,p)` test bounds to the normalized centered
  block `L^s` estimate. It also proves finite weighted `L^q` monotonicity,
  finite weighted `L^q` Minkowski, rectangular grid transposition and
  even-grid dimension monotonicity, nonnegative-grid dimension monotonicity
  including the `1 × p` degree grid, and the passage from a larger even grid
  to `U(4,p)`. Weighted fractional-moment estimates,
  capped-tilt `L^q` bounds, and a finite signed conditional pair-term estimate
  are proved under explicit factor-cap and induced-count hypotheses. The full
  grid-moment trichotomy, its specialization to the graph pair moments, and
  density-increment/transfer backends remain to be formalized.
-/

namespace Erdos787Analytic

/-- Bernoulli's inequality in the form used for the good row-degree product. -/
theorem one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hbase : 0 ≤ 1 - x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih hbase
      calc
        1 - ((n + 1 : ℕ) : ℝ) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
          push_cast
          nlinarith [sq_nonneg x]
        _ ≤ (1 - x)^n * (1 - x) := hmul
        _ = (1 - x)^(n + 1) := by rw [pow_succ]

/-- If every row degree is at least `1 - 1/(4k)`, then their product is
    at least `3/4`. This is the deterministic part of the row-degree step in
    the lower-count induction. -/
theorem row_degree_product_lower {k : ℕ} (hk : 0 < k) (d : Fin k → ℝ)
    (hd : ∀ i, 1 - 1 / (4 * (k : ℝ)) ≤ d i) :
    (3 : ℝ) / 4 ≤ ∏ i : Fin k, d i := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ k := by omega
  have hkR1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hden : 1 ≤ 4 * (k : ℝ) := by nlinarith
  have hx1 : 1 / (4 * (k : ℝ)) ≤ 1 :=
    (div_le_one₀ (by positivity : 0 < 4 * (k : ℝ))).2 hden
  have hbern := one_sub_mul_le_pow hx1 k
  have hleft : 1 - (k : ℝ) * (1 / (4 * (k : ℝ))) = (3 : ℝ) / 4 := by
    field_simp
    norm_num
  let b : ℝ := 1 - 1 / (4 * (k : ℝ))
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hprod : (∏ _i : Fin k, b) ≤ ∏ i : Fin k, d i := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact hb0
    · intro i hi
      exact hd i
  have hprod' : b^k ≤ ∏ i : Fin k, d i := by simpa using hprod
  calc
    (3 : ℝ) / 4 = 1 - (k : ℝ) * (1 / (4 * (k : ℝ))) := hleft.symm
    _ ≤ b^k := by simpa [b] using hbern
    _ ≤ ∏ i : Fin k, d i := hprod'

/-- A nonnegative weighted average retains the lower bound on any event
    carrying at least three quarters of the mass. -/
theorem finite_weighted_good_lower {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w f : Ω → ℝ) (good : Finset Ω)
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω)
    (hgood : ∀ ω ∈ good, (3 : ℝ) / 4 ≤ f ω)
    (hmass : (3 : ℝ) / 4 ≤ ∑ ω ∈ good, w ω) :
    (9 : ℝ) / 16 ≤ ∑ ω, w ω * f ω := by
  have hsubset : (∑ ω ∈ good, w ω * f ω) ≤ ∑ ω, w ω * f ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (by
        intro ω hω hnot
        exact mul_nonneg (hw ω) (hf ω))
  have hpoint : (3 : ℝ) / 4 * (∑ ω ∈ good, w ω) ≤
      ∑ ω ∈ good, w ω * f ω := by
    calc
      (3 : ℝ) / 4 * (∑ ω ∈ good, w ω) =
          ∑ ω ∈ good, (3 : ℝ) / 4 * w ω := by rw [Finset.mul_sum]
      _ ≤ ∑ ω ∈ good, w ω * f ω := by
        apply Finset.sum_le_sum
        intro ω hω
        simpa [mul_comm] using
          (mul_le_mul_of_nonneg_left (hgood ω hω) (hw ω))
  have hmass' : (9 : ℝ) / 16 ≤ (3 : ℝ) / 4 * (∑ ω ∈ good, w ω) := by
    nlinarith
  exact le_trans hmass' (le_trans hpoint hsubset)

/-- The good-row portion of the sink-split count is at least `9/16` of the
    old weighted count whenever the good source tuples carry mass `3/4`. -/
theorem good_rows_weighted_average_lower {k : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (hk : 0 < k)
    (w : Ω → ℝ) (good : Finset Ω) (d : Fin k → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hd : ∀ i ω, 0 ≤ d i ω)
    (hdgood : ∀ ω ∈ good, ∀ i,
      1 - 1 / (4 * (k : ℝ)) ≤ d i ω)
    (hmass : (3 : ℝ) / 4 ≤ ∑ ω ∈ good, w ω) :
    (9 : ℝ) / 16 ≤ ∑ ω, w ω * (∏ i : Fin k, d i ω) := by
  have hprodNonneg (ω : Ω) : 0 ≤ ∏ i : Fin k, d i ω := by
    apply Finset.prod_nonneg
    intro i hi
    exact hd i ω
  have hprodGood (ω : Ω) (hω : ω ∈ good) :
      (3 : ℝ) / 4 ≤ ∏ i : Fin k, d i ω := by
    exact row_degree_product_lower (k := k) hk
      (fun i => d i ω) (fun i => hdgood ω hω i)
  exact finite_weighted_good_lower w (fun ω => ∏ i : Fin k, d i ω)
    good hw hprodNonneg hprodGood hmass

/-- Weighted finite unions obey the usual union bound. -/
theorem weighted_biUnion_mass_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (w : Ω → ℝ) (E : ι → Finset Ω)
    (hw : ∀ ω, 0 ≤ w ω) :
    (∑ ω ∈ (Finset.univ.biUnion E), w ω) ≤
      ∑ i, ∑ ω ∈ E i, w ω := by
  classical
  let U := Finset.univ.biUnion E
  have hpoint (ω : Ω) :
      (if ω ∈ U then w ω else 0) ≤
        ∑ i, if ω ∈ E i then w ω else 0 := by
    by_cases hω : ω ∈ U
    · obtain ⟨i, hi, hmem⟩ :=
        Finset.mem_biUnion.mp (show ω ∈ Finset.univ.biUnion E from hω)
      have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
          0 ≤ (if ω ∈ E j then w ω else 0) := by
        intro j hj
        by_cases hmemj : ω ∈ E j <;> simp [hmemj, hw ω]
      have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
      simpa [hω, hmem] using hsingle
    · simp [hω]
      apply Finset.sum_nonneg
      intro i hi
      by_cases hmem : ω ∈ E i <;> simp [hmem, hw ω]
  calc
    (∑ ω ∈ U, w ω) = ∑ ω, if ω ∈ U then w ω else 0 := by
      rw [Finset.sum_ite_mem]
      simp [U]
    _ ≤ ∑ ω, ∑ i, if ω ∈ E i then w ω else 0 := by
      apply Finset.sum_le_sum
      intro ω hω
      exact hpoint ω
    _ = ∑ i, ∑ ω ∈ E i, w ω := by
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_mem]

/-- If the total weighted mass is one and the sum of all bad-event budgets
    is at most `1/4`, the simultaneous good event retains mass `3/4`. -/
theorem weighted_good_mass_lower {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (w : Ω → ℝ) (E : ι → Finset Ω) (δ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (htotal : ∑ ω, w ω = 1)
    (hbad : ∀ i, (∑ ω ∈ E i, w ω) ≤ δ)
    (hbudget : (Fintype.card ι : ℝ) * δ ≤ 1 / 4) :
    (3 : ℝ) / 4 ≤
      ∑ ω ∈ (Finset.univ \ (Finset.univ.biUnion E)), w ω := by
  classical
  let U := Finset.univ.biUnion E
  have hbadTotal : (∑ i, ∑ ω ∈ E i, w ω) ≤
      (Fintype.card ι : ℝ) * δ := by
    calc
      (∑ i, ∑ ω ∈ E i, w ω) ≤ ∑ i, δ := by
        apply Finset.sum_le_sum
        intro i hi
        exact hbad i
      _ = (Fintype.card ι : ℝ) * δ := by simp
  have hU : (∑ ω ∈ U, w ω) ≤ (Fintype.card ι : ℝ) * δ :=
    le_trans (weighted_biUnion_mass_le w E hw) hbadTotal
  have hsplit :
      (∑ ω ∈ (Finset.univ \ U), w ω) + (∑ ω ∈ U, w ω) = ∑ ω, w ω := by
    exact Finset.sum_sdiff (Finset.subset_univ U)
  have hgood : (3 : ℝ) / 4 ≤ ∑ ω ∈ (Finset.univ \ U), w ω := by
    rw [htotal] at hsplit
    linarith [hbudget, hU, hsplit]
  simpa [U] using hgood

/-- With bad-row mass at most `δ` per source and `k δ ≤ 1/4`, the good-row
    part of the sink split contributes at least `9/16` of the old count. -/
theorem sink_split_good_rows_lower {k : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (hk : 0 < k)
    (w : Ω → ℝ) (E : Fin k → Finset Ω) (d : Fin k → Ω → ℝ) (δ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (htotal : ∑ ω, w ω = 1)
    (hbad : ∀ i, (∑ ω ∈ E i, w ω) ≤ δ)
    (hbudget : (k : ℝ) * δ ≤ 1 / 4)
    (hd : ∀ i ω, 0 ≤ d i ω)
    (hdgood : ∀ ω i, ω ∉ E i →
      1 - 1 / (4 * (k : ℝ)) ≤ d i ω) :
    (9 : ℝ) / 16 ≤ ∑ ω, w ω * (∏ i : Fin k, d i ω) := by
  let good := Finset.univ \ (Finset.univ.biUnion E)
  have hmass := weighted_good_mass_lower w E δ hw htotal hbad (by
    simpa using hbudget)
  have hrows := good_rows_weighted_average_lower hk w good d hw hd
    (by
      intro ω hω i
      have hnotUnion : ω ∉ Finset.univ.biUnion E := (Finset.mem_sdiff.mp hω).2
      have hnot : ω ∉ E i := by
        intro hmem
        exact hnotUnion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
      exact hdgood ω i hnot)
    (by simpa [good] using hmass)
  simpa [good] using hrows

/-- Summing fewer than `k^2` centered summands, each bounded by `q * ε`,
    costs at most `q/4` whenever `k^2 ε ≤ 1/4`. -/
theorem centered_sum_error_budget {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (k : ℕ) (q ε : ℝ) (term : ι → ℝ)
    (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hcard : (I.card : ℝ) ≤ (k : ℝ)^2)
    (hbudget : (k : ℝ)^2 * ε ≤ 1 / 4)
    (hterm : ∀ i ∈ I, |term i| ≤ q * ε) :
    |∑ i ∈ I, term i| ≤ (1 : ℝ) / 4 * q := by
  have hsum : (∑ i ∈ I, |term i|) ≤ (I.card : ℝ) * (q * ε) := by
    calc
      (∑ i ∈ I, |term i|) ≤ ∑ i ∈ I, q * ε := by
        apply Finset.sum_le_sum
        intro i hi
        exact hterm i hi
      _ = (I.card : ℝ) * (q * ε) := by simp
  have htotal : (I.card : ℝ) * (q * ε) ≤ (1 : ℝ) / 4 * q := by
    calc
      (I.card : ℝ) * (q * ε) ≤ (k : ℝ)^2 * (q * ε) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hq hε)
      _ = q * ((k : ℝ)^2 * ε) := by ring
      _ ≤ q * ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hbudget hq
      _ = (1 : ℝ) / 4 * q := by ring
  exact le_trans (Finset.abs_sum_le_sum_abs term I) (le_trans hsum htotal)

/-- A high moment controls the weighted mass of a lower-tail event. -/
theorem weighted_moment_lower_tail {Ω : Type*} [Fintype Ω]
    (μ x : Ω → ℝ) (p : ℕ) (t M : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (ht : 0 < t)
    (hmoment : (∑ ω, μ ω * |x ω| ^ p) ≤ M) :
    (∑ ω ∈ Finset.univ.filter (fun ω => x ω ≤ -t), μ ω) ≤ M / t ^ p := by
  classical
  let E := Finset.univ.filter (fun ω => x ω ≤ -t)
  have hpoint (ω : Ω) (hω : ω ∈ E) : t ^ p ≤ |x ω| ^ p := by
    have hx : x ω ≤ -t := (Finset.mem_filter.mp hω).2
    have hnonpos : x ω ≤ 0 := by linarith
    have habs : t ≤ |x ω| := by
      rw [abs_of_nonpos hnonpos]
      linarith
    gcongr
  have hlocal :
      (∑ ω ∈ E, μ ω) * t ^ p ≤ ∑ ω ∈ E, μ ω * |x ω| ^ p := by
    calc
      (∑ ω ∈ E, μ ω) * t ^ p = ∑ ω ∈ E, μ ω * t ^ p := by
        rw [Finset.sum_mul]
      _ ≤ ∑ ω ∈ E, μ ω * |x ω| ^ p := by
        apply Finset.sum_le_sum
        intro ω hω
        exact mul_le_mul_of_nonneg_left (hpoint ω hω) (hμ ω)
  have hsubset :
      (∑ ω ∈ E, μ ω * |x ω| ^ p) ≤ ∑ ω, μ ω * |x ω| ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (by
      intro ω hω hnot
      exact mul_nonneg (hμ ω) (pow_nonneg (abs_nonneg (x ω)) p))
  have htotal : (∑ ω ∈ E, μ ω) * t ^ p ≤ M :=
    le_trans hlocal (le_trans hsubset hmoment)
  exact (le_div_iff₀ (pow_pos ht p)).2 htotal

/-- A product of nonnegative factors bounded by `M` is at most `M` to the
    number of factors. -/
theorem list_prod_le_pow_length {fs : List ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hfactor : ∀ x ∈ fs, 0 ≤ x ∧ x ≤ M) :
    fs.prod ≤ M ^ fs.length := by
  induction fs with
  | nil => simp
  | cons x fs ih =>
      have hx := hfactor x (by simp)
      have htail : ∀ y ∈ fs, 0 ≤ y ∧ y ≤ M := by
        intro y hy
        exact hfactor y (by simp [hy])
      have hprod : 0 ≤ fs.prod :=
        List.prod_nonneg (fun y hy => (htail y hy).1)
      have hfs := ih htail
      simp only [List.prod_cons, List.length_cons]
      calc
        x * fs.prod ≤ M * fs.prod := mul_le_mul_of_nonneg_right hx.2 hprod
        _ ≤ M * M ^ fs.length := mul_le_mul_of_nonneg_left hfs hM
        _ = M ^ (fs.length + 1) := by rw [pow_succ]; ring

/-- If the factor cap is at least one and the list has at most `N` factors,
    the product is bounded by the corresponding `N`th power. -/
theorem list_prod_le_pow_of_length {fs : List ℝ} {M : ℝ} {N : ℕ}
    (hM : 1 ≤ M) (hfactor : ∀ x ∈ fs, 0 ≤ x ∧ x ≤ M)
    (hlen : fs.length ≤ N) :
    fs.prod ≤ M ^ N := by
  calc
    fs.prod ≤ M ^ fs.length :=
      list_prod_le_pow_length (le_trans (by norm_num) hM) hfactor
    _ ≤ M ^ N := by gcongr

/-- A product of at most `2k` normalized edge factors is bounded by the
    corresponding inverse-density power. -/
theorem normalized_factor_product_bound {k : ℕ} {α : ℝ}
    (fs : List ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hfactor : ∀ x ∈ fs, 0 ≤ x ∧ x ≤ 1 / α)
    (hlen : fs.length ≤ 2 * k) :
    fs.prod ≤ (1 / α) ^ (2 * k) := by
  have hcap : 1 ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα1)
  exact list_prod_le_pow_of_length hcap hfactor hlen

/-- A normalized zero-one kernel factor is nonnegative and at most the
    reciprocal of its density lower bound. -/
theorem normalized_indicator_factor_bounds {α β u : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hu : u = 0 ∨ u = 1) :
    0 ≤ u / β ∧ u / β ≤ 1 / α := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hu0 : 0 ≤ u := by
    rcases hu with h | h <;> simp [h]
  have hu1 : u ≤ 1 := by
    rcases hu with h | h <;> simp [h]
  constructor
  · exact div_nonneg hu0 hβ.le
  · calc
      u / β ≤ 1 / β := div_le_div_of_nonneg_right hu1 hβ.le
      _ ≤ 1 / α := one_div_le_one_div_of_le hα hαβ

/-- The incident-edge factor of a zero-one graph kernel is bounded by
    `α⁻²ᵏ` when it contains at most `2k` edges of density at least `α`. -/
theorem normalized_indicator_list_product_bound {k : ℕ} {α : ℝ}
    (fs : List (ℝ × ℝ)) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : ∀ e ∈ fs, α ≤ e.2)
    (hu : ∀ e ∈ fs, e.1 = 0 ∨ e.1 = 1)
    (hlen : fs.length ≤ 2 * k) :
    (fs.map fun e => e.1 / e.2).prod ≤ (1 / α) ^ (2 * k) := by
  apply normalized_factor_product_bound (fs.map fun e => e.1 / e.2) hα hα1
  · intro u huMem
    rcases List.mem_map.mp huMem with ⟨e, he, rfl⟩
    exact normalized_indicator_factor_bounds hα (hβ e he) (hu e he)
  · simpa using hlen

/-- Failure of a row-degree test implies a small unweighted bad-row mass
    whenever its centered `p`th moment is small. -/
theorem weighted_bad_row_mass_from_moment {Ω : Type*} [Fintype Ω]
    (k p : ℕ) (hk : 0 < k) (μ d : Ω → ℝ) (d₀ : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (hmoment : (∑ ω, μ ω * |d ω - 1| ^ p) ≤ (d₀ / (k : ℝ)) ^ p) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω => d ω - 1 ≤ -(1 / (4 * (k : ℝ)))), μ ω) ≤ (4 * d₀) ^ p := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have ht : 0 < (1 : ℝ) / (4 * (k : ℝ)) := by positivity
  have htail := weighted_moment_lower_tail μ (fun ω => d ω - 1) p
    (1 / (4 * (k : ℝ))) ((d₀ / (k : ℝ)) ^ p) hμ ht hmoment
  have hratio :
      (d₀ / (k : ℝ)) ^ p / (1 / (4 * (k : ℝ))) ^ p = (4 * d₀) ^ p := by
    rw [div_pow, div_pow, one_pow, mul_pow, mul_pow]
    field_simp [hkR]
  rw [hratio] at htail
  exact htail

/-- Product factorization transfers a small event under the base source law
    to a small event under a nonnegative tilted law. -/
theorem product_tilt_event_mass_bound {X Z : Type*}
    [Fintype X] [Fintype Z]
    (μ : X → ℝ) (ν q₀ : Z → ℝ) (q₁ : X → Z → ℝ)
    (E : Finset X) (B C ρ q : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ z, 0 ≤ ν z)
    (hq₀ : ∀ z, 0 ≤ q₀ z)
    (hq₁ : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hEvent : (∑ x ∈ E, μ x) ≤ ρ)
    (hQ₀ : (∑ z, ν z * q₀ z) ≤ C * q) :
    (∑ x ∈ E, μ x * (∑ z, ν z * q₀ z * q₁ x z)) ≤
      B * C * ρ * q := by
  have hQ₀nonneg : 0 ≤ ∑ z, ν z * q₀ z := by
    apply Finset.sum_nonneg
    intro z hz
    exact mul_nonneg (hν z) (hq₀ z)
  have hEmass : 0 ≤ ∑ x ∈ E, μ x := by
    apply Finset.sum_nonneg
    intro x hx
    exact hμ x
  have hinner (x : X) :
      (∑ z, ν z * q₀ z * q₁ x z) ≤
        B * (∑ z, ν z * q₀ z) := by
    calc
      (∑ z, ν z * q₀ z * q₁ x z) ≤
          ∑ z, B * (ν z * q₀ z) := by
            apply Finset.sum_le_sum
            intro z hz
            have hbase : 0 ≤ ν z * q₀ z := mul_nonneg (hν z) (hq₀ z)
            calc
              ν z * q₀ z * q₁ x z = (ν z * q₀ z) * q₁ x z := by ring
              _ ≤ (ν z * q₀ z) * B :=
                mul_le_mul_of_nonneg_left (hq₁ x z).2 hbase
              _ = B * (ν z * q₀ z) := by ring
      _ = B * (∑ z, ν z * q₀ z) := by rw [Finset.mul_sum]
  calc
    (∑ x ∈ E, μ x * (∑ z, ν z * q₀ z * q₁ x z)) ≤
        (∑ x ∈ E, μ x * (B * (∑ z, ν z * q₀ z))) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (hinner x) (hμ x)
    _ = B * (∑ z, ν z * q₀ z) * (∑ x ∈ E, μ x) := by
          rw [← Finset.sum_mul]
          ring
    _ ≤ B * (C * q) * (∑ x ∈ E, μ x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ₀ hB) hEmass
    _ ≤ B * (C * q) * ρ :=
          mul_le_mul_of_nonneg_left hEvent (mul_nonneg hB (mul_nonneg hC hq))
    _ = B * C * ρ * q := by ring

/-- Combining the moment tail bound with product factorization gives the
    weighted bad-row budget used in the sink-splitting induction. -/
theorem product_tilt_bad_row_mass_from_moment {X Z : Type*}
    [Fintype X] [Fintype Z]
    (k p : ℕ) (hk : 0 < k) (μ : X → ℝ) (ν q₀ : Z → ℝ)
    (q₁ : X → Z → ℝ) (d : X → ℝ) (d₀ B C q : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ z, 0 ≤ ν z)
    (hq₀ : ∀ z, 0 ≤ q₀ z)
    (hq₁ : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hmoment : (∑ x, μ x * |d x - 1| ^ p) ≤ (d₀ / (k : ℝ)) ^ p)
    (hQ₀ : (∑ z, ν z * q₀ z) ≤ C * q) :
    (∑ x ∈ Finset.univ.filter
      (fun x => d x - 1 ≤ -(1 / (4 * (k : ℝ)))),
        μ x * (∑ z, ν z * q₀ z * q₁ x z)) ≤
      B * C * (4 * d₀) ^ p * q := by
  have hbad := weighted_bad_row_mass_from_moment k p hk μ d d₀ hμ hmoment
  exact product_tilt_event_mass_bound μ ν q₀ q₁
    (Finset.univ.filter
      (fun x => d x - 1 ≤ -(1 / (4 * (k : ℝ)))))
    B C ((4 * d₀) ^ p) q hμ hν hq₀ hq₁ hB hC
    hq hbad hQ₀

/-- After normalizing the product tilt, the moment estimate gives a direct
    probability bound for its bad-row event. -/
theorem product_tilt_bad_row_probability_from_moment {X Z : Type*}
    [Fintype X] [Fintype Z]
    (k p : ℕ) (hk : 0 < k) (μ : X → ℝ) (ν q₀ : Z → ℝ)
    (q₁ : X → Z → ℝ) (d : X → ℝ) (d₀ B C q : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ z, 0 ≤ ν z)
    (hq₀ : ∀ z, 0 ≤ q₀ z)
    (hq₁ : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 < q)
    (hmoment : (∑ x, μ x * |d x - 1| ^ p) ≤ (d₀ / (k : ℝ)) ^ p)
    (hQ₀ : (∑ z, ν z * q₀ z) ≤ C * q) :
    ((∑ x ∈ Finset.univ.filter
      (fun x => d x - 1 ≤ -(1 / (4 * (k : ℝ)))),
        μ x * (∑ z, ν z * q₀ z * q₁ x z)) / q) ≤
      B * C * (4 * d₀) ^ p := by
  apply (div_le_iff₀ hq).2
  calc
    (∑ x ∈ Finset.univ.filter
        (fun x => d x - 1 ≤ -(1 / (4 * (k : ℝ)))),
          μ x * (∑ z, ν z * q₀ z * q₁ x z)) ≤
      B * C * (4 * d₀) ^ p * q :=
        product_tilt_bad_row_mass_from_moment k p hk μ ν q₀ q₁ d
          d₀ B C q hμ hν hq₀ hq₁ hB hC hq.le hmoment hQ₀
    _ = (B * C * (4 * d₀) ^ p) * q := by ring

/-- D-branch bad-row estimate with the induced-count ratio and normalized
    factor bound made explicit. -/
theorem induced_count_ratio_bound {k : ℕ} (C q₀ q : ℝ)
    (hC : 0 ≤ C) (hq₀ : q₀ ≤ C ^ k)
    (hq : (1 / 4 : ℝ) ^ k ≤ q) :
    q₀ ≤ (4 * C) ^ k * q := by
  have hfactor : 0 ≤ (4 * C : ℝ) ^ k := by positivity
  have hpow : C ^ k = (4 * C) ^ k * (1 / 4 : ℝ) ^ k := by
    calc
      C ^ k = ((4 * C) * (1 / 4 : ℝ)) ^ k := by congr 1; ring
      _ = (4 * C) ^ k * (1 / 4 : ℝ) ^ k := by rw [mul_pow]
  calc
    q₀ ≤ C ^ k := hq₀
    _ = (4 * C) ^ k * (1 / 4 : ℝ) ^ k := hpow
    _ ≤ (4 * C) ^ k * q := mul_le_mul_of_nonneg_left hq hfactor

theorem d_branch_tilted_bad_row_probability_bound {X Z : Type*}
    [Fintype X] [Fintype Z]
    (k p : ℕ) (hk : 0 < k) (α C₁ d₀ q : ℝ)
    (μ : X → ℝ) (ν q₀ : Z → ℝ) (q₁ : X → Z → ℝ) (d : X → ℝ)
    (hα : 0 < α) (hC₁ : 0 ≤ C₁)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ z, 0 ≤ ν z)
    (hq₀ : ∀ z, 0 ≤ q₀ z)
    (hq₁ : ∀ x z, 0 ≤ q₁ x z ∧ q₁ x z ≤ (1 / α) ^ (2 * k))
    (hmoment : (∑ x, μ x * |d x - 1| ^ p) ≤ (d₀ / (k : ℝ)) ^ p)
    (hQ₀ : (∑ z, ν z * q₀ z) ≤ C₁ ^ k)
    (hQ : (1 / 4 : ℝ) ^ k ≤ q) :
    ((∑ x ∈ Finset.univ.filter
      (fun x => d x - 1 ≤ -(1 / (4 * (k : ℝ)))),
        μ x * (∑ z, ν z * q₀ z * q₁ x z)) / q) ≤
      (1 / α) ^ (2 * k) * (4 * C₁) ^ k * (4 * d₀) ^ p := by
  have hqpos : 0 < q := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) k) hQ
  have hratio := induced_count_ratio_bound C₁ (∑ z, ν z * q₀ z) q
    hC₁ hQ₀ hQ
  exact product_tilt_bad_row_probability_from_moment k p hk μ ν q₀ q₁ d d₀
    ((1 / α) ^ (2 * k)) ((4 * C₁) ^ k) q
    hμ hν hq₀ hq₁ (by positivity) (by positivity) hqpos hmoment hratio

/-- A finite weighted expectation. The weights need not be uniform; probability
    weights are specified by the normalization hypothesis in the lemmas below. -/
noncomputable def weightedExpect {Y : Type*} [Fintype Y]
    (μ f : Y → ℝ) : ℝ :=
  ∑ y, μ y * f y

/-- Finite expectation tensorization over independent coordinates. -/
theorem weightedExpect_product {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] [DecidableEq X]
    (μ : X → ℝ) (f : ι → X → ℝ) :
    weightedExpect (fun xs : ι → X => ∏ i, μ (xs i))
      (fun xs => ∏ i, f i (xs i)) =
        ∏ i, weightedExpect μ (f i) := by
  unfold weightedExpect
  calc
    (∑ xs : ι → X, (∏ i, μ (xs i)) * (∏ i, f i (xs i))) =
        ∑ xs : ι → X, ∏ i, (μ (xs i) * f i (xs i)) := by
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x, μ x * f i x := by
          symm
          exact Fintype.prod_sum (fun i x => μ x * f i x)
    _ = ∏ i, weightedExpect μ (f i) := by
          simp [weightedExpect]

/-- The expectation of a product of identically distributed independent copies
    is the corresponding power of the one-coordinate expectation. -/
theorem weightedExpect_independent_copies {X : Type*} [Fintype X]
    [DecidableEq X] (k : ℕ) (μ f : X → ℝ) :
    weightedExpect (fun xs : Fin k → X => ∏ i, μ (xs i))
      (fun xs => ∏ i, f (xs i)) = (weightedExpect μ f) ^ k := by
  rw [weightedExpect_product]
  simp [weightedExpect]

/-- Uniform probability weights on a finite nonempty type. -/
noncomputable def uniformWeight {Ω : Type*} [Fintype Ω] (_ω : Ω) : ℝ :=
  1 / (Fintype.card Ω : ℝ)

theorem uniformWeight_nonneg {Ω : Type*} [Fintype Ω] (ω : Ω) :
    0 ≤ uniformWeight ω := by
  unfold uniformWeight
  positivity

theorem uniformWeight_sum_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    ∑ ω, uniformWeight (Ω := Ω) ω = 1 := by
  have hcardNat : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcardNat)
  unfold uniformWeight
  calc
    (∑ ω, 1 / (Fintype.card Ω : ℝ)) =
        (Fintype.card Ω : ℝ) * (1 / (Fintype.card Ω : ℝ)) := by simp
    _ = 1 := by field_simp

/-- The uniform weight on a word is the product of the coordinate weights. -/
theorem uniformWeight_fin_fun_eq_prod {X : Type*} [Fintype X]
    (n : ℕ) (xs : Fin n → X) :
    uniformWeight (Ω := Fin n → X) xs =
      ∏ i : Fin n, uniformWeight (Ω := X) (xs i) := by
  unfold uniformWeight
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← one_div_pow]
  simp

/-- The normalized rectangular grid product, written as two independent
    product-weighted expectations. -/
noncomputable def uniformGridRawMoment {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (K : X → Y → ℝ) : ℝ :=
  weightedExpect (fun ys : Fin p → Y =>
      ∏ b : Fin p, uniformWeight (Ω := Y) (ys b))
    (fun ys => weightedExpect (fun xs : Fin r → X =>
        ∏ i : Fin r, uniformWeight (Ω := X) (xs i))
      (fun xs => ∏ i : Fin r, ∏ b : Fin p, K (xs i) (ys b)))

/-- The normalized root of the full rectangular grid moment. -/
noncomputable def uniformGridRawNormReal {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (K : X → Y → ℝ) : ℝ :=
  (uniformGridRawMoment r p K) ^ (1 / ((r : ℝ) * (p : ℝ)))

/-- The rectangular grid product is unchanged by transposing its two
    coordinate classes. -/
theorem uniformGridRawMoment_transpose {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (K : X → Y → ℝ) :
    uniformGridRawMoment r p K =
      uniformGridRawMoment p r (fun y x => K x y) := by
  classical
  have hprod (xs : Fin r → X) (ys : Fin p → Y) :
      (∏ i : Fin r, ∏ b : Fin p, K (xs i) (ys b)) =
        ∏ b : Fin p, ∏ i : Fin r, K (xs i) (ys b) := by
    simpa using (Finset.prod_comm
      (s := (Finset.univ : Finset (Fin r)))
      (t := (Finset.univ : Finset (Fin p)))
      (f := fun i b => K (xs i) (ys b)))
  unfold uniformGridRawMoment weightedExpect
  calc
    (∑ ys : Fin p → Y,
        (∏ b : Fin p, uniformWeight (Ω := Y) (ys b)) *
          ∑ xs : Fin r → X,
            (∏ i : Fin r, uniformWeight (Ω := X) (xs i)) *
              ∏ i : Fin r, ∏ b : Fin p, K (xs i) (ys b)) =
      ∑ ys : Fin p → Y, ∑ xs : Fin r → X,
        (∏ b : Fin p, uniformWeight (Ω := Y) (ys b)) *
          (∏ i : Fin r, uniformWeight (Ω := X) (xs i)) *
            ∏ i : Fin r, ∏ b : Fin p, K (xs i) (ys b) := by
          apply Finset.sum_congr rfl
          intro ys hys
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro xs hxs
          ring
    _ = ∑ xs : Fin r → X, ∑ ys : Fin p → Y,
        (∏ i : Fin r, uniformWeight (Ω := X) (xs i)) *
          (∏ b : Fin p, uniformWeight (Ω := Y) (ys b)) *
            ∏ b : Fin p, ∏ i : Fin r, K (xs i) (ys b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro xs hxs
          apply Finset.sum_congr rfl
          intro ys hys
          rw [hprod]
          ring
    _ = (∑ xs : Fin r → X,
        (∏ i : Fin r, uniformWeight (Ω := X) (xs i)) *
          (∑ ys : Fin p → Y,
            (∏ b : Fin p, uniformWeight (Ω := Y) (ys b)) *
              ∏ b : Fin p, ∏ i : Fin r, K (xs i) (ys b))) := by
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ys hys
          ring
    _ = uniformGridRawMoment p r (fun y x => K x y) := rfl

/-- The source average of a `p`-copy centered-kernel block. -/
noncomputable def centeredKernelBlock {X Y : Type*} [Fintype X]
    (μ : X → ℝ) (J : X → Y → ℝ) (ys : Fin p → Y) : ℝ :=
  weightedExpect μ (fun x => ∏ a : Fin p, J x (ys a))

/-- Expanding first over source copies identifies the grid product with the
    source-block moment. -/
theorem uniformGridRawMoment_eq_source_block {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (K : X → Y → ℝ) :
    uniformGridRawMoment r p K =
      ∑ ys : Fin p → Y, uniformWeight (Ω := Fin p → Y) ys *
        (centeredKernelBlock (uniformWeight (Ω := X)) K ys) ^ r := by
  classical
  unfold uniformGridRawMoment
  change (∑ ys : Fin p → Y,
      (∏ b : Fin p, uniformWeight (Ω := Y) (ys b)) *
        weightedExpect (fun xs : Fin r → X =>
          ∏ i : Fin r, uniformWeight (Ω := X) (xs i))
          (fun xs => ∏ i : Fin r, ∏ b : Fin p, K (xs i) (ys b))) = _
  apply Finset.sum_congr rfl
  intro ys hys
  rw [weightedExpect_independent_copies (X := X) r
    (uniformWeight (Ω := X)) (fun x => ∏ b : Fin p, K x (ys b))]
  rw [uniformWeight_fin_fun_eq_prod]
  rfl

/-- The row-degree function of a kernel under uniform sink measure. -/
noncomputable def uniformRowMean {X Y : Type*} [Fintype Y]
    (K : X → Y → ℝ) (x : X) : ℝ :=
  weightedExpect (uniformWeight (Ω := Y)) (K x)

/-- The `1 × p` grid moment is exactly the `p`th moment of the row means.
    This identifies the degree test with the first grid dimension of the
    nonnegative `G`-test. -/
theorem uniformGridRawMoment_one_eq_rowMeanMoment {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (K : X → Y → ℝ) :
    uniformGridRawMoment 1 p K =
      ∑ x, uniformWeight (Ω := X) x * (uniformRowMean K x) ^ p := by
  classical
  rw [uniformGridRawMoment_transpose 1 p K,
    uniformGridRawMoment_eq_source_block p 1 (fun y x => K x y)]
  let e : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
  refine Fintype.sum_equiv e _ _ ?_
  intro xs
  rw [uniformWeight_fin_fun_eq_prod 1 xs]
  simp [e, uniformRowMean, centeredKernelBlock, weightedExpect]

/-- The raw `2 × p` grid moment of a centered kernel, written as an average
    over two independent source variables and `p` independent sink copies. -/
noncomputable def sourcePairGridMoment {X Y : Type*} [Fintype X]
    [Fintype (Fin p → Y)] (μ : X → ℝ)
    (ν : (Fin p → Y) → ℝ) (J : X → Y → ℝ) : ℝ :=
  ∑ ys, ν ys *
    ∑ x, ∑ x', μ x * μ x' *
      ∏ a : Fin p, J x (ys a) * J x' (ys a)

/-- The same grid moment is the second moment of the source-averaged block.
    This is the finite Fubini identity underlying the `U(2,p)` C-test. -/
theorem sourcePairGridMoment_eq_centeredBlockMoment {X Y : Type*}
    [Fintype X] [Fintype (Fin p → Y)] (μ : X → ℝ)
    (ν : (Fin p → Y) → ℝ) (J : X → Y → ℝ) :
    sourcePairGridMoment μ ν J =
      ∑ ys, ν ys * (centeredKernelBlock μ J ys) ^ 2 := by
  unfold sourcePairGridMoment centeredKernelBlock weightedExpect
  apply Finset.sum_congr rfl
  intro ys hys
  have hprod (x x' : X) :
      (∏ a : Fin p, J x (ys a) * J x' (ys a)) =
        (∏ a : Fin p, J x (ys a)) * (∏ a : Fin p, J x' (ys a)) := by
    rw [Finset.prod_mul_distrib]
  congr 1
  calc
    (∑ x, ∑ x', μ x * μ x' *
        ∏ a : Fin p, J x (ys a) * J x' (ys a)) =
      ∑ x, (μ x * (∏ a : Fin p, J x (ys a))) *
        (∑ x', μ x' * (∏ a : Fin p, J x' (ys a))) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x' hx'
          rw [hprod x x']
          ring
    _ = (∑ x, μ x * (∏ a : Fin p, J x (ys a))) ^ 2 := by
          rw [← Finset.sum_mul]
          ring

theorem sourcePairGridMoment_nonneg {X Y : Type*} [Fintype X]
    [Fintype (Fin p → Y)] (μ : X → ℝ)
    (ν : (Fin p → Y) → ℝ) (J : X → Y → ℝ)
    (hν : ∀ ys, 0 ≤ ν ys) : 0 ≤ sourcePairGridMoment μ ν J := by
  rw [sourcePairGridMoment_eq_centeredBlockMoment]
  apply Finset.sum_nonneg
  intro ys hys
  exact mul_nonneg (hν ys) (sq_nonneg (centeredKernelBlock μ J ys))

/-- The uniform `2 × p` grid moment used by the `U(2,p)` centered test. -/
noncomputable def uniformSourcePairGridMoment {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) : ℝ :=
  sourcePairGridMoment (uniformWeight (Ω := X))
    (uniformWeight (Ω := Fin p → Y)) J

/-- The normalized `U(2,p)` norm represented as the `(2p)`-th root of its
    raw uniform grid moment. -/
noncomputable def uniformU2Norm {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) : ℝ :=
  (uniformSourcePairGridMoment p J) ^ (1 / (2 * (p : ℝ)))

theorem uniformSourcePairGridMoment_nonneg {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    0 ≤ uniformSourcePairGridMoment p J := by
  exact sourcePairGridMoment_nonneg _ _ _ (fun ys => uniformWeight_nonneg ys)

/-- The uniform grid moment is exactly the average square of the source
    blocks, so this is the finite `U(2,p)` moment identity. -/
theorem uniformSourcePairGridMoment_eq_block_average {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    uniformSourcePairGridMoment p J =
      ∑ ys, uniformWeight (Ω := Fin p → Y) ys *
        (centeredKernelBlock (uniformWeight (Ω := X)) J ys) ^ 2 := by
  exact sourcePairGridMoment_eq_centeredBlockMoment
    (uniformWeight (Ω := X)) (uniformWeight (Ω := Fin p → Y)) J

/-- The row Gram kernel of `J`, obtained by averaging two rows against the
    same uniform sink variable. -/
noncomputable def uniformRowGram {X Y : Type*} [Fintype Y]
    (J : X → Y → ℝ) (x x' : X) : ℝ :=
  weightedExpect (uniformWeight (Ω := Y)) (fun y => J x y * J x' y)

/-- The `p`th moment of the row Gram kernel under the uniform measure on
    pairs of source variables. -/
noncomputable def uniformRowGramMoment {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (J : X → Y → ℝ) : ℝ :=
  ∑ xx : X × X, uniformWeight (Ω := X × X) xx *
    (uniformRowGram J xx.1 xx.2) ^ p

/-- Uniform measure on a Cartesian product is the product of the uniform
    measures on its factors. -/
theorem uniformWeight_prod_eq {X : Type*} [Fintype X] (x x' : X) :
    uniformWeight (Ω := X × X) (x, x') =
      uniformWeight (Ω := X) x * uniformWeight (Ω := X) x' := by
  simp [uniformWeight, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    mul_inv]

/-- Squaring the normalized `U(2,p)` norm gives the `p`-th root of the raw
    `2 × p` grid moment. -/
theorem uniformU2Norm_sq_eq_moment_root {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) :
    (uniformU2Norm p J) ^ 2 =
      (uniformSourcePairGridMoment p J) ^ (1 / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  have hM := uniformSourcePairGridMoment_nonneg p J
  unfold uniformU2Norm
  calc
    (uniformSourcePairGridMoment p J ^ (1 / (2 * (p : ℝ)))) ^ (2 : ℕ) =
        (uniformSourcePairGridMoment p J ^ (1 / (2 * (p : ℝ)))) ^ (2 : ℝ) := by
      exact (Real.rpow_natCast _ _).symm
    _ =
        uniformSourcePairGridMoment p J ^ ((1 / (2 * (p : ℝ))) * 2) :=
      (Real.rpow_mul hM _ _).symm
    _ = uniformSourcePairGridMoment p J ^ (1 / (p : ℝ)) := by
      congr 1
      field_simp

/-- Failure of the normalized `U(2,p)` test at threshold `τ` implies the
    corresponding raw-grid-moment bound `M ≤ τ^p`. -/
theorem uniformU2Norm_sq_le_implies_moment_le {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) (τ : ℝ)
    (hbound : (uniformU2Norm p J) ^ 2 ≤ τ) :
    uniformSourcePairGridMoment p J ≤ τ ^ p := by
  have hpR : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  have hM := uniformSourcePairGridMoment_nonneg p J
  rw [uniformU2Norm_sq_eq_moment_root p hp J] at hbound
  have hrootNonneg :
      0 ≤ uniformSourcePairGridMoment p J ^ (1 / (p : ℝ)) :=
    Real.rpow_nonneg hM _
  have hpow := Real.rpow_le_rpow hrootNonneg hbound
    (by positivity : 0 ≤ (p : ℝ))
  have hroot :
      (uniformSourcePairGridMoment p J ^ (1 / (p : ℝ))) ^ (p : ℝ) =
        uniformSourcePairGridMoment p J := by
    calc
      (uniformSourcePairGridMoment p J ^ (1 / (p : ℝ))) ^ (p : ℝ) =
          uniformSourcePairGridMoment p J ^ ((1 / (p : ℝ)) * (p : ℝ)) :=
        (Real.rpow_mul hM _ _).symm
      _ = uniformSourcePairGridMoment p J := by
        rw [show (1 / (p : ℝ)) * (p : ℝ) = 1 by field_simp]
        rw [Real.rpow_one]
  calc
    uniformSourcePairGridMoment p J =
        (uniformSourcePairGridMoment p J ^ (1 / (p : ℝ))) ^ (p : ℝ) := hroot.symm
    _ ≤ τ ^ p := by simpa using hpow

/-- Under the `U(2,p)` failure threshold, the average square of the centered
    source blocks is at most `τ^p`. -/
theorem uniform_centered_block_moment_bound_of_u2_test {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) (τ : ℝ)
    (hbound : (uniformU2Norm p J) ^ 2 ≤ τ) :
    (∑ ys, uniformWeight (Ω := Fin p → Y) ys *
      (centeredKernelBlock (uniformWeight (Ω := X)) J ys) ^ 2) ≤ τ ^ p := by
  rw [← uniformSourcePairGridMoment_eq_block_average p J]
  exact uniformU2Norm_sq_le_implies_moment_le p hp J τ hbound

/-- A block formed from the pointwise product of two source copies is the
    square of the original averaged block. -/
theorem centeredKernelBlock_pair_eq_square {X Y : Type*}
    [Fintype X] (μ : X → ℝ) (J : X → Y → ℝ) (ys : Fin p → Y) :
    centeredKernelBlock (fun xx : X × X => μ xx.1 * μ xx.2)
      (fun xx y => J xx.1 y * J xx.2 y) ys =
        (centeredKernelBlock μ J ys) ^ 2 := by
  unfold centeredKernelBlock weightedExpect
  have hprod (x x' : X) :
      (∏ a : Fin p, J x (ys a) * J x' (ys a)) =
        (∏ a : Fin p, J x (ys a)) * (∏ a : Fin p, J x' (ys a)) := by
    rw [Finset.prod_mul_distrib]
  calc
    (∑ xx : X × X,
        μ xx.1 * μ xx.2 *
          ∏ a : Fin p, J xx.1 (ys a) * J xx.2 (ys a)) =
      ∑ x, ∑ x', μ x * μ x' *
        ∏ a : Fin p, J x (ys a) * J x' (ys a) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ x, (μ x * (∏ a : Fin p, J x (ys a))) *
        (∑ x', μ x' * (∏ a : Fin p, J x' (ys a))) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x' hx'
          rw [hprod x x']
          ring
    _ = (∑ x, μ x * (∏ a : Fin p, J x (ys a))) ^ 2 := by
          rw [← Finset.sum_mul]
          ring

/-- Tensoring two copies of a kernel turns the second grid dimension into
    the `2 × p` grid moment of the original kernel. -/
theorem uniformGridRawMoment_one_tensor_eq_two {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (J : X → Y → ℝ) :
    uniformGridRawMoment 1 p (fun xx : X × X => fun y => J xx.1 y * J xx.2 y) =
      uniformGridRawMoment 2 p J := by
  rw [uniformGridRawMoment_eq_source_block 1 p
      (fun xx : X × X => fun y => J xx.1 y * J xx.2 y),
    uniformGridRawMoment_eq_source_block 2 p J]
  have hmeasure : (fun xx : X × X =>
      uniformWeight (Ω := X) xx.1 * uniformWeight (Ω := X) xx.2) =
        uniformWeight (Ω := X × X) := by
    funext xx
    exact (uniformWeight_prod_eq xx.1 xx.2).symm
  apply Finset.sum_congr rfl
  intro ys hys
  have hblock := centeredKernelBlock_pair_eq_square
    (uniformWeight (Ω := X)) J ys
  rw [hmeasure] at hblock
  simp only [pow_one]
  rw [hblock]

/-- The row-Gram moment is exactly the `2 × p` grid moment. This is the
    finite Fubini identity behind the Gram-moment C-branch extraction. -/
theorem uniformRowGramMoment_eq_sourcePairGridMoment {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (J : X → Y → ℝ) :
    uniformRowGramMoment p J = uniformSourcePairGridMoment p J := by
  unfold uniformRowGramMoment
  calc
    (∑ xx : X × X, uniformWeight (Ω := X × X) xx *
        (uniformRowGram J xx.1 xx.2) ^ p) =
      uniformGridRawMoment 1 p
        (fun xx : X × X => fun y => J xx.1 y * J xx.2 y) := by
      rw [uniformGridRawMoment_one_eq_rowMeanMoment]
      rfl
    _ = uniformGridRawMoment 2 p J :=
      uniformGridRawMoment_one_tensor_eq_two p J
    _ = uniformSourcePairGridMoment p J := by
      rw [uniformGridRawMoment_eq_source_block 2 p J,
        uniformSourcePairGridMoment_eq_block_average]

/-- Every finite row-Gram moment is nonnegative. In particular, the odd
    moment used to extract a positive rectangle from the C-test cannot
    cancel between positive and negative Gram values. -/
theorem uniformRowGramMoment_nonneg {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (J : X → Y → ℝ) :
    0 ≤ uniformRowGramMoment p J := by
  rw [uniformRowGramMoment_eq_sourcePairGridMoment]
  exact uniformSourcePairGridMoment_nonneg p J

/-- The raw `4 × p` grid moment, encoded as the `2 × p` moment of the
    tensor-square kernel. -/
noncomputable def uniformSourceFourGridMoment {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) : ℝ :=
  sourcePairGridMoment
    (fun xx : X × X =>
      uniformWeight (Ω := X) xx.1 * uniformWeight (Ω := X) xx.2)
    (uniformWeight (Ω := Fin p → Y))
    (fun xx y => J xx.1 y * J xx.2 y)

theorem uniformSourceFourGridMoment_nonneg {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    0 ≤ uniformSourceFourGridMoment p J := by
  unfold uniformSourceFourGridMoment
  apply sourcePairGridMoment_nonneg
  intro ys
  exact uniformWeight_nonneg ys

/-- The `4 × p` grid moment is the uniform fourth moment of the centered
    source block. -/
theorem uniformSourceFourGridMoment_eq_block_fourth_average {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    uniformSourceFourGridMoment p J =
      ∑ ys, uniformWeight (Ω := Fin p → Y) ys *
        (centeredKernelBlock (uniformWeight (Ω := X)) J ys) ^ 4 := by
  unfold uniformSourceFourGridMoment
  rw [sourcePairGridMoment_eq_centeredBlockMoment]
  apply Finset.sum_congr rfl
  intro ys hys
  rw [centeredKernelBlock_pair_eq_square]
  ring

/-- The normalized `U(4,p)` norm represented as the `(4p)`-th root of its
    raw uniform grid moment. -/
noncomputable def uniformU4Norm {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) : ℝ :=
  (uniformSourceFourGridMoment p J) ^ (1 / (4 * (p : ℝ)))

theorem uniformU4Norm_nonneg {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    0 ≤ uniformU4Norm p J := by
  exact Real.rpow_nonneg (uniformSourceFourGridMoment_nonneg p J) _

theorem uniformU4Norm_rpow_eq_moment {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) :
    (uniformU4Norm p J) ^ (4 * (p : ℝ)) =
      uniformSourceFourGridMoment p J := by
  have hpR : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  have hM := uniformSourceFourGridMoment_nonneg p J
  unfold uniformU4Norm
  calc
    (uniformSourceFourGridMoment p J ^ (1 / (4 * (p : ℝ)))) ^
        (4 * (p : ℝ)) =
      uniformSourceFourGridMoment p J ^
        ((1 / (4 * (p : ℝ))) * (4 * (p : ℝ))) :=
      (Real.rpow_mul hM _ _).symm
    _ = uniformSourceFourGridMoment p J ^ (1 : ℝ) := by
      rw [show (1 / (4 * (p : ℝ))) * (4 * (p : ℝ)) = 1 by field_simp [hpR]]
    _ = uniformSourceFourGridMoment p J := by rw [Real.rpow_one]

theorem uniformU4Norm_le_implies_moment_le {X Y : Type*}
    (p : ℕ) [Fintype X] [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) (C : ℝ)
    (hbound : uniformU4Norm p J ≤ C) :
    uniformSourceFourGridMoment p J ≤ C ^ (4 * (p : ℝ)) := by
  have hpow := Real.rpow_le_rpow (uniformU4Norm_nonneg p J) hbound
    (by positivity : 0 ≤ 4 * (p : ℝ))
  calc
    uniformSourceFourGridMoment p J =
        (uniformU4Norm p J) ^ (4 * (p : ℝ)) :=
      (uniformU4Norm_rpow_eq_moment p hp J).symm
    _ ≤ C ^ (4 * (p : ℝ)) := hpow

/-- Finite two-moment interpolation in its powered form. For `a+b=1`,
    Hölder bounds the intermediate moment by the geometric interpolation
    between the second and fourth moments. -/
theorem finite_nnreal_two_moment_interpolation {ι : Type*}
    (S : Finset ι) (f : ι → NNReal) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (∑ i ∈ S, f i ^ (2 * a + 4 * b)) ≤
      (∑ i ∈ S, f i ^ 2) ^ a * (∑ i ∈ S, f i ^ 4) ^ b := by
  have hpq : (1 / a).HolderConjugate (1 / b) :=
    Real.holderConjugate_one_div ha hb hab
  have hholder := NNReal.inner_le_Lp_mul_Lq S
    (fun i => (f i ^ 2) ^ a) (fun i => (f i ^ 4) ^ b) hpq
  have hpoint_rpow (i : ι) :
      f i ^ (2 * a + 4 * b) =
        (f i ^ ((2 : ℕ) : ℝ)) ^ a * (f i ^ ((4 : ℕ) : ℝ)) ^ b := by
    by_cases hzero : f i = 0
    · have hpos : 0 < 2 * a + 4 * b := by positivity
      simp [hzero, hpos.ne', ha.ne', hb.ne']
    · calc
        f i ^ (2 * a + 4 * b) =
            f i ^ (2 * a) * f i ^ (4 * b) := by
          rw [NNReal.rpow_add hzero]
        _ = (f i ^ ((2 : ℕ) : ℝ)) ^ a *
            (f i ^ ((4 : ℕ) : ℝ)) ^ b := by
          rw [← NNReal.rpow_mul (f i) ((2 : ℕ) : ℝ) a,
            ← NNReal.rpow_mul (f i) ((4 : ℕ) : ℝ) b]
          norm_num
  have hpoint (i : ι) :
      f i ^ (2 * a + 4 * b) = (f i ^ 2) ^ a * (f i ^ 4) ^ b := by
    simpa only [NNReal.rpow_natCast] using hpoint_rpow i
  have hleft :
      (∑ i ∈ S, f i ^ (2 * a + 4 * b)) =
        ∑ i ∈ S, (f i ^ 2) ^ a * (f i ^ 4) ^ b := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hpoint i
  have hsecond :
      (∑ i ∈ S, ((f i ^ 2) ^ a) ^ (1 / a)) =
        ∑ i ∈ S, f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← NNReal.rpow_mul]
    rw [show a * (1 / a) = 1 by field_simp [ne_of_gt ha]]
    rw [NNReal.rpow_one]
  have hfourth :
      (∑ i ∈ S, ((f i ^ 4) ^ b) ^ (1 / b)) =
        ∑ i ∈ S, f i ^ 4 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← NNReal.rpow_mul]
    rw [show b * (1 / b) = 1 by field_simp [ne_of_gt hb]]
    rw [NNReal.rpow_one]
  calc
    (∑ i ∈ S, f i ^ (2 * a + 4 * b)) =
        ∑ i ∈ S, (f i ^ 2) ^ a * (f i ^ 4) ^ b := hleft
    _ ≤
        (∑ i ∈ S, ((f i ^ 2) ^ a) ^ (1 / a)) ^ (1 / (1 / a)) *
          (∑ i ∈ S, ((f i ^ 4) ^ b) ^ (1 / b)) ^ (1 / (1 / b)) := hholder
    _ = (∑ i ∈ S, f i ^ 2) ^ a * (∑ i ∈ S, f i ^ 4) ^ b := by
      rw [hsecond, hfourth]
      congr 2 <;> field_simp [ne_of_gt ha, ne_of_gt hb]

/-- Weighted finite two-moment interpolation. This is the Hölder step for a
    finite probability space, before specializing its weights to uniforms. -/
theorem finite_weighted_nnreal_two_moment_interpolation {ι : Type*}
    (S : Finset ι) (w f : ι → NNReal) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (∑ i ∈ S, w i * f i ^ (2 * a + 4 * b)) ≤
      (∑ i ∈ S, w i * f i ^ 2) ^ a *
        (∑ i ∈ S, w i * f i ^ 4) ^ b := by
  have hpq : (1 / a).HolderConjugate (1 / b) :=
    Real.holderConjugate_one_div ha hb hab
  have hholder := NNReal.inner_le_Lp_mul_Lq S
    (fun i => (w i * f i ^ 2) ^ a)
    (fun i => (w i * f i ^ 4) ^ b) hpq
  have hkernel_rpow (i : ι) :
      f i ^ (2 * a + 4 * b) =
        (f i ^ ((2 : ℕ) : ℝ)) ^ a * (f i ^ ((4 : ℕ) : ℝ)) ^ b := by
    by_cases hzero : f i = 0
    · have hpos : 0 < 2 * a + 4 * b := by positivity
      simp [hzero, hpos.ne', ha.ne', hb.ne']
    · calc
        f i ^ (2 * a + 4 * b) =
            f i ^ (2 * a) * f i ^ (4 * b) := by
          rw [NNReal.rpow_add hzero]
        _ = (f i ^ ((2 : ℕ) : ℝ)) ^ a *
            (f i ^ ((4 : ℕ) : ℝ)) ^ b := by
          rw [← NNReal.rpow_mul (f i) ((2 : ℕ) : ℝ) a,
            ← NNReal.rpow_mul (f i) ((4 : ℕ) : ℝ) b]
          norm_num
  have hkernel (i : ι) :
      f i ^ (2 * a + 4 * b) = (f i ^ 2) ^ a * (f i ^ 4) ^ b := by
    simpa only [NNReal.rpow_natCast] using hkernel_rpow i
  have hpoint (i : ι) :
      w i * f i ^ (2 * a + 4 * b) =
        (w i * f i ^ 2) ^ a * (w i * f i ^ 4) ^ b := by
    by_cases hwzero : w i = 0
    · simp [hwzero, ha.ne', hb.ne']
    · symm
      calc
        (w i * f i ^ 2) ^ a * (w i * f i ^ 4) ^ b =
            (w i ^ a * w i ^ b) *
              ((f i ^ 2) ^ a * (f i ^ 4) ^ b) := by
          rw [NNReal.mul_rpow, NNReal.mul_rpow]
          ring
        _ = w i ^ (a + b) *
              ((f i ^ 2) ^ a * (f i ^ 4) ^ b) := by
          rw [← NNReal.rpow_add hwzero]
        _ = w i * f i ^ (2 * a + 4 * b) := by
          rw [hab, NNReal.rpow_one, ← hkernel i]
  have hleft :
      (∑ i ∈ S, w i * f i ^ (2 * a + 4 * b)) =
        ∑ i ∈ S, (w i * f i ^ 2) ^ a * (w i * f i ^ 4) ^ b := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hpoint i
  have hsecond :
      (∑ i ∈ S, ((w i * f i ^ 2) ^ a) ^ (1 / a)) =
        ∑ i ∈ S, w i * f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← NNReal.rpow_mul]
    rw [show a * (1 / a) = 1 by field_simp [ne_of_gt ha]]
    rw [NNReal.rpow_one]
  have hfourth :
      (∑ i ∈ S, ((w i * f i ^ 4) ^ b) ^ (1 / b)) =
        ∑ i ∈ S, w i * f i ^ 4 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← NNReal.rpow_mul]
    rw [show b * (1 / b) = 1 by field_simp [ne_of_gt hb]]
    rw [NNReal.rpow_one]
  calc
    (∑ i ∈ S, w i * f i ^ (2 * a + 4 * b)) =
        ∑ i ∈ S, (w i * f i ^ 2) ^ a * (w i * f i ^ 4) ^ b := hleft
    _ ≤
        (∑ i ∈ S, ((w i * f i ^ 2) ^ a) ^ (1 / a)) ^ (1 / (1 / a)) *
          (∑ i ∈ S, ((w i * f i ^ 4) ^ b) ^ (1 / b)) ^ (1 / (1 / b)) := hholder
    _ = (∑ i ∈ S, w i * f i ^ 2) ^ a *
          (∑ i ∈ S, w i * f i ^ 4) ^ b := by
      rw [hsecond, hfourth]
      congr 2 <;> field_simp [ne_of_gt ha, ne_of_gt hb]

/-- Root form of weighted two-moment interpolation, matching the `L^s`
    inequality used for each centered summand. -/
theorem finite_weighted_nnreal_two_moment_root_interpolation {ι : Type*}
    (S : Finset ι) (w f : ι → NNReal) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (∑ i ∈ S, w i * f i ^ (2 * a + 4 * b)) ^ (1 / (2 * a + 4 * b)) ≤
      (∑ i ∈ S, w i * f i ^ 2) ^ (a / (2 * a + 4 * b)) *
        (∑ i ∈ S, w i * f i ^ 4) ^ (b / (2 * a + 4 * b)) := by
  have hs : 0 < 2 * a + 4 * b := by positivity
  have hmoment := finite_weighted_nnreal_two_moment_interpolation S w f ha hb hab
  calc
    (∑ i ∈ S, w i * f i ^ (2 * a + 4 * b)) ^ (1 / (2 * a + 4 * b)) ≤
        ((∑ i ∈ S, w i * f i ^ 2) ^ a *
          (∑ i ∈ S, w i * f i ^ 4) ^ b) ^ (1 / (2 * a + 4 * b)) :=
      NNReal.rpow_le_rpow hmoment (by positivity)
    _ = (∑ i ∈ S, w i * f i ^ 2) ^ (a / (2 * a + 4 * b)) *
          (∑ i ∈ S, w i * f i ^ 4) ^ (b / (2 * a + 4 * b)) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
      congr 2 <;> ring

/-- Weighted Jensen/Hölder: a fractional moment under a finite weight is
    bounded by the same power of its weighted first moment. -/
theorem finite_weighted_concave_power_bound {ι : Type*}
    (S : Finset ι) (w u : ι → NNReal) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∑ i ∈ S, w i * u i ^ s) ≤
      (∑ i ∈ S, w i) ^ (1 - s) *
        (∑ i ∈ S, w i * u i) ^ s := by
  have hp : 1 ≤ 1 / s := by
    rw [le_div_iff₀ hs0]
    simpa using hs1
  have hHolder := NNReal.inner_le_weight_mul_Lp S hp w (fun i => u i ^ s)
  have hInv : (1 / s)⁻¹ = s := by
    field_simp [ne_of_gt hs0]
  have hpower (i : ι) : (u i ^ s) ^ (1 / s) = u i := by
    calc
      (u i ^ s) ^ (1 / s) = u i ^ (s * (1 / s)) :=
        (NNReal.rpow_mul (u i) s (1 / s)).symm
      _ = u i ^ (1 : ℝ) := by
        rw [show s * (1 / s) = 1 by field_simp [ne_of_gt hs0]]
      _ = u i := by rw [NNReal.rpow_one]
  calc
    (∑ i ∈ S, w i * u i ^ s) ≤
        (∑ i ∈ S, w i) ^ (1 - (1 / s)⁻¹) *
          (∑ i ∈ S, w i * (u i ^ s) ^ (1 / s)) ^ ((1 / s)⁻¹) := hHolder
    _ = (∑ i ∈ S, w i) ^ (1 - s) *
          (∑ i ∈ S, w i * u i) ^ s := by
      rw [hInv]
      simp_rw [hpower]

/-- The preceding weighted fractional-moment estimate in the `P` notation
    used for the old-edge tilt, with exponent `1 - 1/P`. -/
theorem finite_weighted_holder_tilt_bound {ι : Type*}
    (S : Finset ι) (w u : ι → NNReal) {P : ℝ} (hP : 1 < P) :
    (∑ i ∈ S, w i * u i ^ (1 - 1 / P)) ≤
      (∑ i ∈ S, w i) ^ (1 / P) *
        (∑ i ∈ S, w i * u i) ^ (1 - 1 / P) := by
  have hPpos : 0 < P := by linarith
  have hfrac : 1 / P < 1 := by
    rw [div_lt_iff₀ hPpos]
    linarith
  have hs0 : 0 < 1 - 1 / P := by linarith
  have hs1 : 1 - 1 / P ≤ 1 := by
    have hnonneg : 0 ≤ 1 / P := by positivity
    linarith
  have h := finite_weighted_concave_power_bound S w u hs0 hs1
  simpa only [show 1 - (1 - 1 / P) = 1 / P by ring] using h

/-- A pointwise cap and a first-moment bound control every finite weighted
    `L^q` norm. This is the truncation step for the old-edge tilt. -/
theorem finite_weighted_bounded_lq_norm {ι : Type*}
    (S : Finset ι) (ν W : ι → NNReal) (A : NNReal) {q : ℝ}
    (hq : 1 ≤ q) (hcap : ∀ i ∈ S, W i ≤ A) :
    (∑ i ∈ S, ν i * W i ^ q) ^ (1 / q) ≤
      A ^ (1 - 1 / q) * (∑ i ∈ S, ν i * W i) ^ (1 / q) := by
  have hqpos : 0 < q := by linarith
  have hqminus : 0 ≤ q - 1 := by linarith
  have hterm (i : ι) : W i ^ q = W i * W i ^ (q - 1) := by
    calc
      W i ^ q = W i ^ (1 + (q - 1)) := by congr 1; ring
      _ = W i ^ 1 * W i ^ (q - 1) :=
        NNReal.rpow_add_of_nonneg (W i) (by norm_num) hqminus
      _ = W i * W i ^ (q - 1) := by rw [NNReal.rpow_one]
  have hmoment :
      (∑ i ∈ S, ν i * W i ^ q) ≤
        A ^ (q - 1) * (∑ i ∈ S, ν i * W i) := by
    calc
      (∑ i ∈ S, ν i * W i ^ q) ≤
          ∑ i ∈ S, (ν i * W i) * A ^ (q - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hterm i]
        calc
          ν i * (W i * W i ^ (q - 1)) =
              (ν i * W i) * W i ^ (q - 1) := by ring
          _ ≤ (ν i * W i) * A ^ (q - 1) :=
            mul_le_mul_of_nonneg_left
              (NNReal.rpow_le_rpow (hcap i hi) hqminus) (by positivity)
      _ = (∑ i ∈ S, ν i * W i) * A ^ (q - 1) := by
        rw [← Finset.sum_mul]
      _ = A ^ (q - 1) * (∑ i ∈ S, ν i * W i) := by
        ring
  have hroot := NNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / q)
  calc
    (∑ i ∈ S, ν i * W i ^ q) ^ (1 / q) ≤
        (A ^ (q - 1) * (∑ i ∈ S, ν i * W i)) ^ (1 / q) := hroot
    _ = A ^ ((q - 1) * (1 / q)) *
          (∑ i ∈ S, ν i * W i) ^ (1 / q) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul]
    _ = A ^ (1 - 1 / q) * (∑ i ∈ S, ν i * W i) ^ (1 / q) := by
      rw [show (q - 1) * (1 / q) = 1 - 1 / q by field_simp [ne_of_gt hqpos]]

/-- The bounded-weight norm estimate with its first moment replaced by an
    externally supplied count comparison. -/
theorem finite_weighted_bounded_norm_of_mean_bound {ι : Type*}
    (S : Finset ι) (ν W : ι → NNReal) (A C Q : NNReal) {q : ℝ}
    (hq : 1 ≤ q) (hcap : ∀ i ∈ S, W i ≤ A)
    (hmean : (∑ i ∈ S, ν i * W i) ≤ C * Q) :
    (∑ i ∈ S, ν i * W i ^ q) ^ (1 / q) ≤
      A ^ (1 - 1 / q) * (C * Q) ^ (1 / q) := by
  have hnorm := finite_weighted_bounded_lq_norm S ν W A hq hcap
  have hmeanRoot := NNReal.rpow_le_rpow hmean (by positivity : 0 ≤ 1 / q)
  calc
    (∑ i ∈ S, ν i * W i ^ q) ^ (1 / q) ≤
        A ^ (1 - 1 / q) * (∑ i ∈ S, ν i * W i) ^ (1 / q) := hnorm
    _ ≤ A ^ (1 - 1 / q) * (C * Q) ^ (1 / q) :=
      mul_le_mul_of_nonneg_left hmeanRoot (by positivity)

/-- Weighted Hölder over a finite measure, with the weights absorbed into the
    conjugate-power factors. -/
theorem finite_weighted_holder {ι : Type*}
    (S : Finset ι) (w f g : ι → NNReal) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    (∑ i ∈ S, w i * f i * g i) ≤
      (∑ i ∈ S, w i * f i ^ p) ^ (1 / p) *
        (∑ i ∈ S, w i * g i ^ q) ^ (1 / q) := by
  let F : ι → NNReal := fun i => w i ^ p⁻¹ * f i
  let G : ι → NNReal := fun i => w i ^ q⁻¹ * g i
  have hprod (i : ι) : F i * G i = w i * f i * g i := by
    calc
      F i * G i = (w i ^ p⁻¹ * w i ^ q⁻¹) * (f i * g i) := by
        dsimp [F, G]
        ring
      _ = w i ^ (p⁻¹ + q⁻¹) * (f i * g i) := by
        rw [← NNReal.rpow_add_of_nonneg (w i)
          hpq.inv_nonneg hpq.symm.inv_nonneg]
      _ = w i * f i * g i := by
        rw [hpq.inv_add_inv_eq_one, NNReal.rpow_one]
        ring
  have hFpoint (i : ι) : F i ^ p = w i * f i ^ p := by
    dsimp [F]
    rw [NNReal.mul_rpow, ← NNReal.rpow_mul]
    rw [show p⁻¹ * p = 1 by field_simp [hpq.ne_zero]]
    rw [NNReal.rpow_one]
  have hGpoint (i : ι) : G i ^ q = w i * g i ^ q := by
    dsimp [G]
    rw [NNReal.mul_rpow, ← NNReal.rpow_mul]
    rw [show q⁻¹ * q = 1 by field_simp [hpq.symm.ne_zero]]
    rw [NNReal.rpow_one]
  have hFsum : (∑ i ∈ S, F i ^ p) = ∑ i ∈ S, w i * f i ^ p := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hFpoint i
  have hGsum : (∑ i ∈ S, G i ^ q) = ∑ i ∈ S, w i * g i ^ q := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hGpoint i
  have hHolder := NNReal.inner_le_Lp_mul_Lq S F G hpq
  calc
    (∑ i ∈ S, w i * f i * g i) = ∑ i ∈ S, F i * G i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hprod i).symm
    _ ≤ (∑ i ∈ S, F i ^ p) ^ (1 / p) *
          (∑ i ∈ S, G i ^ q) ^ (1 / q) := hHolder
    _ = (∑ i ∈ S, w i * f i ^ p) ^ (1 / p) *
          (∑ i ∈ S, w i * g i ^ q) ^ (1 / q) := by
      rw [hFsum, hGsum]

/-- Minkowski's inequality for a finite weighted `L^p` norm, proved from
    weighted Hölder. -/
theorem finite_weighted_lq_root_add_le {ι : Type*}
    (S : Finset ι) (w f g : ι → NNReal) {p : ℝ} (hp : 1 < p) :
    (∑ i ∈ S, w i * (f i + g i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ S, w i * f i ^ p) ^ (1 / p) +
        (∑ i ∈ S, w i * g i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hfrac : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  let q : ℝ := 1 / (1 - 1 / p)
  have hpq : p.HolderConjugate q := by
    have hconj := Real.holderConjugate_one_div
      (by positivity : 0 < 1 / p) hfrac
      (by ring : 1 / p + (1 - 1 / p) = 1)
    have hinv : 1 / (1 / p) = p := by field_simp [ne_of_gt hp0]
    simpa only [hinv, q] using hconj
  have hqinv : 1 / q = 1 - 1 / p := by
    dsimp [q]
    field_simp [ne_of_gt hfrac]
  let H : ι → NNReal := fun i => (f i + g i) ^ (p - 1)
  let M : NNReal := ∑ i ∈ S, w i * (f i + g i) ^ p
  let A : NNReal := (∑ i ∈ S, w i * f i ^ p) ^ (1 / p)
  let B : NNReal := (∑ i ∈ S, w i * g i ^ p) ^ (1 / p)
  have hsplit (i : ι) :
      (f i + g i) ^ p = H i * f i + H i * g i := by
    have hpow : (f i + g i) ^ p =
        (f i + g i) ^ (p - 1) * (f i + g i) := by
      calc
        (f i + g i) ^ p = (f i + g i) ^ ((p - 1) + 1) := by
          exact congrArg (fun e : ℝ => (f i + g i) ^ e) (by ring)
        _ = (f i + g i) ^ (p - 1) * (f i + g i) ^ (1 : ℝ) :=
          NNReal.rpow_add_of_nonneg (f i + g i) hpm.le (by norm_num)
        _ = (f i + g i) ^ (p - 1) * (f i + g i) := by
          rw [NNReal.rpow_one]
    rw [hpow]
    dsimp [H]
    ring
  have hqexp : (p - 1) * q = p := by
    dsimp [q]
    field_simp [ne_of_gt hfrac]
  have hHpower (i : ι) : H i ^ q = (f i + g i) ^ p := by
    dsimp [H]
    calc
      ((f i + g i) ^ (p - 1)) ^ q =
          (f i + g i) ^ ((p - 1) * q) :=
        (NNReal.rpow_mul (f i + g i) (p - 1) q).symm
      _ = (f i + g i) ^ p := by rw [hqexp]
  have hHsum : (∑ i ∈ S, w i * H i ^ q) = M := by
    dsimp [M]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hHpower]
  have hsplitSum :
      M = (∑ i ∈ S, w i * f i * H i) +
        (∑ i ∈ S, w i * g i * H i) := by
    calc
      M = ∑ i ∈ S, w i * (H i * f i + H i * g i) := by
        dsimp [M]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← hsplit i]
      _ = ∑ i ∈ S, (w i * (H i * f i) + w i * (H i * g i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i ∈ S, w i * f i * H i) +
          (∑ i ∈ S, w i * g i * H i) := by
        rw [Finset.sum_add_distrib]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro i hi
          ring
        · apply Finset.sum_congr rfl
          intro i hi
          ring
  have hholderF := finite_weighted_holder S w f H hpq
  have hholderG := finite_weighted_holder S w g H hpq
  have hholderF' : (∑ i ∈ S, w i * f i * H i) ≤ A * M ^ (1 / q) := by
    calc
      (∑ i ∈ S, w i * f i * H i) ≤
          (∑ i ∈ S, w i * f i ^ p) ^ (1 / p) *
            (∑ i ∈ S, w i * H i ^ q) ^ (1 / q) := hholderF
      _ = A * M ^ (1 / q) := by rw [hHsum]
  have hholderG' : (∑ i ∈ S, w i * g i * H i) ≤ B * M ^ (1 / q) := by
    calc
      (∑ i ∈ S, w i * g i * H i) ≤
          (∑ i ∈ S, w i * g i ^ p) ^ (1 / p) *
            (∑ i ∈ S, w i * H i ^ q) ^ (1 / q) := hholderG
      _ = B * M ^ (1 / q) := by rw [hHsum]
  have hmoment : M ≤ (A + B) * M ^ (1 - 1 / p) := by
    calc
      M = (∑ i ∈ S, w i * f i * H i) +
          (∑ i ∈ S, w i * g i * H i) := hsplitSum
      _ ≤ A * M ^ (1 / q) + B * M ^ (1 / q) := add_le_add hholderF' hholderG'
      _ = (A + B) * M ^ (1 - 1 / p) := by rw [hqinv]; ring
  have hroot : (M ^ (1 / p)) ^ p = M := by
    calc
      (M ^ (1 / p)) ^ p = M ^ ((1 / p) * p) :=
        (NNReal.rpow_mul M (1 / p) p).symm
      _ = M ^ (1 : ℝ) := by
        rw [show (1 / p) * p = 1 by field_simp [ne_of_gt hp0]]
      _ = M := NNReal.rpow_one M
  have hrootFactor :
      M ^ (1 - 1 / p) = (M ^ (1 / p)) ^ (p - 1) := by
    calc
      M ^ (1 - 1 / p) = ((M ^ (1 / p)) ^ p) ^ (1 - 1 / p) := by rw [hroot]
      _ = (M ^ (1 / p)) ^ (p * (1 - 1 / p)) :=
        (NNReal.rpow_mul (M ^ (1 / p)) p (1 - 1 / p)).symm
      _ = (M ^ (1 / p)) ^ (p - 1) := by
        rw [show p * (1 - 1 / p) = p - 1 by
          field_simp [ne_of_gt hp0] <;> ring]
  have hrootSplit :
      (M ^ (1 / p)) ^ p = M ^ (1 / p) * (M ^ (1 / p)) ^ (p - 1) := by
    calc
      (M ^ (1 / p)) ^ p =
          (M ^ (1 / p)) ^ ((p - 1) + 1) := by congr 1 <;> ring
      _ = (M ^ (1 / p)) ^ (p - 1) * (M ^ (1 / p)) ^ 1 :=
        NNReal.rpow_add_of_nonneg (M ^ (1 / p)) (by linarith) (by norm_num)
      _ = M ^ (1 / p) * (M ^ (1 / p)) ^ (p - 1) := by
        rw [NNReal.rpow_one]
        ring
  by_cases hM : M = 0
  · change M ^ (1 / p) ≤ A + B
    rw [hM]
    rw [NNReal.zero_rpow (ne_of_gt (by positivity : 0 < 1 / p))]
    positivity
  · have hMpos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM)
    have hcpos : 0 < M ^ (1 / p) := NNReal.rpow_pos hMpos
    have hfactorPos : 0 < (M ^ (1 / p)) ^ (p - 1) :=
      NNReal.rpow_pos hcpos
    have hineq :
        M ^ (1 / p) * (M ^ (1 / p)) ^ (p - 1) ≤
          (A + B) * (M ^ (1 / p)) ^ (p - 1) := by
      calc
        M ^ (1 / p) * (M ^ (1 / p)) ^ (p - 1) =
            (M ^ (1 / p)) ^ p := hrootSplit.symm
        _ = M := hroot
        _ ≤ (A + B) * M ^ (1 - 1 / p) := hmoment
        _ = (A + B) * (M ^ (1 / p)) ^ (p - 1) := by rw [hrootFactor]
    have hcancel := (mul_le_mul_iff_left₀ hfactorPos).mp hineq
    simpa [A, B, M] using hcancel

/-- Minkowski for a finite sum of nonnegative functions on a finite weighted
    space, obtained by iterating the two-term inequality. -/
theorem finite_weighted_lq_root_finset_sum_le {ι κ : Type*}
    (S : Finset ι) (w : ι → NNReal) (T : Finset κ)
    (f : κ → ι → NNReal) {p : ℝ} (hp : 1 < p) :
    (∑ i ∈ S, w i * (∑ j ∈ T, f j i) ^ p) ^ (1 / p) ≤
      ∑ j ∈ T, (∑ i ∈ S, w i * (f j i) ^ p) ^ (1 / p) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have hpne : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
      simp [NNReal.zero_rpow hpne, hpne]
  | @insert a T ha ih =>
      calc
        (∑ i ∈ S, w i * (∑ j ∈ insert a T, f j i) ^ p) ^ (1 / p) =
            (∑ i ∈ S, w i * (f a i + ∑ j ∈ T, f j i) ^ p) ^ (1 / p) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_insert ha]
        _ ≤ (∑ i ∈ S, w i * (f a i) ^ p) ^ (1 / p) +
              (∑ i ∈ S, w i * (∑ j ∈ T, f j i) ^ p) ^ (1 / p) :=
          finite_weighted_lq_root_add_le S w (f a)
            (fun i => ∑ j ∈ T, f j i) hp
        _ ≤ (∑ i ∈ S, w i * (f a i) ^ p) ^ (1 / p) +
              ∑ j ∈ T, (∑ i ∈ S, w i * (f j i) ^ p) ^ (1 / p) := by
            exact add_le_add_right ih _
        _ = ∑ j ∈ insert a T,
              (∑ i ∈ S, w i * (f j i) ^ p) ^ (1 / p) := by
            rw [Finset.sum_insert ha]

/-- Four-factor Hölder for a finite weighted measure, obtained by three
    applications of the two-factor weighted Hölder inequality. -/
theorem finite_weighted_four_holder {ι : Type*}
    (S : Finset ι) (w f₀ f₁ f₂ f₃ : ι → NNReal) :
    (∑ i ∈ S, w i * f₀ i * f₁ i * f₂ i * f₃ i) ≤
      (∑ i ∈ S, w i * f₀ i ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
        (∑ i ∈ S, w i * f₁ i ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
          (∑ i ∈ S, w i * f₂ i ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
            (∑ i ∈ S, w i * f₃ i ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  have hp22 : (2 : ℝ).HolderConjugate 2 := by
    have h := Real.holderConjugate_one_div
      (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hInv : 1 / (1 / 2 : ℝ) = 2 := by norm_num
    simpa only [hInv] using h
  let s₀₁ : NNReal := ∑ i ∈ S, w i * (f₀ i * f₁ i) ^ (2 : ℝ)
  let s₂₃ : NNReal := ∑ i ∈ S, w i * (f₂ i * f₃ i) ^ (2 : ℝ)
  let m₀ : NNReal := ∑ i ∈ S, w i * f₀ i ^ (4 : ℝ)
  let m₁ : NNReal := ∑ i ∈ S, w i * f₁ i ^ (4 : ℝ)
  let m₂ : NNReal := ∑ i ∈ S, w i * f₂ i ^ (4 : ℝ)
  let m₃ : NNReal := ∑ i ∈ S, w i * f₃ i ^ (4 : ℝ)
  have hpow (f : ι → NNReal) (i : ι) :
      (f i ^ (2 : ℝ)) ^ (2 : ℝ) = f i ^ (4 : ℝ) := by
    rw [← NNReal.rpow_mul]
    norm_num
  have hpowSum (f : ι → NNReal) :
      (∑ i ∈ S, w i * (f i ^ (2 : ℝ)) ^ (2 : ℝ)) =
        ∑ i ∈ S, w i * f i ^ (4 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpow]
  have hpowPair (f g : ι → NNReal) (i : ι) :
      (f i * g i) ^ (2 : ℝ) = f i ^ (2 : ℝ) * g i ^ (2 : ℝ) := by
    rw [NNReal.mul_rpow]
  have hpair01 : s₀₁ ≤ m₀ ^ (1 / (2 : ℝ)) * m₁ ^ (1 / (2 : ℝ)) := by
    have h := finite_weighted_holder S w
      (fun i => f₀ i ^ (2 : ℝ)) (fun i => f₁ i ^ (2 : ℝ)) hp22
    calc
      s₀₁ = ∑ i ∈ S, w i * f₀ i ^ (2 : ℝ) * f₁ i ^ (2 : ℝ) := by
        dsimp [s₀₁]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpowPair]
        ring
      _ ≤ (∑ i ∈ S, w i * (f₀ i ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑ i ∈ S, w i * (f₁ i ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h
      _ = m₀ ^ (1 / (2 : ℝ)) * m₁ ^ (1 / (2 : ℝ)) := by
        rw [hpowSum f₀, hpowSum f₁]
  have hpair23 : s₂₃ ≤ m₂ ^ (1 / (2 : ℝ)) * m₃ ^ (1 / (2 : ℝ)) := by
    have h := finite_weighted_holder S w
      (fun i => f₂ i ^ (2 : ℝ)) (fun i => f₃ i ^ (2 : ℝ)) hp22
    calc
      s₂₃ = ∑ i ∈ S, w i * f₂ i ^ (2 : ℝ) * f₃ i ^ (2 : ℝ) := by
        dsimp [s₂₃]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpowPair]
        ring
      _ ≤ (∑ i ∈ S, w i * (f₂ i ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑ i ∈ S, w i * (f₃ i ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h
      _ = m₂ ^ (1 / (2 : ℝ)) * m₃ ^ (1 / (2 : ℝ)) := by
        rw [hpowSum f₂, hpowSum f₃]
  have houter := finite_weighted_holder S w
    (fun i => f₀ i * f₁ i) (fun i => f₂ i * f₃ i) hp22
  have houter' :
      (∑ i ∈ S, w i * f₀ i * f₁ i * f₂ i * f₃ i) ≤
        s₀₁ ^ (1 / (2 : ℝ)) * s₂₃ ^ (1 / (2 : ℝ)) := by
    calc
      (∑ i ∈ S, w i * f₀ i * f₁ i * f₂ i * f₃ i) =
          ∑ i ∈ S, w i * (f₀ i * f₁ i) * (f₂ i * f₃ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ (∑ i ∈ S, w i * (f₀ i * f₁ i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑ i ∈ S, w i * (f₂ i * f₃ i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := houter
      _ = s₀₁ ^ (1 / (2 : ℝ)) * s₂₃ ^ (1 / (2 : ℝ)) := by rfl
  have hroot01 := NNReal.rpow_le_rpow hpair01 (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hroot23 := NNReal.rpow_le_rpow hpair23 (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hroot01' : s₀₁ ^ (1 / (2 : ℝ)) ≤
      m₀ ^ (1 / (4 : ℝ)) * m₁ ^ (1 / (4 : ℝ)) := by
    calc
      s₀₁ ^ (1 / (2 : ℝ)) ≤
          (m₀ ^ (1 / (2 : ℝ)) * m₁ ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) := hroot01
      _ = m₀ ^ (1 / (4 : ℝ)) * m₁ ^ (1 / (4 : ℝ)) := by
        rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
        norm_num
  have hroot23' : s₂₃ ^ (1 / (2 : ℝ)) ≤
      m₂ ^ (1 / (4 : ℝ)) * m₃ ^ (1 / (4 : ℝ)) := by
    calc
      s₂₃ ^ (1 / (2 : ℝ)) ≤
          (m₂ ^ (1 / (2 : ℝ)) * m₃ ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) := hroot23
      _ = m₂ ^ (1 / (4 : ℝ)) * m₃ ^ (1 / (4 : ℝ)) := by
        rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
        norm_num
  calc
    (∑ i ∈ S, w i * f₀ i * f₁ i * f₂ i * f₃ i) ≤
        s₀₁ ^ (1 / (2 : ℝ)) * s₂₃ ^ (1 / (2 : ℝ)) := houter'
    _ ≤ (m₀ ^ (1 / (4 : ℝ)) * m₁ ^ (1 / (4 : ℝ))) *
          (m₂ ^ (1 / (4 : ℝ)) * m₃ ^ (1 / (4 : ℝ))) :=
        mul_le_mul hroot01' hroot23' (by positivity) (by positivity)
    _ = m₀ ^ (1 / (4 : ℝ)) * m₁ ^ (1 / (4 : ℝ)) *
          m₂ ^ (1 / (4 : ℝ)) * m₃ ^ (1 / (4 : ℝ)) := by ac_rfl
    _ = _ := by rfl

/-- Monotonicity of finite weighted `L^q` norms on a probability weight.
    This is the analytic step behind monotonicity of rectangular grid norms
    when either grid dimension increases. -/
theorem finite_weighted_lq_root_mono {ι : Type*}
    (S : Finset ι) (w f : ι → NNReal) {s t : ℝ}
    (hmass : (∑ i ∈ S, w i) = 1)
    (hs : 0 < s) (hst : s ≤ t) :
    (∑ i ∈ S, w i * f i ^ s) ^ (1 / s) ≤
      (∑ i ∈ S, w i * f i ^ t) ^ (1 / t) := by
  by_cases hstEq : s = t
  · subst t
    rfl
  · have ht : 0 < t := lt_of_lt_of_le hs hst
    have hstLt : s < t := lt_of_le_of_ne hst hstEq
    let a : ℝ := s / t
    let b : ℝ := 1 - a
    have ha : 0 < a := div_pos hs ht
    have hb : 0 < b := by
      dsimp [a, b]
      rw [sub_pos, div_lt_one ht]
      exact hstLt
    have hab : a + b = 1 := by dsimp [b]; ring
    have hpq : (1 / a).HolderConjugate (1 / b) :=
      Real.holderConjugate_one_div ha hb hab
    have hpower (i : ι) : (f i ^ s) ^ (1 / a) = f i ^ t := by
      calc
        (f i ^ s) ^ (1 / a) = f i ^ (s * (1 / a)) :=
          (NNReal.rpow_mul (f i) s (1 / a)).symm
        _ = f i ^ t := by
          congr 1
          dsimp [a]
          field_simp [ne_of_gt hs, ne_of_gt ht]
    have hpowerSum :
        (∑ i ∈ S, w i * (f i ^ s) ^ (1 / a)) =
          ∑ i ∈ S, w i * f i ^ t := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpower i]
    have hconst :
        (∑ i ∈ S, w i * (1 : NNReal) ^ (1 / b)) = 1 := by
      simp [hmass]
    have hinvA : 1 / (1 / a) = a := by field_simp [ne_of_gt ha]
    have hinvB : 1 / (1 / b) = b := by field_simp [ne_of_gt hb]
    have hholder := finite_weighted_holder S w
      (fun i => f i ^ s) (fun _ => 1) hpq
    have hmoment :
        (∑ i ∈ S, w i * f i ^ s) ≤
          (∑ i ∈ S, w i * f i ^ t) ^ a := by
      calc
        (∑ i ∈ S, w i * f i ^ s) =
            ∑ i ∈ S, w i * f i ^ s * (1 : NNReal) := by simp
        _ ≤ (∑ i ∈ S, w i * (f i ^ s) ^ (1 / a)) ^ a *
              (∑ i ∈ S, w i * (1 : NNReal) ^ (1 / b)) ^ b := by
          simpa only [one_mul, mul_one, hinvA, hinvB] using hholder
        _ = (∑ i ∈ S, w i * f i ^ t) ^ a := by
          rw [hpowerSum, hconst]
          simp
    have hroot := NNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / s)
    calc
      (∑ i ∈ S, w i * f i ^ s) ^ (1 / s) ≤
          ((∑ i ∈ S, w i * f i ^ t) ^ a) ^ (1 / s) := hroot
      _ = (∑ i ∈ S, w i * f i ^ t) ^ (a / s) := by
        rw [← NNReal.rpow_mul]
        congr 1
        ring
      _ = (∑ i ∈ S, w i * f i ^ t) ^ (1 / t) := by
        congr 1
        dsimp [a]
        field_simp [ne_of_gt hs, ne_of_gt ht]

/-- Weighted first moment bounded by the conjugate `L^q` moment. -/
theorem finite_weighted_first_by_lq {ι : Type*}
    (S : Finset ι) (w f : ι → NNReal) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∑ i ∈ S, w i * f i) ≤
      (∑ i ∈ S, w i) ^ (1 - s) *
        (∑ i ∈ S, w i * f i ^ (1 / s)) ^ s := by
  have hp : 0 < 1 - s := by linarith
  have hpq : (1 / (1 - s)).HolderConjugate (1 / s) :=
    Real.holderConjugate_one_div hp hs0 (by ring)
  have hHolder := finite_weighted_holder S w (fun _ => 1) f hpq
  calc
    (∑ i ∈ S, w i * f i) ≤
        (∑ i ∈ S, w i) ^ (1 / (1 / (1 - s))) *
          (∑ i ∈ S, w i * f i ^ (1 / s)) ^ (1 / (1 / s)) := by
      simpa using hHolder
    _ = (∑ i ∈ S, w i) ^ (1 - s) *
          (∑ i ∈ S, w i * f i ^ (1 / s)) ^ s := by
      rw [show 1 / (1 / (1 - s)) = 1 - s by field_simp [ne_of_gt hp],
        show 1 / (1 / s) = s by field_simp [ne_of_gt hs0]]

/-- Conditional weighted Hölder with a pointwise cap on the likelihood
    factor. This is the source-variable estimate in the pair-term argument. -/
theorem finite_conditional_weighted_lq_bound {ι : Type*}
    (S : Finset ι) (μ q₁ t : ι → NNReal) {P : ℝ}
    (hP : 1 < P) (B : NNReal) (hcap : ∀ i ∈ S, q₁ i ≤ B) :
    (∑ i ∈ S, μ i * q₁ i * t i) ≤
      (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
        B ^ (1 / P) * (∑ i ∈ S, μ i * t i ^ P) ^ (1 / P) := by
  have hPpos : 0 < P := by linarith
  have hs0 : 0 < 1 / P := by positivity
  have hs1 : 1 / P < 1 := by
    rw [div_lt_iff₀ hPpos]
    linarith
  have hpow : 1 / (1 / P) = P := by
    field_simp [ne_of_gt hPpos]
  have hfirst := finite_weighted_first_by_lq S
    (fun i => μ i * q₁ i) t hs0 hs1
  have hfirst' :
      (∑ i ∈ S, μ i * q₁ i * t i) ≤
        (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
          (∑ i ∈ S, μ i * q₁ i * t i ^ P) ^ (1 / P) := by
    simpa only [hpow] using hfirst
  have hterm (i : ι) (hi : i ∈ S) :
      μ i * q₁ i * t i ^ P ≤ μ i * B * t i ^ P := by
    have hfactor := mul_le_mul_of_nonneg_left
      (hcap i hi) (by positivity : 0 ≤ μ i)
    exact mul_le_mul_of_nonneg_right hfactor (by positivity)
  have hsumFactor :
      (∑ i ∈ S, μ i * B * t i ^ P) =
        B * (∑ i ∈ S, μ i * t i ^ P) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have htiltMoment :
      (∑ i ∈ S, μ i * q₁ i * t i ^ P) ≤
        B * (∑ i ∈ S, μ i * t i ^ P) := by
    exact (Finset.sum_le_sum hterm).trans_eq hsumFactor
  have hmomentRoot := NNReal.rpow_le_rpow htiltMoment (by positivity : 0 ≤ 1 / P)
  calc
    (∑ i ∈ S, μ i * q₁ i * t i) ≤
        (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
          (∑ i ∈ S, μ i * q₁ i * t i ^ P) ^ (1 / P) := by
      exact hfirst'
    _ ≤ (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
          (B * (∑ i ∈ S, μ i * t i ^ P)) ^ (1 / P) :=
      mul_le_mul_of_nonneg_left hmomentRoot (by positivity)
    _ = (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
          (B ^ (1 / P) *
            (∑ i ∈ S, μ i * t i ^ P) ^ (1 / P)) := by
      rw [NNReal.mul_rpow]
    _ = (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) *
          B ^ (1 / P) * (∑ i ∈ S, μ i * t i ^ P) ^ (1 / P) := by
      ac_rfl

/-- The source-likelihood tilt has a controlled mean whenever deleting the
    conditioned source variables changes the old count by at most a factor
    `C`. This is the finite weighted-Hölder form of the comparison in (2). -/
theorem finite_weighted_tilt_mean_bound {ι : Type*}
    (S : Finset ι) (ν q₀ U : ι → NNReal) {P : ℝ}
    (hP : 1 < P) (C Q : NNReal)
    (hdeleted : (∑ i ∈ S, ν i * q₀ i) ≤ C * Q)
    (hcount : (∑ i ∈ S, ν i * q₀ i * U i) = Q) :
    (∑ i ∈ S, ν i * q₀ i * U i ^ (1 - 1 / P)) ≤
      C ^ (1 / P) * Q := by
  have htilt := finite_weighted_holder_tilt_bound S
    (fun i => ν i * q₀ i) U hP
  have hPpos : 0 < P := by linarith
  have hfrac : 1 / P < 1 := by
    rw [div_lt_iff₀ hPpos]
    linarith
  have hpow_nonneg : 0 ≤ 1 - 1 / P := by linarith
  have hq0 := NNReal.rpow_le_rpow hdeleted
    (by positivity : 0 ≤ 1 / P)
  have hq := NNReal.rpow_le_rpow
    (show (∑ i ∈ S, ν i * q₀ i * U i) ≤ Q by rw [hcount])
    hpow_nonneg
  calc
    (∑ i ∈ S, ν i * q₀ i * U i ^ (1 - 1 / P)) ≤
        (∑ i ∈ S, ν i * q₀ i) ^ (1 / P) *
          (∑ i ∈ S, ν i * q₀ i * U i) ^ (1 - 1 / P) := htilt
    _ ≤ (C * Q) ^ (1 / P) * Q ^ (1 - 1 / P) :=
      mul_le_mul hq0 hq (by positivity) (by positivity)
    _ = C ^ (1 / P) * Q := by
      rw [NNReal.mul_rpow]
      rw [mul_assoc]
      rw [← NNReal.rpow_add_of_nonneg Q (by positivity) (by positivity)]
      rw [show 1 / P + (1 - 1 / P) = 1 by ring, NNReal.rpow_one]

/-- Two-stage conditional Hölder: first condition on the old variables and
    use a cap on the likelihood factor, then apply a capped `L^p` estimate to
    the old-source tilt. This isolates the analytic inequality used to bound
    one conditioned pair term before its graph-specific grid-moment bounds. -/
theorem finite_nested_conditional_holder_bound {X Z : Type*}
    (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (t : X → Z → NNReal)
    {P p q : ℝ} (hP : 1 < P) (hp : 1 ≤ p)
    (hpq : p.HolderConjugate q) (B A C Q : NNReal)
    (hcap₁ : ∀ x ∈ Sx, ∀ z ∈ Sz, q₁ x z ≤ B)
    (hcapW : ∀ z ∈ Sz,
      q₀ z * (∑ x ∈ Sx, μ x * q₁ x z) ^ (1 - 1 / P) ≤ A)
    (hmeanW :
      (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z) ^ (1 - 1 / P)) ≤ C * Q) :
    (∑ z ∈ Sz, ν z * q₀ z *
      (∑ x ∈ Sx, μ x * q₁ x z * t x z)) ≤
        B ^ (1 / P) * A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * t x z ^ P) ^ (q / P)) ^ (1 / q) := by
  let U : Z → NNReal := fun z => ∑ x ∈ Sx, μ x * q₁ x z
  let M : Z → NNReal := fun z => ∑ x ∈ Sx, μ x * t x z ^ P
  let H : Z → NNReal := fun z => M z ^ (1 / P)
  let W : Z → NNReal := fun z => q₀ z * U z ^ (1 - 1 / P)
  have hcapW' : ∀ z ∈ Sz, W z ≤ A := by
    intro z hz
    exact hcapW z hz
  have hmeanW' : (∑ z ∈ Sz, ν z * W z) ≤ C * Q := by
    simpa [W, U, mul_assoc] using hmeanW
  have hsource (z : Z) (hz : z ∈ Sz) :
      (∑ x ∈ Sx, μ x * q₁ x z * t x z) ≤
        U z ^ (1 - 1 / P) * B ^ (1 / P) * M z ^ (1 / P) := by
    simpa [U, M] using
      (finite_conditional_weighted_lq_bound Sx μ
        (fun x => q₁ x z) (fun x => t x z) hP B
        (fun x hx => hcap₁ x hx z hz))
  have hsourceSum :
      (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z * t x z)) ≤
        B ^ (1 / P) * (∑ z ∈ Sz, ν z * W z * H z) := by
    calc
      (∑ z ∈ Sz, ν z * q₀ z *
          (∑ x ∈ Sx, μ x * q₁ x z * t x z)) =
          ∑ z ∈ Sz, (ν z * q₀ z) *
            (∑ x ∈ Sx, μ x * q₁ x z * t x z) := by
              apply Finset.sum_congr rfl
              intro z hz
              ring
      _ ≤ ∑ z ∈ Sz, B ^ (1 / P) * (ν z * W z * H z) := by
            apply Finset.sum_le_sum
            intro z hz
            have hmul := mul_le_mul_of_nonneg_left (hsource z hz)
              (by positivity : 0 ≤ ν z * q₀ z)
            calc
              (ν z * q₀ z) *
                  (∑ x ∈ Sx, μ x * q₁ x z * t x z) ≤
                (ν z * q₀ z) *
                  (U z ^ (1 - 1 / P) * B ^ (1 / P) * M z ^ (1 / P)) := hmul
              _ = B ^ (1 / P) * (ν z * W z * H z) := by
                simp [W, H, U, M]
                ac_rfl
      _ = B ^ (1 / P) * (∑ z ∈ Sz, ν z * W z * H z) := by
            rw [Finset.mul_sum]
  have hholder := finite_weighted_holder Sz ν W H hpq
  have hHpoint (z : Z) : H z ^ q = M z ^ (q / P) := by
    dsimp [H]
    calc
      (M z ^ (1 / P)) ^ q = M z ^ ((1 / P) * q) :=
        (NNReal.rpow_mul (M z) (1 / P) q).symm
      _ = M z ^ (q / P) := by congr 1; ring
  have hHsum :
      (∑ z ∈ Sz, ν z * H z ^ q) =
        ∑ z ∈ Sz, ν z * M z ^ (q / P) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [hHpoint]
  have hholder' :
      (∑ z ∈ Sz, ν z * W z * H z) ≤
        (∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) *
          (∑ z ∈ Sz, ν z * M z ^ (q / P)) ^ (1 / q) := by
    calc
      (∑ z ∈ Sz, ν z * W z * H z) ≤
          (∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) *
            (∑ z ∈ Sz, ν z * H z ^ q) ^ (1 / q) := hholder
      _ = (∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) *
            (∑ z ∈ Sz, ν z * M z ^ (q / P)) ^ (1 / q) := by rw [hHsum]
  have hWnorm := finite_weighted_bounded_lq_norm Sz ν W A hp hcapW'
  have hmeanRoot := NNReal.rpow_le_rpow hmeanW'
    (by positivity : 0 ≤ 1 / p)
  have hWnorm' :
      (∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) ≤
        A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) := by
    calc
      (∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) ≤
          A ^ (1 - 1 / p) * (∑ z ∈ Sz, ν z * W z) ^ (1 / p) := hWnorm
      _ ≤ A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hmeanRoot (by positivity)
  calc
    (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z * t x z)) ≤
        B ^ (1 / P) * (∑ z ∈ Sz, ν z * W z * H z) := hsourceSum
    _ ≤ B ^ (1 / P) *
          ((∑ z ∈ Sz, ν z * W z ^ p) ^ (1 / p) *
            (∑ z ∈ Sz, ν z * M z ^ (q / P)) ^ (1 / q)) :=
      mul_le_mul_of_nonneg_left hholder' (by positivity)
    _ ≤ B ^ (1 / P) *
          (A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) *
            (∑ z ∈ Sz, ν z * M z ^ (q / P)) ^ (1 / q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hWnorm' (by positivity)
    _ = B ^ (1 / P) * A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z * M z ^ (q / P)) ^ (1 / q) := by ac_rfl
    _ = B ^ (1 / P) * A ^ (1 - 1 / p) * (C * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * t x z ^ P) ^ (q / P)) ^ (1 / q) := by
      simp [M]

/-- The nested conditional-Hölder estimate with its old-source tilt mean
    supplied by the induced-count comparison and the exact factorization of
    the old count. The remaining cap on `W` is the edge-product cap. -/
theorem finite_nested_conditional_holder_bound_of_tilt {X Z : Type*}
    (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (t : X → Z → NNReal)
    {P p q : ℝ} (hP : 1 < P) (hp : 1 ≤ p)
    (hpq : p.HolderConjugate q) (B A C Q : NNReal)
    (hcap₁ : ∀ x ∈ Sx, ∀ z ∈ Sz, q₁ x z ≤ B)
    (hcapW : ∀ z ∈ Sz,
      q₀ z * (∑ x ∈ Sx, μ x * q₁ x z) ^ (1 - 1 / P) ≤ A)
    (hdeleted : (∑ z ∈ Sz, ν z * q₀ z) ≤ C * Q)
    (hcount :
      (∑ z ∈ Sz, ν z * q₀ z * (∑ x ∈ Sx, μ x * q₁ x z)) = Q) :
    (∑ z ∈ Sz, ν z * q₀ z *
      (∑ x ∈ Sx, μ x * q₁ x z * t x z)) ≤
        B ^ (1 / P) * A ^ (1 - 1 / p) *
          (C ^ (1 / P) * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * t x z ^ P) ^ (q / P)) ^ (1 / q) := by
  let U : Z → NNReal := fun z => ∑ x ∈ Sx, μ x * q₁ x z
  have htilt := finite_weighted_tilt_mean_bound Sz ν q₀ U hP C Q
    hdeleted (by simpa [U] using hcount)
  have hmeanW :
      (∑ z ∈ Sz, ν z * q₀ z * U z ^ (1 - 1 / P)) ≤
        C ^ (1 / P) * Q := by
    simpa using htilt
  exact finite_nested_conditional_holder_bound Sx Sz μ ν q₁ q₀ t
    hP hp hpq B A (C ^ (1 / P)) Q hcap₁ hcapW hmeanW

/-- A normalized finite weighted average preserves a pointwise upper cap. -/
theorem finite_weighted_average_cap {ι : Type*}
    (S : Finset ι) (μ f : ι → NNReal) (B : NNReal)
    (hμ : (∑ i ∈ S, μ i) = 1)
    (hcap : ∀ i ∈ S, f i ≤ B) :
    (∑ i ∈ S, μ i * f i) ≤ B := by
  calc
    (∑ i ∈ S, μ i * f i) ≤ ∑ i ∈ S, μ i * B := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hcap i hi) (by positivity)
    _ = B := by
      calc
        (∑ i ∈ S, μ i * B) = ∑ i ∈ S, B * μ i := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = B * (∑ i ∈ S, μ i) := by rw [Finset.mul_sum]
        _ = B := by rw [hμ]; simp

/-- The cap on the old-source tilt follows from the factorized caps on the
    deleted and retained old-edge products, provided the source measure is
    normalized. -/
theorem finite_source_likelihood_tilt_cap {ι : Type*}
    (S : Finset ι) (μ q₁ : ι → NNReal) (q₀ B A₀ : NNReal)
    {P : ℝ} (hP : 1 < P)
    (hμ : (∑ i ∈ S, μ i) = 1)
    (hq₁ : ∀ i ∈ S, q₁ i ≤ B) (hq₀ : q₀ ≤ A₀) :
    q₀ * (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) ≤
      A₀ * B ^ (1 - 1 / P) := by
  have hU := finite_weighted_average_cap S μ q₁ B hμ hq₁
  have hPpos : 0 < P := by linarith
  have hfrac : 0 ≤ 1 - 1 / P := by
    have hlt : 1 / P < 1 := by
      rw [div_lt_iff₀ hPpos]
      linarith
    linarith
  have hU_rpow := NNReal.rpow_le_rpow hU hfrac
  calc
    q₀ * (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) ≤
        A₀ * (∑ i ∈ S, μ i * q₁ i) ^ (1 - 1 / P) :=
      mul_le_mul_of_nonneg_right hq₀ (by positivity)
    _ ≤ A₀ * B ^ (1 - 1 / P) :=
      mul_le_mul_of_nonneg_left hU_rpow (by positivity)

/-- Fully instantiated finite source-conditioning bound. Factorwise caps and
    a normalized conditioned-source measure produce the `W` cap; the
    induced-count comparison controls its mean through tilt Hölder. -/
theorem finite_nested_conditional_holder_bound_of_factor_caps
    {X Z : Type*} (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (t : X → Z → NNReal)
    {P p q : ℝ} (hP : 1 < P) (hp : 1 ≤ p)
    (hpq : p.HolderConjugate q) (B A₀ C Q : NNReal)
    (hμ : (∑ x ∈ Sx, μ x) = 1)
    (hcap₁ : ∀ x ∈ Sx, ∀ z ∈ Sz, q₁ x z ≤ B)
    (hcap₀ : ∀ z ∈ Sz, q₀ z ≤ A₀)
    (hdeleted : (∑ z ∈ Sz, ν z * q₀ z) ≤ C * Q)
    (hcount :
      (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z)) = Q) :
    (∑ z ∈ Sz, ν z * q₀ z *
      (∑ x ∈ Sx, μ x * q₁ x z * t x z)) ≤
        B ^ (1 / P) *
          (A₀ * B ^ (1 - 1 / P)) ^ (1 - 1 / p) *
          (C ^ (1 / P) * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * t x z ^ P) ^ (q / P)) ^ (1 / q) := by
  have hcapW : ∀ z ∈ Sz,
      q₀ z * (∑ x ∈ Sx, μ x * q₁ x z) ^ (1 - 1 / P) ≤
        A₀ * B ^ (1 - 1 / P) := by
    intro z hz
    exact finite_source_likelihood_tilt_cap Sx μ (fun x => q₁ x z)
      (q₀ z) B A₀ hP hμ (fun x hx => hcap₁ x hx z hz) (hcap₀ z hz)
  exact finite_nested_conditional_holder_bound_of_tilt Sx Sz μ ν q₁ q₀ t
    hP hp hpq B (A₀ * B ^ (1 - 1 / P)) C Q hcap₁ hcapW hdeleted hcount

/-- Regard the absolute value of a real summand as a nonnegative real. -/
def absToNNReal (x : ℝ) : NNReal := ⟨|x|, abs_nonneg x⟩

/-- Finite expectation over independent coordinates tensorizes for
    `NNReal`-valued functions. -/
noncomputable def nnrealWeightedExpect {X : Type*} [Fintype X]
    (μ f : X → NNReal) : NNReal :=
  ∑ x, μ x * f x

private theorem nnreal_fin_prod_rpow {k : ℕ} (f : Fin k → NNReal)
    (s : ℝ) :
    (∏ i, f i) ^ s = ∏ i, f i ^ s := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, NNReal.mul_rpow]
      congr 1
      exact ih (fun i => f i.succ)

theorem nnrealWeightedExpect_product {X ι : Type*}
    [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (μ : X → NNReal) (f : ι → X → NNReal) :
    nnrealWeightedExpect (fun xs : ι → X => ∏ i, μ (xs i))
      (fun xs => ∏ i, f i (xs i)) =
        ∏ i, nnrealWeightedExpect μ (f i) := by
  unfold nnrealWeightedExpect
  calc
    (∑ xs : ι → X, (∏ i, μ (xs i)) * (∏ i, f i (xs i))) =
        ∑ xs : ι → X, ∏ i, (μ (xs i) * f i (xs i)) := by
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x, μ x * f i x := by
          symm
          exact Fintype.prod_sum (fun i x => μ x * f i x)
    _ = ∏ i, nnrealWeightedExpect μ (f i) := by
          simp [nnrealWeightedExpect]

/-- The `s`-moment of a product of independent identically distributed
    nonnegative copies is the corresponding power of the one-copy moment. -/
theorem nnrealWeightedExpect_independent_copies_rpow {X : Type*}
    [Fintype X] [DecidableEq X] (k : ℕ) (μ f : X → NNReal) (s : ℝ) :
    (∑ xs : Fin k → X, (∏ i, μ (xs i)) * (∏ i, f (xs i)) ^ s) =
      (∑ x, μ x * f x ^ s) ^ k := by
  calc
    (∑ xs : Fin k → X, (∏ i, μ (xs i)) * (∏ i, f (xs i)) ^ s) =
        nnrealWeightedExpect (fun xs : Fin k → X => ∏ i, μ (xs i))
          (fun xs => ∏ i, f (xs i) ^ s) := by
            unfold nnrealWeightedExpect
            apply Finset.sum_congr rfl
            intro xs hxs
            rw [nnreal_fin_prod_rpow]
    _ = ∏ i : Fin k, nnrealWeightedExpect μ (fun x => f x ^ s) :=
      nnrealWeightedExpect_product μ (fun _ => fun x => f x ^ s)
    _ = (∑ x, μ x * f x ^ s) ^ k := by simp [nnrealWeightedExpect]

/-- Moment tensorization gives the exact root identity used for the two
    centered factors: with `P₀ = k P`, the `L^s` norm over `k` independent
    blocks, raised to `1/P₀`, equals the one-block `L^s` norm raised to `1/P`. -/
theorem nnreal_independent_copies_lq_root {X : Type*}
    [Fintype X] [DecidableEq X] (k : ℕ) (hk : 0 < k)
    (μ f : X → NNReal) (s P : ℝ) (hs : 0 < s) (hP : 0 < P) :
    (∑ xs : Fin k → X,
      (∏ i, μ (xs i)) * (∏ i, f (xs i)) ^ s) ^
        (1 / (s * (k : ℝ) * P)) =
      (∑ x, μ x * f x ^ s) ^ (1 / (s * P)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmoment := nnrealWeightedExpect_independent_copies_rpow k μ f s
  calc
    (∑ xs : Fin k → X,
        (∏ i, μ (xs i)) * (∏ i, f (xs i)) ^ s) ^
        (1 / (s * (k : ℝ) * P)) =
      ((∑ x, μ x * f x ^ s) ^ k) ^ (1 / (s * (k : ℝ) * P)) := by
        rw [hmoment]
    _ = ((∑ x, μ x * f x ^ s) ^ (k : ℝ)) ^
          (1 / (s * (k : ℝ) * P)) := by
        rw [← NNReal.rpow_natCast]
    _ = (∑ x, μ x * f x ^ s) ^
          ((k : ℝ) * (1 / (s * (k : ℝ) * P))) :=
      (NNReal.rpow_mul _ _ _).symm
    _ = (∑ x, μ x * f x ^ s) ^ (1 / (s * P)) := by
      congr 1
      field_simp [ne_of_gt hs, ne_of_gt hkR, ne_of_gt hP]

/-- The uniform probability weight represented in `NNReal`, for applying
    finite weighted-moment interpolation to absolute centered blocks. -/
noncomputable def uniformNNWeight {Ω : Type*} [Fintype Ω] (_ω : Ω) : NNReal :=
  ⟨uniformWeight _ω, uniformWeight_nonneg _ω⟩

/-- `NNReal`-valued absolute block moment of the centered kernel. -/
noncomputable def uniformCenteredBlockMomentNN {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) (s : ℝ) : NNReal :=
  ∑ ys, uniformNNWeight (Ω := Fin p → Y) ys *
    (absToNNReal (centeredKernelBlock (uniformWeight (Ω := X)) J ys)) ^ s

theorem uniformNNWeight_sum_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    (∑ ω, uniformNNWeight (Ω := Ω) ω) = 1 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum]
  simp only [uniformNNWeight]
  exact uniformWeight_sum_eq_one (Ω := Ω)

/-- The centered-block moment has increasing `L^q` root as its exponent
    increases, since the uniform sink-word weights form a probability measure. -/
theorem uniform_centered_block_moment_root_mono {X Y : Type*}
    [Fintype X] [Nonempty Y] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) {r R : ℕ} (hr : 0 < r) (hrr : r ≤ R) :
    (uniformCenteredBlockMomentNN p J (r : ℝ)) ^ (1 / (r : ℝ)) ≤
      (uniformCenteredBlockMomentNN p J (R : ℝ)) ^ (1 / (R : ℝ)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrr' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrr
  simpa [uniformCenteredBlockMomentNN] using
    (finite_weighted_lq_root_mono
      (Finset.univ : Finset (Fin p → Y)) uniformNNWeight
      (fun ys => absToNNReal
        (centeredKernelBlock (uniformWeight (Ω := X)) J ys))
      (uniformNNWeight_sum_eq_one (Ω := Fin p → Y)) hr' hrr')

/-- Monotonicity in the number of source copies for the normalized centered
    grid norm. -/
theorem uniform_centered_block_norm_source_mono {X Y : Type*}
    [Fintype X] [Nonempty Y] (p : ℕ) (hp : 0 < p)
    [Fintype (Fin p → Y)] (J : X → Y → ℝ) {r R : ℕ}
    (hr : 0 < r) (hrr : r ≤ R) :
    (uniformCenteredBlockMomentNN p J (r : ℝ)) ^
        (1 / ((r : ℝ) * (p : ℝ))) ≤
      (uniformCenteredBlockMomentNN p J (R : ℝ)) ^
        (1 / ((R : ℝ) * (p : ℝ))) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hRR : 0 < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrr)
  have hroot := uniform_centered_block_moment_root_mono p J hr hrr
  have hraise := NNReal.rpow_le_rpow hroot
    (by positivity : 0 ≤ 1 / (p : ℝ))
  calc
    (uniformCenteredBlockMomentNN p J (r : ℝ)) ^
        (1 / ((r : ℝ) * (p : ℝ))) =
      ((uniformCenteredBlockMomentNN p J (r : ℝ)) ^ (1 / (r : ℝ))) ^
        (1 / (p : ℝ)) := by
          rw [show 1 / ((r : ℝ) * (p : ℝ)) =
            (1 / (r : ℝ)) * (1 / (p : ℝ)) by
              field_simp [ne_of_gt hrR, ne_of_gt hpR]]
          exact NNReal.rpow_mul _ _ _
    _ ≤ ((uniformCenteredBlockMomentNN p J (R : ℝ)) ^ (1 / (R : ℝ))) ^
        (1 / (p : ℝ)) := hraise
    _ = (uniformCenteredBlockMomentNN p J (R : ℝ)) ^
        (1 / ((R : ℝ) * (p : ℝ))) := by
          rw [show 1 / ((R : ℝ) * (p : ℝ)) =
            (1 / (R : ℝ)) * (1 / (p : ℝ)) by
              field_simp [ne_of_gt hRR, ne_of_gt hpR]]
          exact (NNReal.rpow_mul _ _ _).symm

theorem uniformCenteredBlockMomentNN_coe {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) (s : ℝ) :
    (uniformCenteredBlockMomentNN p J s : ℝ) =
      ∑ ys, uniformWeight (Ω := Fin p → Y) ys *
        |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s := by
  simp only [uniformCenteredBlockMomentNN, NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro ys hys
  rw [NNReal.coe_mul, NNReal.coe_rpow]
  rfl

theorem abs_pow_eq_pow_of_even {x : ℝ} {n : ℕ} (hn : Even n) :
    |x| ^ n = x ^ n := by
  rw [← abs_pow, abs_of_nonneg (hn.pow_nonneg x)]

private noncomputable def fourMixedBlock {X Y : Type*} [Fintype Y]
    (F : Fin 4 → X → Y → ℝ) (xs : Fin 4 → X) : ℝ :=
  weightedExpect (uniformWeight (Ω := Y))
    (fun y => ∏ i : Fin 4, F i (xs i) y)

/-- A mixed four-row block has moment at most the product of the four
    corresponding `U(4,p)` moment roots. This is the four-factor Hölder step
    used to establish the centered grid norm triangle inequality. -/
private theorem four_mixed_row_moment_le {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : Even p)
    (F : Fin 4 → X → Y → ℝ) :
    (∑ xs : Fin 4 → X,
      uniformWeight (Ω := Fin 4 → X) xs * |fourMixedBlock F xs| ^ p) ≤
      ∏ i : Fin 4,
        ((uniformCenteredBlockMomentNN p (F i) (4 : ℝ) : ℝ) ^
          (1 / (4 : ℝ))) := by
  classical
  let μx : X → ℝ := uniformWeight (Ω := X)
  let μy : Y → ℝ := uniformWeight (Ω := Y)
  let ν : (Fin p → Y) → ℝ := fun ys => ∏ a : Fin p, μy (ys a)
  let u (i : Fin 4) (ys : Fin p → Y) : ℝ :=
    weightedExpect μx (fun x => ∏ a : Fin p, F i x (ys a))
  have hprodSwap (xs : Fin 4 → X) (ys : Fin p → Y) :
      (∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a)) =
        ∏ i : Fin 4, ∏ a : Fin p, F i (xs i) (ys a) := by
    simpa using (Finset.prod_comm
      (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin 4)))
      (f := fun a i => F i (xs i) (ys a)))
  have hfactor (ys : Fin p → Y) :
      (∑ xs : Fin 4 → X,
        (∏ i : Fin 4, μx (xs i)) *
          ∏ i : Fin 4, ∏ a : Fin p, F i (xs i) (ys a)) =
        ∏ i : Fin 4, u i ys := by
    calc
      (∑ xs : Fin 4 → X,
        (∏ i : Fin 4, μx (xs i)) *
          ∏ i : Fin 4, ∏ a : Fin p, F i (xs i) (ys a)) =
        weightedExpect (fun xs : Fin 4 → X => ∏ i : Fin 4, μx (xs i))
          (fun xs => ∏ i : Fin 4, ∏ a : Fin p, F i (xs i) (ys a)) := rfl
      _ = ∏ i : Fin 4,
          weightedExpect μx (fun x => ∏ a : Fin p, F i x (ys a)) :=
            weightedExpect_product μx (fun i x => ∏ a : Fin p, F i x (ys a))
      _ = ∏ i : Fin 4, u i ys := by simp [u]
  have hcopy (xs : Fin 4 → X) :
      (weightedExpect μy (fun y => ∏ i : Fin 4, F i (xs i) y)) ^ p =
        ∑ ys : Fin p → Y,
          ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a) := by
    change (weightedExpect μy
      (fun y => ∏ i : Fin 4, F i (xs i) y)) ^ p =
      weightedExpect (fun ys : Fin p → Y => ∏ a : Fin p, μy (ys a))
        (fun ys => ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a))
    exact (weightedExpect_independent_copies p μy
      (fun y => ∏ i : Fin 4, F i (xs i) y)).symm
  have hcopyBlock (xs : Fin 4 → X) :
      fourMixedBlock F xs ^ p =
        ∑ ys : Fin p → Y,
          ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a) := by
    simpa [fourMixedBlock] using hcopy xs
  have hmoment_eq :
      (∑ xs : Fin 4 → X,
        uniformWeight (Ω := Fin 4 → X) xs * fourMixedBlock F xs ^ p) =
        ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, u i ys := by
    calc
      (∑ xs : Fin 4 → X,
        uniformWeight (Ω := Fin 4 → X) xs * fourMixedBlock F xs ^ p) =
        ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs *
            ∑ ys : Fin p → Y,
              ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a) := by
            apply Finset.sum_congr rfl
            intro xs hxs
            rw [hcopyBlock xs]
      _ = ∑ xs : Fin 4 → X, ∑ ys : Fin p → Y,
            uniformWeight (Ω := Fin 4 → X) xs *
              (ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a)) := by
            apply Finset.sum_congr rfl
            intro xs hxs
            rw [Finset.mul_sum]
      _ = ∑ ys : Fin p → Y, ∑ xs : Fin 4 → X,
              uniformWeight (Ω := Fin 4 → X) xs *
                (ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a)) := by
            rw [Finset.sum_comm]
      _ = ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, u i ys := by
            apply Finset.sum_congr rfl
            intro ys hys
            calc
              (∑ xs : Fin 4 → X,
                uniformWeight (Ω := Fin 4 → X) xs *
                  (ν ys * ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a))) =
                ∑ xs : Fin 4 → X,
                  ν ys * (uniformWeight (Ω := Fin 4 → X) xs *
                    ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a)) := by
                      apply Finset.sum_congr rfl
                      intro xs hxs
                      ring
              _ = ν ys * (∑ xs : Fin 4 → X,
                  uniformWeight (Ω := Fin 4 → X) xs *
                    ∏ a : Fin p, ∏ i : Fin 4, F i (xs i) (ys a)) := by
                    rw [← Finset.mul_sum]
              _ = ν ys * (∑ xs : Fin 4 → X,
                  (∏ i : Fin 4, μx (xs i)) *
                    ∏ i : Fin 4, ∏ a : Fin p, F i (xs i) (ys a)) := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro xs hxs
                    rw [uniformWeight_fin_fun_eq_prod 4 xs, hprodSwap]
              _ = ν ys * ∏ i : Fin 4, u i ys := by rw [hfactor]
  have hsigned :
      (∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, u i ys) ≤
        ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, |u i ys| := by
    apply Finset.sum_le_sum
    intro ys hys
    apply mul_le_mul_of_nonneg_left
      (calc
        (∏ i : Fin 4, u i ys) ≤ |∏ i : Fin 4, u i ys| := le_abs_self _
        _ = ∏ i : Fin 4, |u i ys| := by rw [Finset.abs_prod])
      (Finset.prod_nonneg fun a ha => uniformWeight_nonneg (ys a))
  have hholder := finite_weighted_four_holder
    (Finset.univ : Finset (Fin p → Y)) uniformNNWeight
    (fun ys => absToNNReal (u 0 ys))
    (fun ys => absToNNReal (u 1 ys))
    (fun ys => absToNNReal (u 2 ys))
    (fun ys => absToNNReal (u 3 ys))
  have hmomentFactor (i : Fin 4) :
      uniformCenteredBlockMomentNN p (F i) (4 : ℝ) =
        ∑ ys : Fin p → Y,
          uniformNNWeight (Ω := Fin p → Y) ys *
            (absToNNReal (u i ys)) ^ (4 : ℝ) := by
    unfold uniformCenteredBlockMomentNN
    apply Finset.sum_congr rfl
    intro ys hys
    rfl
  have hholderNN :
      (∑ ys : Fin p → Y,
        uniformNNWeight (Ω := Fin p → Y) ys *
          ∏ i : Fin 4, absToNNReal (u i ys)) ≤
        ∏ i : Fin 4,
          (uniformCenteredBlockMomentNN p (F i) (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
    calc
      (∑ ys : Fin p → Y,
        uniformNNWeight (Ω := Fin p → Y) ys *
          ∏ i : Fin 4, absToNNReal (u i ys)) =
        ∑ ys : Fin p → Y,
          uniformNNWeight (Ω := Fin p → Y) ys *
            absToNNReal (u 0 ys) * absToNNReal (u 1 ys) *
              absToNNReal (u 2 ys) * absToNNReal (u 3 ys) := by
            apply Finset.sum_congr rfl
            intro ys hys
            rw [Fin.prod_univ_four]
            ring
      _ ≤
        (∑ ys : Fin p → Y, uniformNNWeight (Ω := Fin p → Y) ys *
          absToNNReal (u 0 ys) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
        (∑ ys : Fin p → Y, uniformNNWeight (Ω := Fin p → Y) ys *
          absToNNReal (u 1 ys) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
        (∑ ys : Fin p → Y, uniformNNWeight (Ω := Fin p → Y) ys *
          absToNNReal (u 2 ys) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) *
        (∑ ys : Fin p → Y, uniformNNWeight (Ω := Fin p → Y) ys *
          absToNNReal (u 3 ys) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := hholder
      _ = ∏ i : Fin 4,
          (uniformCenteredBlockMomentNN p (F i) (4 : ℝ)) ^
            (1 / (4 : ℝ)) := by
              rw [Fin.prod_univ_four]
              simp only [← hmomentFactor]
  have hholderReal :
      (∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, |u i ys|) ≤
        ∏ i : Fin 4,
          ((uniformCenteredBlockMomentNN p (F i) (4 : ℝ) : ℝ) ^
            (1 / (4 : ℝ))) := by
    have hleft :
        ((∑ ys : Fin p → Y,
          uniformNNWeight (Ω := Fin p → Y) ys *
            ∏ i : Fin 4, absToNNReal (u i ys) : NNReal) : ℝ) =
          ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, |u i ys| := by
      rw [NNReal.coe_sum]
      apply Finset.sum_congr rfl
      intro ys hys
      have hweight : (uniformNNWeight (Ω := Fin p → Y) ys : ℝ) = ν ys := by
        change uniformWeight (Ω := Fin p → Y) ys =
          ∏ a : Fin p, uniformWeight (Ω := Y) (ys a)
        exact uniformWeight_fin_fun_eq_prod p ys
      have hprodAbs :
          ((∏ i : Fin 4, absToNNReal (u i ys) : NNReal) : ℝ) =
            ∏ i : Fin 4, |u i ys| := by
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul]
        change |u 0 ys| * |u 1 ys| * |u 2 ys| * |u 3 ys| =
          |u 0 ys| * |u 1 ys| * |u 2 ys| * |u 3 ys|
        rfl
      rw [NNReal.coe_mul, hweight, hprodAbs]
    have hright :
        ((∏ i : Fin 4,
          (uniformCenteredBlockMomentNN p (F i) (4 : ℝ)) ^
            (1 / (4 : ℝ)) : NNReal) : ℝ) =
          ∏ i : Fin 4,
            ((uniformCenteredBlockMomentNN p (F i) (4 : ℝ) : ℝ) ^
              (1 / (4 : ℝ))) := by
      simp [NNReal.coe_prod, NNReal.coe_rpow]
    have hcast := NNReal.coe_le_coe.mpr hholderNN
    rw [hleft, hright] at hcast
    exact hcast
  calc
    (∑ xs : Fin 4 → X,
      uniformWeight (Ω := Fin 4 → X) xs * |fourMixedBlock F xs| ^ p) =
        ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs * fourMixedBlock F xs ^ p := by
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [abs_pow_eq_pow_of_even hp]
    _ = ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, u i ys := hmoment_eq
    _ ≤ ∑ ys : Fin p → Y, ν ys * ∏ i : Fin 4, |u i ys| := hsigned
    _ ≤ ∏ i : Fin 4,
          ((uniformCenteredBlockMomentNN p (F i) (4 : ℝ) : ℝ) ^
            (1 / (4 : ℝ))) := hholderReal

private theorem four_mixed_row_moment_le_nn {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : Even p)
    (F : Fin 4 → X → Y → ℝ) :
    (∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs *
        (absToNNReal (fourMixedBlock F xs)) ^ p) ≤
      ∏ i : Fin 4,
        (uniformCenteredBlockMomentNN p (F i) (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  apply NNReal.coe_le_coe.mp
  have hleft :
      ((∑ xs : Fin 4 → X,
        uniformNNWeight (Ω := Fin 4 → X) xs *
          (absToNNReal (fourMixedBlock F xs)) ^ p : NNReal) : ℝ) =
        ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs * |fourMixedBlock F xs| ^ p := by
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro xs hxs
    rw [NNReal.coe_mul, NNReal.coe_pow]
    change uniformWeight (Ω := Fin 4 → X) xs *
      |fourMixedBlock F xs| ^ p = _
    rfl
  have hright :
      ((∏ i : Fin 4,
        (uniformCenteredBlockMomentNN p (F i) (4 : ℝ)) ^ (1 / (4 : ℝ)) : NNReal) : ℝ) =
        ∏ i : Fin 4,
          ((uniformCenteredBlockMomentNN p (F i) (4 : ℝ) : ℝ) ^
            (1 / (4 : ℝ))) := by
    simp [NNReal.coe_prod, NNReal.coe_rpow]
  rw [hleft, hright]
  exact four_mixed_row_moment_le p hp F

private theorem four_mixed_block_add_decomp {X Y : Type*} [Fintype Y]
    (J K : X → Y → ℝ) (xs : Fin 4 → X) :
    fourMixedBlock (fun _ x y => J x y + K x y) xs =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
        fourMixedBlock (fun i x y => if i ∈ S then J x y else K x y) xs := by
  classical
  have hprod (y : Y) :
      (∏ i : Fin 4, (J (xs i) y + K (xs i) y)) =
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y := by
    calc
      (∏ i : Fin 4, (J (xs i) y + K (xs i) y)) =
          ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
            (∏ i ∈ S, J (xs i) y) *
              ∏ i ∈ (Finset.univ : Finset (Fin 4)) \ S, K (xs i) y :=
        Finset.prod_add (fun i => J (xs i) y) (fun i => K (xs i) y) Finset.univ
      _ = ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y := by
            apply Finset.sum_congr rfl
            intro S hS
            symm
            change (∏ i ∈ (Finset.univ : Finset (Fin 4)),
              if i ∈ S then J (xs i) y else K (xs i) y) = _
            rw [Finset.prod_ite]
            simp only [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
              Finset.univ_inter]
  change
    (∑ y : Y, uniformWeight (Ω := Y) y *
        ∏ i : Fin 4, (J (xs i) y + K (xs i) y)) =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
        ∑ y : Y, uniformWeight (Ω := Y) y *
          ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y
  calc
    (∑ y : Y, uniformWeight (Ω := Y) y *
        ∏ i : Fin 4, (J (xs i) y + K (xs i) y)) =
      ∑ y : Y, uniformWeight (Ω := Y) y *
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [hprod]
    _ = ∑ y : Y, ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          uniformWeight (Ω := Y) y *
            ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ∑ y : Y, uniformWeight (Ω := Y) y *
            ∏ i : Fin 4, if i ∈ S then J (xs i) y else K (xs i) y := by
            rw [Finset.sum_comm]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          fourMixedBlock (fun i x y => if i ∈ S then J x y else K x y) xs := by
            apply Finset.sum_congr rfl
            intro S hS
            rfl

/-- For an even source-copy count, the absolute centered-block moment is
    exactly the corresponding rectangular grid product. -/
theorem uniformCenteredBlockMomentNN_eq_gridRawMoment {X Y : Type*}
    [Fintype X] [Fintype Y] (p r : ℕ) (J : X → Y → ℝ) (hr : Even r) :
    (uniformCenteredBlockMomentNN p J (r : ℝ) : ℝ) =
      uniformGridRawMoment r p J := by
  rw [uniformCenteredBlockMomentNN_coe, uniformGridRawMoment_eq_source_block]
  apply Finset.sum_congr rfl
  intro ys hys
  congr 1
  rw [Real.rpow_natCast, abs_pow_eq_pow_of_even hr]

/-- Even-by-even grid moments are symmetric under transposition. -/
theorem uniformCenteredBlockMomentNN_transpose {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (J : X → Y → ℝ)
    (hr : Even r) (hp : Even p) :
    uniformCenteredBlockMomentNN p J (r : ℝ) =
      uniformCenteredBlockMomentNN r (fun y x => J x y) (p : ℝ) := by
  apply NNReal.coe_injective
  calc
    (uniformCenteredBlockMomentNN p J (r : ℝ) : ℝ) =
        uniformGridRawMoment r p J :=
      uniformCenteredBlockMomentNN_eq_gridRawMoment p r J hr
    _ = uniformGridRawMoment p r (fun y x => J x y) :=
      uniformGridRawMoment_transpose r p J
    _ = (uniformCenteredBlockMomentNN r (fun y x => J x y) (p : ℝ) : ℝ) :=
      (uniformCenteredBlockMomentNN_eq_gridRawMoment r p
        (fun y x => J x y) hp).symm

/-- Monotonicity in the number of sink copies follows by transposing the
    even-by-even grid and applying source-copy monotonicity. -/
theorem uniform_centered_block_norm_sink_mono {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X]
    (r : ℕ) (hr : 0 < r) (hre : Even r)
    (J : X → Y → ℝ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hpe : Even p) (hqe : Even q) :
    (uniformCenteredBlockMomentNN p J (r : ℝ)) ^
        (1 / ((r : ℝ) * (p : ℝ))) ≤
      (uniformCenteredBlockMomentNN q J (r : ℝ)) ^
        (1 / ((r : ℝ) * (q : ℝ))) := by
  have hsource := uniform_centered_block_norm_source_mono
    (X := Y) (Y := X) r hr (fun y x => J x y) hp hpq
  have htransP := uniformCenteredBlockMomentNN_transpose r p J hre hpe
  have htransQ := uniformCenteredBlockMomentNN_transpose r q J hre hqe
  have hpr : (p : ℝ) * (r : ℝ) = (r : ℝ) * (p : ℝ) := by ring
  have hqr : (q : ℝ) * (r : ℝ) = (r : ℝ) * (q : ℝ) := by ring
  calc
    (uniformCenteredBlockMomentNN p J (r : ℝ)) ^
        (1 / ((r : ℝ) * (p : ℝ))) =
      (uniformCenteredBlockMomentNN r (fun y x => J x y) (p : ℝ)) ^
        (1 / ((p : ℝ) * (r : ℝ))) := by
          rw [htransP, hpr]
    _ ≤ (uniformCenteredBlockMomentNN r (fun y x => J x y) (q : ℝ)) ^
        (1 / ((q : ℝ) * (r : ℝ))) := hsource
    _ = (uniformCenteredBlockMomentNN q J (r : ℝ)) ^
        (1 / ((r : ℝ) * (q : ℝ))) := by
          rw [htransQ, hqr]

/-- Normalized centered block moment in the real notation used for the grid
    norms in the analytic argument. -/
noncomputable def uniformCenteredBlockGridNormReal {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (r : ℕ)
    (J : X → Y → ℝ) : ℝ :=
  ↑((uniformCenteredBlockMomentNN p J (r : ℝ)) ^
    (1 / ((r : ℝ) * (p : ℝ))))

theorem uniform_centered_block_grid_norm_source_mono {X Y : Type*}
    [Fintype X] [Nonempty Y] (p : ℕ) (hp : 0 < p)
    [Fintype (Fin p → Y)] (J : X → Y → ℝ) {r R : ℕ}
    (hr : 0 < r) (hrr : r ≤ R) :
    uniformCenteredBlockGridNormReal p r J ≤
      uniformCenteredBlockGridNormReal p R J := by
  change ↑((uniformCenteredBlockMomentNN p J (r : ℝ)) ^
      (1 / ((r : ℝ) * (p : ℝ)))) ≤
    ↑((uniformCenteredBlockMomentNN p J (R : ℝ)) ^
      (1 / ((R : ℝ) * (p : ℝ))))
  apply NNReal.coe_le_coe.mpr
  exact uniform_centered_block_norm_source_mono p hp J hr hrr

theorem uniform_centered_block_grid_norm_sink_mono {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X]
    (r : ℕ) (hr : 0 < r) (hre : Even r)
    (J : X → Y → ℝ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hpe : Even p) (hqe : Even q) :
    uniformCenteredBlockGridNormReal p r J ≤
      uniformCenteredBlockGridNormReal q r J := by
  change ↑((uniformCenteredBlockMomentNN p J (r : ℝ)) ^
      (1 / ((r : ℝ) * (p : ℝ)))) ≤
    ↑((uniformCenteredBlockMomentNN q J (r : ℝ)) ^
      (1 / ((r : ℝ) * (q : ℝ))))
  apply NNReal.coe_le_coe.mpr
  exact uniform_centered_block_norm_sink_mono r hr hre J hp hpq hpe hqe

theorem uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p r : ℕ) (J : X → Y → ℝ) (hr : Even r) :
    uniformCenteredBlockGridNormReal p r J =
      uniformGridRawNormReal r p J := by
  unfold uniformCenteredBlockGridNormReal uniformGridRawNormReal
  rw [NNReal.coe_rpow,
    uniformCenteredBlockMomentNN_eq_gridRawMoment p r J hr]

/-- For a nonnegative kernel, every centered-block average is nonnegative,
    so its absolute-value moment agrees with the raw rectangular grid moment
    even when the number of source copies is odd. -/
theorem uniformCenteredBlockMomentNN_eq_gridRawMoment_of_nonneg
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p r : ℕ) (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    (uniformCenteredBlockMomentNN p K (r : ℝ) : ℝ) =
      uniformGridRawMoment r p K := by
  rw [uniformCenteredBlockMomentNN_coe, uniformGridRawMoment_eq_source_block]
  apply Finset.sum_congr rfl
  intro ys hys
  have hblock :
      0 ≤ centeredKernelBlock (uniformWeight (Ω := X)) K ys := by
    unfold centeredKernelBlock weightedExpect
    apply Finset.sum_nonneg
    intro x hx
    apply mul_nonneg (uniformWeight_nonneg x)
    exact Finset.prod_nonneg fun b hb => hK x (ys b)
  congr 1
  rw [Real.rpow_natCast, abs_of_nonneg hblock]

/-- For nonnegative kernels, the real centered-block grid norm is exactly the
    raw grid norm at arbitrary (not necessarily even) source dimension. -/
theorem uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal_of_nonneg
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p r : ℕ) (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    uniformCenteredBlockGridNormReal p r K =
      uniformGridRawNormReal r p K := by
  unfold uniformCenteredBlockGridNormReal uniformGridRawNormReal
  rw [NNReal.coe_rpow,
    uniformCenteredBlockMomentNN_eq_gridRawMoment_of_nonneg p r K hK]

/-- The raw normalized grid norm of a nonnegative kernel is monotone in its
    source dimension, including the `1 × p` degree grid. -/
theorem uniformGridRawNormReal_source_mono_of_nonneg
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : ℕ) (hp : 0 < p) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) {r R : ℕ}
    (hr : 0 < r) (hrr : r ≤ R) :
    uniformGridRawNormReal r p K ≤ uniformGridRawNormReal R p K := by
  rw [← uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal_of_nonneg
        p r K hK,
      ← uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal_of_nonneg
        p R K hK]
  exact uniform_centered_block_grid_norm_source_mono p hp K hr hrr

/-- Transposing a nonnegative rectangular grid preserves its normalized
    raw norm. -/
theorem uniformGridRawNormReal_transpose {X Y : Type*}
    [Fintype X] [Fintype Y] (r p : ℕ) (K : X → Y → ℝ) :
    uniformGridRawNormReal r p K =
      uniformGridRawNormReal p r (fun y x => K x y) := by
  unfold uniformGridRawNormReal
  rw [uniformGridRawMoment_transpose]
  congr 1
  ring

/-- For nonnegative kernels, the normalized raw grid norm is monotone in its
    sink dimension as well as its source dimension. -/
theorem uniformGridRawNormReal_sink_mono_of_nonneg
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (r : ℕ) (hr : 0 < r) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) {p q : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) :
    uniformGridRawNormReal r p K ≤ uniformGridRawNormReal r q K := by
  rw [uniformGridRawNormReal_transpose r p K,
    uniformGridRawNormReal_transpose r q K]
  exact uniformGridRawNormReal_source_mono_of_nonneg r hr
    (fun y x => K x y) (fun y x => hK x y) hp hpq

/-- Increasing either dimension of a nonnegative rectangular grid can only
    increase its normalized raw norm. -/
theorem uniformGridRawNormReal_mono_of_nonneg
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    {r R p P : ℕ} (hr : 0 < r) (hrr : r ≤ R)
    (hp : 0 < p) (hpP : p ≤ P) :
    uniformGridRawNormReal r p K ≤ uniformGridRawNormReal R P K := by
  exact (uniformGridRawNormReal_source_mono_of_nonneg p hp K hK hr hrr).trans
    (uniformGridRawNormReal_sink_mono_of_nonneg R
      (lt_of_lt_of_le hr hrr) K hK hp hpP)

/-- The row-mean `L^p` norm is bounded by any larger nonnegative grid norm.
    In particular, failure of a large `G`-test controls the degree function's
    `L^p` norm. -/
theorem uniformRowMean_lq_norm_le_larger_grid
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p P R : ℕ) (hp : 0 < p) (hP : p ≤ P)
    (hR : 1 ≤ R) (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    (∑ x, uniformWeight (Ω := X) x * (uniformRowMean K x) ^ p) ^
        (1 / (p : ℝ)) ≤ uniformGridRawNormReal R P K := by
  have hrow := uniformGridRawMoment_one_eq_rowMeanMoment p K
  have hfirst :
      (∑ x, uniformWeight (Ω := X) x * (uniformRowMean K x) ^ p) ^
          (1 / (p : ℝ)) = uniformGridRawNormReal 1 p K := by
    unfold uniformGridRawNormReal
    rw [← hrow]
    congr 1
    congr 1
    norm_num
  rw [hfirst]
  exact uniformGridRawNormReal_mono_of_nonneg K hK
    (by norm_num) hR hp hP

theorem uniformCenteredBlockMomentNN_two_eq_grid {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) :
    (uniformCenteredBlockMomentNN p J 2 : ℝ) =
      uniformSourcePairGridMoment p J := by
  rw [uniformCenteredBlockMomentNN_coe, uniformSourcePairGridMoment_eq_block_average]
  apply Finset.sum_congr rfl
  intro ys hys
  congr 1
  have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.rpow_natCast, sq_abs]

theorem uniformCenteredBlockMomentNN_four_eq_grid {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) :
    (uniformCenteredBlockMomentNN p J 4 : ℝ) =
      uniformSourceFourGridMoment p J := by
  rw [uniformCenteredBlockMomentNN_coe,
    uniformSourceFourGridMoment_eq_block_fourth_average]
  apply Finset.sum_congr rfl
  intro ys hys
  congr 1
  have hcast : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.rpow_natCast, ← abs_pow, abs_of_nonneg (by positivity)]

/-- The paper's `U(2,p)` norm is the real cast of the centered-block grid
    norm with two source copies. -/
theorem uniformU2Norm_eq_uniformCenteredBlockGridNormReal {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    uniformU2Norm p J = uniformCenteredBlockGridNormReal p 2 J := by
  unfold uniformU2Norm uniformCenteredBlockGridNormReal
  rw [← uniformCenteredBlockMomentNN_two_eq_grid p J]
  exact (NNReal.coe_rpow _ _).symm

/-- The paper's `U(4,p)` norm is the real cast of the centered-block grid
    norm with four source copies. -/
theorem uniformU4Norm_eq_uniformCenteredBlockGridNormReal {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (J : X → Y → ℝ) :
    uniformU4Norm p J = uniformCenteredBlockGridNormReal p 4 J := by
  unfold uniformU4Norm uniformCenteredBlockGridNormReal
  rw [← uniformCenteredBlockMomentNN_four_eq_grid p J]
  exact (NNReal.coe_rpow _ _).symm

private theorem uniformU4Norm_eq_four_source_lq_root {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : 0 < p) (hpe : Even p)
    (J : X → Y → ℝ) :
    uniformU4Norm p J =
      ((∑ xs : Fin 4 → X,
        uniformNNWeight (Ω := Fin 4 → X) xs *
          (absToNNReal
            (fourMixedBlock (fun _ x y => J x y) xs)) ^ p : NNReal) : ℝ) ^
        (1 / ((4 : ℝ) * (p : ℝ))) := by
  classical
  let F : Fin 4 → X → Y → ℝ := fun _ x y => J x y
  let M : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs *
        (absToNNReal (fourMixedBlock F xs)) ^ p
  have hsource :
      uniformGridRawMoment 4 p J =
        ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs *
            |fourMixedBlock F xs| ^ p := by
    calc
      uniformGridRawMoment 4 p J =
          uniformGridRawMoment p 4 (fun y x => J x y) :=
        uniformGridRawMoment_transpose 4 p J
      _ = ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs *
            (centeredKernelBlock (uniformWeight (Ω := Y))
              (fun y x => J x y) xs) ^ p :=
        uniformGridRawMoment_eq_source_block p 4 (fun y x => J x y)
      _ = ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs *
            |fourMixedBlock F xs| ^ p := by
              apply Finset.sum_congr rfl
              intro xs hxs
              rw [← abs_pow_eq_pow_of_even hpe]
              rfl
  have hcast :
      (M : ℝ) =
        ∑ xs : Fin 4 → X,
          uniformWeight (Ω := Fin 4 → X) xs *
            |fourMixedBlock F xs| ^ p := by
    dsimp [M]
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro xs hxs
    rw [NNReal.coe_mul, NNReal.coe_pow]
    change uniformWeight (Ω := Fin 4 → X) xs *
      |fourMixedBlock F xs| ^ p = _
    rfl
  have hmoment : uniformGridRawMoment 4 p J = (M : ℝ) :=
    hsource.trans hcast.symm
  have hnorm : uniformU4Norm p J = uniformGridRawNormReal 4 p J := by
    calc
      uniformU4Norm p J = uniformCenteredBlockGridNormReal p 4 J :=
        uniformU4Norm_eq_uniformCenteredBlockGridNormReal p J
      _ = uniformGridRawNormReal 4 p J :=
        uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal
          p 4 J (by decide)
  have hroot : uniformU4Norm p J =
      (M : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
    calc
      uniformU4Norm p J = uniformGridRawNormReal 4 p J := hnorm
      _ = (M : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
        unfold uniformGridRawNormReal
        rw [hmoment]
        congr 1
  simpa [M, F] using hroot

/-- Triangle inequality for the finite normalized `U(4,p)` grid norm when
    the sink-copy exponent is even. The proof transposes to an `L^p` norm on
    four source copies, expands the four row choices, and applies finite
    Minkowski together with four-factor Hölder. -/
theorem uniformU4Norm_add_le {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : 0 < p) (hpe : Even p)
    (J K : X → Y → ℝ) :
    uniformU4Norm p (fun x y => J x y + K x y) ≤
      uniformU4Norm p J + uniformU4Norm p K := by
  classical
  let T : Finset (Finset (Fin 4)) :=
    (Finset.univ : Finset (Fin 4)).powerset
  let rowSum : Fin 4 → X → Y → ℝ := fun _ x y => J x y + K x y
  let rowMix (S : Finset (Fin 4)) : Fin 4 → X → Y → ℝ :=
    fun i x y => if i ∈ S then J x y else K x y
  let plusTerm (xs : Fin 4 → X) : NNReal :=
    absToNNReal (fourMixedBlock rowSum xs)
  let term (S : Finset (Fin 4)) (xs : Fin 4 → X) : NNReal :=
    absToNNReal (fourMixedBlock (rowMix S) xs)
  let mPlus : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs * plusTerm xs ^ (p : ℝ)
  let mTerm (S : Finset (Fin 4)) : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs * term S xs ^ (p : ℝ)
  let a : ℝ := uniformU4Norm p J
  let b : ℝ := uniformU4Norm p K
  have hpR : 1 < (p : ℝ) := by
    have hp2 : 2 ≤ p := by
      rcases hpe with ⟨n, hn⟩
      omega
    exact_mod_cast (show 1 < p by omega)
  have hdecomp (xs : Fin 4 → X) :
      fourMixedBlock rowSum xs =
        ∑ S ∈ T, fourMixedBlock (rowMix S) xs := by
    simpa [rowSum, rowMix, T] using four_mixed_block_add_decomp J K xs
  have habs (xs : Fin 4 → X) :
      plusTerm xs ≤ ∑ S ∈ T, term S xs := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum]
    change |fourMixedBlock rowSum xs| ≤
      ∑ S ∈ T, |fourMixedBlock (rowMix S) xs|
    rw [hdecomp xs]
    exact Finset.abs_sum_le_sum_abs _ _
  have hmomentPoint :
      mPlus ≤ ∑ xs : Fin 4 → X,
        uniformNNWeight (Ω := Fin 4 → X) xs *
          (∑ S ∈ T, term S xs) ^ (p : ℝ) := by
    dsimp [mPlus]
    apply Finset.sum_le_sum
    intro xs hxs
    exact mul_le_mul_of_nonneg_left
      (NNReal.rpow_le_rpow (habs xs) (by positivity)) (by positivity)
  have hLp :
      mPlus ^ (1 / (p : ℝ)) ≤
        ∑ S ∈ T, (mTerm S) ^ (1 / (p : ℝ)) := by
    calc
      mPlus ^ (1 / (p : ℝ)) ≤
          (∑ xs : Fin 4 → X,
            uniformNNWeight (Ω := Fin 4 → X) xs *
              (∑ S ∈ T, term S xs) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
        NNReal.rpow_le_rpow hmomentPoint (by positivity)
      _ ≤ ∑ S ∈ T,
            (∑ xs : Fin 4 → X,
              uniformNNWeight (Ω := Fin 4 → X) xs *
                term S xs ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
              simpa [mTerm] using
                (finite_weighted_lq_root_finset_sum_le
                  (Finset.univ : Finset (Fin 4 → X))
                  uniformNNWeight T term (p := (p : ℝ)) hpR)
  have hchoice (S : Finset (Fin 4)) (i : Fin 4) :
      uniformU4Norm p (fun x y => if i ∈ S then J x y else K x y) =
        if i ∈ S then a else b := by
    by_cases hi : i ∈ S <;> simp [hi, a, b]
  have htermBound (S : Finset (Fin 4)) :
      (((mTerm S) ^ (1 / (p : ℝ)) : NNReal) : ℝ) ≤
        ∏ i : Fin 4, if i ∈ S then a else b := by
    let μ (i : Fin 4) : NNReal :=
      uniformCenteredBlockMomentNN p (rowMix S i) (4 : ℝ)
    have hmomentBound :
        mTerm S ≤ ∏ i : Fin 4, μ i ^ (1 / (4 : ℝ)) := by
      simpa only [mTerm, term, μ, NNReal.rpow_natCast] using
        (four_mixed_row_moment_le_nn p hpe (rowMix S))
    have hpower :
        (∏ i : Fin 4, μ i ^ (1 / (4 : ℝ))) ^ (1 / (p : ℝ)) =
          ∏ i : Fin 4, μ i ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
      calc
        (∏ i : Fin 4, μ i ^ (1 / (4 : ℝ))) ^ (1 / (p : ℝ)) =
            ∏ i : Fin 4, (μ i ^ (1 / (4 : ℝ))) ^ (1 / (p : ℝ)) := by
              symm
              exact NNReal.finsetProd_rpow Finset.univ
                (fun i => μ i ^ (1 / (4 : ℝ))) (1 / (p : ℝ))
        _ = ∏ i : Fin 4, μ i ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [(NNReal.rpow_mul (μ i) (1 / (4 : ℝ))
                (1 / (p : ℝ))).symm]
              congr 1
              field_simp [ne_of_gt (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
              <;> ring
    have hnormProduct :
        ((∏ i : Fin 4,
          μ i ^ (1 / ((4 : ℝ) * (p : ℝ))) : NNReal) : ℝ) =
          ∏ i : Fin 4,
            uniformU4Norm p
              (fun x y => if i ∈ S then J x y else K x y) := by
      rw [NNReal.coe_prod]
      apply Finset.prod_congr rfl
      intro i hi
      simpa [uniformCenteredBlockGridNormReal, rowMix] using
        (uniformU4Norm_eq_uniformCenteredBlockGridNormReal p
          (fun x y => if i ∈ S then J x y else K x y)).symm
    calc
      (((mTerm S) ^ (1 / (p : ℝ)) : NNReal) : ℝ) ≤
          (((∏ i : Fin 4, μ i ^ (1 / (4 : ℝ))) ^
            (1 / (p : ℝ)) : NNReal) : ℝ) := by
              exact NNReal.coe_le_coe.mpr
                (NNReal.rpow_le_rpow hmomentBound (by positivity))
      _ = ∏ i : Fin 4,
            uniformU4Norm p
              (fun x y => if i ∈ S then J x y else K x y) := by
              calc
                (((∏ i : Fin 4, μ i ^ (1 / (4 : ℝ))) ^
                    (1 / (p : ℝ)) : NNReal) : ℝ) =
                    ((∏ i : Fin 4,
                      μ i ^ (1 / ((4 : ℝ) * (p : ℝ))) : NNReal) : ℝ) :=
                  congrArg (fun z : NNReal => (z : ℝ)) hpower
                _ = ∏ i : Fin 4,
                      uniformU4Norm p
                        (fun x y => if i ∈ S then J x y else K x y) := hnormProduct
      _ = ∏ i : Fin 4, if i ∈ S then a else b := by
            apply Finset.prod_congr rfl
            intro i hi
            exact hchoice S i
  have hsumBound :
      (∑ S ∈ T, ((mTerm S) ^ (1 / (p : ℝ)) : NNReal) : ℝ) ≤
        ∑ S ∈ T, ∏ i : Fin 4, if i ∈ S then a else b := by
    apply Finset.sum_le_sum
    intro S hS
    exact htermBound S
  have hsplit (S : Finset (Fin 4)) :
      (∏ i : Fin 4, if i ∈ S then a else b) =
        (∏ i ∈ S, a) *
          ∏ i ∈ (Finset.univ : Finset (Fin 4)) \ S, b := by
    change (∏ i ∈ (Finset.univ : Finset (Fin 4)),
      if i ∈ S then a else b) = _
    rw [Finset.prod_ite]
    simp only [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
      Finset.univ_inter]
  have hbinomial :
      (∑ S ∈ T, (∏ i : Fin 4, (if i ∈ S then a else b))) =
        (a + b) ^ 4 := by
    calc
      (∑ S ∈ T, (∏ i : Fin 4, (if i ∈ S then a else b))) =
          ∑ S ∈ T, (∏ i ∈ S, a) *
            ∏ i ∈ (Finset.univ : Finset (Fin 4)) \ S, b := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [hsplit]
      _ = ∏ i ∈ (Finset.univ : Finset (Fin 4)), (a + b) := by
            symm
            exact Finset.prod_add (fun _ => a) (fun _ => b) Finset.univ
      _ = (a + b) ^ 4 := by
            rw [Fin.prod_univ_four]
            ring
  have hlpBound :
      ((mPlus ^ (1 / (p : ℝ)) : NNReal) : ℝ) ≤ (a + b) ^ 4 := by
    calc
      ((mPlus ^ (1 / (p : ℝ)) : NNReal) : ℝ) ≤
          ((∑ S ∈ T, (mTerm S) ^ (1 / (p : ℝ)) : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr hLp
      _ = ∑ S ∈ T, ((mTerm S) ^ (1 / (p : ℝ)) : NNReal) := by
            rw [NNReal.coe_sum]
      _ ≤ ∑ S ∈ T, ∏ i : Fin 4, if i ∈ S then a else b := hsumBound
      _ = (a + b) ^ 4 := hbinomial
  have hlpBoundReal :
      (mPlus : ℝ) ^ (1 / (p : ℝ)) ≤ (a + b) ^ 4 := by
    simpa [NNReal.coe_rpow] using hlpBound
  have hrootBound :
      ((mPlus : ℝ) ^ (1 / (p : ℝ))) ^ (1 / (4 : ℝ)) ≤
        ((a + b) ^ 4) ^ (1 / (4 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hlpBoundReal (by norm_num)
  have hnormPlus :
      uniformU4Norm p (fun x y => J x y + K x y) =
        (mPlus : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
    simpa [mPlus, plusTerm, rowSum, NNReal.rpow_natCast] using
      (uniformU4Norm_eq_four_source_lq_root p hp hpe
        (fun x y => J x y + K x y))
  have hrootLeft :
      uniformU4Norm p (fun x y => J x y + K x y) =
        ((mPlus : ℝ) ^ (1 / (p : ℝ))) ^ (1 / (4 : ℝ)) := by
    calc
      uniformU4Norm p (fun x y => J x y + K x y) =
          (mPlus : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := hnormPlus
      _ = ((mPlus : ℝ) ^ (1 / (p : ℝ))) ^ (1 / (4 : ℝ)) := by
            calc
              (mPlus : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) =
                  (mPlus : ℝ) ^ ((1 / (p : ℝ)) * (1 / (4 : ℝ))) := by
                    congr 1
                    field_simp [ne_of_gt (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
                    <;> ring
              _ = ((mPlus : ℝ) ^ (1 / (p : ℝ))) ^ (1 / (4 : ℝ)) :=
                Real.rpow_mul (by positivity) _ _
  have habNonneg : 0 ≤ a + b := by
    dsimp [a, b]
    exact add_nonneg (uniformU4Norm_nonneg p J) (uniformU4Norm_nonneg p K)
  have hfourth : ((a + b) ^ 4) ^ (1 / (4 : ℝ)) = a + b := by
    calc
      ((a + b) ^ 4) ^ (1 / (4 : ℝ)) =
          ((a + b) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
            exact congrArg (fun z : ℝ => z ^ (1 / (4 : ℝ)))
              (Real.rpow_natCast (a + b) 4).symm
      _ = (a + b) ^ ((4 : ℝ) * (1 / (4 : ℝ))) :=
        (Real.rpow_mul habNonneg _ _).symm
      _ = a + b := by
            rw [show (4 : ℝ) * (1 / (4 : ℝ)) = 1 by norm_num,
              Real.rpow_one]
  calc
    uniformU4Norm p (fun x y => J x y + K x y) =
        ((mPlus : ℝ) ^ (1 / (p : ℝ))) ^ (1 / (4 : ℝ)) := hrootLeft
    _ ≤ ((a + b) ^ 4) ^ (1 / (4 : ℝ)) := hrootBound
    _ = uniformU4Norm p J + uniformU4Norm p K := by
          rw [hfourth]

/-- Negating a kernel leaves the normalized `U(4,p)` norm unchanged. The
    four source factors cancel the sign before taking the sink moment. -/
theorem uniformU4Norm_neg_eq {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : 0 < p) (hpe : Even p)
    (J : X → Y → ℝ) :
    uniformU4Norm p (fun x y => -J x y) = uniformU4Norm p J := by
  classical
  let Mneg : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs *
        (absToNNReal (fourMixedBlock (fun _ x y => -J x y) xs)) ^ p
  let Mpos : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs *
        (absToNNReal (fourMixedBlock (fun _ x y => J x y) xs)) ^ p
  have hblock (xs : Fin 4 → X) :
      fourMixedBlock (fun _ x y => -J x y) xs =
        fourMixedBlock (fun _ x y => J x y) xs := by
    unfold fourMixedBlock weightedExpect
    apply Finset.sum_congr rfl
    intro y hy
    change uniformWeight (Ω := Y) y *
        (∏ i : Fin 4, -J (xs i) y) =
      uniformWeight (Ω := Y) y * (∏ i : Fin 4, J (xs i) y)
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    ring
  have hmoment : Mneg = Mpos := by
    dsimp [Mneg, Mpos]
    apply Finset.sum_congr rfl
    intro xs hxs
    rw [hblock xs]
  calc
    uniformU4Norm p (fun x y => -J x y) =
        (Mneg : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
          simpa [Mneg] using
            (uniformU4Norm_eq_four_source_lq_root p hp hpe
              (fun x y => -J x y))
    _ = (Mpos : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
          rw [hmoment]
    _ = uniformU4Norm p J := by
          symm
          simpa [Mpos] using
            (uniformU4Norm_eq_four_source_lq_root p hp hpe J)

/-- Subtraction costs at most the sum of the two normalized `U(4,p)` norms. -/
theorem uniformU4Norm_sub_le {X Y : Type*}
    [Fintype X] [Fintype Y] (p : ℕ) (hp : 0 < p) (hpe : Even p)
    (J K : X → Y → ℝ) :
    uniformU4Norm p (fun x y => J x y - K x y) ≤
      uniformU4Norm p J + uniformU4Norm p K := by
  calc
    uniformU4Norm p (fun x y => J x y - K x y) =
        uniformU4Norm p (fun x y => J x y + -K x y) := by
          congr 2
    _ ≤ uniformU4Norm p J +
          uniformU4Norm p (fun x y => -K x y) :=
        uniformU4Norm_add_le p hp hpe J (fun x y => -K x y)
    _ = uniformU4Norm p J + uniformU4Norm p K := by
          rw [uniformU4Norm_neg_eq p hp hpe K]

/-- A kernel constant in the sink variable has `U(4,p)` norm equal to the
    ordinary normalized `L^p` norm of its source function. -/
theorem uniformU4Norm_const_sink_eq_lq {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (p : ℕ) (hp : 0 < p) (hpe : Even p) (d : X → ℝ) :
    uniformU4Norm p (fun x (_y : Y) => d x) =
      (∑ x : X, uniformWeight (Ω := X) x * |d x| ^ p) ^
        (1 / (p : ℝ)) := by
  classical
  let F : Fin 4 → X → Y → ℝ := fun _ x _ => d x
  let g : X → NNReal := fun x => absToNNReal (d x)
  let q : NNReal :=
    ∑ x : X, uniformNNWeight (Ω := X) x * g x ^ (p : ℝ)
  let M : NNReal :=
    ∑ xs : Fin 4 → X,
      uniformNNWeight (Ω := Fin 4 → X) xs *
        (absToNNReal (fourMixedBlock F xs)) ^ p
  have hblock (xs : Fin 4 → X) :
      fourMixedBlock F xs = ∏ i : Fin 4, d (xs i) := by
    dsimp [fourMixedBlock, F, weightedExpect]
    calc
      (∑ y : Y, uniformWeight (Ω := Y) y * ∏ i : Fin 4, d (xs i)) =
          (∑ y : Y, uniformWeight (Ω := Y) y) *
            ∏ i : Fin 4, d (xs i) := by
              rw [← Finset.sum_mul]
      _ = ∏ i : Fin 4, d (xs i) := by
            rw [uniformWeight_sum_eq_one]
            ring
  have hweight (xs : Fin 4 → X) :
      uniformNNWeight (Ω := Fin 4 → X) xs =
        ∏ i : Fin 4, uniformNNWeight (Ω := X) (xs i) := by
    apply NNReal.coe_injective
    change uniformWeight (Ω := Fin 4 → X) xs =
      ∏ i : Fin 4, uniformWeight (Ω := X) (xs i)
    exact uniformWeight_fin_fun_eq_prod 4 xs
  have habsProd (xs : Fin 4 → X) :
      absToNNReal (∏ i : Fin 4, d (xs i)) =
        ∏ i : Fin 4, g (xs i) := by
    apply NNReal.coe_injective
    change |∏ i : Fin 4, d (xs i)| =
      ∏ i : Fin 4, |d (xs i)|
    rw [Finset.abs_prod]
  have hmoment : M = q ^ (4 : ℕ) := by
    calc
      M = ∑ xs : Fin 4 → X,
          (∏ i : Fin 4, uniformNNWeight (Ω := X) (xs i)) *
            (∏ i : Fin 4, g (xs i)) ^ (p : ℝ) := by
              dsimp [M]
              apply Finset.sum_congr rfl
              intro xs hxs
              rw [hweight xs, hblock xs, habsProd xs]
              rw [← NNReal.rpow_natCast]
      _ = q ^ (4 : ℕ) := by
            simpa [q] using
              (nnrealWeightedExpect_independent_copies_rpow
                (X := X) 4 (uniformNNWeight (Ω := X)) g (p : ℝ))
  have hqcast :
      (q : ℝ) =
        ∑ x : X, uniformWeight (Ω := X) x * |d x| ^ p := by
    dsimp [q]
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [NNReal.coe_mul, NNReal.coe_rpow]
    change uniformWeight (Ω := X) x * |d x| ^ (p : ℝ) =
      uniformWeight (Ω := X) x * |d x| ^ p
    rw [Real.rpow_natCast]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hroot :
      uniformU4Norm p (fun x (_y : Y) => d x) =
        (M : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
    simpa [M, F] using
      (uniformU4Norm_eq_four_source_lq_root p hp hpe
        (fun x (_y : Y) => d x))
  calc
    uniformU4Norm p (fun x (_y : Y) => d x) =
        (M : ℝ) ^ (1 / ((4 : ℝ) * (p : ℝ))) := hroot
    _ = ((q : ℝ) ^ 4) ^ (1 / ((4 : ℝ) * (p : ℝ))) := by
          rw [hmoment, NNReal.coe_pow]
    _ = (q : ℝ) ^ (1 / (p : ℝ)) := by
          calc
            ((q : ℝ) ^ 4) ^ (1 / ((4 : ℝ) * (p : ℝ))) =
                ((q : ℝ) ^ (4 : ℝ)) ^
                  (1 / ((4 : ℝ) * (p : ℝ))) := by
                    exact congrArg (fun z : ℝ => z ^
                      (1 / ((4 : ℝ) * (p : ℝ))))
                      (Real.rpow_natCast (q : ℝ) 4).symm
            _ = (q : ℝ) ^
                  ((4 : ℝ) * (1 / ((4 : ℝ) * (p : ℝ)))) :=
              (Real.rpow_mul (NNReal.coe_nonneg q) _ _).symm
            _ = (q : ℝ) ^ (1 / (p : ℝ)) := by
              congr 1
              field_simp [ne_of_gt hpR]
    _ = (∑ x : X,
          uniformWeight (Ω := X) x * |d x| ^ p) ^ (1 / (p : ℝ)) := by
            rw [hqcast]

/-- Increasing both even grid dimensions can only increase the normalized
    grid norm. This is the finite monotonicity principle needed to pass from
    the large `G`-test grid to the `U(4,p)` centered grid. -/
theorem uniformU4Norm_le_of_larger_even_grid {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p P₀ R : ℕ) (hp : 0 < p) (hpP₀ : p ≤ P₀)
    (hpe : Even p) (hP₀e : Even P₀)
    (hR : 4 ≤ R) (hRe : Even R) (J : X → Y → ℝ) :
    uniformU4Norm p J ≤ uniformGridRawNormReal R P₀ J := by
  rw [uniformU4Norm_eq_uniformCenteredBlockGridNormReal]
  have hP₀pos : 0 < P₀ := lt_of_lt_of_le hp hpP₀
  have hsink := uniform_centered_block_grid_norm_sink_mono
    4 (by norm_num) (by decide) J hp hpP₀ hpe hP₀e
  have hsource := uniform_centered_block_grid_norm_source_mono
    P₀ hP₀pos J (by norm_num) hR
  exact (hsink.trans hsource).trans
    (le_of_eq (uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal
      P₀ R J hRe))

/-- Under a nonnegative large-grid cap, centering by row means costs at most
    one additional copy of the same grid norm. This is the U(4,p) input used
    for the centered factors in the graph-count estimate. -/
theorem uniform_centered_kernel_u4_le_twice_grid {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (p P R : ℕ) (hp : 0 < p) (hpP : p ≤ P)
    (hpe : Even p) (hPe : Even P)
    (hR : 4 ≤ R) (hRe : Even R)
    (K : X → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    uniformU4Norm p (fun x y => K x y - uniformRowMean K x) ≤
      2 * uniformGridRawNormReal R P K := by
  have hsub := uniformU4Norm_sub_le p hp hpe K
    (fun x (_y : Y) => uniformRowMean K x)
  have hmean := uniformU4Norm_const_sink_eq_lq
    (X := X) (Y := Y) p hp hpe (uniformRowMean K)
  have hgrid := uniformU4Norm_le_of_larger_even_grid
    p P R hp hpP hpe hPe hR hRe K
  have hrow := uniformRowMean_lq_norm_le_larger_grid
    p P R hp hpP (by omega : 1 ≤ R) K hK
  have hd_nonneg (x : X) : 0 ≤ uniformRowMean K x := by
    unfold uniformRowMean weightedExpect
    apply Finset.sum_nonneg
    intro y hy
    exact mul_nonneg (uniformWeight_nonneg y) (hK x y)
  have hrowAbs :
      (∑ x : X, uniformWeight (Ω := X) x *
        |uniformRowMean K x| ^ p) ^ (1 / (p : ℝ)) =
      (∑ x : X, uniformWeight (Ω := X) x *
        uniformRowMean K x ^ p) ^ (1 / (p : ℝ)) := by
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [abs_of_nonneg (hd_nonneg x)]
  have hrow' :
      (∑ x : X, uniformWeight (Ω := X) x *
        |uniformRowMean K x| ^ p) ^ (1 / (p : ℝ)) ≤
        uniformGridRawNormReal R P K := by
    calc
      (∑ x : X, uniformWeight (Ω := X) x *
          |uniformRowMean K x| ^ p) ^ (1 / (p : ℝ)) =
        (∑ x : X, uniformWeight (Ω := X) x *
          uniformRowMean K x ^ p) ^ (1 / (p : ℝ)) := hrowAbs
      _ ≤ uniformGridRawNormReal R P K := hrow
  calc
    uniformU4Norm p (fun x y => K x y - uniformRowMean K x) ≤
        uniformU4Norm p K +
          uniformU4Norm p (fun x (_y : Y) => uniformRowMean K x) := hsub
    _ = uniformU4Norm p K +
          (∑ x : X, uniformWeight (Ω := X) x *
            |uniformRowMean K x| ^ p) ^ (1 / (p : ℝ)) := by
              rw [hmean]
    _ ≤ uniformGridRawNormReal R P K +
          uniformGridRawNormReal R P K :=
            add_le_add hgrid hrow'
    _ = 2 * uniformGridRawNormReal R P K := by ring

/-- Interpolate the `s`-moment of the centered source block between its
    uniform second and fourth moments. -/
theorem uniform_centered_block_two_moment_interpolation {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)]
    (J : X → Y → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (uniformCenteredBlockMomentNN p J (2 * a + 4 * b)) ^
        (1 / (2 * a + 4 * b)) ≤
      (uniformCenteredBlockMomentNN p J 2) ^ (a / (2 * a + 4 * b)) *
        (uniformCenteredBlockMomentNN p J 4) ^ (b / (2 * a + 4 * b)) := by
  have h := finite_weighted_nnreal_two_moment_root_interpolation
    (Finset.univ : Finset (Fin p → Y)) uniformNNWeight
    (fun ys => absToNNReal
      (centeredKernelBlock (uniformWeight (Ω := X)) J ys)) ha hb hab
  simpa [uniformCenteredBlockMomentNN, Finset.sum_subset] using h

/-- Convert the `U(2,p)` and `U(4,p)` test bounds into the interpolated
    centered-block moment bound used in the two-moment graph-count estimate.
    The exponents are left parameterized by `a` and `b` with `a + b = 1`. -/
theorem uniform_centered_block_moment_root_le_of_u2_u4 {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) {a b τ C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hU2 : (uniformU2Norm p J) ^ 2 ≤ τ)
    (hU4 : uniformU4Norm p J ≤ C) :
    (uniformCenteredBlockMomentNN p J (2 * a + 4 * b)) ^
        (1 / (2 * a + 4 * b)) ≤
      (τ.toNNReal) ^ ((p : ℝ) * a / (2 * a + 4 * b)) *
        (C.toNNReal) ^ (4 * (p : ℝ) * b / (2 * a + 4 * b)) := by
  let τN : NNReal := τ.toNNReal
  let CN : NNReal := C.toNNReal
  have hs : 0 < 2 * a + 4 * b := by positivity
  have ha' : 0 ≤ a / (2 * a + 4 * b) := by positivity
  have hb' : 0 ≤ b / (2 * a + 4 * b) := by positivity
  have hM2real := uniformU2Norm_sq_le_implies_moment_le p hp J τ hU2
  have hM4real := uniformU4Norm_le_implies_moment_le p hp J C hU4
  have hτcoe : (τN : ℝ) = τ := by
    dsimp [τN]
    exact Real.coe_toNNReal τ hτ
  have hCcoe : (CN : ℝ) = C := by
    dsimp [CN]
    exact Real.coe_toNNReal C hC
  have hM2cast :
      (uniformCenteredBlockMomentNN p J 2 : ℝ) =
        uniformSourcePairGridMoment p J :=
    uniformCenteredBlockMomentNN_two_eq_grid p J
  have hM4cast :
      (uniformCenteredBlockMomentNN p J 4 : ℝ) =
        uniformSourceFourGridMoment p J :=
    uniformCenteredBlockMomentNN_four_eq_grid p J
  have hM2 : uniformCenteredBlockMomentNN p J 2 ≤ τN ^ p := by
    apply NNReal.coe_le_coe.mp
    calc
      (uniformCenteredBlockMomentNN p J 2 : ℝ) =
          uniformSourcePairGridMoment p J := hM2cast
      _ ≤ τ ^ p := hM2real
      _ = ((τN ^ p : NNReal) : ℝ) := by
        rw [NNReal.coe_pow, hτcoe]
  have hM4 : uniformCenteredBlockMomentNN p J 4 ≤ CN ^ (4 * (p : ℝ)) := by
    apply NNReal.coe_le_coe.mp
    calc
      (uniformCenteredBlockMomentNN p J 4 : ℝ) =
          uniformSourceFourGridMoment p J := hM4cast
      _ ≤ C ^ (4 * (p : ℝ)) := hM4real
      _ = ((CN ^ (4 * (p : ℝ)) : NNReal) : ℝ) := by
        rw [NNReal.coe_rpow, hCcoe]
  have hinterp := uniform_centered_block_two_moment_interpolation
    p J ha hb hab
  have hroot2 := NNReal.rpow_le_rpow hM2 ha'
  have hroot4 := NNReal.rpow_le_rpow hM4 hb'
  have hpow2 : (τN ^ p) ^ (a / (2 * a + 4 * b)) =
      τN ^ ((p : ℝ) * a / (2 * a + 4 * b)) := by
    calc
      (τN ^ p) ^ (a / (2 * a + 4 * b)) =
          (τN ^ (p : ℝ)) ^ (a / (2 * a + 4 * b)) := by
            rw [← NNReal.rpow_natCast]
      _ = τN ^ ((p : ℝ) * (a / (2 * a + 4 * b)) ) :=
        (NNReal.rpow_mul τN _ _).symm
      _ = τN ^ ((p : ℝ) * a / (2 * a + 4 * b)) := by
        congr 1
        ring
  have hpow4 : (CN ^ (4 * (p : ℝ))) ^ (b / (2 * a + 4 * b)) =
      CN ^ (4 * (p : ℝ) * b / (2 * a + 4 * b)) := by
    calc
      (CN ^ (4 * (p : ℝ))) ^ (b / (2 * a + 4 * b)) =
          CN ^ ((4 * (p : ℝ)) * (b / (2 * a + 4 * b))) :=
        (NNReal.rpow_mul CN _ _).symm
      _ = CN ^ (4 * (p : ℝ) * b / (2 * a + 4 * b)) := by
        congr 1
        ring
  calc
    (uniformCenteredBlockMomentNN p J (2 * a + 4 * b)) ^
        (1 / (2 * a + 4 * b)) ≤
      (uniformCenteredBlockMomentNN p J 2) ^ (a / (2 * a + 4 * b)) *
        (uniformCenteredBlockMomentNN p J 4) ^ (b / (2 * a + 4 * b)) := hinterp
    _ ≤ (τN ^ p) ^ (a / (2 * a + 4 * b)) *
          (CN ^ (4 * (p : ℝ))) ^ (b / (2 * a + 4 * b)) :=
      mul_le_mul hroot2 hroot4 (by positivity) (by positivity)
    _ = τN ^ ((p : ℝ) * a / (2 * a + 4 * b)) *
          CN ^ (4 * (p : ℝ) * b / (2 * a + 4 * b)) := by
      rw [hpow2, hpow4]

/-- The normalized `L^s` bound for one centered block. Raising the previous
    moment estimate to `1/p` gives exactly the tensorized factor used in the
    sink-pair Hölder step. -/
theorem uniform_centered_block_lq_root_le_of_u2_u4 {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) {a b τ C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hU2 : (uniformU2Norm p J) ^ 2 ≤ τ)
    (hU4 : uniformU4Norm p J ≤ C) :
    (uniformCenteredBlockMomentNN p J (2 * a + 4 * b)) ^
        (1 / ((2 * a + 4 * b) * (p : ℝ))) ≤
      (τ.toNNReal) ^ (a / (2 * a + 4 * b)) *
        (C.toNNReal) ^ (4 * b / (2 * a + 4 * b)) := by
  let s : ℝ := 2 * a + 4 * b
  let τN : NNReal := τ.toNNReal
  let CN : NNReal := C.toNNReal
  have hs : 0 < s := by dsimp [s]; positivity
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hroot := uniform_centered_block_moment_root_le_of_u2_u4
    p hp J ha hb hab hτ hC hU2 hU4
  have hraise := NNReal.rpow_le_rpow hroot (by positivity : 0 ≤ 1 / (p : ℝ))
  calc
    (uniformCenteredBlockMomentNN p J s) ^ (1 / (s * (p : ℝ))) =
        ((uniformCenteredBlockMomentNN p J s) ^ (1 / s)) ^ (1 / (p : ℝ)) := by
          rw [show 1 / (s * (p : ℝ)) = (1 / s) * (1 / (p : ℝ)) by
            field_simp [ne_of_gt hs, ne_of_gt hpR]]
          exact NNReal.rpow_mul _ _ _
    _ ≤ ((τN) ^ ((p : ℝ) * a / s) *
          (CN) ^ (4 * (p : ℝ) * b / s)) ^ (1 / (p : ℝ)) := by
      simpa [s, τN, CN] using hraise
    _ = (τN ^ ((p : ℝ) * a / s)) ^ (1 / (p : ℝ)) *
          (CN ^ (4 * (p : ℝ) * b / s)) ^ (1 / (p : ℝ)) :=
        by rw [NNReal.mul_rpow]
    _ = τN ^ (((p : ℝ) * a / s) * (1 / (p : ℝ))) *
          CN ^ (((4 * (p : ℝ) * b / s) * (1 / (p : ℝ)))) := by
      rw [← NNReal.rpow_mul, ← NNReal.rpow_mul]
    _ = τN ^ (a / s) * CN ^ (4 * b / s) := by
      have hexp2 : ((p : ℝ) * a / s) * (1 / (p : ℝ)) = a / s := by
        field_simp [ne_of_gt hs, ne_of_gt hpR]
      have hexp4 : (4 * (p : ℝ) * b / s) * (1 / (p : ℝ)) =
          4 * b / s := by
        field_simp [ne_of_gt hs, ne_of_gt hpR]
      rw [hexp2, hexp4]

/-- The preceding estimate in the paper's interpolation parameter
    `w = 4/s - 1`: the `U(2,p)` threshold contributes `τ^(w/2)` and the
    `U(4,p)` cap contributes `C^(1-w)`. -/
theorem uniform_centered_block_lq_root_le_of_u2_u4_weight {X Y : Type*}
    [Fintype X] (p : ℕ) [Fintype (Fin p → Y)] (hp : 0 < p)
    (J : X → Y → ℝ) {s τ C : ℝ}
    (hs2 : 2 < s) (hs4 : s < 4)
    (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hU2 : (uniformU2Norm p J) ^ 2 ≤ τ)
    (hU4 : uniformU4Norm p J ≤ C) :
    (uniformCenteredBlockMomentNN p J s) ^
        (1 / (s * (p : ℝ))) ≤
      (τ.toNNReal) ^ ((4 / s - 1) / 2) *
        (C.toNNReal) ^ (2 - 4 / s) := by
  let a : ℝ := (4 - s) / 2
  let b : ℝ := (s - 2) / 2
  have hs : 0 < s := by linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hsdecomp : 2 * a + 4 * b = s := by dsimp [a, b]; ring
  have hbound := uniform_centered_block_lq_root_le_of_u2_u4
    p hp J ha hb hab hτ hC hU2 hU4
  have hbound' :
      (uniformCenteredBlockMomentNN p J s) ^ (1 / (s * (p : ℝ))) ≤
        (τ.toNNReal) ^ (a / s) * (C.toNNReal) ^ (4 * b / s) := by
    simpa only [hsdecomp] using hbound
  have hA : a / s = (4 / s - 1) / 2 := by
    dsimp [a]
    field_simp [ne_of_gt hs]
  have hB : 4 * b / s = 2 - 4 / s := by
    dsimp [b]
    field_simp [ne_of_gt hs]; ring
  rw [hA, hB] at hbound'
  exact hbound'

/-- A signed finite pair average is bounded by its corresponding weighted
    absolute-value average. All source and old-graph weights are nonnegative. -/
theorem finite_nnreal_weighted_pair_abs_bound {X Z : Type*}
    (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (T : X → Z → ℝ) :
    |∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
      (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| ≤
      ↑(∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z * absToNNReal (T x z))) := by
  have hinner (z : Z) :
      |∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z| ≤
        ∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z| := by
    calc
      |∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z| ≤
          ∑ x ∈ Sx, |(μ x : ℝ) * (q₁ x z : ℝ) * T x z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z| := by
        apply Finset.sum_congr rfl
        intro x hx
        have hμx : 0 ≤ (μ x : ℝ) := by positivity
        have hq₁xz : 0 ≤ (q₁ x z : ℝ) := by positivity
        rw [abs_mul, abs_mul, abs_of_nonneg hμx, abs_of_nonneg hq₁xz]
  have houter :
      |∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
        (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| ≤
        ∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
          (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z|) := by
    calc
      |∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
          (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| ≤
          ∑ z ∈ Sz, |(ν z : ℝ) * (q₀ z : ℝ) *
            (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
          (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z|) := by
            apply Finset.sum_le_sum
            intro z hz
            have hw : 0 ≤ (ν z : ℝ) * (q₀ z : ℝ) := by positivity
            calc
              |(ν z : ℝ) * (q₀ z : ℝ) *
                  (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| =
                  ((ν z : ℝ) * (q₀ z : ℝ)) *
                    |∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z| := by
                      rw [abs_mul, abs_of_nonneg hw]
              _ ≤ ((ν z : ℝ) * (q₀ z : ℝ)) *
                    (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z|) :=
                  mul_le_mul_of_nonneg_left (hinner z) hw
              _ = (ν z : ℝ) * (q₀ z : ℝ) *
                    (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z|) := by ring
  have hcoe :
      (∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
        (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * |T x z|)) =
      ↑(∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z * absToNNReal (T x z))) := by
    simp only [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [NNReal.coe_mul, NNReal.coe_sum]
    apply congrArg (fun r : ℝ => (ν z : ℝ) * (q₀ z : ℝ) * r)
    apply Finset.sum_congr rfl
    intro x hx
    simp only [absToNNReal]
    rfl
  rw [← hcoe]
  exact houter

/-- The finite conditional estimate for a signed pair term. It combines
    factorized old-graph weights, induced-count comparison, and an outer
    conditional moment bound; the remaining moment is exactly the `P`-moment
    of the absolute pair term over conditioned source variables. -/
theorem finite_conditioned_signed_pair_term_bound {X Z : Type*}
    (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (T : X → Z → ℝ)
    {P p q : ℝ} (hP : 1 < P) (hp : 1 ≤ p)
    (hpq : p.HolderConjugate q) (B A₀ C Q : NNReal)
    (hμ : (∑ x ∈ Sx, μ x) = 1)
    (hcap₁ : ∀ x ∈ Sx, ∀ z ∈ Sz, q₁ x z ≤ B)
    (hcap₀ : ∀ z ∈ Sz, q₀ z ≤ A₀)
    (hdeleted : (∑ z ∈ Sz, ν z * q₀ z) ≤ C * Q)
    (hcount :
      (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z)) = Q) :
    |∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
      (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| ≤
        ↑(B ^ (1 / P) *
          (A₀ * B ^ (1 - 1 / P)) ^ (1 - 1 / p) *
          (C ^ (1 / P) * Q) ^ (1 / p) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * (absToNNReal (T x z)) ^ P) ^ (q / P)) ^ (1 / q)) := by
  have habs := finite_nnreal_weighted_pair_abs_bound Sx Sz μ ν q₁ q₀ T
  have hmoment := finite_nested_conditional_holder_bound_of_factor_caps
    Sx Sz μ ν q₁ q₀ (fun x z => absToNNReal (T x z))
    hP hp hpq B A₀ C Q hμ hcap₁ hcap₀ hdeleted hcount
  exact le_trans habs (NNReal.coe_le_coe.mpr hmoment)

/-- The signed conditional pair bound in the outer-moment notation of the
    graph-count argument, with conjugate exponent `P₀/(P₀-1)` paired with
    `P₀`. -/
theorem finite_conditioned_signed_pair_term_bound_p0 {X Z : Type*}
    (Sx : Finset X) (Sz : Finset Z)
    (μ : X → NNReal) (ν : Z → NNReal)
    (q₁ : X → Z → NNReal) (q₀ : Z → NNReal) (T : X → Z → ℝ)
    {P P₀ : ℝ} (hP : 1 < P) (hP₀ : 1 < P₀)
    (B A₀ C Q : NNReal)
    (hμ : (∑ x ∈ Sx, μ x) = 1)
    (hcap₁ : ∀ x ∈ Sx, ∀ z ∈ Sz, q₁ x z ≤ B)
    (hcap₀ : ∀ z ∈ Sz, q₀ z ≤ A₀)
    (hdeleted : (∑ z ∈ Sz, ν z * q₀ z) ≤ C * Q)
    (hcount :
      (∑ z ∈ Sz, ν z * q₀ z *
        (∑ x ∈ Sx, μ x * q₁ x z)) = Q) :
    |∑ z ∈ Sz, (ν z : ℝ) * (q₀ z : ℝ) *
      (∑ x ∈ Sx, (μ x : ℝ) * (q₁ x z : ℝ) * T x z)| ≤
        ↑(B ^ (1 / P) *
          (A₀ * B ^ (1 - 1 / P)) ^ (1 / P₀) *
          (C ^ (1 / P) * Q) ^ (1 - 1 / P₀) *
          (∑ z ∈ Sz, ν z *
            (∑ x ∈ Sx, μ x * (absToNNReal (T x z)) ^ P) ^ (P₀ / P)) ^ (1 / P₀)) := by
  have hP₀pos : 0 < P₀ := by linarith
  have hfrac : 0 < 1 - 1 / P₀ := by
    have hrecip : 1 / P₀ < 1 := by
      rw [div_lt_iff₀ hP₀pos]
      linarith
    linarith
  have hpq : (1 / (1 - 1 / P₀)).HolderConjugate P₀ := by
    have hconj := Real.holderConjugate_one_div hfrac
      (by positivity : 0 < 1 / P₀) (by ring)
    have hrecip : 1 / (1 / P₀) = P₀ := by
      field_simp [ne_of_gt hP₀pos]
    simpa only [hrecip] using hconj
  have hp : 1 ≤ 1 / (1 - 1 / P₀) := by
    rw [le_div_iff₀ hfrac]
    nlinarith [show 0 ≤ 1 / P₀ by positivity]
  have hbound := finite_conditioned_signed_pair_term_bound Sx Sz μ ν q₁ q₀ T
    hP hp hpq B A₀ C Q hμ hcap₁ hcap₀ hdeleted hcount
  have hinvp : 1 / (1 / (1 - 1 / P₀)) = 1 - 1 / P₀ := by
    field_simp [ne_of_gt hfrac]
  have hsub : 1 - (1 - 1 / P₀) = 1 / P₀ := by ring
  simpa only [hinvp, hsub] using hbound

/-- Uniform-specialized row-tail bound, with the moment stated as an
    ordinary finite average. -/
theorem uniform_bad_row_mass_from_moment {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] (k p : ℕ) (hk : 0 < k) (d : Ω → ℝ) (d₀ : ℝ)
    (hmoment : (∑ ω, uniformWeight ω * |d ω - 1| ^ p) ≤
      (d₀ / (k : ℝ)) ^ p) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω => d ω - 1 ≤ -(1 / (4 * (k : ℝ)))), uniformWeight ω) ≤
      (4 * d₀) ^ p := by
  apply weighted_bad_row_mass_from_moment k p hk (uniformWeight (Ω := Ω)) d d₀
  · exact uniformWeight_nonneg
  · exact hmoment

/-- Product of a finite ordered list of sink factors at a fixed sink value. -/
def sinkProduct {Y : Type*} (fs : List (Y → ℝ)) (y : Y) : ℝ :=
  (fs.map fun f => f y).prod

/-- Product of the individual row means for a list of sink factors. -/
noncomputable def sinkDegreeProduct {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Y → ℝ)) : ℝ :=
  (fs.map (weightedExpect μ)).prod

/-- One-sided product telescoping, with each difference `f - E f` centered. -/
noncomputable def sinkProductDelta {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Y → ℝ) → Y → ℝ
  | [] => fun _ => 0
  | f :: fs => fun y =>
      (f y - weightedExpect μ f) * sinkProduct fs y +
        weightedExpect μ f * sinkProductDelta μ fs y

/-- Recursive sum of the two-centered sink terms. The first summand centers
    the head factor and multiplies it by the discrepancy of the remaining
    product; `sinkProductDelta` expands that discrepancy into a second centered
    factor. -/
noncomputable def sinkPairError {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Y → ℝ) → ℝ
  | [] => 0
  | f :: fs =>
      let d := weightedExpect μ f
      let t := sinkDegreeProduct μ fs
      weightedExpect μ (fun y => (f y - d) * (sinkProduct fs y - t)) +
        d * sinkPairError μ fs

/-- The one-sided telescoping identity for a product minus the product of its
    row means. -/
theorem sinkProductDelta_eq {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Y → ℝ)) (y : Y) :
    sinkProduct fs y - sinkDegreeProduct μ fs = sinkProductDelta μ fs y := by
  induction fs with
  | nil => simp [sinkProduct, sinkDegreeProduct, sinkProductDelta]
  | cons f fs ih =>
      change f y * sinkProduct fs y -
          weightedExpect μ f * sinkDegreeProduct μ fs =
        (f y - weightedExpect μ f) * sinkProduct fs y +
          weightedExpect μ f * sinkProductDelta μ fs y
      rw [← ih]
      ring

theorem weightedExpect_const {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (hμ : ∑ y, μ y = 1) (c : ℝ) :
    weightedExpect μ (fun _ => c) = c := by
  unfold weightedExpect
  calc
    (∑ y, μ y * c) = (∑ y, μ y) * c := by rw [Finset.sum_mul]
    _ = c := by rw [hμ]; ring

theorem weightedExpect_add {Y : Type*} [Fintype Y]
    (μ f g : Y → ℝ) :
    weightedExpect μ (fun y => f y + g y) =
      weightedExpect μ f + weightedExpect μ g := by
  simp [weightedExpect, mul_add, Finset.sum_add_distrib]

theorem weightedExpect_sub {Y : Type*} [Fintype Y]
    (μ f g : Y → ℝ) :
    weightedExpect μ (fun y => f y - g y) =
      weightedExpect μ f - weightedExpect μ g := by
  simp [weightedExpect, mul_sub, Finset.sum_sub_distrib]

theorem weightedExpect_mul_right {Y : Type*} [Fintype Y]
    (μ f : Y → ℝ) (c : ℝ) :
    weightedExpect μ (fun y => f y * c) = weightedExpect μ f * c := by
  unfold weightedExpect
  calc
    (∑ y, μ y * (f y * c)) = ∑ y, (μ y * f y) * c := by
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = (∑ y, μ y * f y) * c := by rw [Finset.sum_mul]

theorem weightedExpect_mul_left {Y : Type*} [Fintype Y]
    (μ f : Y → ℝ) (c : ℝ) :
    weightedExpect μ (fun y => c * f y) = c * weightedExpect μ f := by
  unfold weightedExpect
  calc
    (∑ y, μ y * (c * f y)) = ∑ y, c * (μ y * f y) := by
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = c * (∑ y, μ y * f y) := by rw [Finset.mul_sum]

/-- Sum of a list of sink kernels, evaluated at one sink value. -/
def sinkKernelSum {Y : Type*} (fs : List (Y → ℝ)) (y : Y) : ℝ :=
  (fs.map fun g => g y).sum

/-- The one-centered terms in the product-difference telescoping identity. -/
noncomputable def sinkDeltaTerms {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Y → ℝ) → List (Y → ℝ)
  | [] => []
  | f :: fs =>
      (fun y => (f y - weightedExpect μ f) * sinkProduct fs y) ::
        (sinkDeltaTerms μ fs).map
          (fun g => fun y => weightedExpect μ f * g y)

/-- Explicit list of the two-centered terms from the recursive sink error. -/
noncomputable def sinkPairTerms {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Y → ℝ) → List (Y → ℝ)
  | [] => []
  | f :: fs =>
      (sinkDeltaTerms μ fs).map
        (fun g => fun y => (f y - weightedExpect μ f) * g y) ++
      (sinkPairTerms μ fs).map
        (fun g => fun y => weightedExpect μ f * g y)

private theorem list_sum_mul_left (a : ℝ) (xs : List ℝ) :
    (xs.map fun x => a * x).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

private theorem list_sum_scalar_kernels {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (c : ℝ) (fs : List (Y → ℝ)) :
    (fs.map fun g => weightedExpect μ (fun y => c * g y)).sum =
      c * (fs.map (weightedExpect μ)).sum := by
  induction fs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [weightedExpect_mul_left, ih]
      ring

private theorem weightedExpect_sum_kernels {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (g : Y → ℝ) (fs : List (Y → ℝ))
    (kernelSum : List (Y → ℝ) → Y → ℝ)
    (hsum : ∀ fs y, kernelSum fs y = (fs.map fun f => f y).sum) :
    weightedExpect μ (fun y => g y * kernelSum fs y) =
      (fs.map fun f => weightedExpect μ (fun y => g y * f y)).sum := by
  induction fs with
  | nil => simp [weightedExpect, hsum]
  | cons f fs ih =>
      have hfun :
          (fun y => g y * kernelSum (f :: fs) y) =
            (fun y => g y * f y + g y * kernelSum fs y) := by
        funext y
        rw [hsum, hsum]
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hfun, weightedExpect_add, ih]
      simp only [List.map_cons, List.sum_cons]

private theorem sinkKernelSum_scale {Y : Type*}
    (fs : List (Y → ℝ)) (c : ℝ) (y : Y) :
    sinkKernelSum (fs.map fun g => fun y => c * g y) y =
      c * sinkKernelSum fs y := by
  have hmap : fs.map (fun g : Y → ℝ => c * g y) =
      (fs.map fun g => g y).map (fun x => c * x) := by
    rw [List.map_map]
    simp [Function.comp_def]
  unfold sinkKernelSum
  rw [List.map_map]
  change (fs.map (fun g => c * g y)).sum =
    c * (fs.map fun g => g y).sum
  rw [hmap]
  exact list_sum_mul_left c (fs.map fun g => g y)

private theorem sinkDeltaTerms_sum {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Y → ℝ)) (y : Y) :
    sinkProductDelta μ fs y = sinkKernelSum (sinkDeltaTerms μ fs) y := by
  induction fs with
  | nil => simp [sinkProductDelta, sinkKernelSum, sinkDeltaTerms]
  | cons f fs ih =>
      change (f y - weightedExpect μ f) * sinkProduct fs y +
          weightedExpect μ f * sinkProductDelta μ fs y =
        sinkKernelSum (sinkDeltaTerms μ (f :: fs)) y
      simp only [sinkDeltaTerms]
      change (f y - weightedExpect μ f) * sinkProduct fs y +
          weightedExpect μ f * sinkProductDelta μ fs y =
        (fun y => (f y - weightedExpect μ f) * sinkProduct fs y) y +
          sinkKernelSum ((sinkDeltaTerms μ fs).map
            (fun g => fun y => weightedExpect μ f * g y)) y
      rw [sinkKernelSum_scale, ih]

/-- The recursive two-centered error is exactly a finite sum of pair terms;
    this exposes the terms to which the moment estimate is applied. -/
theorem sinkPairError_eq_terms {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Y → ℝ)) :
    sinkPairError μ fs = ((sinkPairTerms μ fs).map (weightedExpect μ)).sum := by
  induction fs with
  | nil => simp [sinkPairError, sinkPairTerms]
  | cons f fs ih =>
      let d := weightedExpect μ f
      have hfirst :
          weightedExpect μ (fun y =>
            (f y - d) * (sinkProduct fs y - sinkDegreeProduct μ fs)) =
          ((sinkDeltaTerms μ fs).map
            (fun g : Y → ℝ => weightedExpect μ (fun y => (f y - d) * g y))).sum := by
        have hfun : ∀ y, sinkProduct fs y - sinkDegreeProduct μ fs =
            sinkKernelSum (sinkDeltaTerms μ fs) y := by
          intro y
          calc
            sinkProduct fs y - sinkDegreeProduct μ fs =
                sinkProductDelta μ fs y := sinkProductDelta_eq μ fs y
            _ = sinkKernelSum (sinkDeltaTerms μ fs) y := sinkDeltaTerms_sum μ fs y
        have hfunc :
            (fun y => (f y - d) * (sinkProduct fs y - sinkDegreeProduct μ fs)) =
              (fun y => (f y - d) * sinkKernelSum (sinkDeltaTerms μ fs) y) := by
          funext y
          rw [hfun y]
        rw [hfunc]
        exact weightedExpect_sum_kernels μ (fun y => f y - d)
          (sinkDeltaTerms μ fs) sinkKernelSum (by intro fs y; rfl)
      have hsecond : d * sinkPairError μ fs =
          ((sinkPairTerms μ fs).map
            (fun g : Y → ℝ => weightedExpect μ (fun y => d * g y))).sum := by
        rw [ih]
        exact (list_sum_scalar_kernels μ d (sinkPairTerms μ fs)).symm
      simp only [sinkPairError, sinkPairTerms, List.map_append, List.sum_append]
      simp only [List.map_map, Function.comp_def]
      rw [hfirst, hsecond]

/-- One-centered product-difference summands, parameterized by the old source. -/
noncomputable def sourceDeltaTerms {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Ω → Y → ℝ) → List (Ω → Y → ℝ)
  | [] => []
  | f :: fs =>
      (fun ω y =>
        (f ω y - weightedExpect μ (f ω)) *
          sinkProduct (fs.map fun g => g ω) y) ::
      (sourceDeltaTerms μ fs).map
        (fun g => fun ω y => weightedExpect μ (f ω) * g ω y)

/-- The one-centered source term at a specified list position. Positions
    before the selected one multiply by row degrees; the selected factor is
    sink-centered and all later factors remain original. -/
noncomputable def sourceDeltaAt {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Ω → Y → ℝ) → ℕ → Option (Ω → Y → ℝ)
  | [], _ => none
  | f :: fs, 0 => some (fun ω y =>
      (f ω y - weightedExpect μ (f ω)) *
        sinkProduct (fs.map fun g => g ω) y)
  | f :: fs, n + 1 =>
      (sourceDeltaAt μ fs n).map
        (fun g => fun ω y => weightedExpect μ (f ω) * g ω y)

/-- Every one-centered list term is the indexed term at some position. -/
private theorem sourceDeltaAt_mem {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) (g : Ω → Y → ℝ)
    (hg : g ∈ sourceDeltaTerms μ fs) :
    ∃ i, i < fs.length ∧ sourceDeltaAt μ fs i = some g := by
  revert g hg
  induction fs with
  | nil => intro g hg; simp [sourceDeltaTerms] at hg
  | cons f fs ih =>
      intro g hg
      simp only [sourceDeltaTerms, List.mem_cons] at hg
      rcases hg with hhead | htail
      · refine ⟨0, ?_, ?_⟩
        · simp
        · simp [sourceDeltaAt, hhead]
      · rcases List.mem_map.mp htail with ⟨g', hg', hmap⟩
        obtain ⟨i, hlen, hi⟩ := ih g' hg'
        refine ⟨i + 1, ?_, ?_⟩
        · simp
          omega
        · simp [sourceDeltaAt, hi, hmap]

/-- Pair-error summands with the old-source argument left explicit. -/
noncomputable def sourcePairTerms {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Ω → Y → ℝ) → List (Ω → Y → ℝ)
  | [] => []
  | f :: fs =>
      (sourceDeltaTerms μ fs).map
        (fun g => fun ω y =>
          (f ω y - weightedExpect μ (f ω)) * g ω y) ++
      (sourcePairTerms μ fs).map
        (fun g => fun ω y => weightedExpect μ (f ω) * g ω y)

/-- The pair term with centered coordinates `i<j`. The recursion makes the
    position pattern explicit: degrees precede `j` except for centered `i`,
    the `j` factor is centered, and every factor after `j` stays original. -/
noncomputable def sourcePairAt {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : List (Ω → Y → ℝ) → ℕ → ℕ → Option (Ω → Y → ℝ)
  | [], _, _ => none
  | f :: fs, 0, j + 1 =>
      (sourceDeltaAt μ fs j).map
        (fun g => fun ω y =>
          (f ω y - weightedExpect μ (f ω)) * g ω y)
  | f :: fs, i + 1, j + 1 =>
      (sourcePairAt μ fs i j).map
        (fun g => fun ω y => weightedExpect μ (f ω) * g ω y)
  | _ :: _, _, _ => none

/-- Every recursive source-pair error term has a pair of positions `i<j`
    represented by `sourcePairAt`. A function may occur at multiple positions
    when list entries coincide, so the conclusion is existential. -/
theorem sourcePairAt_mem {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) (g : Ω → Y → ℝ)
    (hg : g ∈ sourcePairTerms μ fs) :
    ∃ i j, i < j ∧ j < fs.length ∧ sourcePairAt μ fs i j = some g := by
  revert g hg
  induction fs with
  | nil => intro g hg; simp [sourcePairTerms] at hg
  | cons f fs ih =>
      intro g hg
      simp only [sourcePairTerms] at hg
      rcases List.mem_append.mp hg with hfirst | hrest
      · rcases List.mem_map.mp hfirst with ⟨g', hg', hmap⟩
        obtain ⟨j, hlen, hj⟩ := sourceDeltaAt_mem μ fs g' hg'
        refine ⟨0, j + 1, by omega, ?_, ?_⟩
        · simp
          omega
        · simp [sourcePairAt, hj, hmap]
      · rcases List.mem_map.mp hrest with ⟨g', hg', hmap⟩
        obtain ⟨i, j, hij, hlen, hj⟩ := ih g' hg'
        refine ⟨i + 1, j + 1, by omega, ?_, ?_⟩
        · simp
          omega
        · simp [sourcePairAt, hj, hmap]

/-- Evaluating source-parameterized one-centered terms at `ω` recovers the
    corresponding sink-only list. -/
private theorem sourceDeltaTerms_at {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) (ω : Ω) :
    (sourceDeltaTerms μ fs).map (fun g => g ω) =
      sinkDeltaTerms μ (fs.map fun f => f ω) := by
  induction fs with
  | nil => simp [sourceDeltaTerms, sinkDeltaTerms]
  | cons f fs ih =>
      have hleft :
          ((sourceDeltaTerms μ fs).map
            (fun g => fun ω y => weightedExpect μ (f ω) * g ω y)).map
              (fun g => g ω) =
            (sourceDeltaTerms μ fs).map
              (fun g => fun y => weightedExpect μ (f ω) * g ω y) := by
        rw [List.map_map]
        rfl
      have hright :
          (sinkDeltaTerms μ (fs.map fun g => g ω)).map
            (fun g => fun y => weightedExpect μ (f ω) * g y) =
          (sourceDeltaTerms μ fs).map
            (fun g => fun y => weightedExpect μ (f ω) * g ω y) := by
        rw [← ih, List.map_map]
        rfl
      simp only [sourceDeltaTerms, sinkDeltaTerms, List.map_cons]
      change (fun y => (f ω y - weightedExpect μ (f ω)) *
          sinkProduct (fs.map fun g => g ω) y) :: _ =
        (fun y => (f ω y - weightedExpect μ (f ω)) *
          sinkProduct (fs.map fun g => g ω) y) :: _
      rw [hleft, hright]

/-- Evaluating source-parameterized pair terms at `ω` recovers the
    corresponding sink-only pair-term list. -/
private theorem sourcePairTerms_at {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) (ω : Ω) :
    (sourcePairTerms μ fs).map (fun g => g ω) =
      sinkPairTerms μ (fs.map fun f => f ω) := by
  induction fs with
  | nil => simp [sourcePairTerms, sinkPairTerms]
  | cons f fs ih =>
      simp only [sourcePairTerms, List.map_append, List.map_map,
        Function.comp_def]
      change
        (sourceDeltaTerms μ fs).map
            (fun g => fun y =>
              (f ω y - weightedExpect μ (f ω)) * g ω y) ++
          (sourcePairTerms μ fs).map
            (fun g => fun y => weightedExpect μ (f ω) * g ω y) =
        (sinkDeltaTerms μ (fs.map fun g => g ω)).map
            (fun g => fun y =>
              (f ω y - weightedExpect μ (f ω)) * g y) ++
          (sinkPairTerms μ (fs.map fun g => g ω)).map
            (fun g => fun y => weightedExpect μ (f ω) * g y)
      have hdelta :
          (sourceDeltaTerms μ fs).map
              (fun g => fun y =>
                (f ω y - weightedExpect μ (f ω)) * g ω y) =
            (sinkDeltaTerms μ (fs.map fun g => g ω)).map
              (fun g => fun y =>
                (f ω y - weightedExpect μ (f ω)) * g y) := by
        calc
          _ = ((sourceDeltaTerms μ fs).map (fun g => g ω)).map
              (fun g => fun y =>
                (f ω y - weightedExpect μ (f ω)) * g y) := by
                  rw [List.map_map]
                  rfl
          _ = _ := by rw [sourceDeltaTerms_at]
      have hpairs :
          (sourcePairTerms μ fs).map
              (fun g => fun y => weightedExpect μ (f ω) * g ω y) =
            (sinkPairTerms μ (fs.map fun g => g ω)).map
              (fun g => fun y => weightedExpect μ (f ω) * g y) := by
        calc
          _ = ((sourcePairTerms μ fs).map (fun g => g ω)).map
              (fun g => fun y => weightedExpect μ (f ω) * g y) := by
                  rw [List.map_map]
                  rfl
          _ = _ := by rw [ih]
      rw [hdelta, hpairs]

/-- The old-source weighted average of one pair term. -/
noncomputable def weightedSourcePairTerm {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (g : Ω → Y → ℝ) : ℝ :=
  ∑ ω, w ω * weightedExpect μ (g ω)

private theorem weightedSourceTerm_sum {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] [DecidableEq Ω]
    (w : Ω → ℝ) (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) :
    (∑ ω, w ω * weightedExpect μ
      (fun y => sinkKernelSum (fs.map fun f => f ω) y)) =
      (fs.map (weightedSourcePairTerm w μ)).sum := by
  induction fs with
  | nil => simp [weightedExpect, sinkKernelSum]
  | cons f fs ih =>
      have hpoint (ω : Ω) :
          weightedExpect μ
            (fun y => sinkKernelSum ((f :: fs).map fun g => g ω) y) =
          weightedExpect μ (f ω) +
            weightedExpect μ (fun y => sinkKernelSum (fs.map fun g => g ω) y) := by
        have hfun :
            (fun y => sinkKernelSum ((f :: fs).map fun g => g ω) y) =
              (fun y => f ω y + sinkKernelSum (fs.map fun g => g ω) y) := by
          funext y
          simp [sinkKernelSum]
        rw [hfun, weightedExpect_add]
      calc
        (∑ ω, w ω * weightedExpect μ
            (fun y => sinkKernelSum ((f :: fs).map fun g => g ω) y)) =
          ∑ ω, (w ω * weightedExpect μ (f ω) +
            w ω * weightedExpect μ
              (fun y => sinkKernelSum (fs.map fun g => g ω) y)) := by
                apply Finset.sum_congr rfl
                intro ω hω
                rw [hpoint]
                ring
        _ = (∑ ω, w ω * weightedExpect μ (f ω)) +
            ∑ ω, w ω * weightedExpect μ
              (fun y => sinkKernelSum (fs.map fun g => g ω) y) := by
                rw [Finset.sum_add_distrib]
        _ = weightedSourcePairTerm w μ f +
            (fs.map (weightedSourcePairTerm w μ)).sum := by
                rw [weightedSourcePairTerm, ih]
        _ = ((f :: fs).map (weightedSourcePairTerm w μ)).sum := by
                simp [List.map_cons, List.sum_cons]

private theorem weightedSourceMap_sum {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] [DecidableEq Ω]
    (w : Ω → ℝ) (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) :
    (∑ ω, w ω *
      ((fs.map fun g => weightedExpect μ (g ω)).sum)) =
      (fs.map (weightedSourcePairTerm w μ)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        (∑ ω, w ω *
            (weightedExpect μ (f ω) +
              (fs.map fun g => weightedExpect μ (g ω)).sum)) =
            (∑ ω, w ω * weightedExpect μ (f ω)) +
              ∑ ω, w ω * (fs.map fun g => weightedExpect μ (g ω)).sum := by
                calc
                  _ = ∑ ω, (w ω * weightedExpect μ (f ω) +
                      w ω * (fs.map fun g => weightedExpect μ (g ω)).sum) := by
                        apply Finset.sum_congr rfl
                        intro ω hω
                        rw [mul_add]
                  _ = _ := by rw [Finset.sum_add_distrib]
        _ = weightedSourcePairTerm w μ f +
            (fs.map (weightedSourcePairTerm w μ)).sum := by
              rw [weightedSourcePairTerm, ih]
        _ = ((f :: fs).map (weightedSourcePairTerm w μ)).sum := by
              simp [List.map_cons, List.sum_cons]

private theorem sourceDeltaTerms_length {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) :
    (sourceDeltaTerms μ fs).length = fs.length := by
  induction fs with
  | nil => simp [sourceDeltaTerms]
  | cons f fs ih => simp [sourceDeltaTerms, ih]

private theorem list_abs_sum_le_length_mul {xs : List ℝ} {ε : ℝ}
    (hterm : ∀ x, x ∈ xs → |x| ≤ ε) :
    |xs.sum| ≤ (xs.length : ℝ) * ε := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : |x| ≤ ε := hterm x (by simp)
      have htail : |xs.sum| ≤ (xs.length : ℝ) * ε := by
        apply ih
        intro y hy
        exact hterm y (by simp [hy])
      simp only [List.sum_cons, List.length_cons]
      calc
        |x + xs.sum| ≤ |x| + |xs.sum| := abs_add_le _ _
        _ ≤ ε + (xs.length : ℝ) * ε := add_le_add hx htail
        _ = ((xs.length + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- The explicit pair expansion has at most the square of the number of
    incoming factors many terms. -/
theorem sourcePairTerms_length_le_sq {Ω Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) :
    (sourcePairTerms μ fs).length ≤ fs.length ^ 2 := by
  induction fs with
  | nil => simp [sourcePairTerms]
  | cons f fs ih =>
      simp only [sourcePairTerms, List.length_append, List.length_map,
        sourceDeltaTerms_length, List.length_cons]
      nlinarith [ih]

/-- Exact two-step sink splitting. After expectation, every error term has
    two centered factors; this is the algebraic identity used before applying
    the moment estimates. -/
theorem sinkPairError_eq {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (hμ : ∑ y, μ y = 1) (fs : List (Y → ℝ)) :
    weightedExpect μ (sinkProduct fs) - sinkDegreeProduct μ fs =
      sinkPairError μ fs := by
  induction fs with
  | nil => simp [weightedExpect, sinkProduct, sinkDegreeProduct, sinkPairError, hμ]
  | cons f fs ih =>
      simp only [sinkProduct, List.map_cons, List.prod_cons,
        sinkDegreeProduct, sinkPairError]
      let d := weightedExpect μ f
      let t := sinkDegreeProduct μ fs
      change weightedExpect μ (fun y => f y * sinkProduct fs y) - d * t =
        weightedExpect μ (fun y => (f y - d) * (sinkProduct fs y - t)) +
          d * sinkPairError μ fs
      rw [← ih]
      have hmean : weightedExpect μ f = d := rfl
      have hcenter :
          weightedExpect μ (fun y => (f y - d) * (sinkProduct fs y - t)) =
            weightedExpect μ (fun y => f y * sinkProduct fs y) -
              weightedExpect μ f * t - d * weightedExpect μ (sinkProduct fs) +
                d * t := by
        have hex : (fun y => (f y - d) * (sinkProduct fs y - t)) =
            (fun y => f y * sinkProduct fs y - f y * t -
              d * sinkProduct fs y + d * t) := by
          funext y
          ring
        rw [hex, weightedExpect_add, weightedExpect_sub, weightedExpect_sub]
        rw [weightedExpect_mul_right μ f t]
        rw [weightedExpect_mul_left μ (sinkProduct fs) d]
        rw [weightedExpect_const μ hμ (d * t)]
      rw [hcenter, hmean]
      ring

/-- Sink count averaged over an arbitrary finite old-source space. -/
noncomputable def weightedSinkCount {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (fs : List (Ω → Y → ℝ)) : ℝ :=
  ∑ ω, w ω * weightedExpect μ (fun y => sinkProduct (fs.map fun f => f ω) y)

/-- The count obtained by replacing each incoming sink factor by its row mean. -/
noncomputable def weightedSinkSplit {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (fs : List (Ω → Y → ℝ)) : ℝ :=
  ∑ ω, w ω * sinkDegreeProduct μ (fs.map fun f => f ω)

/-- The weighted centered error in the finite sink split. -/
noncomputable def weightedSinkPairError {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (fs : List (Ω → Y → ℝ)) : ℝ :=
  ∑ ω, w ω * sinkPairError μ (fs.map fun f => f ω)

/-- The finite-source centered error is the sum of its explicit pair terms. -/
theorem weightedSinkPairError_eq_source_terms {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] [DecidableEq Ω]
    (w : Ω → ℝ) (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) :
    weightedSinkPairError w μ fs =
      ((sourcePairTerms μ fs).map (weightedSourcePairTerm w μ)).sum := by
  unfold weightedSinkPairError
  have hterms (ω : Ω) :
      ((sinkPairTerms μ (fs.map fun f => f ω)).map (weightedExpect μ)).sum =
        ((sourcePairTerms μ fs).map
          (fun g => weightedExpect μ (g ω))).sum := by
    calc
      _ = (((sourcePairTerms μ fs).map (fun g => g ω)).map
          (weightedExpect μ)).sum := by
            rw [← sourcePairTerms_at]
      _ = _ := by simp [List.map_map, Function.comp_def]
  calc
    (∑ ω, w ω * sinkPairError μ (fs.map fun f => f ω)) =
        ∑ ω, w ω *
          ((sourcePairTerms μ fs).map
            (fun g => weightedExpect μ (g ω))).sum := by
          apply Finset.sum_congr rfl
          intro ω hω
          rw [sinkPairError_eq_terms, hterms]
    _ = ((sourcePairTerms μ fs).map
          (weightedSourcePairTerm w μ)).sum :=
        weightedSourceMap_sum w μ (sourcePairTerms μ fs)

/-- Uniform control of every explicit pair term bounds the total centered
    error by the number of pairs times that term budget. -/
theorem weightedSinkPairError_bound_of_pair_terms {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] [DecidableEq Ω]
    (w : Ω → ℝ) (μ : Y → ℝ) (fs : List (Ω → Y → ℝ)) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hterm : ∀ g ∈ sourcePairTerms μ fs,
      |weightedSourcePairTerm w μ g| ≤ ε) :
    |weightedSinkPairError w μ fs| ≤ (fs.length : ℝ) ^ 2 * ε := by
  rw [weightedSinkPairError_eq_source_terms]
  have hlist : ∀ x ∈
      (sourcePairTerms μ fs).map (weightedSourcePairTerm w μ), |x| ≤ ε := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
    exact hterm g hg
  have hlenNat := sourcePairTerms_length_le_sq μ fs
  have hlen :
      (((sourcePairTerms μ fs).map (weightedSourcePairTerm w μ)).length : ℝ) ≤
        (fs.length : ℝ) ^ 2 := by
    rw [List.length_map]
    exact_mod_cast hlenNat
  calc
    |((sourcePairTerms μ fs).map (weightedSourcePairTerm w μ)).sum| ≤
        (((sourcePairTerms μ fs).map (weightedSourcePairTerm w μ)).length : ℝ) * ε :=
          list_abs_sum_le_length_mul hlist
    _ ≤ (fs.length : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right hlen hε

/-- Exact finite-source form of the two-centered sink decomposition. -/
theorem weightedSink_decomposition {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (hμ : ∑ y, μ y = 1) (fs : List (Ω → Y → ℝ)) :
    weightedSinkCount w μ fs - weightedSinkSplit w μ fs =
      weightedSinkPairError w μ fs := by
  unfold weightedSinkCount weightedSinkSplit weightedSinkPairError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω hω
  calc
    w ω * weightedExpect μ (fun y => sinkProduct (fs.map fun f => f ω) y) -
        w ω * sinkDegreeProduct μ (fs.map fun f => f ω) =
      w ω * (weightedExpect μ (fun y => sinkProduct (fs.map fun f => f ω) y) -
        sinkDegreeProduct μ (fs.map fun f => f ω)) := by ring
    _ = w ω * sinkPairError μ (fs.map fun f => f ω) := by
      rw [sinkPairError_eq μ hμ]

/-- If the row-mean split retains `9/16` of the old mass and the exact
    two-centered error costs at most `1/4`, the actual finite sink count
    retains at least `1/4`. -/
theorem weightedSink_count_step {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] (w : Ω → ℝ) (μ : Y → ℝ)
    (hμ : ∑ y, μ y = 1) (fs : List (Ω → Y → ℝ)) (q : ℝ)
    (hsplit : (9 : ℝ) / 16 * q ≤ weightedSinkSplit w μ fs)
    (herr : |weightedSinkPairError w μ fs| ≤ (1 : ℝ) / 4 * q) :
    (1 : ℝ) / 4 * q ≤ weightedSinkCount w μ fs := by
  have hdecomp := weightedSink_decomposition w μ hμ fs
  have hrec : weightedSinkCount w μ fs =
      weightedSinkSplit w μ fs + weightedSinkPairError w μ fs := by
    linarith
  rw [hrec]
  have herrLower : -(1 : ℝ) / 4 * q ≤ weightedSinkPairError w μ fs := by
    have h := abs_le.mp herr
    linarith
  have hq : 0 ≤ q := by
    nlinarith [abs_nonneg (weightedSinkPairError w μ fs)]
  nlinarith

/-- Pair-term moment estimates imply the sink-count step once their total
    absolute budget is at most one quarter of the old count. -/
theorem weightedSink_count_step_of_pair_terms {Ω Y : Type*}
    [Fintype Ω] [Fintype Y] [DecidableEq Ω]
    (w : Ω → ℝ) (μ : Y → ℝ) (hμ : ∑ y, μ y = 1)
    (fs : List (Ω → Y → ℝ)) (q ε : ℝ)
    (hsplit : (9 : ℝ) / 16 * q ≤ weightedSinkSplit w μ fs)
    (hε : 0 ≤ ε)
    (hbudget : (fs.length : ℝ) ^ 2 * ε ≤ (1 : ℝ) / 4 * q)
    (hterm : ∀ g ∈ sourcePairTerms μ fs,
      |weightedSourcePairTerm w μ g| ≤ ε) :
    (1 : ℝ) / 4 * q ≤ weightedSinkCount w μ fs := by
  have herr := weightedSinkPairError_bound_of_pair_terms w μ fs ε hε hterm
  have herr' : |weightedSinkPairError w μ fs| ≤ (1 : ℝ) / 4 * q :=
    le_trans herr hbudget
  exact weightedSink_count_step w μ hμ fs q hsplit herr'

/-- Finite-kernel version of one sink addition: the row-degree bad-event
    budgets give the `9/16` split, and a bound on the exact centered error
    yields the quarter-count step. -/
theorem finite_kernel_sink_count_step {k : ℕ} {Ω Y : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Y]
    (hk : 0 < k) (w : Ω → ℝ) (μ : Y → ℝ) (δ : ℝ)
    (f : Fin k → Ω → Y → ℝ) (E : Fin k → Finset Ω)
    (d : Fin k → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (htotal : ∑ ω, w ω = 1)
    (hbad : ∀ i, (∑ ω ∈ E i, w ω) ≤ δ)
    (hbudget : (k : ℝ) * δ ≤ 1 / 4)
    (hd : ∀ i ω, 0 ≤ d i ω)
    (hdgood : ∀ ω i, ω ∉ E i →
      1 - 1 / (4 * (k : ℝ)) ≤ d i ω)
    (hμ : ∑ y, μ y = 1)
    (hdmean : ∀ i ω, d i ω = weightedExpect μ (f i ω))
    (herr : |weightedSinkPairError w μ (List.ofFn f)| ≤ (1 : ℝ) / 4) :
    (1 : ℝ) / 4 ≤ weightedSinkCount w μ (List.ofFn f) := by
  have hsplit := sink_split_good_rows_lower hk w E d δ
    hw htotal hbad hbudget hd hdgood
  have hsplit_eq : weightedSinkSplit w μ (List.ofFn f) =
      ∑ ω, w ω * ∏ i : Fin k, d i ω := by
    simp [weightedSinkSplit, sinkDegreeProduct, List.map_ofFn,
      List.prod_ofFn, hdmean]
  have hsplit' : (9 : ℝ) / 16 * 1 ≤
      weightedSinkSplit w μ (List.ofFn f) := by
    rw [hsplit_eq]
    simpa using hsplit
  have hstep := weightedSink_count_step w μ hμ (List.ofFn f) 1 hsplit'
    (by simpa using herr)
  simpa using hstep

/-- The finite-kernel count step follows from a per-term error budget whose
    product with `k²` is at most `1/4`. -/
theorem finite_kernel_sink_count_step_of_pair_terms {k : ℕ} {Ω Y : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Y]
    (hk : 0 < k) (w : Ω → ℝ) (μ : Y → ℝ) (δ : ℝ)
    (f : Fin k → Ω → Y → ℝ) (E : Fin k → Finset Ω)
    (d : Fin k → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (htotal : ∑ ω, w ω = 1)
    (hbad : ∀ i, (∑ ω ∈ E i, w ω) ≤ δ)
    (hbudget : (k : ℝ) * δ ≤ 1 / 4)
    (hd : ∀ i ω, 0 ≤ d i ω)
    (hdgood : ∀ ω i, ω ∉ E i →
      1 - 1 / (4 * (k : ℝ)) ≤ d i ω)
    (hμ : ∑ y, μ y = 1)
    (hdmean : ∀ i ω, d i ω = weightedExpect μ (f i ω))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hpairBudget : (k : ℝ) ^ 2 * ε ≤ (1 : ℝ) / 4)
    (hpair : ∀ g ∈ sourcePairTerms μ (List.ofFn f),
      |weightedSourcePairTerm w μ g| ≤ ε) :
    (1 : ℝ) / 4 ≤ weightedSinkCount w μ (List.ofFn f) := by
  have hlen : (List.ofFn f).length = k := by simp
  have hsplit := sink_split_good_rows_lower hk w E d δ
    hw htotal hbad hbudget hd hdgood
  have hsplit_eq : weightedSinkSplit w μ (List.ofFn f) =
      ∑ ω, w ω * ∏ i : Fin k, d i ω := by
    simp [weightedSinkSplit, sinkDegreeProduct, List.map_ofFn,
      List.prod_ofFn, hdmean]
  have hsplit' : (9 : ℝ) / 16 * 1 ≤
      weightedSinkSplit w μ (List.ofFn f) := by
    rw [hsplit_eq]
    simpa using hsplit
  have htermBudget :
      ((List.ofFn f).length : ℝ) ^ 2 * ε ≤ (1 : ℝ) / 4 * 1 := by
    simpa [hlen] using hpairBudget
  have hstep := weightedSink_count_step_of_pair_terms w μ hμ
    (List.ofFn f) 1 ε hsplit' hε htermBudget hpair
  simpa using hstep

/-- The split contribution minus an error of at most one quarter leaves a
    quarter of the old count. -/
theorem sink_split_count_step (q split err : ℝ)
    (hsplit : (9 : ℝ) / 16 * q ≤ split)
    (herr : |err| ≤ (1 : ℝ) / 4 * q) :
    (1 : ℝ) / 4 * q ≤ split + err := by
  have herrLower : -(1 : ℝ) / 4 * q ≤ err := by
    have h := abs_le.mp herr
    linarith
  have hq : 0 ≤ q := by nlinarith [abs_nonneg err]
  nlinarith

/-- The natural-number iteration of the one-step quarter-count inequality. -/
theorem count_from_quarter_steps (count : ℕ → ℝ)
    (hbase : count 1 = 1)
    (hstep : ∀ n, 1 ≤ n → (1 : ℝ) / 4 * count n ≤ count (n + 1)) :
    ∀ n, 1 ≤ n → ((1 : ℝ) / 4)^(n - 1) ≤ count n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      cases n with
      | zero => simp [hbase]
      | succ j =>
          have hprevRaw := ih (by omega)
          have hexpPrev : Nat.succ j - 1 = j := by omega
          have hprev : ((1 : ℝ) / 4)^j ≤ count (j + 1) := by
            simpa [hexpPrev] using hprevRaw
          have hstep' : (1 : ℝ) / 4 * count (j + 1) ≤ count (j + 2) := by
            simpa [show j + 2 = (j + 1) + 1 by omega] using
              hstep (j + 1) (by omega)
          have hexp : Nat.succ j + 1 - 1 = j + 1 := by omega
          rw [hexp]
          calc
            ((1 : ℝ) / 4)^(j + 1) =
                (1 : ℝ) / 4 * ((1 : ℝ) / 4)^j := by rw [pow_succ]; ring
            _ ≤ (1 : ℝ) / 4 * count (j + 1) :=
              mul_le_mul_of_nonneg_left hprev (by norm_num)
            _ ≤ count (j + 2) := hstep'

/-- A base count of one and the previous one-step estimates imply the
    `4^{-(j-1)}` lower count used in the graph-count induction. -/
theorem normalized_count_lower_from_steps (count split err : ℕ → ℝ)
    (hbase : count 1 = 1)
    (hsplit : ∀ n, 1 ≤ n → (9 : ℝ) / 16 * count n ≤ split n)
    (herr : ∀ n, 1 ≤ n → |err n| ≤ (1 : ℝ) / 4 * count n)
    (hrec : ∀ n, 1 ≤ n → count (n + 1) = split n + err n) :
    ∀ n, 1 ≤ n → ((1 : ℝ) / 4)^(n - 1) ≤ count n := by
  apply count_from_quarter_steps count hbase
  intro n hn
  have hstep := sink_split_count_step (count n) (split n) (err n)
    (hsplit n hn) (herr n hn)
  rw [hrec n hn]
  exact hstep

end Erdos787Analytic
