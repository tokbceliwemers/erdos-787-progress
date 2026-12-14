import Erdos787Analytic.GraphCount

public section

namespace Erdos787Analytic

noncomputable def conditionedPairSummand
    {X X' Y Z : Type*} [Fintype Y]
    (J : X → Y → ℝ) (K : X' → Y → ℝ) (U : Z → Y → ℝ)
    (x : X) (x' : X') (z : Z) : ℝ :=
  weightedExpect (uniformWeight (Ω := Y))
    (fun y => J x y * K x' y * U z y)

/-- A Pth power of the sink average is the average over P independently
resampled sink copies. -/
theorem conditionedPairSummand_pow_eq_sink_copies
    {X X' Y Z : Type*} [Fintype Y] [DecidableEq Y]
    (P : ℕ) (J : X → Y → ℝ) (K : X' → Y → ℝ) (U : Z → Y → ℝ)
    (x : X) (x' : X') (z : Z) :
    conditionedPairSummand J K U x x' z ^ P =
      weightedExpect
        (fun ys : Fin P → Y =>
          ∏ a : Fin P, uniformWeight (Ω := Y) (ys a))
        (fun ys =>
          ∏ a : Fin P, J x (ys a) * K x' (ys a) * U z (ys a)) := by
  simpa [conditionedPairSummand] using
    (weightedExpect_independent_copies P (uniformWeight (Ω := Y))
      (fun y => J x y * K x' y * U z y)).symm

/-- Exact mixed-moment identity for one two-centred summand. The k source
blocks and their P sink copies are resampled independently, while z (the
uncentred-source environment) is shared across all blocks. -/
theorem conditionedPair_mixed_moment_identity
    {X X' Y Z : Type*} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq X'] [DecidableEq Y]
    (k P : ℕ) (J : X → Y → ℝ) (K : X' → Y → ℝ)
    (U : Z → Y → ℝ) :
    weightedExpect (uniformWeight (Ω := Z))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx => conditionedPairSummand J K U xx.1 xx.2 z ^ P)) ^ k) =
    weightedExpect (uniformWeight (Ω := Z))
      (fun z =>
        weightedExpect
          (fun xs : Fin k → X × X' =>
            ∏ b : Fin k, uniformWeight (Ω := X × X') (xs b))
          (fun xs =>
            weightedExpect
              (fun ys : Fin k → Fin P → Y =>
                ∏ b : Fin k,
                  ∏ a : Fin P, uniformWeight (Ω := Y) (ys b a))
              (fun ys =>
                ∏ b : Fin k, ∏ a : Fin P,
                  J (xs b).1 (ys b a) *
                  K (xs b).2 (ys b a) *
                  U z (ys b a)))) := by
  classical
  apply congrArg (weightedExpect (uniformWeight (Ω := Z)))
  funext z
  rw [← weightedExpect_independent_copies k
    (uniformWeight (Ω := X × X'))
    (fun xx => conditionedPairSummand J K U xx.1 xx.2 z ^ P)]
  simp_rw [conditionedPairSummand_pow_eq_sink_copies]
  apply congrArg (weightedExpect (fun xs : Fin k → X × X' =>
    ∏ b : Fin k, uniformWeight (Ω := X × X') (xs b)))
  funext xs
  change (∏ b : Fin k, weightedExpect
      (fun ys : Fin P → Y =>
        ∏ a : Fin P, uniformWeight (Ω := Y) (ys a))
      (fun ys => ∏ a : Fin P,
        J (xs b).1 (ys a) * K (xs b).2 (ys a) * U z (ys a))) =
    weightedExpect
      (fun ys : Fin k → Fin P → Y =>
        ∏ b : Fin k, ∏ a : Fin P, uniformWeight (Ω := Y) (ys b a))
      (fun ys => ∏ b : Fin k, ∏ a : Fin P,
        J (xs b).1 (ys b a) * K (xs b).2 (ys b a) * U z (ys b a))
  exact (weightedExpect_product
    (fun ys : Fin P → Y =>
      ∏ a : Fin P, uniformWeight (Ω := Y) (ys a))
    (fun b ys => ∏ a : Fin P,
      J (xs b).1 (ys a) * K (xs b).2 (ys a) * U z (ys a))).symm

/-- Probability-weighted AM--GM in normalized form: if each nonnegative
factor has mean one, then the mean of their product with exponents whose
sum is at most one is at most one. The unused exponent is assigned to a
dummy factor equal to one. -/
theorem finite_probability_normalized_geom_holder
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμsum : ∑ ω, μ ω = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i ≤ 1)
    (g : ι → Ω → ℝ) (hg : ∀ i ω, 0 ≤ g i ω)
    (hmean : ∀ i, ∑ ω, μ ω * g i ω = 1) :
    ∑ ω, μ ω * ∏ i : ι, g i ω ^ q i ≤ 1 := by
  classical
  let w : Option (ι) → ℝ := fun j =>
    match j with
    | none => 1 - ∑ i, q i
    | some i => q i
  let z : Ω → Option (ι) → ℝ := fun ω j =>
    match j with
    | none => 1
    | some i => g i ω
  have hw (j : Option (ι)) : 0 ≤ w j := by
    cases j with
    | none => dsimp [w]; linarith [hqsum]
    | some i => exact hq i
  have hw_sum : ∑ j : Option (ι), w j = 1 := by
    simp [w]
  have hz (ω : Ω) (j : Option (ι)) : 0 ≤ z ω j := by
    cases j with
    | none => simp [z]
    | some i => exact hg i ω
  have hpoint (ω : Ω) :
      (∏ j : Option (ι), z ω j ^ w j) ≤
        ∑ j : Option (ι), w j * z ω j := by
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ w (z ω)
      (fun j hj => hw j) hw_sum (fun j hj => hz ω j)
  have hpoint' (ω : Ω) :
      (∏ i : ι, g i ω ^ q i) ≤
        (1 - ∑ i, q i) + ∑ i : ι, q i * g i ω := by
    simpa [w, z] using hpoint ω
  calc
    ∑ ω, μ ω * ∏ i : ι, g i ω ^ q i ≤
        ∑ ω, μ ω * ((1 - ∑ i, q i) + ∑ i : ι, q i * g i ω) := by
      apply Finset.sum_le_sum
      intro ω hω
      exact mul_le_mul_of_nonneg_left (hpoint' ω) (hμ ω)
    _ = (∑ ω, μ ω) * (1 - ∑ i, q i) +
        ∑ i : ι, q i * (∑ ω, μ ω * g i ω) := by
      have hconst :
          (∑ ω, μ ω * (1 - ∑ i, q i)) =
            (∑ ω, μ ω) * (1 - ∑ i, q i) := by
        rw [← Finset.sum_mul]
      have hvar :
          (∑ ω, μ ω * (∑ i : ι, q i * g i ω)) =
            ∑ i : ι, q i * (∑ ω, μ ω * g i ω) := by
        calc
          (∑ ω, μ ω * (∑ i : ι, q i * g i ω)) =
              ∑ ω, ∑ i : ι, μ ω * (q i * g i ω) := by
                apply Finset.sum_congr rfl
                intro ω hω
                rw [Finset.mul_sum]
          _ = ∑ i : ι, ∑ ω, μ ω * (q i * g i ω) := by
                rw [Finset.sum_comm]
          _ = ∑ i : ι, q i * (∑ ω, μ ω * g i ω) := by
                apply Finset.sum_congr rfl
                intro i hi
                calc
                  (∑ ω, μ ω * (q i * g i ω)) =
                      ∑ ω, q i * (μ ω * g i ω) := by
                        apply Finset.sum_congr rfl
                        intro ω hω
                        ring_nf
                  _ = q i * (∑ ω, μ ω * g i ω) := by
                        rw [Finset.mul_sum]
      calc
        (∑ ω, μ ω * (1 - ∑ i, q i + ∑ i : ι, q i * g i ω)) =
            (∑ ω, μ ω * (1 - ∑ i, q i)) +
              ∑ ω, μ ω * (∑ i : ι, q i * g i ω) := by
                simp_rw [mul_add, Finset.sum_add_distrib]
        _ = _ := by rw [hconst, hvar]
    _ = 1 := by
      rw [hμsum]
      simp_rw [hmean]
      ring_nf

/-- Finite generalized Hölder for nonnegative real-valued factors on a
probability mass. This positive-moment form is the normalized AM--GM
argument, with the complementary exponent placed on a unit dummy factor. -/
theorem finite_probability_holder_many_of_moments_pos
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμsum : ∑ ω, μ ω = 1)
    (f : ι → Ω → ℝ) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i)
    (hrecip : ∑ i : ι, 1 / p i ≤ 1)
    (hf : ∀ i ω, 0 ≤ f i ω)
    (hmom : ∀ i, 0 < ∑ ω, μ ω * f i ω ^ p i) :
    ∑ ω, μ ω * ∏ i : ι, f i ω ≤
      ∏ i : ι, (∑ ω, μ ω * f i ω ^ p i) ^ (1 / p i) := by
  classical
  let M : ι → ℝ := fun i => ∑ ω, μ ω * f i ω ^ p i
  let g : ι → Ω → ℝ := fun i ω => f i ω ^ p i / M i
  have hq (i : ι) : 0 ≤ 1 / p i :=
    div_nonneg (by norm_num) (le_of_lt (hp i))
  have hmean (i : ι) : ∑ ω, μ ω * g i ω = 1 := by
    have hdiv :
        (∑ ω, μ ω * (f i ω ^ p i / M i)) =
          (∑ ω, μ ω * f i ω ^ p i) / M i := by
      calc
        (∑ ω, μ ω * (f i ω ^ p i / M i)) =
            ∑ ω, (μ ω * f i ω ^ p i) / M i := by
              apply Finset.sum_congr rfl
              intro ω hω
              ring_nf
        _ = (∑ ω, μ ω * f i ω ^ p i) / M i := by
              rw [Finset.sum_div]
    change (∑ ω, μ ω * (f i ω ^ p i / M i)) = 1
    rw [hdiv]
    dsimp [M]
    exact div_self (ne_of_gt (hmom i))
  have hg (i : ι) (ω : Ω) : 0 ≤ g i ω := by
    dsimp [g]
    exact div_nonneg (Real.rpow_nonneg (hf i ω) _) (le_of_lt (hmom i))
  have hnorm := finite_probability_normalized_geom_holder μ hμ hμsum
    (fun i => 1 / p i) hq hrecip g hg hmean
  let denom : ℝ := ∏ i : ι, M i ^ (1 / p i)
  have hdenom : 0 < denom := by
    dsimp [denom]
    apply Finset.prod_pos
    intro i hi
    exact Real.rpow_pos_of_pos (hmom i) _
  have hroot (i : ι) (ω : Ω) :
      g i ω ^ (1 / p i) = f i ω / M i ^ (1 / p i) := by
    dsimp [g]
    calc
      (f i ω ^ p i / M i) ^ (1 / p i) =
          (f i ω ^ p i) ^ (1 / p i) / M i ^ (1 / p i) :=
        Real.div_rpow (Real.rpow_nonneg (hf i ω) _) (le_of_lt (hmom i)) _
      _ = f i ω ^ (p i * (1 / p i)) / M i ^ (1 / p i) := by
        rw [← Real.rpow_mul (hf i ω) (p i) (1 / p i)]
      _ = f i ω / M i ^ (1 / p i) := by
        have hpq : p i * (1 / p i) = 1 := by
          field_simp [ne_of_gt (hp i)]
        rw [hpq, Real.rpow_one]
  have hprod (ω : Ω) :
      (∏ i : ι, g i ω ^ (1 / p i)) =
        (∏ i : ι, f i ω) / denom := by
    calc
      (∏ i : ι, g i ω ^ (1 / p i)) =
          ∏ i : ι, f i ω / M i ^ (1 / p i) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact hroot i ω
      _ = (∏ i : ι, f i ω) / denom := by
            rw [Finset.prod_div_distrib]
  have hnorm' :
      (∑ ω, μ ω * ((∏ i : ι, f i ω) / denom)) ≤ 1 := by
    calc
      (∑ ω, μ ω * ((∏ i : ι, f i ω) / denom)) =
          ∑ ω, μ ω * ∏ i : ι, g i ω ^ (1 / p i) := by
            apply Finset.sum_congr rfl
            intro ω hω
            rw [hprod]
      _ ≤ 1 := by simpa using hnorm
  have hdiv :
      (∑ ω, μ ω * (∏ i : ι, f i ω)) / denom ≤ 1 := by
    calc
      (∑ ω, μ ω * (∏ i : ι, f i ω)) / denom =
          ∑ ω, μ ω * ((∏ i : ι, f i ω) / denom) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro ω hω
            ring_nf
      _ ≤ 1 := hnorm'
  have hmul := (div_le_iff₀ hdenom).mp hdiv
  simpa [denom, M] using hmul

/-- Generalized finite Hölder with zero moments included. A zero moment forces
the corresponding factor to vanish wherever the probability mass is positive,
so both sides are exactly zero in that case. -/
theorem finite_probability_holder_many
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμsum : ∑ ω, μ ω = 1)
    (f : ι → Ω → ℝ) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i)
    (hrecip : ∑ i : ι, 1 / p i ≤ 1)
    (hf : ∀ i ω, 0 ≤ f i ω) :
    ∑ ω, μ ω * ∏ i : ι, f i ω ≤
      ∏ i : ι, (∑ ω, μ ω * f i ω ^ p i) ^ (1 / p i) := by
  classical
  let M : ι → ℝ := fun i => ∑ ω, μ ω * f i ω ^ p i
  have hM_nonneg (i : ι) : 0 ≤ M i := by
    apply Finset.sum_nonneg
    intro ω hω
    exact mul_nonneg (hμ ω) (Real.rpow_nonneg (hf i ω) _)
  by_cases hMpos : ∀ i : ι, 0 < M i
  · apply finite_probability_holder_many_of_moments_pos
      μ hμ hμsum f p hp hrecip hf ?_
    intro i
    simpa [M] using hMpos i
  · push Not at hMpos
    obtain ⟨i, hi⟩ := hMpos
    have hMzero : M i = 0 := le_antisymm hi (hM_nonneg i)
    have hterm_nonneg (ω : Ω) : 0 ≤ μ ω * f i ω ^ p i :=
      mul_nonneg (hμ ω) (Real.rpow_nonneg (hf i ω) _)
    have hterm_zero (ω : Ω) : μ ω * f i ω ^ p i = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun ω => μ ω * f i ω ^ p i)
        (fun ω hω => hterm_nonneg ω)).mp (by simpa [M] using hMzero)
      exact hz ω (Finset.mem_univ ω)
    have hfi_zero (ω : Ω) (hμpos : 0 < μ ω) : f i ω = 0 := by
      by_contra hne
      have hfi_pos : 0 < f i ω := lt_of_le_of_ne (hf i ω) (Ne.symm hne)
      have hpow_pos : 0 < f i ω ^ p i := Real.rpow_pos_of_pos hfi_pos _
      have hmul_pos := mul_pos hμpos hpow_pos
      rw [hterm_zero ω] at hmul_pos
      exact (lt_irrefl 0) hmul_pos
    have hLzero : (∑ ω, μ ω * ∏ j : ι, f j ω) = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      by_cases hμzero : μ ω = 0
      · simp [hμzero]
      · have hμpos : 0 < μ ω := lt_of_le_of_ne (hμ ω) (Ne.symm hμzero)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hfi_zero ω hμpos)]
        simp
    have hRzero :
        (∏ j : ι, (∑ ω, μ ω * f j ω ^ p j) ^ (1 / p j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change M i ^ (1 / p i) = 0
      rw [hMzero]
      exact Real.zero_rpow (ne_of_gt (div_pos one_pos (hp i)))
    rw [hLzero, hRzero]

/-- Signed finite Hölder follows by the triangle inequality and applying the
nonnegative theorem to pointwise absolute values. -/
theorem finite_probability_holder_many_signed
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμsum : ∑ ω, μ ω = 1)
    (f : ι → Ω → ℝ) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i)
    (hrecip : ∑ i : ι, 1 / p i ≤ 1) :
    |∑ ω, μ ω * ∏ i : ι, f i ω| ≤
      ∏ i : ι, (∑ ω, μ ω * |f i ω| ^ p i) ^ (1 / p i) := by
  have hnonneg := finite_probability_holder_many μ hμ hμsum
    (fun i ω => |f i ω|) p hp hrecip (fun i ω => abs_nonneg (f i ω))
  calc
    |∑ ω, μ ω * ∏ i : ι, f i ω| ≤
        ∑ ω, |μ ω * ∏ i : ι, f i ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, μ ω * ∏ i : ι, |f i ω| := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [abs_mul, abs_of_nonneg (hμ ω), Finset.abs_prod]
    _ ≤ ∏ i : ι, (∑ ω, μ ω * |f i ω| ^ p i) ^ (1 / p i) := hnonneg

/-- The graph-pair exponent profile: two centered factors use `s` and all
remaining (shared-source) factors use `R`. The displayed moment factors are
the explicit inputs that must be bounded from the U2/U4 and G tests. -/
theorem conditionedPair_two_centered_shared_holder
    {Ω : Type*} [Fintype Ω] (m : ℕ)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμsum : ∑ ω, μ ω = 1)
    (V : (Fin 2 ⊕ Fin m) → Ω → ℝ) (s R : ℝ)
    (hs : 0 < s) (hR : 0 < R)
    (hbudget : 2 / s + (m : ℝ) / R ≤ 1) :
    |∑ ω, μ ω * ∏ i : Fin 2 ⊕ Fin m, V i ω| ≤
      (∏ i : Fin 2,
        (∑ ω, μ ω * |V (Sum.inl i) ω| ^ s) ^ (1 / s)) *
      (∏ i : Fin m,
        (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R)) := by
  classical
  let p : (Fin 2 ⊕ Fin m) → ℝ := Sum.elim (fun _ => s) (fun _ => R)
  have hp (i : Fin 2 ⊕ Fin m) : 0 < p i := by
    cases i with
    | inl j => exact hs
    | inr j => exact hR
  have hrecip : ∑ i : Fin 2 ⊕ Fin m, 1 / p i ≤ 1 := by
    simpa [p, Fintype.sum_sum_type, div_eq_mul_inv] using hbudget
  have h := finite_probability_holder_many_signed
    μ hμ hμsum V p hp hrecip
  simpa [p, Fintype.prod_sum_type] using h

/-- Aggregate the two-centered/shared-factor Hölder bound once the individual
moment caps have been supplied by the graph tests. -/
theorem conditionedPair_two_centered_shared_holder_of_caps
    {Ω : Type*} [Fintype Ω] (m : ℕ)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμsum : ∑ ω, μ ω = 1)
    (V : (Fin 2 ⊕ Fin m) → Ω → ℝ) (s R C G : ℝ)
    (hs : 0 < s) (hR : 0 < R)
    (hbudget : 2 / s + (m : ℝ) / R ≤ 1)
    (hcenter : ∀ i : Fin 2,
      (∑ ω, μ ω * |V (Sum.inl i) ω| ^ s) ^ (1 / s) ≤ C)
    (hshared : ∀ i : Fin m,
      (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R) ≤ G) :
    |∑ ω, μ ω * ∏ i : Fin 2 ⊕ Fin m, V i ω| ≤ C ^ 2 * G ^ m := by
  have h := conditionedPair_two_centered_shared_holder
    m μ hμ hμsum V s R hs hR hbudget
  have hcenterProd :
      (∏ i : Fin 2,
        (∑ ω, μ ω * |V (Sum.inl i) ω| ^ s) ^ (1 / s)) ≤ C ^ 2 := by
    calc
      (∏ i : Fin 2,
          (∑ ω, μ ω * |V (Sum.inl i) ω| ^ s) ^ (1 / s)) ≤
          ∏ _i : Fin 2, C := by
            apply Finset.prod_le_prod₀
            · intro i hi
              apply Real.rpow_nonneg
              apply Finset.sum_nonneg
              intro ω hω
              exact mul_nonneg (hμ ω)
                (Real.rpow_nonneg (abs_nonneg (V (Sum.inl i) ω)) _)
            · intro i hi
              exact hcenter i
      _ = C ^ 2 := by simp
  have hsharedProd :
      (∏ i : Fin m,
        (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R)) ≤
          ∏ _i : Fin m, G := by
    calc
      (∏ i : Fin m,
          (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R)) ≤
          ∏ _i : Fin m, G := by
            apply Finset.prod_le_prod₀
            · intro i hi
              apply Real.rpow_nonneg
              apply Finset.sum_nonneg
              intro ω hω
              exact mul_nonneg (hμ ω)
                (Real.rpow_nonneg (abs_nonneg (V (Sum.inr i) ω)) _)
            · intro i hi
              exact hshared i
      _ = ∏ _i : Fin m, G := by simp
  have hsharedNonneg : 0 ≤
      ∏ i : Fin m, (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R) := by
    apply Finset.prod_nonneg
    intro i hi
    apply Real.rpow_nonneg
    apply Finset.sum_nonneg
    intro ω hω
    exact mul_nonneg (hμ ω)
      (Real.rpow_nonneg (abs_nonneg (V (Sum.inr i) ω)) _)
  calc
    |∑ ω, μ ω * ∏ i : Fin 2 ⊕ Fin m, V i ω| ≤
        (∏ i : Fin 2,
          (∑ ω, μ ω * |V (Sum.inl i) ω| ^ s) ^ (1 / s)) *
        (∏ i : Fin m,
          (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R)) := h
    _ ≤ C ^ 2 *
        (∏ i : Fin m,
          (∑ ω, μ ω * |V (Sum.inr i) ω| ^ R) ^ (1 / R)) :=
        mul_le_mul_of_nonneg_right hcenterProd hsharedNonneg
    _ ≤ C ^ 2 * (∏ i : Fin m, G) :=
        mul_le_mul_of_nonneg_left hsharedProd (sq_nonneg C)
    _ = C ^ 2 * G ^ m := by simp

/-- Tensor expectation for a dependent finite product of source spaces. -/
theorem weightedExpect_pi_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Fintype (X i)]
    (μ f : ∀ i, X i → ℝ) :
    weightedExpect (fun xs : ∀ i, X i => ∏ i, μ i (xs i))
      (fun xs => ∏ i, f i (xs i)) =
        ∏ i, weightedExpect (μ i) (f i) := by
  classical
  unfold weightedExpect
  calc
    (∑ xs : ∀ i, X i, (∏ i, μ i (xs i)) * (∏ i, f i (xs i))) =
        ∑ xs : ∀ i, X i, ∏ i, (μ i (xs i) * f i (xs i)) := by
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x : X i, μ i x * f i x := by
          symm
          exact Fintype.prod_sum (fun i x => μ i x * f i x)
    _ = ∏ i, weightedExpect (μ i) (f i) := by
          simp [weightedExpect]

/-- Uniform measure on a dependent finite product is the product of the
coordinate uniform measures. -/
theorem uniformWeight_pi_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] (xs : ∀ i, X i) :
    uniformWeight (Ω := ∀ i, X i) xs =
      ∏ i, uniformWeight (Ω := X i) (xs i) := by
  classical
  simp [uniformWeight, Fintype.card_pi, Nat.cast_prod, div_eq_mul_inv]

/-- Uniform product weights factor even when the two finite spaces differ. -/
theorem uniformWeight_prod_eq_hetero {X X' : Type*}
    [Fintype X] [Fintype X'] (x : X) (x' : X') :
    uniformWeight (Ω := X × X') (x, x') =
      uniformWeight (Ω := X) x * uniformWeight (Ω := X') x' := by
  simp [uniformWeight, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv]
  ring

/-- Swapping two finite expectations is finite Fubini. -/
theorem weightedExpect_swap {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :
    weightedExpect μ (fun x => weightedExpect ν (f x)) =
      weightedExpect ν (fun y => weightedExpect μ (fun x => f x y)) := by
  classical
  unfold weightedExpect
  change (∑ x : X, μ x * ∑ y : Y, ν y * f x y) =
    ∑ y : Y, ν y * ∑ x : X, μ x * f x y
  calc
    (∑ x : X, μ x * ∑ y : Y, ν y * f x y) =
        ∑ x : X, ∑ y : Y, μ x * (ν y * f x y) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
    _ = ∑ y : Y, ∑ x : X, ν y * (μ x * f x y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = ∑ y : Y, ν y * ∑ x : X, μ x * f x y := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mul_sum]

/-- Independent finite source coordinates factor under product weights. -/
theorem weightedExpect_pair_factor {X Z : Type*} [Fintype X] [Fintype Z]
    (μ : X → ℝ) (ν : Z → ℝ) (f : X → ℝ) (g : Z → ℝ) :
    weightedExpect (fun xz : X × Z => μ xz.1 * ν xz.2)
      (fun xz => f xz.1 * g xz.2) =
        weightedExpect μ f * weightedExpect ν g := by
  classical
  unfold weightedExpect
  rw [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ z, μ x * ν z * (f x * g z)) =
        (∑ x, μ x * f x) * (∑ z, ν z * g z) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z hz
          ring
    _ = weightedExpect μ f * weightedExpect ν g := by
          simp [weightedExpect]

/-- Pulling a constant factor through a finite expectation. -/
theorem weightedExpect_mul_right_const {X : Type*} [Fintype X]
    (μ : X → ℝ) (f : X → ℝ) (c : ℝ) :
    weightedExpect μ (fun x => f x * c) = weightedExpect μ f * c := by
  unfold weightedExpect
  calc
    (∑ x, μ x * (f x * c)) = ∑ x, (μ x * f x) * c := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x, μ x * f x) * c := (Finset.sum_mul ..).symm

/-- Pulling a constant factor through a finite expectation on the left. -/
theorem weightedExpect_mul_left_const {X : Type*} [Fintype X]
    (μ : X → ℝ) (c : ℝ) (f : X → ℝ) :
    weightedExpect μ (fun x => c * f x) = c * weightedExpect μ f := by
  calc
    weightedExpect μ (fun x => c * f x) =
        weightedExpect μ (fun x => f x * c) := by
          apply congrArg (weightedExpect μ)
          funext x
          ring
    _ = weightedExpect μ f * c := weightedExpect_mul_right_const μ f c
    _ = c * weightedExpect μ f := by ring

/-- Flatten a nested `k`-by-`P` sink array in row-major order. -/
def conditionedSinkFlattenEquiv (k P : ℕ) (Y : Type*) :
    (Fin k → Fin P → Y) ≃ (Fin (k * P) → Y) where
  toFun ys i := ys (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun ys b a := ys (finProdFinEquiv (b, a))
  left_inv ys := by
    funext b a
    exact congrArg (fun q : Fin k × Fin P => ys q.1 q.2)
      (finProdFinEquiv.symm_apply_apply (b, a))
  right_inv ys := by
    funext i
    exact congrArg ys (finProdFinEquiv.apply_symm_apply i)

/-- The product of two centered source blocks, one for each centered edge. -/
noncomputable def conditionedCenteredArrayFactor
    {X Y : Type*} [Fintype X]
    (k P : ℕ) (J : X → Y → ℝ)
    (ys : Fin k → Fin P → Y) : ℝ :=
  ∏ b : Fin k,
    centeredKernelBlock (uniformWeight (Ω := X)) J (ys b)

/-- One shared (uncentred) source factor on the full nested sink array. -/
noncomputable def conditionedSharedArrayFactor
    {X Y : Type*} [Fintype X]
    (k P : ℕ) (K : X → Y → ℝ)
    (ys : Fin k → Fin P → Y) : ℝ :=
  weightedExpect (uniformWeight (Ω := X))
    (fun x => ∏ b : Fin k, ∏ a : Fin P, K x (ys b a))

/-- The actual Hölder factors on a nested sink array: two centered factors
and one factor for each shared old source. -/
noncomputable def conditionedPairActualV
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    (J : X → Y → ℝ) (J' : X' → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ) (k P : ℕ)
    (i : Fin 2 ⊕ Fin m) (ys : Fin k → Fin P → Y) : ℝ :=
  match i with
  | Sum.inl j => if j.val = 0 then
      conditionedCenteredArrayFactor k P J ys
    else conditionedCenteredArrayFactor k P J' ys
  | Sum.inr h => conditionedSharedArrayFactor k P (K h) ys

/-- Their product is the integrand in the source-factored mixed moment. -/
theorem conditionedPairActualV_prod
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    (J : X → Y → ℝ) (J' : X' → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ) (k P : ℕ)
    (ys : Fin k → Fin P → Y) :
    (∏ i : Fin 2 ⊕ Fin m,
      conditionedPairActualV Z J J' K k P i ys) =
      conditionedCenteredArrayFactor k P J ys *
        conditionedCenteredArrayFactor k P J' ys *
          ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp [conditionedPairActualV]

/-- Raising a normalized moment-root bound to an integer power. -/
theorem real_rpow_scale_cap {A C s : ℝ} (n : ℕ)
    (hA : 0 ≤ A) (hs : 0 < s) (hn : 0 < n)
    (hroot : A ^ (1 / (s * (n : ℝ))) ≤ C) :
    A ^ (1 / s) ≤ C ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : (1 / (s * (n : ℝ))) * (n : ℝ) = 1 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hnR]
  calc
    A ^ (1 / s) = A ^ ((1 / (s * (n : ℝ))) * (n : ℝ)) := by
      congr 1
      exact hexp.symm
    _ = (A ^ (1 / (s * (n : ℝ)))) ^ (n : ℝ) :=
      Real.rpow_mul hA _ _
    _ ≤ C ^ (n : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hA _) hroot (by positivity)
    _ = C ^ n := by rw [Real.rpow_natCast]

/-- The `n`th-root of an `n`th power of a nonnegative real is the real. -/
theorem real_rpow_nat_root {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (hn : 0 < n) :
    (A ^ n) ^ (1 / (n : ℝ)) = A := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (A ^ n) ^ (1 / (n : ℝ)) =
        (A ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast]
    _ = A ^ ((n : ℝ) * (1 / (n : ℝ))) :=
      (Real.rpow_mul hA _ _).symm
    _ = A := by
      rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp]
      rw [Real.rpow_one]

/-- Independence of the `k` sink blocks gives the exact centered moment
power identity, for every real exponent. -/
theorem conditionedCenteredArrayFactor_moment_power
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k P : ℕ) (J : X → Y → ℝ) (s : ℝ) :
    weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
        (fun ys => |conditionedCenteredArrayFactor k P J ys| ^ s) =
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys =>
          |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)) ^ k := by
  classical
  unfold weightedExpect conditionedCenteredArrayFactor
  calc
    (∑ ys : Fin k → Fin P → Y,
        uniformWeight (Ω := Fin k → Fin P → Y) ys *
          |∏ b : Fin k,
            centeredKernelBlock (uniformWeight (Ω := X)) J (ys b)| ^ s) =
      weightedExpect
        (fun ys : Fin k → (Fin P → Y) =>
          ∏ b : Fin k, uniformWeight (Ω := Fin P → Y) (ys b))
        (fun ys => ∏ b : Fin k,
          |centeredKernelBlock (uniformWeight (Ω := X)) J (ys b)| ^ s) := by
        apply Finset.sum_congr rfl
        intro ys hys
        rw [uniformWeight_fin_fun_eq_prod]
        congr 2
        rw [Finset.abs_prod]
        symm
        exact Real.finsetProd_rpow Finset.univ
          (fun b => |centeredKernelBlock (uniformWeight (Ω := X)) J (ys b)|)
          (fun b hb => abs_nonneg _) s
    _ = _ := weightedExpect_independent_copies k
      (uniformWeight (Ω := Fin P → Y))
      (fun ys =>
        |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)

/-- The centered moment root on the full `kP` sink array is exactly the
single-block root at `P`, with the corresponding normalization. -/
theorem conditionedCenteredArrayFactor_root_identity
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k P : ℕ) (J : X → Y → ℝ) (s : ℝ)
    (hk : 0 < k) (hP : 0 < P) (hs : 0 < s) :
    (weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys => |conditionedCenteredArrayFactor k P J ys| ^ s)) ^
        (1 / (s * ((k * P : ℕ) : ℝ))) =
    (weightedExpect (uniformWeight (Ω := Fin P → Y))
      (fun ys =>
        |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)) ^
        (1 / (s * (P : ℝ))) := by
  have hpow := conditionedCenteredArrayFactor_moment_power k P J s
  let M := weightedExpect (uniformWeight (Ω := Fin P → Y))
    (fun ys => |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)
  have hM : 0 ≤ M := by
    dsimp [M, weightedExpect]
    apply Finset.sum_nonneg
    intro ys hys
    exact mul_nonneg (uniformWeight_nonneg ys)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hexp : (k : ℝ) * (1 / (s * ((k * P : ℕ) : ℝ))) =
      1 / (s * (P : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp
  calc
    (weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys => |conditionedCenteredArrayFactor k P J ys| ^ s)) ^
        (1 / (s * ((k * P : ℕ) : ℝ))) =
      (M ^ (k : ℝ)) ^ (1 / (s * ((k * P : ℕ) : ℝ))) := by
        rw [hpow]
        rw [← Real.rpow_natCast]
    _ = M ^ ((k : ℝ) * (1 / (s * ((k * P : ℕ) : ℝ)))) :=
        (Real.rpow_mul hM _ _).symm
    _ = M ^ (1 / (s * (P : ℝ))) := by rw [hexp]

/-- The shared-source `R`th moment is exactly the rectangular grid moment
after flattening the nested sink array. -/
theorem conditionedSharedArrayFactor_moment_eq_grid
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k P r : ℕ) (K : X → Y → ℝ) :
    weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys => (conditionedSharedArrayFactor k P K ys) ^ r) =
        uniformGridRawMoment r (k * P) K := by
  classical
  rw [uniformGridRawMoment_eq_source_block r (k * P) K]
  let e := conditionedSinkFlattenEquiv k P Y
  unfold weightedExpect
  apply Fintype.sum_equiv e
  intro ys
  have hweight :
      uniformWeight (Ω := Fin k → Fin P → Y) ys =
        uniformWeight (Ω := Fin (k * P) → Y) (e ys) := by
    unfold uniformWeight
    rw [Fintype.card_congr e]
  rw [hweight]
  congr 1
  unfold conditionedSharedArrayFactor centeredKernelBlock
  have hprod (x : X) :
      (∏ b : Fin k, ∏ a : Fin P, K x (ys b a)) =
        ∏ c : Fin (k * P), K x (e ys c) := by
    calc
      (∏ b : Fin k, ∏ a : Fin P, K x (ys b a)) =
          ∏ q : Fin k × Fin P, K x (ys q.1 q.2) := by
            rw [← Fintype.prod_prod_type']
      _ = ∏ c : Fin (k * P), K x (e ys c) := by
            exact Fintype.prod_equiv finProdFinEquiv
              (fun q : Fin k × Fin P => K x (ys q.1 q.2))
              (fun c : Fin (k * P) => K x (e ys c))
              (by
                intro q
                change K x (ys q.1 q.2) =
                  K x (ys (finProdFinEquiv.symm (finProdFinEquiv q)).1
                    (finProdFinEquiv.symm (finProdFinEquiv q)).2)
                rw [finProdFinEquiv.symm_apply_apply])
  have hrow :
      weightedExpect (uniformWeight (Ω := X))
          (fun x => ∏ b : Fin k, ∏ a : Fin P, K x (ys b a)) =
        centeredKernelBlock (uniformWeight (Ω := X)) K (e ys) := by
    unfold weightedExpect centeredKernelBlock
    apply Finset.sum_congr rfl
    intro x hx
    change uniformWeight (Ω := X) x *
        (∏ b : Fin k, ∏ a : Fin P, K x (ys b a)) =
      uniformWeight (Ω := X) x *
        (∏ c : Fin (k * P), K x (e ys c))
    rw [hprod x]
  change (weightedExpect (uniformWeight (Ω := X))
      (fun x => ∏ b : Fin k, ∏ a : Fin P, K x (ys b a))) ^ r =
    (centeredKernelBlock (uniformWeight (Ω := X)) K (e ys)) ^ r
  rw [hrow]

/-- Nonnegative shared kernels give nonnegative array factors. -/
theorem conditionedSharedArrayFactor_nonneg
    {X Y : Type*} [Fintype X]
    (k P : ℕ) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (ys : Fin k → Fin P → Y) :
    0 ≤ conditionedSharedArrayFactor k P K ys := by
  unfold conditionedSharedArrayFactor weightedExpect
  apply Finset.sum_nonneg
  intro x hx
  apply mul_nonneg (uniformWeight_nonneg x)
  apply Finset.prod_nonneg
  intro b hb
  apply Finset.prod_nonneg
  intro a ha
  exact hK x (ys b a)

/-- Absolute shared moments agree with the raw grid moment for
nonnegative kernels. -/
theorem conditionedSharedArrayFactor_abs_moment_eq_grid
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k P r : ℕ) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) :
    weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys => |conditionedSharedArrayFactor k P K ys| ^ r) =
        uniformGridRawMoment r (k * P) K := by
  unfold weightedExpect
  calc
    (∑ ys, uniformWeight (Ω := Fin k → Fin P → Y) ys *
        |conditionedSharedArrayFactor k P K ys| ^ r) =
      ∑ ys, uniformWeight (Ω := Fin k → Fin P → Y) ys *
        (conditionedSharedArrayFactor k P K ys) ^ r := by
          apply Finset.sum_congr rfl
          intro ys hys
          rw [abs_of_nonneg (conditionedSharedArrayFactor_nonneg k P K hK ys)]
    _ = uniformGridRawMoment r (k * P) K :=
      conditionedSharedArrayFactor_moment_eq_grid k P r K

/-- The shared array-factor root is exactly the normalized `R × (kP)` grid
norm after transporting the nested sinks to one flat word. -/
theorem conditionedSharedArrayFactor_root_identity
    {X Y : Type*} [Fintype X] [Fintype Y]
    (k P r : ℕ) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) :
    (weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys => |conditionedSharedArrayFactor k P K ys| ^ r)) ^
        (1 / ((r : ℝ) * ((k * P : ℕ) : ℝ))) =
      uniformGridRawNormReal r (k * P) K := by
  rw [conditionedSharedArrayFactor_abs_moment_eq_grid k P r K hK]
  rfl

/-- Independent source-pair arrays factor into the two centered array
factors, one for each (possibly different) source type. -/
theorem conditionedCenteredPairArray_expect
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    (k P : ℕ) (J : X → Y → ℝ) (K : X' → Y → ℝ)
    (ys : Fin k → Fin P → Y) :
    weightedExpect (uniformWeight (Ω := Fin k → X × X'))
      (fun xs => ∏ b : Fin k,
        ((∏ a : Fin P, J (xs b).1 (ys b a)) *
          (∏ a : Fin P, K (xs b).2 (ys b a)))) =
      conditionedCenteredArrayFactor k P J ys *
        conditionedCenteredArrayFactor k P K ys := by
  classical
  have harray := weightedExpect_product
    (uniformWeight (Ω := X × X'))
    (fun b : Fin k => fun xx : X × X' =>
      (∏ a : Fin P, J xx.1 (ys b a)) *
        (∏ a : Fin P, K xx.2 (ys b a)))
  have hpair (b : Fin k) :
      weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx : X × X' =>
            (∏ a : Fin P, J xx.1 (ys b a)) *
              (∏ a : Fin P, K xx.2 (ys b a))) =
        centeredKernelBlock (uniformWeight (Ω := X)) J (ys b) *
          centeredKernelBlock (uniformWeight (Ω := X')) K (ys b) := by
    calc
      weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx : X × X' =>
            (∏ a : Fin P, J xx.1 (ys b a)) *
              (∏ a : Fin P, K xx.2 (ys b a))) =
        weightedExpect
          (fun xx : X × X' =>
            uniformWeight (Ω := X) xx.1 * uniformWeight (Ω := X') xx.2)
          (fun xx : X × X' =>
            (∏ a : Fin P, J xx.1 (ys b a)) *
              (∏ a : Fin P, K xx.2 (ys b a))) := by
                unfold weightedExpect
                apply Finset.sum_congr rfl
                intro xx hxx
                rw [uniformWeight_prod_eq_hetero]
      _ = centeredKernelBlock (uniformWeight (Ω := X)) J (ys b) *
            centeredKernelBlock (uniformWeight (Ω := X')) K (ys b) :=
        weightedExpect_pair_factor
          (uniformWeight (Ω := X)) (uniformWeight (Ω := X'))
          (fun x => ∏ a : Fin P, J x (ys b a))
          (fun x' => ∏ a : Fin P, K x' (ys b a))
  calc
    weightedExpect (uniformWeight (Ω := Fin k → X × X'))
        (fun xs => ∏ b : Fin k,
          ((∏ a : Fin P, J (xs b).1 (ys b a)) *
            (∏ a : Fin P, K (xs b).2 (ys b a)))) =
      weightedExpect
        (fun xs : Fin k → X × X' =>
          ∏ b : Fin k, uniformWeight (Ω := X × X') (xs b))
        (fun xs => ∏ b : Fin k,
          ((∏ a : Fin P, J (xs b).1 (ys b a)) *
            (∏ a : Fin P, K (xs b).2 (ys b a)))) := by
          unfold weightedExpect
          apply Finset.sum_congr rfl
          intro xs hxs
          rw [uniformWeight_fin_fun_eq_prod]
    _ = ∏ b : Fin k, weightedExpect (uniformWeight (Ω := X × X'))
        (fun xx : X × X' =>
          (∏ a : Fin P, J xx.1 (ys b a)) *
            (∏ a : Fin P, K xx.2 (ys b a))) := harray
    _ = ∏ b : Fin k,
        (centeredKernelBlock (uniformWeight (Ω := X)) J (ys b) *
          centeredKernelBlock (uniformWeight (Ω := X')) K (ys b)) := by
            apply Finset.prod_congr rfl
            intro b hb
            exact hpair b
    _ = conditionedCenteredArrayFactor k P J ys *
        conditionedCenteredArrayFactor k P K ys := by
          simp [conditionedCenteredArrayFactor, Finset.prod_mul_distrib]

/-- Independent heterogeneous shared-source coordinates factor into their
individual full-array factors. -/
theorem conditionedSharedSources_factor
    {m : ℕ} {Y : Type*} [Fintype Y]
    (X : Fin m → Type*) [∀ i, Fintype (X i)]
    (K : ∀ i, X i → Y → ℝ) (k P : ℕ)
    (ys : Fin k → Fin P → Y) :
    weightedExpect (uniformWeight (Ω := ∀ i, X i))
      (fun z => ∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
        K i (z i) (ys b a)) =
      ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
  classical
  have hcomm (z : ∀ i, X i) :
      (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
        K i (z i) (ys b a)) =
      ∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
        K i (z i) (ys b a) := by
    calc
      (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
          K i (z i) (ys b a)) =
        ∏ q : Fin k × Fin P, ∏ i : Fin m,
          K i (z i) (ys q.1 q.2) := by
            rw [← Fintype.prod_prod_type']
      _ = ∏ i : Fin m, ∏ q : Fin k × Fin P,
          K i (z i) (ys q.1 q.2) := by
            rw [Finset.prod_comm
              (s := (Finset.univ : Finset (Fin k × Fin P)))
              (t := (Finset.univ : Finset (Fin m)))
              (f := fun q i => K i (z i) (ys q.1 q.2))]
      _ = ∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
          K i (z i) (ys b a) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact Fintype.prod_prod_type' (fun b a => K i (z i) (ys b a))
  calc
    weightedExpect (uniformWeight (Ω := ∀ i, X i))
        (fun z => ∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
          K i (z i) (ys b a)) =
      weightedExpect (fun z : ∀ i, X i =>
          ∏ i : Fin m, uniformWeight (Ω := X i) (z i))
        (fun z => ∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
          K i (z i) (ys b a)) := by
            unfold weightedExpect
            apply Finset.sum_congr rfl
            intro z hz
            change uniformWeight (Ω := ∀ i, X i) z *
                (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
                  K i (z i) (ys b a)) =
              (∏ i : Fin m, uniformWeight (Ω := X i) (z i)) *
                (∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
                  K i (z i) (ys b a))
            rw [uniformWeight_pi_eq_prod, hcomm z]
    _ = ∏ i : Fin m,
        weightedExpect (uniformWeight (Ω := X i))
          (fun x => ∏ b : Fin k, ∏ a : Fin P, K i x (ys b a)) :=
            weightedExpect_pi_product X
              (fun i x => uniformWeight (Ω := X i) x)
              (fun i x => ∏ b : Fin k, ∏ a : Fin P, K i x (ys b a))
    _ = ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
          rfl

/-- Uniform weight on a nested sink array is its coordinatewise product
weight. -/
theorem uniformWeight_nestedSink_eq_prod
    {Y : Type*} [Fintype Y] (k P : ℕ)
    (ys : Fin k → Fin P → Y) :
    uniformWeight (Ω := Fin k → Fin P → Y) ys =
      ∏ b : Fin k, ∏ a : Fin P, uniformWeight (Ω := Y) (ys b a) := by
  rw [uniformWeight_fin_fun_eq_prod]
  apply Finset.prod_congr rfl
  intro b hb
  exact uniformWeight_fin_fun_eq_prod P (ys b)

/-- Replacing a finite probability weight pointwise preserves its expectation. -/
theorem weightedExpect_congr_weight {Ω : Type*} [Fintype Ω]
    (μ ν f : Ω → ℝ) (hμν : ∀ ω, μ ω = ν ω) :
    weightedExpect μ f = weightedExpect ν f := by
  unfold weightedExpect
  apply Finset.sum_congr rfl
  intro ω hω
  rw [hμν]

/-- The source variables in the resampled mixed moment factor exactly at a
fixed nested sink array. -/
theorem conditionedPair_sources_factor_at_sinks
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    (J : X → Y → ℝ) (J' : X' → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ) (k P : ℕ)
    (ys : Fin k → Fin P → Y) :
    weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z => weightedExpect (uniformWeight (Ω := Fin k → X × X'))
        (fun xs => ∏ b : Fin k, ∏ a : Fin P,
          J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
            ∏ i : Fin m, K i (z i) (ys b a))) =
      conditionedCenteredArrayFactor k P J ys *
        conditionedCenteredArrayFactor k P J' ys *
          ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
  classical
  let L : (Fin k → X × X') → ℝ := fun xs =>
    ∏ b : Fin k,
      ((∏ a : Fin P, J (xs b).1 (ys b a)) *
        (∏ a : Fin P, J' (xs b).2 (ys b a)))
  let S : (∀ i, Z i) → ℝ := fun z =>
    ∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
      K i (z i) (ys b a)
  have hK (z : ∀ i, Z i) :
      (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
        K i (z i) (ys b a)) = S z := by
    dsimp [S]
    calc
      (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
          K i (z i) (ys b a)) =
        ∏ q : Fin k × Fin P, ∏ i : Fin m,
          K i (z i) (ys q.1 q.2) := by
            rw [← Fintype.prod_prod_type']
      _ = ∏ i : Fin m, ∏ q : Fin k × Fin P,
          K i (z i) (ys q.1 q.2) := by
            rw [Finset.prod_comm
              (s := (Finset.univ : Finset (Fin k × Fin P)))
              (t := (Finset.univ : Finset (Fin m)))
              (f := fun q i => K i (z i) (ys q.1 q.2))]
      _ = ∏ i : Fin m, ∏ b : Fin k, ∏ a : Fin P,
          K i (z i) (ys b a) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact Fintype.prod_prod_type' (fun b a => K i (z i) (ys b a))
  have hkernel (xs : Fin k → X × X') (z : ∀ i, Z i) :
      (∏ b : Fin k, ∏ a : Fin P,
        J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
          ∏ i : Fin m, K i (z i) (ys b a)) = L xs * S z := by
    have hsplit :
        (∏ b : Fin k, ∏ a : Fin P,
          J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
            ∏ i : Fin m, K i (z i) (ys b a)) =
          (∏ b : Fin k, ∏ a : Fin P, J (xs b).1 (ys b a)) *
          (∏ b : Fin k, ∏ a : Fin P, J' (xs b).2 (ys b a)) *
          (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
            K i (z i) (ys b a)) := by
      simp_rw [Finset.prod_mul_distrib]
    rw [hsplit, hK]
    dsimp [L]
    rw [← Finset.prod_mul_distrib]
  have hL :
      weightedExpect (uniformWeight (Ω := Fin k → X × X')) L =
        conditionedCenteredArrayFactor k P J ys *
          conditionedCenteredArrayFactor k P J' ys := by
    simpa [L] using conditionedCenteredPairArray_expect k P J J' ys
  have hS : weightedExpect (uniformWeight (Ω := ∀ i, Z i)) S =
      ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
    calc
      weightedExpect (uniformWeight (Ω := ∀ i, Z i)) S =
          weightedExpect (uniformWeight (Ω := ∀ i, Z i))
            (fun z => ∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
              K i (z i) (ys b a)) := by
                unfold weightedExpect
                apply Finset.sum_congr rfl
                intro z hz
                change uniformWeight (Ω := ∀ i, Z i) z * S z =
                  uniformWeight (Ω := ∀ i, Z i) z *
                    (∏ b : Fin k, ∏ a : Fin P, ∏ i : Fin m,
                      K i (z i) (ys b a))
                rw [hK z]
      _ = ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys :=
        conditionedSharedSources_factor Z K k P ys
  calc
    weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z => weightedExpect (uniformWeight (Ω := Fin k → X × X'))
          (fun xs => ∏ b : Fin k, ∏ a : Fin P,
            J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
              ∏ i : Fin m, K i (z i) (ys b a))) =
      weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z => weightedExpect (uniformWeight (Ω := Fin k → X × X'))
          (fun xs => L xs * S z)) := by
            apply congrArg
            funext z
            apply congrArg
            funext xs
            exact hkernel xs z
    _ = weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z => weightedExpect (uniformWeight (Ω := Fin k → X × X')) L * S z) := by
            apply congrArg
            funext z
            exact weightedExpect_mul_right_const
              (uniformWeight (Ω := Fin k → X × X')) L (S z)
    _ = (weightedExpect (uniformWeight (Ω := Fin k → X × X')) L) *
        (weightedExpect (uniformWeight (Ω := ∀ i, Z i)) S) :=
          weightedExpect_mul_left_const
            (uniformWeight (Ω := ∀ i, Z i))
            (weightedExpect (uniformWeight (Ω := Fin k → X × X')) L) S
    _ = conditionedCenteredArrayFactor k P J ys *
          conditionedCenteredArrayFactor k P J' ys *
            ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys := by
          rw [hL, hS]

/-- The actual resampled graph-pair moment has the claimed factorization on
the nested `k`-by-`P` sink array. -/
theorem conditionedPair_mixed_moment_factorized
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    (k P : ℕ) (J : X → Y → ℝ) (J' : X' → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ) :
    weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx =>
            (conditionedPairSummand J J'
              (fun z y => ∏ i : Fin m, K i (z i) y)
              xx.1 xx.2 z) ^ P)) ^ k) =
    weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
      (fun ys =>
        conditionedCenteredArrayFactor k P J ys *
          conditionedCenteredArrayFactor k P J' ys *
            ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys) := by
  classical
  let μZ : (∀ i, Z i) → ℝ := uniformWeight
  let μX : (Fin k → X × X') → ℝ := uniformWeight
  let μY : (Fin k → Fin P → Y) → ℝ :=
    fun ys => ∏ b : Fin k, ∏ a : Fin P, uniformWeight (Ω := Y) (ys b a)
  have hbase := conditionedPair_mixed_moment_identity k P J J'
    (fun (z : ∀ i, Z i) (y : Y) => ∏ i : Fin m, K i (z i) y)
  calc
    weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := X × X'))
            (fun xx =>
              (conditionedPairSummand J J'
                (fun z y => ∏ i : Fin m, K i (z i) y)
                xx.1 xx.2 z) ^ P)) ^ k) =
      weightedExpect μZ (fun z =>
        weightedExpect μX (fun xs =>
          weightedExpect μY (fun ys =>
            ∏ b : Fin k, ∏ a : Fin P,
              J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
                ∏ i : Fin m, K i (z i) (ys b a)))) := by
          simpa [μZ, μX, μY, ← uniformWeight_fin_fun_eq_prod] using hbase
    _ = weightedExpect μZ (fun z =>
        weightedExpect μY (fun ys =>
          weightedExpect μX (fun xs =>
            ∏ b : Fin k, ∏ a : Fin P,
              J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
                ∏ i : Fin m, K i (z i) (ys b a)))) := by
          apply congrArg (weightedExpect μZ)
          funext z
          exact weightedExpect_swap μX μY
            (fun xs ys => ∏ b : Fin k, ∏ a : Fin P,
              J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
                ∏ i : Fin m, K i (z i) (ys b a))
    _ = weightedExpect μY (fun ys =>
        weightedExpect μZ (fun z =>
          weightedExpect μX (fun xs =>
            ∏ b : Fin k, ∏ a : Fin P,
              J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
                ∏ i : Fin m, K i (z i) (ys b a)))) :=
          weightedExpect_swap μZ μY
            (fun z ys => weightedExpect μX (fun xs =>
              ∏ b : Fin k, ∏ a : Fin P,
                J (xs b).1 (ys b a) * J' (xs b).2 (ys b a) *
                  ∏ i : Fin m, K i (z i) (ys b a)))
    _ = weightedExpect μY (fun ys =>
        conditionedCenteredArrayFactor k P J ys *
          conditionedCenteredArrayFactor k P J' ys *
            ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys) := by
          apply congrArg (weightedExpect μY)
          funext ys
          exact conditionedPair_sources_factor_at_sinks Z J J' K k P ys
    _ = weightedExpect (uniformWeight (Ω := Fin k → Fin P → Y))
        (fun ys =>
          conditionedCenteredArrayFactor k P J ys *
            conditionedCenteredArrayFactor k P J' ys *
              ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys) := by
          exact weightedExpect_congr_weight μY
            (uniformWeight (Ω := Fin k → Fin P → Y)) _
            (fun ys => (uniformWeight_nestedSink_eq_prod k P ys).symm)

set_option maxHeartbeats 1000000
/-- The actual mixed graph-pair term is controlled by the source-side
centered moment roots and the shared `R × (kP)` grid norms. -/
theorem conditionedPair_actual_mixed_root_bound_of_grid_caps
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y] [Nonempty Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    (k P : ℕ) (hk : 0 < k) (hP : 0 < P)
    (J : X → Y → ℝ) (J' : X' → Y → ℝ)
    (K : ∀ i, Z i → Y → ℝ)
    (hK : ∀ i x y, 0 ≤ K i x y)
    (s R C G : ℝ) (hs : 0 < s) (hR : 0 < R)
    (hbudget : 2 / s + (m : ℝ) / R ≤ 1)
    (hG : 0 ≤ G)
    (hcenterL :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys =>
          |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ C)
    (hcenterR :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys =>
          |centeredKernelBlock (uniformWeight (Ω := X')) J' ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ C)
    (hshared : ∀ i : Fin m,
      uniformGridRawNormReal (Nat.ceil R) (k * P) (K i) ≤ G)
    (hRnat : (Nat.ceil R : ℝ) = R) :
    (abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx =>
            (conditionedPairSummand J J'
              (fun z y => ∏ i : Fin m, K i (z i) y)
              xx.1 xx.2 z) ^ P)) ^ k))) ^
          (1 / ((k * P : ℕ) : ℝ)) ≤
      C ^ 2 * G ^ m := by
  classical
  let P₀ : ℕ := k * P
  let μ : (Fin k → Fin P → Y) → ℝ := uniformWeight
  let V := conditionedPairActualV Z J J' K k P
  have hP₀ : 0 < P₀ := by dsimp [P₀]; exact Nat.mul_pos hk hP
  have hμ (ys : Fin k → Fin P → Y) : 0 ≤ μ ys := by
    exact uniformWeight_nonneg ys
  have hμsum : ∑ ys, μ ys = 1 := by
    exact uniformWeight_sum_eq_one
  have hmoment_nonneg (F : (Fin k → Fin P → Y) → ℝ) (hF : ∀ ys, 0 ≤ F ys) :
      0 ≤ weightedExpect μ F := by
    unfold weightedExpect
    apply Finset.sum_nonneg
    intro ys hys
    exact mul_nonneg (hμ ys) (hF ys)
  have hbaseL :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys =>
          |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ C := hcenterL
  have hbaseR :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys =>
          |centeredKernelBlock (uniformWeight (Ω := X')) J' ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ C := hcenterR
  have hrootL := conditionedCenteredArrayFactor_root_identity
    k P J s hk hP hs
  have hrootR := conditionedCenteredArrayFactor_root_identity
    k P J' s hk hP hs
  have hcenterL_actual :
      (weightedExpect μ
        (fun ys =>
          |conditionedCenteredArrayFactor k P J ys| ^ s)) ^ (1 / s) ≤ C ^ P₀ := by
    apply real_rpow_scale_cap P₀
      (hmoment_nonneg _ (fun ys => Real.rpow_nonneg (abs_nonneg _) _))
      hs hP₀
    calc
      (weightedExpect μ
        (fun ys =>
          |conditionedCenteredArrayFactor k P J ys| ^ s)) ^
          (1 / (s * (P₀ : ℝ))) =
        (weightedExpect (uniformWeight (Ω := Fin P → Y))
          (fun ys =>
            |centeredKernelBlock (uniformWeight (Ω := X)) J ys| ^ s)) ^
          (1 / (s * (P : ℝ))) := by
            simpa [μ, P₀] using hrootL
      _ ≤ C := hbaseL
  have hcenterR_actual :
      (weightedExpect μ
        (fun ys =>
          |conditionedCenteredArrayFactor k P J' ys| ^ s)) ^ (1 / s) ≤ C ^ P₀ := by
    apply real_rpow_scale_cap P₀
      (hmoment_nonneg _ (fun ys => Real.rpow_nonneg (abs_nonneg _) _))
      hs hP₀
    calc
      (weightedExpect μ
        (fun ys =>
          |conditionedCenteredArrayFactor k P J' ys| ^ s)) ^
          (1 / (s * (P₀ : ℝ))) =
        (weightedExpect (uniformWeight (Ω := Fin P → Y))
          (fun ys =>
            |centeredKernelBlock (uniformWeight (Ω := X')) J' ys| ^ s)) ^
          (1 / (s * (P : ℝ))) := by
            simpa [μ, P₀] using hrootR
      _ ≤ C := hbaseR
  have hshared_actual : ∀ i : Fin m,
      (weightedExpect μ
        (fun ys =>
          |conditionedSharedArrayFactor k P (K i) ys| ^ R)) ^
            (1 / R) ≤ G ^ P₀ := by
    intro i
    have hroot := conditionedSharedArrayFactor_root_identity
      k P (Nat.ceil R) (K i) (hK i)
    apply real_rpow_scale_cap P₀
      (hmoment_nonneg _ (fun ys => Real.rpow_nonneg (abs_nonneg _) _))
      hR hP₀
    calc
      (weightedExpect μ
        (fun ys =>
          |conditionedSharedArrayFactor k P (K i) ys| ^ R)) ^
            (1 / (R * (P₀ : ℝ))) =
        uniformGridRawNormReal (Nat.ceil R) P₀ (K i) := by
          simpa [μ, P₀, hRnat, ← Real.rpow_natCast] using hroot
      _ ≤ G := by simpa [P₀] using hshared i
  have hholder := conditionedPair_two_centered_shared_holder_of_caps
    m μ hμ hμsum V s R (C ^ P₀) (G ^ P₀)
    hs hR hbudget
    (by
      intro i
      fin_cases i
      · simpa [V, conditionedPairActualV, weightedExpect] using hcenterL_actual
      · simpa [V, conditionedPairActualV, weightedExpect] using hcenterR_actual)
    (by
      intro i
      simpa [V, conditionedPairActualV, weightedExpect] using hshared_actual i)
  have hexp := conditionedPair_mixed_moment_factorized Z k P J J' K
  have hidentify :
      weightedExpect μ (fun ys => ∏ i : Fin 2 ⊕ Fin m, V i ys) =
        weightedExpect (uniformWeight (Ω := ∀ i, Z i))
          (fun z =>
            (weightedExpect (uniformWeight (Ω := X × X'))
              (fun xx =>
                (conditionedPairSummand J J'
                  (fun z y => ∏ i : Fin m, K i (z i) y)
                  xx.1 xx.2 z) ^ P)) ^ k) := by
    calc
      weightedExpect μ (fun ys => ∏ i : Fin 2 ⊕ Fin m, V i ys) =
          weightedExpect μ
            (fun ys =>
              conditionedCenteredArrayFactor k P J ys *
                conditionedCenteredArrayFactor k P J' ys *
                  ∏ i : Fin m, conditionedSharedArrayFactor k P (K i) ys) := by
                    apply congrArg
                    funext ys
                    exact conditionedPairActualV_prod Z J J' K k P ys
      _ = weightedExpect (uniformWeight (Ω := ∀ i, Z i))
            (fun z =>
              (weightedExpect (uniformWeight (Ω := X × X'))
                (fun xx =>
                  (conditionedPairSummand J J'
                    (fun z y => ∏ i : Fin m, K i (z i) y)
                    xx.1 xx.2 z) ^ P)) ^ k) := hexp.symm
  have hbound :
      abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := X × X'))
            (fun xx =>
              (conditionedPairSummand J J'
                (fun z y => ∏ i : Fin m, K i (z i) y)
                  xx.1 xx.2 z) ^ P)) ^ k)) ≤
        (C ^ P₀) ^ 2 * (G ^ P₀) ^ m := by
    rw [← hidentify]
    simpa [weightedExpect] using hholder
  have hpow : (C ^ P₀) ^ 2 * (G ^ P₀) ^ m =
      (C ^ 2 * G ^ m) ^ P₀ := by
    calc
      (C ^ P₀) ^ 2 * (G ^ P₀) ^ m =
          C ^ (P₀ * 2) * G ^ (P₀ * m) := by
            rw [← pow_mul, ← pow_mul]
      _ = C ^ (2 * P₀) * G ^ (m * P₀) := by
          rw [Nat.mul_comm P₀ 2, Nat.mul_comm P₀ m]
      _ = (C ^ 2) ^ P₀ * (G ^ m) ^ P₀ := by rw [← pow_mul, ← pow_mul]
      _ = (C ^ 2 * G ^ m) ^ P₀ := (mul_pow _ _ _).symm
  have hnonneg : 0 ≤ C ^ 2 * G ^ m :=
    mul_nonneg (sq_nonneg C) (pow_nonneg hG m)
  have hroot :
      (abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := X × X'))
            (fun xx =>
              (conditionedPairSummand J J'
                (fun z y => ∏ i : Fin m, K i (z i) y)
                xx.1 xx.2 z) ^ P)) ^ k))) ^ (1 / (P₀ : ℝ)) ≤
        ((C ^ 2 * G ^ m) ^ P₀) ^ (1 / (P₀ : ℝ)) := by
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [hpow] at hbound
      exact hbound
    · positivity
  calc
    (abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx =>
            (conditionedPairSummand J J'
              (fun z y => ∏ i : Fin m, K i (z i) y)
              xx.1 xx.2 z) ^ P)) ^ k))) ^
          (1 / ((k * P : ℕ) : ℝ)) ≤
      ((C ^ 2 * G ^ m) ^ P₀) ^ (1 / (P₀ : ℝ)) := by
        simpa [P₀] using hroot
    _ = C ^ 2 * G ^ m := real_rpow_nat_root hnonneg P₀ hP₀

/-- A kernel constant in the sink coordinate has rectangular grid norm equal
to the source `L^p` norm, where `p` is the number of sink copies. -/
theorem uniformGridRawNormReal_const_sink_eq_lq
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r p : ℕ) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hr : 0 < r) (hp : 0 < p) :
    uniformGridRawNormReal r p (fun x (_y : Y) => D x) =
      (∑ x : X, uniformWeight (Ω := X) x * D x ^ p) ^ (1 / (p : ℝ)) := by
  classical
  let B : ℝ := ∑ x : X, uniformWeight (Ω := X) x * D x ^ p
  have hB : 0 ≤ B := by
    dsimp [B]
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (uniformWeight_nonneg x) (pow_nonneg (hD x) p)
  have hblock (ys : Fin p → Y) :
      centeredKernelBlock (uniformWeight (Ω := X))
          (fun x (_y : Y) => D x) ys = B := by
    dsimp [centeredKernelBlock, B]
    unfold weightedExpect
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    simp [Finset.prod_const]
  have hmoment : uniformGridRawMoment r p (fun x (_y : Y) => D x) = B ^ r := by
    rw [uniformGridRawMoment_eq_source_block r p (fun x (_y : Y) => D x)]
    rw [show (∑ ys : Fin p → Y,
        uniformWeight (Ω := Fin p → Y) ys *
          (centeredKernelBlock (uniformWeight (Ω := X))
            (fun x (_y : Y) => D x) ys) ^ r) =
          ∑ ys : Fin p → Y, uniformWeight (Ω := Fin p → Y) ys * B ^ r by
        apply Finset.sum_congr rfl
        intro ys hys
        rw [hblock ys]]
    rw [← Finset.sum_mul, uniformWeight_sum_eq_one]
    ring
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  unfold uniformGridRawNormReal
  rw [hmoment]
  calc
    (B ^ r) ^ (1 / ((r : ℝ) * (p : ℝ))) =
        (B ^ (r : ℝ)) ^ (1 / ((r : ℝ) * (p : ℝ))) := by
          rw [← Real.rpow_natCast]
    _ = B ^ ((r : ℝ) * (1 / ((r : ℝ) * (p : ℝ)))) :=
          (Real.rpow_mul hB _ _).symm
    _ = B ^ (1 / (p : ℝ)) := by
          congr 1
          field_simp [ne_of_gt hrR, ne_of_gt hpR]

/-- Instantiate the mixed-root bound from the actual U2/G tests. The two
centered kernels are `F - rowMean F`; each shared source is either `F` or
the corresponding row mean, selected by `isDegree`. -/
theorem conditionedPair_actual_mixed_root_bound_from_tests
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    [Nonempty X] [Nonempty X'] [Nonempty Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    [∀ i, Nonempty (Z i)]
    (k P r : ℕ) (hk : 0 < k) (hP : 0 < P)
    (hPe : Even P) (hr : 4 ≤ r) (hre : Even r)
    (FLeft : X → Y → ℝ) (FRight : X' → Y → ℝ)
    (F : ∀ i : Fin m, Z i → Y → ℝ)
    (isDegree : Fin m → Bool)
    (s δ G : ℝ) (hs2 : 2 < s) (hs4 : s < 4)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G)
    (hbudget : 2 / s + (m : ℝ) / (r : ℝ) ≤ 1)
    (hFLeft : ∀ x y, 0 ≤ FLeft x y)
    (hFRight : ∀ x y, 0 ≤ FRight x y)
    (hF : ∀ i x y, 0 ≤ F i x y)
    (hU2Left :
      (uniformU2Norm P (fun x y => FLeft x y - uniformRowMean FLeft x)) ^ 2 ≤ δ)
    (hU2Right :
      (uniformU2Norm P (fun x y => FRight x y - uniformRowMean FRight x)) ^ 2 ≤ δ)
    (hGridLeft : uniformGridRawNormReal r (k * P) FLeft ≤ G)
    (hGridRight : uniformGridRawNormReal r (k * P) FRight ≤ G)
    (hGrid : ∀ i : Fin m, uniformGridRawNormReal r (k * P) (F i) ≤ G) :
    (abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx =>
            (conditionedPairSummand
              (fun x y => FLeft x y - uniformRowMean FLeft x)
              (fun x y => FRight x y - uniformRowMean FRight x)
              (fun z y => ∏ i : Fin m,
                (if isDegree i then uniformRowMean (F i) (z i) else F i (z i) y))
              xx.1 xx.2 z) ^ P)) ^ k))) ^
        (1 / ((k * P : ℕ) : ℝ)) ≤
      G ^ m * (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1) := by
  classical
  let P₀ : ℕ := k * P
  let JLeft : X → Y → ℝ := fun x y => FLeft x y - uniformRowMean FLeft x
  let JRight : X' → Y → ℝ := fun x y => FRight x y - uniformRowMean FRight x
  let K : ∀ i : Fin m, Z i → Y → ℝ := fun i z y =>
    if isDegree i then uniformRowMean (F i) z else F i z y
  let w : ℝ := 4 / s - 1
  let α : ℝ := w / 2
  let β : ℝ := 1 - w
  let Ccap : ℝ := δ ^ α * (2 * G) ^ β
  have hP₀ : 0 < P₀ := by dsimp [P₀]; exact Nat.mul_pos hk hP
  have hP_le_P₀ : P ≤ P₀ := by
    dsimp [P₀]
    have hk1 : 1 ≤ k := by omega
    calc
      P = 1 * P := by simp
      _ ≤ k * P := Nat.mul_le_mul_right P hk1
  have hP₀_even : Even P₀ := by
    dsimp [P₀]
    exact hPe.mul_left k
  have hrR : 0 < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr)
  have hRnat : (Nat.ceil (r : ℝ) : ℝ) = (r : ℝ) := by simp
  have h2G : 0 ≤ 2 * G := by positivity
  have hbudget' : 2 / s + (m : ℝ) / (r : ℝ) ≤ 1 := hbudget
  have hJLeft_u4 : uniformU4Norm P JLeft ≤ 2 * G := by
    calc
      uniformU4Norm P JLeft ≤ 2 * uniformGridRawNormReal r P₀ FLeft := by
        exact uniform_centered_kernel_u4_le_twice_grid
          P P₀ r hP hP_le_P₀ hPe hP₀_even hr hre FLeft hFLeft
      _ ≤ 2 * G := by nlinarith [hGridLeft]
  have hJRight_u4 : uniformU4Norm P JRight ≤ 2 * G := by
    calc
      uniformU4Norm P JRight ≤ 2 * uniformGridRawNormReal r P₀ FRight := by
        exact uniform_centered_kernel_u4_le_twice_grid
          P P₀ r hP hP_le_P₀ hPe hP₀_even hr hre FRight hFRight
      _ ≤ 2 * G := by nlinarith [hGridRight]
  have hcenterNNLeft := uniform_centered_block_lq_root_le_of_u2_u4_weight
    P hP JLeft hs2 hs4 hδ h2G hU2Left hJLeft_u4
  have hcenterNNRight := uniform_centered_block_lq_root_le_of_u2_u4_weight
    P hP JRight hs2 hs4 hδ h2G hU2Right hJRight_u4
  have hcenterLeft :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys => |centeredKernelBlock (uniformWeight (Ω := X)) JLeft ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ Ccap := by
    have hcoe := NNReal.coe_le_coe.mpr hcenterNNLeft
    simp only [NNReal.coe_rpow, NNReal.coe_mul] at hcoe
    rw [Real.coe_toNNReal δ hδ,
      Real.coe_toNNReal (2 * G) h2G] at hcoe
    have hmomentCoe :
        (uniformCenteredBlockMomentNN P JLeft s : ℝ) =
          weightedExpect (uniformWeight (Ω := Fin P → Y))
            (fun ys => |centeredKernelBlock (uniformWeight (Ω := X)) JLeft ys| ^ s) := by
      simpa [weightedExpect] using uniformCenteredBlockMomentNN_coe P JLeft s
    calc
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys => |centeredKernelBlock (uniformWeight (Ω := X)) JLeft ys| ^ s)) ^
          (1 / (s * (P : ℝ))) =
        ((uniformCenteredBlockMomentNN P JLeft s : NNReal) : ℝ) ^
          (1 / (s * (P : ℝ))) := by
            rw [← hmomentCoe]
      _ ≤ δ ^ ((4 / s - 1) / 2) * (2 * G) ^ (2 - 4 / s) := by
            simpa [NNReal.coe_rpow] using hcoe
      _ = Ccap := by
        rw [show 2 - 4 / s = β by dsimp [β, w]; ring]
  have hcenterRight :
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys => |centeredKernelBlock (uniformWeight (Ω := X')) JRight ys| ^ s)) ^
          (1 / (s * (P : ℝ))) ≤ Ccap := by
    have hcoe := NNReal.coe_le_coe.mpr hcenterNNRight
    simp only [NNReal.coe_rpow, NNReal.coe_mul] at hcoe
    rw [Real.coe_toNNReal δ hδ,
      Real.coe_toNNReal (2 * G) h2G] at hcoe
    have hmomentCoe :
        (uniformCenteredBlockMomentNN P JRight s : ℝ) =
          weightedExpect (uniformWeight (Ω := Fin P → Y))
            (fun ys => |centeredKernelBlock (uniformWeight (Ω := X')) JRight ys| ^ s) := by
      simpa [weightedExpect] using uniformCenteredBlockMomentNN_coe P JRight s
    calc
      (weightedExpect (uniformWeight (Ω := Fin P → Y))
        (fun ys => |centeredKernelBlock (uniformWeight (Ω := X')) JRight ys| ^ s)) ^
          (1 / (s * (P : ℝ))) =
        ((uniformCenteredBlockMomentNN P JRight s : NNReal) : ℝ) ^
          (1 / (s * (P : ℝ))) := by
            rw [← hmomentCoe]
      _ ≤ δ ^ ((4 / s - 1) / 2) * (2 * G) ^ (2 - 4 / s) := by
            simpa [NNReal.coe_rpow] using hcoe
      _ = Ccap := by
        rw [show 2 - 4 / s = β by dsimp [β, w]; ring]
  have hK_nonneg : ∀ i z y, 0 ≤ K i z y := by
    intro i z y
    by_cases hi : isDegree i
    · simp [K, hi]
      unfold uniformRowMean weightedExpect
      apply Finset.sum_nonneg
      intro yy hyy
      exact mul_nonneg (uniformWeight_nonneg yy) (hF i z yy)
    · simp [K, hi, hF i z y]
  have hshared : ∀ i : Fin m,
      uniformGridRawNormReal (Nat.ceil (r : ℝ)) P₀ (K i) ≤ G := by
    intro i
    by_cases hi : isDegree i
    · have hrow := uniformRowMean_lq_norm_le_larger_grid
        P₀ P₀ r hP₀ (by rfl) (by omega : 1 ≤ r) (F i) (hF i)
      have hconst := uniformGridRawNormReal_const_sink_eq_lq
        (X := Z i) (Y := Y) r P₀ (uniformRowMean (F i))
        (by
          intro z
          unfold uniformRowMean weightedExpect
          apply Finset.sum_nonneg
          intro y hy
          exact mul_nonneg (uniformWeight_nonneg y) (hF i z y))
        (lt_of_lt_of_le (by norm_num) hr) hP₀
      rw [Nat.ceil_natCast]
      calc
        uniformGridRawNormReal r P₀ (K i) =
            uniformGridRawNormReal r P₀ (fun z (_y : Y) => uniformRowMean (F i) z) := by
              congr 1
              funext z y
              simp [K, hi]
        _ = (∑ z : Z i, uniformWeight (Ω := Z i) z *
              uniformRowMean (F i) z ^ P₀) ^ (1 / (P₀ : ℝ)) := hconst
        _ ≤ uniformGridRawNormReal r P₀ (F i) := hrow
        _ ≤ G := hGrid i
    · rw [Nat.ceil_natCast]
      simpa [K, hi] using hGrid i
  have hactual := conditionedPair_actual_mixed_root_bound_of_grid_caps
    (Z := Z) k P hk hP JLeft JRight K hK_nonneg s (r : ℝ) Ccap G
    (by linarith [hs2]) hrR hbudget' hG hcenterLeft hcenterRight hshared hRnat
  have hcap_sq : Ccap ^ 2 = δ ^ w * (2 * G) ^ (2 * (1 - w)) := by
    have hδsq : (δ ^ α) ^ 2 = δ ^ (α * 2) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hδ α 2).symm
    have h2Gsq : ((2 * G) ^ β) ^ 2 = (2 * G) ^ (β * 2) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul h2G β 2).symm
    calc
      Ccap ^ 2 = δ ^ (α * 2) * (2 * G) ^ (β * 2) := by
        dsimp [Ccap]
        rw [mul_pow, hδsq, h2Gsq]
      _ = δ ^ w * (2 * G) ^ (2 * (1 - w)) := by
        rw [show α * 2 = w by dsimp [α]; ring,
          show β * 2 = 2 * (1 - w) by dsimp [β]; ring]
  calc
    (abs (weightedExpect (uniformWeight (Ω := ∀ i, Z i))
      (fun z =>
        (weightedExpect (uniformWeight (Ω := X × X'))
          (fun xx =>
            (conditionedPairSummand
              (fun x y => FLeft x y - uniformRowMean FLeft x)
              (fun x y => FRight x y - uniformRowMean FRight x)
              (fun z y => ∏ i : Fin m,
                (if isDegree i then uniformRowMean (F i) (z i) else F i (z i) y))
              xx.1 xx.2 z) ^ P)) ^ k))) ^
        (1 / ((k * P : ℕ) : ℝ)) ≤ Ccap ^ 2 * G ^ m := hactual
    _ = G ^ m * (2 * G) ^ (2 * (1 - w)) * δ ^ w := by
      rw [hcap_sq]
      dsimp [w]
      ac_rfl

/-- The finite `NNReal` mixed absolute moment used by the conditional signed
pair lemma is the same as the real mixed moment when the inner exponent is
even. -/
theorem uniformNN_pair_abs_moment_eq_real
    {X Z : Type*} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (k p : ℕ) (T : X → Z → ℝ) (hpe : Even p) :
    ((∑ z : Z, uniformNNWeight (Ω := Z) z *
      (∑ x : X, uniformNNWeight (Ω := X) x *
        (absToNNReal (T x z)) ^ (p : ℝ)) ^ k : NNReal) : ℝ) =
      weightedExpect (uniformWeight (Ω := Z))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := X))
            (fun x => T x z ^ p)) ^ k) := by
  classical
  have hinner (z : Z) :
      ((∑ x : X, uniformNNWeight (Ω := X) x *
        (absToNNReal (T x z)) ^ (p : ℝ) : NNReal) : ℝ) =
        ∑ x : X, uniformWeight (Ω := X) x * T x z ^ p := by
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [NNReal.coe_mul, NNReal.coe_rpow]
    simp only [uniformNNWeight, absToNNReal]
    rw [Real.rpow_natCast]
    change uniformWeight (Ω := X) x * |T x z| ^ p =
      uniformWeight (Ω := X) x * T x z ^ p
    rw [abs_pow_eq_pow_of_even hpe]
  unfold weightedExpect
  rw [NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [NNReal.coe_mul, NNReal.coe_pow, hinner z]
  simp only [uniformNNWeight]
  change uniformWeight (Ω := Z) z *
      (∑ x : X, uniformWeight (Ω := X) x * T x z ^ p) ^ k =
    uniformWeight (Ω := Z) z *
      (∑ x : X, uniformWeight (Ω := X) x * T x z ^ p) ^ k
  rfl

/-- Exact split of a source-pair average when the old-vertex weight factors
    into a Q0 weight on the shared coordinates and a Q1 weight on the two
    centered coordinates. This is the algebraic interface to the weighted
    summand bound below. -/
theorem weightedSourcePairTerm_eq_uniform_Q0_Q1_summand
    {X X' Z Y : Type*} [Fintype X] [Fintype X'] [Fintype Z] [Fintype Y]
    (q₀ : Z → NNReal) (q₁ : (X × X') → Z → NNReal)
    (J : X → Y → ℝ) (K : X' → Y → ℝ) (U : Z → Y → ℝ) :
    weightedSourcePairTerm
      (fun ω : (X × X') × Z =>
        uniformWeight (Ω := (X × X') × Z) ω *
          (q₀ ω.2 : ℝ) * (q₁ ω.1 ω.2 : ℝ))
      (uniformWeight (Ω := Y))
      (fun ω y => J ω.1.1 y * K ω.1.2 y * U ω.2 y) =
    ∑ z : Z, uniformWeight (Ω := Z) z * (q₀ z : ℝ) *
      ∑ xx : X × X', uniformWeight (Ω := X × X') xx *
        (q₁ xx z : ℝ) * conditionedPairSummand J K U xx.1 xx.2 z := by
  classical
  unfold weightedSourcePairTerm
  rw [Fintype.sum_prod_type_right]
  have hweightAZ (xx : X × X') (z : Z) :
      uniformWeight (Ω := (X × X') × Z) (xx, z) =
        uniformWeight (Ω := X × X') xx * uniformWeight (Ω := Z) z := by
    simp [uniformWeight, Fintype.card_prod]
    ring
  simp_rw [hweightAZ, weightedExpect, conditionedPairSummand]
  apply Finset.sum_congr rfl
  intro z hz
  calc
    (∑ xx : X × X',
      (uniformWeight (Ω := X × X') xx * uniformWeight (Ω := Z) z) *
        (q₀ z : ℝ) * (q₁ xx z : ℝ) *
          (∑ y : Y, uniformWeight (Ω := Y) y *
            (J xx.1 y * K xx.2 y * U z y))) =
      ∑ xx : X × X',
        (uniformWeight (Ω := Z) z * (q₀ z : ℝ)) *
          (uniformWeight (Ω := X × X') xx * (q₁ xx z : ℝ) *
            (∑ y : Y, uniformWeight (Ω := Y) y *
              (J xx.1 y * K xx.2 y * U z y))) := by
        apply Finset.sum_congr rfl
        intro xx hxx
        ring
    _ = uniformWeight (Ω := Z) z * (q₀ z : ℝ) *
        ∑ xx : X × X', uniformWeight (Ω := X × X') xx *
          (q₁ xx z : ℝ) *
            (∑ y : Y, uniformWeight (Ω := Y) y *
              (J xx.1 y * K xx.2 y * U z y)) := by
        rw [Finset.mul_sum]

/-- Reindex a homogeneous old-vertex tuple into the two distinguished
    coordinates and the subtype of all other coordinates. -/
noncomputable def sourceTuplePairSplit {X : Type*} {n : ℕ}
    (i j : Fin n) (ω : Fin n → X) :
    (X × X) × ({a : Fin n // a ≠ i ∧ a ≠ j} → X) :=
  ((ω i, ω j), fun a => ω a.1)

noncomputable def sourceTuplePairJoin {X : Type*} {n : ℕ}
    (i j : Fin n) :
    (X × X) × ({a : Fin n // a ≠ i ∧ a ≠ j} → X) → Fin n → X := by
  classical
  intro p a
  exact if hi : a = i then p.1.1
    else if hj : a = j then p.1.2
    else p.2 ⟨a, hi, hj⟩

noncomputable def sourceTuplePairEquiv {X : Type*} [Fintype X]
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Fin n → X) ≃ (X × X) × ({a : Fin n // a ≠ i ∧ a ≠ j} → X) where
  toFun := sourceTuplePairSplit i j
  invFun := sourceTuplePairJoin i j
  left_inv ω := by
    funext a
    by_cases ha : a = i
    · subst a
      simp [sourceTuplePairJoin, sourceTuplePairSplit]
    · by_cases hb : a = j
      · subst a
        simp [sourceTuplePairJoin, sourceTuplePairSplit, ha, ne_comm.mpr hij]
      · simp [sourceTuplePairJoin, sourceTuplePairSplit, ha, hb]
  right_inv p := by
    rcases p with ⟨⟨x, x'⟩, z⟩
    apply Prod.ext
    · apply Prod.ext
      · simp [sourceTuplePairJoin, sourceTuplePairSplit]
      · simp [sourceTuplePairJoin, sourceTuplePairSplit, ne_comm.mpr hij]
    · funext a
      simp [sourceTuplePairJoin, sourceTuplePairSplit, a.2.1, a.2.2]

/-- Identify the twice-restricted subtype from removing `i` then `j` with the
    subtype of coordinates different from both. -/
noncomputable def sourceTupleRestEquiv {n : ℕ} (i j : Fin n) :
    {b : {a : Fin n // a ≠ i} // b.1 ≠ j} ≃
      {a : Fin n // a ≠ i ∧ a ≠ j} where
  toFun b := ⟨b.1.1, b.1.2, b.2⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv b := by cases b; rfl
  right_inv a := by cases a; rfl

/-- An old edge avoids the distinguished pair when neither endpoint is one
    of its two coordinates. -/
def sourcePairEdgeAvoids {n : ℕ} (i j : Fin n)
    (e : Fin n × Fin n) : Prop :=
  e.1 ≠ i ∧ e.1 ≠ j ∧ e.2 ≠ i ∧ e.2 ≠ j

/-- Product of old-edge kernels on a full homogeneous source tuple. -/
noncomputable def sourceTupleOldEdgeProduct {X : Type*} {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal) (ω : Fin n → X) : NNReal :=
  ∏ e ∈ E, K e.1 e.2 (ω e.1) (ω e.2)

/-- The old-graph count under a uniform old-source tuple. -/
noncomputable def sourceTupleOldEdgeCount {X : Type*} [Fintype X] {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal) : NNReal :=
  ∑ ω : Fin n → X,
    uniformNNWeight (Ω := Fin n → X) ω * sourceTupleOldEdgeProduct E K ω

/-- Old-edge product on edges wholly inside the shared-coordinate tuple. -/
noncomputable def sourcePairQ0 {X : Type*} [Nonempty X] {n : ℕ}
    (E : Finset (Fin n × Fin n)) (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (z : {a : Fin n // a ≠ i ∧ a ≠ j} → X) : NNReal := by
  classical
  let x₀ : X := Classical.choice inferInstance
  exact ∏ e ∈ E.filter (sourcePairEdgeAvoids i j),
    K e.1 e.2
      (sourceTuplePairJoin i j (((x₀, x₀), z)) e.1)
      (sourceTuplePairJoin i j (((x₀, x₀), z)) e.2)

/-- Old-edge product on edges incident to either distinguished coordinate. -/
noncomputable def sourcePairQ1 {X : Type*} {n : ℕ}
    (E : Finset (Fin n × Fin n)) (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (xx : X × X)
    (z : {a : Fin n // a ≠ i ∧ a ≠ j} → X) : NNReal := by
  classical
  exact ∏ e ∈ E.filter (fun e => ¬ sourcePairEdgeAvoids i j e),
    K e.1 e.2
      (sourceTuplePairJoin i j ((xx, z)) e.1)
      (sourceTuplePairJoin i j ((xx, z)) e.2)

/-- Splitting an old-edge product into edges wholly on the shared tuple and
    edges incident to one of the two resampled coordinates. -/
theorem sourceTupleOldEdgeProduct_eq_sourcePairQ0_mul_Q1
    {X : Type*} [Nonempty X] {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n)
    (xx : X × X)
    (z : {a : Fin n // a ≠ i ∧ a ≠ j} → X) :
    sourceTupleOldEdgeProduct E K (sourceTuplePairJoin i j ((xx, z))) =
      sourcePairQ0 E K i j z * sourcePairQ1 E K i j xx z := by
  classical
  let f : Fin n × Fin n → NNReal := fun e =>
    K e.1 e.2
      (sourceTuplePairJoin i j ((xx, z)) e.1)
      (sourceTuplePairJoin i j ((xx, z)) e.2)
  have hsplit :=
    Finset.prod_filter_mul_prod_filter_not E (sourcePairEdgeAvoids i j) f
  change (∏ e ∈ E, f e) =
    sourcePairQ0 E K i j z * sourcePairQ1 E K i j xx z
  rw [← hsplit]
  unfold sourcePairQ0 sourcePairQ1
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hei, hej, hki, hkj⟩
    simp [f, sourceTuplePairJoin, hei, hej, hki, hkj]
  · rfl

/-- The old-graph count is exactly the Q0/Q1 nested count after splitting the
    uniform old tuple into its shared and two distinguished coordinates. -/
theorem sourceTupleOldEdgeCount_eq_Q0_Q1
    {X : Type*} [Fintype X] [Nonempty X] {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (hij : i ≠ j) :
    sourceTupleOldEdgeCount E K =
      ∑ z : {a : Fin n // a ≠ i ∧ a ≠ j} → X,
        uniformNNWeight (Ω := ({a : Fin n // a ≠ i ∧ a ≠ j} → X)) z *
          sourcePairQ0 E K i j z *
            ∑ xx : X × X,
              uniformNNWeight (Ω := X × X) xx * sourcePairQ1 E K i j xx z := by
  classical
  unfold sourceTupleOldEdgeCount
  let R : Type := {a : Fin n // a ≠ i ∧ a ≠ j}
  let e : (Fin n → X) ≃ ((X × X) × (R → X)) :=
    sourceTuplePairEquiv i j hij
  calc
    (∑ ω : Fin n → X,
      uniformNNWeight (Ω := Fin n → X) ω *
        sourceTupleOldEdgeProduct E K ω) =
      ∑ p : (X × X) × (R → X),
        uniformNNWeight (Ω := (X × X) × (R → X)) p *
          sourcePairQ0 E K i j p.2 * sourcePairQ1 E K i j p.1 p.2 := by
        apply Fintype.sum_equiv e
        intro ω
        have hweight :
            uniformNNWeight (Ω := Fin n → X) ω =
              uniformNNWeight (Ω := (X × X) × (R → X)) (e ω) := by
          apply NNReal.coe_injective
          change uniformWeight (Ω := Fin n → X) ω =
            uniformWeight (Ω := (X × X) × (R → X)) (e ω)
          unfold uniformWeight
          rw [Fintype.card_congr e]
        have hjoin : sourceTuplePairJoin i j (e ω) = ω := by
          exact e.left_inv ω
        have hprod :
            sourceTupleOldEdgeProduct E K ω =
              sourcePairQ0 E K i j (e ω).2 *
                sourcePairQ1 E K i j (e ω).1 (e ω).2 := by
          calc
            sourceTupleOldEdgeProduct E K ω =
                sourceTupleOldEdgeProduct E K (sourceTuplePairJoin i j (e ω)) :=
              congrArg (sourceTupleOldEdgeProduct E K) hjoin.symm
            _ = sourcePairQ0 E K i j (e ω).2 *
                sourcePairQ1 E K i j (e ω).1 (e ω).2 :=
              sourceTupleOldEdgeProduct_eq_sourcePairQ0_mul_Q1 E K i j
                (e ω).1 (e ω).2
        rw [hweight, hprod]
        ring
    _ = ∑ z : R → X,
        uniformNNWeight (Ω := R → X) z * sourcePairQ0 E K i j z *
          ∑ xx : X × X,
            uniformNNWeight (Ω := X × X) xx * sourcePairQ1 E K i j xx z := by
        rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro z hz
        have hweight (xx : X × X) :
            uniformNNWeight (Ω := (X × X) × (R → X)) (xx, z) =
              uniformNNWeight (Ω := X × X) xx *
                uniformNNWeight (Ω := R → X) z := by
          apply NNReal.coe_injective
          change uniformWeight (Ω := (X × X) × (R → X)) (xx, z) =
            uniformWeight (Ω := X × X) xx * uniformWeight (Ω := R → X) z
          exact uniformWeight_prod_eq_hetero xx z
        simp_rw [hweight]
        calc
          (∑ xx : X × X,
              uniformNNWeight (Ω := X × X) xx *
                uniformNNWeight (Ω := R → X) z *
                  sourcePairQ0 E K i j z * sourcePairQ1 E K i j xx z) =
              ∑ xx : X × X,
                (uniformNNWeight (Ω := R → X) z * sourcePairQ0 E K i j z) *
                  (uniformNNWeight (Ω := X × X) xx *
                    sourcePairQ1 E K i j xx z) := by
              apply Finset.sum_congr rfl
              intro xx hxx
              ring
          _ = uniformNNWeight (Ω := R → X) z * sourcePairQ0 E K i j z *
                ∑ xx : X × X,
                  uniformNNWeight (Ω := X × X) xx *
                    sourcePairQ1 E K i j xx z := by
              rw [Finset.mul_sum]

/-- A product of per-edge upper bounds controls the shared-coordinate Q0
    weight. -/
theorem sourcePairQ0_le_edge_caps
    {X : Type*} [Nonempty X] {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (caps : Fin n × Fin n → NNReal)
    [DecidablePred (sourcePairEdgeAvoids i j)]
    (hcap : ∀ e ∈ E, ∀ x x' : X, K e.1 e.2 x x' ≤ caps e)
    (z : {a : Fin n // a ≠ i ∧ a ≠ j} → X) :
    sourcePairQ0 E K i j z ≤
      ∏ e ∈ E.filter (sourcePairEdgeAvoids i j), caps e := by
  classical
  unfold sourcePairQ0
  dsimp
  rw [Finset.prod_filter, Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro e he
    split_ifs <;> positivity
  · intro e he
    by_cases h : sourcePairEdgeAvoids i j e
    · simp [h]
      exact hcap e he
        (sourceTuplePairJoin i j (((Classical.choice inferInstance,
          Classical.choice inferInstance), z)) e.1)
        (sourceTuplePairJoin i j (((Classical.choice inferInstance,
          Classical.choice inferInstance), z)) e.2)
    · simp [h]

/-- A product of per-edge upper bounds controls the incident-edge Q1
    weight. -/
theorem sourcePairQ1_le_edge_caps
    {X : Type*} {n : ℕ}
    (E : Finset (Fin n × Fin n))
    (K : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (caps : Fin n × Fin n → NNReal)
    [DecidablePred (sourcePairEdgeAvoids i j)]
    (hcap : ∀ e ∈ E, ∀ x x' : X, K e.1 e.2 x x' ≤ caps e)
    (xx : X × X)
    (z : {a : Fin n // a ≠ i ∧ a ≠ j} → X) :
    sourcePairQ1 E K i j xx z ≤
      ∏ e ∈ E.filter (fun e => ¬ sourcePairEdgeAvoids i j e), caps e := by
  classical
  unfold sourcePairQ1
  rw [Finset.prod_filter, Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro e he
    split_ifs <;> positivity
  · intro e he
    by_cases h : ¬ sourcePairEdgeAvoids i j e
    · simp [h]
      exact hcap e he
        (sourceTuplePairJoin i j ((xx, z)) e.1)
        (sourceTuplePairJoin i j ((xx, z)) e.2)
    · simp [h]

/-- Coordinate-local factor at one position of a one-centered source term. -/
noncomputable def sourceDeltaLocalFactor {X Y : Type*} [Fintype Y]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (j a : Fin n) (x : X) (y : Y) : ℝ :=
  if a = j then F a x y - weightedExpect μ (F a x)
  else if a.val < j.val then weightedExpect μ (F a x)
  else F a x y

/-- Coordinate-local factor at one position of a two-centered source term. -/
noncomputable def sourcePairLocalFactor {X Y : Type*} [Fintype Y]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (i j a : Fin n) (x : X) (y : Y) : ℝ :=
  if a = i then F a x y - weightedExpect μ (F a x)
  else if a = j then F a x y - weightedExpect μ (F a x)
  else if a.val < j.val then weightedExpect μ (F a x)
  else F a x y

/-- The one-centered recursive list term is the product of its coordinate-local
    factors: degrees before the selected coordinate, the centered factor there,
    and raw kernels afterward. -/
theorem sourceDeltaAt_local_factorization {Ω X Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : ∀ (n : ℕ) (coord : Fin n → Ω → X)
    (F : Fin n → X → Y → ℝ) (j : Fin n),
    sourceDeltaAt μ
      (List.ofFn (fun a : Fin n => fun ω : Ω => fun y => F a (coord a ω) y))
      j.val =
    some (fun ω y =>
      ∏ a : Fin n, sourceDeltaLocalFactor μ F j a (coord a ω) y) := by
  intro n
  induction n with
  | zero => intro coord F j; exact Fin.elim0 j
  | succ n ih =>
      intro coord F j
      cases j using Fin.cases with
      | zero =>
          simp [sourceDeltaAt, List.ofFn_succ, sourceDeltaLocalFactor,
            sinkProduct, Fin.prod_univ_succ, List.prod_ofFn, Function.comp_def]
      | succ j =>
          rw [List.ofFn_succ]
          change (sourceDeltaAt μ
            (List.ofFn (fun a : Fin n => fun ω : Ω => fun y =>
              F a.succ (coord a.succ ω) y)) j.val).map
              (fun g ω y => weightedExpect μ (F 0 (coord 0 ω)) * g ω y) =
            some (fun ω y =>
              ∏ a : Fin (n + 1),
                sourceDeltaLocalFactor μ F j.succ a (coord a ω) y)
          rw [ih (fun a ω => coord a.succ ω)
            (fun a x y => F a.succ x y) j]
          simp only [Option.map_some]
          congr 1
          funext ω y
          rw [Fin.prod_univ_succ]
          simp [sourceDeltaLocalFactor, (Fin.succ_ne_zero j).symm,
            Fin.succ_inj, Fin.succ_lt_succ_iff]

/-- Every indexed recursive pair term factors coordinatewise: positions `i`
    and `j` are sink-centered, coordinates before `j` other than `i` are
    replaced by their row means, and coordinates after `j` remain raw. -/
theorem sourcePairAt_local_factorization {Ω X Y : Type*} [Fintype Y]
    (μ : Y → ℝ) : ∀ (n : ℕ) (coord : Fin n → Ω → X)
    (F : Fin n → X → Y → ℝ) (i j : Fin n), i < j →
    sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Ω => fun y => F a (coord a ω) y))
      i.val j.val =
    some (fun ω y =>
      ∏ a : Fin n, sourcePairLocalFactor μ F i j a (coord a ω) y) := by
  intro n
  induction n with
  | zero => intro coord F i j hij; exact Fin.elim0 i
  | succ n ih =>
      intro coord F i j hij
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => omega
          | succ j =>
              rw [List.ofFn_succ]
              change (sourceDeltaAt μ
                (List.ofFn (fun a : Fin n => fun ω : Ω => fun y =>
                  F a.succ (coord a.succ ω) y)) j.val).map
                  (fun g ω y =>
                    (F 0 (coord 0 ω) y - weightedExpect μ (F 0 (coord 0 ω))) *
                      g ω y) =
                some (fun ω y =>
                  ∏ a : Fin (n + 1),
                    sourcePairLocalFactor μ F 0 j.succ a (coord a ω) y)
              rw [sourceDeltaAt_local_factorization μ n
                (fun a ω => coord a.succ ω) (fun a x y => F a.succ x y) j]
              simp only [Option.map_some]
              congr 1
              funext ω y
              rw [Fin.prod_univ_succ]
              simp [sourcePairLocalFactor, sourceDeltaLocalFactor,
                (Fin.succ_ne_zero j).symm, Fin.succ_ne_zero,
                Fin.succ_inj,
                Fin.succ_lt_succ_iff]
      | succ i =>
          cases j using Fin.cases with
          | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le (i.succ))) hij)
          | succ j =>
              rw [List.ofFn_succ]
              change (sourcePairAt μ
                (List.ofFn (fun a : Fin n => fun ω : Ω => fun y =>
                  F a.succ (coord a.succ ω) y)) i.val j.val).map
                  (fun g ω y => weightedExpect μ (F 0 (coord 0 ω)) * g ω y) =
                some (fun ω y =>
                  ∏ a : Fin (n + 1),
                    sourcePairLocalFactor μ F i.succ j.succ a (coord a ω) y)
              rw [ih (fun a ω => coord a.succ ω)
                (fun a x y => F a.succ x y) i j
                (Fin.succ_lt_succ_iff.mp hij)]
              simp only [Option.map_some]
              congr 1
              funext ω y
              rw [Fin.prod_univ_succ]
              simp [sourcePairLocalFactor, (Fin.succ_ne_zero i).symm,
                (Fin.succ_ne_zero j).symm, Fin.succ_inj,
                Fin.succ_lt_succ_iff]

/-- Split the full coordinate product of an indexed source-pair term into
    its two centered kernels and a product over all other source coordinates. -/
theorem sourcePairAt_split_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : Y → ℝ) {n : ℕ} (F : Fin n → X → Y → ℝ)
    (i j : Fin n) (hij : i < j) :
    (sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
      i.val j.val).map
        (fun g => fun p y => g (sourceTuplePairJoin i j p) y) =
    some (fun p y =>
      (F i p.1.1 y - weightedExpect μ (F i p.1.1)) *
        (F j p.1.2 y - weightedExpect μ (F j p.1.2)) *
          ∏ a : {a : Fin n // a ≠ i ∧ a ≠ j},
            sourcePairLocalFactor μ F i j a.1 (p.2 a) y) := by
  classical
  have hlocal := sourcePairAt_local_factorization μ n
    (fun a (ω : Fin n → X) => ω a) F i j hij
  rw [hlocal]
  simp only [Option.map_some]
  congr 1
  funext p y
  let H : Fin n → ℝ := fun a =>
    sourcePairLocalFactor μ F i j a (sourceTuplePairJoin i j p a) y
  have hprod1 : (∏ a : Fin n, H a) =
      H i * ∏ a : {a : Fin n // a ≠ i}, H a.1 :=
    Fintype.prod_eq_mul_prod_subtype_ne H i
  have hji : j ≠ i := ne_of_gt hij
  let e :
      {a : {a : Fin n // a ≠ i} // a ≠ ⟨j, hji⟩} ≃
        {b : {a : Fin n // a ≠ i} // b.1 ≠ j} := {
    toFun := fun a => ⟨a.1, by
      intro h
      apply a.2
      apply Subtype.ext
      exact h⟩
    invFun := fun b => ⟨b.1, by
      intro h
      apply b.2
      exact congrArg Subtype.val h⟩
    left_inv := by intro a; apply Subtype.ext; rfl
    right_inv := by intro b; apply Subtype.ext; rfl }
  have hprod2 :
      (∏ a : {a : Fin n // a ≠ i}, H a.1) =
        H j * ∏ b : {b : {a : Fin n // a ≠ i} // b.1 ≠ j}, H b.1.1 := by
    calc
      (∏ a : {a : Fin n // a ≠ i}, H a.1) =
          H j * ∏ a : {a : {a : Fin n // a ≠ i} // a ≠ ⟨j, hji⟩},
            H a.1.1 :=
        Fintype.prod_eq_mul_prod_subtype_ne
          (fun a : {a : Fin n // a ≠ i} => H a.1) ⟨j, hji⟩
      _ = H j * ∏ b : {b : {a : Fin n // a ≠ i} // b.1 ≠ j},
            H b.1.1 := by
        congr 1
        exact Fintype.prod_equiv e (fun a => H a.1.1) (fun b => H b.1.1)
          (by intro a; rfl)
  have hrest :
      (∏ b : {b : {a : Fin n // a ≠ i} // b.1 ≠ j}, H b.1.1) =
        ∏ a : {a : Fin n // a ≠ i ∧ a ≠ j},
          sourcePairLocalFactor μ F i j a.1 (p.2 a) y := by
    exact Fintype.prod_equiv (sourceTupleRestEquiv i j)
      (fun b : {b : {a : Fin n // a ≠ i} // b.1 ≠ j} => H b.1.1)
      (fun a : {a : Fin n // a ≠ i ∧ a ≠ j} =>
        sourcePairLocalFactor μ F i j a.1 (p.2 a) y)
      (by
        intro b
        simp [H, sourceTupleRestEquiv, sourceTuplePairJoin,
          sourcePairLocalFactor, b.1.2, b.2])
  have hHi : H i = F i p.1.1 y - weightedExpect μ (F i p.1.1) := by
    simp [H, sourceTuplePairJoin, sourcePairLocalFactor]
  have hHj : H j = F j p.1.2 y - weightedExpect μ (F j p.1.2) := by
    simp [H, sourceTuplePairJoin, sourcePairLocalFactor, hij.ne,
      ne_comm.mpr hij.ne]
  rw [hprod1, hprod2, hHi, hHj, hrest]
  ring

/-- Membership in the actual recursive source-pair list yields the exact
    centered-pair/shared-coordinate factorization after splitting the old
    tuple at its two selected incoming coordinates. -/
theorem sourcePairTerms_local_split_factorization {X Y : Type*} [Fintype X]
    [Fintype Y] (μ : Y → ℝ) (n : ℕ) (F : Fin n → X → Y → ℝ)
    (g : (Fin n → X) → Y → ℝ)
    (hg : g ∈ sourcePairTerms μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))) :
    ∃ i j : Fin n, i < j ∧
      (fun p y => g (sourceTuplePairJoin i j p) y) =
        (fun p y =>
          (F i p.1.1 y - weightedExpect μ (F i p.1.1)) *
            (F j p.1.2 y - weightedExpect μ (F j p.1.2)) *
              ∏ a : {a : Fin n // a ≠ i ∧ a ≠ j},
                sourcePairLocalFactor μ F i j a.1 (p.2 a) y) := by
  classical
  obtain ⟨i₀, j₀, hij₀, hlen, hmem⟩ :=
    sourcePairAt_mem μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
      g hg
  have hj₀ : j₀ < n := by simpa using hlen
  have hi₀ : i₀ < n := lt_trans hij₀ hj₀
  let i : Fin n := ⟨i₀, hi₀⟩
  let j : Fin n := ⟨j₀, hj₀⟩
  have hij : i < j := by simpa [i, j] using hij₀
  have hmem' : sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
        i.val j.val = some g := by simpa [i, j] using hmem
  have hsplit := sourcePairAt_split_factorization μ F i j hij
  rw [hmem'] at hsplit
  refine ⟨i, j, hij, ?_⟩
  simpa only [Option.map_some] using Option.some.inj hsplit

/-- Apply the Q0/Q1 weighted rearrangement to an actual recursive source-pair
    term with a product old-edge weight. The source tuple is reindexed by the
    two selected coordinates and the shared rest tuple. -/
theorem weightedSourcePairTerm_actual_Q0_Q1
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (E : Finset (Fin n × Fin n))
    (oldK : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (hij : i < j)
    (g : (Fin n → X) → Y → ℝ)
    (hg : sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
        i.val j.val = some g) :
    weightedSourcePairTerm
      (fun ω => uniformWeight (Ω := Fin n → X) ω *
        (sourceTupleOldEdgeProduct E oldK ω : ℝ))
      (uniformWeight (Ω := Y)) g =
    ∑ z : {a : Fin n // a ≠ i ∧ a ≠ j} → X,
      uniformWeight (Ω := ({a : Fin n // a ≠ i ∧ a ≠ j} → X)) z *
        (sourcePairQ0 E oldK i j z : ℝ) *
          ∑ xx : X × X,
            uniformWeight (Ω := X × X) xx *
              (sourcePairQ1 E oldK i j xx z : ℝ) *
                conditionedPairSummand
                  (fun x y => F i x y - weightedExpect μ (F i x))
                  (fun x y => F j x y - weightedExpect μ (F j x))
                  (fun z y =>
                    ∏ a : {a : Fin n // a ≠ i ∧ a ≠ j},
                      sourcePairLocalFactor μ F i j a.1 (z a) y)
                  xx.1 xx.2 z := by
  classical
  let R : Type := {a : Fin n // a ≠ i ∧ a ≠ j}
  let e : (Fin n → X) ≃ ((X × X) × (R → X)) :=
    sourceTuplePairEquiv i j (ne_of_lt hij)
  let q0 : (R → X) → NNReal := sourcePairQ0 E oldK i j
  let q1 : (X × X) → (R → X) → NNReal := sourcePairQ1 E oldK i j
  let J : X → Y → ℝ := fun x y => F i x y - weightedExpect μ (F i x)
  let K : X → Y → ℝ := fun x y => F j x y - weightedExpect μ (F j x)
  let U : (R → X) → Y → ℝ := fun z y =>
    ∏ a : R, sourcePairLocalFactor μ F i j a.1 (z a) y
  have hsplit := sourcePairAt_split_factorization μ F i j hij
  rw [hg] at hsplit
  have hfactor : ∀ p y, g (sourceTuplePairJoin i j p) y =
      J p.1.1 y * K p.1.2 y * U p.2 y := by
    intro p y
    have hfun := Option.some.inj hsplit
    exact congrFun (congrFun hfun p) y
  have hsourceReindex :
      weightedSourcePairTerm
        (fun ω => uniformWeight (Ω := Fin n → X) ω *
          (sourceTupleOldEdgeProduct E oldK ω : ℝ))
        (uniformWeight (Ω := Y)) g =
      weightedSourcePairTerm
        (fun p => uniformWeight (Ω := (X × X) × (R → X)) p *
          (q0 p.2 : ℝ) * (q1 p.1 p.2 : ℝ))
        (uniformWeight (Ω := Y))
        (fun p y => J p.1.1 y * K p.1.2 y * U p.2 y) := by
    unfold weightedSourcePairTerm
    apply Fintype.sum_equiv e
    intro ω
    have hweight :
        uniformWeight (Ω := Fin n → X) ω =
          uniformWeight (Ω := (X × X) × (R → X)) (e ω) := by
      unfold uniformWeight
      rw [Fintype.card_congr e]
    have hjoin : sourceTuplePairJoin i j (e ω) = ω := e.left_inv ω
    have hold :
        sourceTupleOldEdgeProduct E oldK ω = q0 (e ω).2 * q1 (e ω).1 (e ω).2 := by
      calc
        sourceTupleOldEdgeProduct E oldK ω =
            sourceTupleOldEdgeProduct E oldK (sourceTuplePairJoin i j (e ω)) :=
          congrArg (sourceTupleOldEdgeProduct E oldK) hjoin.symm
        _ = sourcePairQ0 E oldK i j (e ω).2 *
            sourcePairQ1 E oldK i j (e ω).1 (e ω).2 :=
          sourceTupleOldEdgeProduct_eq_sourcePairQ0_mul_Q1 E oldK i j
            (e ω).1 (e ω).2
    have hkernel :
        weightedExpect (uniformWeight (Ω := Y)) (g ω) =
          weightedExpect (uniformWeight (Ω := Y))
            (fun y => J (e ω).1.1 y * K (e ω).1.2 y * U (e ω).2 y) := by
      calc
        weightedExpect (uniformWeight (Ω := Y)) (g ω) =
            weightedExpect (uniformWeight (Ω := Y))
              (g (sourceTuplePairJoin i j (e ω))) := by
          congr 1
          exact congrArg g hjoin.symm
        _ = weightedExpect (uniformWeight (Ω := Y))
              (fun y => J (e ω).1.1 y * K (e ω).1.2 y * U (e ω).2 y) := by
          congr 1
          funext y
          exact hfactor (e ω) y
    change uniformWeight (Ω := Fin n → X) ω *
        (sourceTupleOldEdgeProduct E oldK ω : ℝ) *
          weightedExpect (uniformWeight (Ω := Y)) (g ω) =
      uniformWeight (Ω := (X × X) × (R → X)) (e ω) *
        (q0 (e ω).2 : ℝ) * (q1 (e ω).1 (e ω).2 : ℝ) *
          weightedExpect (uniformWeight (Ω := Y))
            (fun y => J (e ω).1.1 y * K (e ω).1.2 y * U (e ω).2 y)
    rw [hweight, hold, NNReal.coe_mul, hkernel]
    ring
  calc
    weightedSourcePairTerm
        (fun ω => uniformWeight (Ω := Fin n → X) ω *
          (sourceTupleOldEdgeProduct E oldK ω : ℝ))
        (uniformWeight (Ω := Y)) g =
      weightedSourcePairTerm
        (fun p => uniformWeight (Ω := (X × X) × (R → X)) p *
          (q0 p.2 : ℝ) * (q1 p.1 p.2 : ℝ))
        (uniformWeight (Ω := Y))
        (fun p y => J p.1.1 y * K p.1.2 y * U p.2 y) := hsourceReindex
    _ = ∑ z : R → X,
        uniformWeight (Ω := R → X) z * (q0 z : ℝ) *
          ∑ xx : X × X,
            uniformWeight (Ω := X × X) xx * (q1 xx z : ℝ) *
              conditionedPairSummand J K U xx.1 xx.2 z :=
      weightedSourcePairTerm_eq_uniform_Q0_Q1_summand q0 q1 J K U

/-- The Q0/Q1-conditioned real source average associated to a specified pair
    of centered coordinates in an actual source term. -/
noncomputable def sourcePairActualQ0Q1Sum
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (E : Finset (Fin n × Fin n))
    (oldK : Fin n → Fin n → X → X → NNReal) (i j : Fin n) : ℝ :=
  ∑ z : {a : Fin n // a ≠ i ∧ a ≠ j} → X,
    uniformWeight (Ω := ({a : Fin n // a ≠ i ∧ a ≠ j} → X)) z *
      (sourcePairQ0 E oldK i j z : ℝ) *
        ∑ xx : X × X,
          uniformWeight (Ω := X × X) xx *
            (sourcePairQ1 E oldK i j xx z : ℝ) *
              conditionedPairSummand
                (fun x y => F i x y - weightedExpect μ (F i x))
                (fun x y => F j x y - weightedExpect μ (F j x))
                (fun z y =>
                  ∏ a : {a : Fin n // a ≠ i ∧ a ≠ j},
                    sourcePairLocalFactor μ F i j a.1 (z a) y)
                xx.1 xx.2 z

/-- Every actual member of `sourcePairTerms` admits the applied Q0/Q1
    weighted-sum rearrangement, with the index pair supplied by membership. -/
theorem weightedSourcePairTerm_actual_sourcePairTerms_Q0_Q1
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (E : Finset (Fin n × Fin n))
    (oldK : Fin n → Fin n → X → X → NNReal)
    (g : (Fin n → X) → Y → ℝ)
    (hg : g ∈ sourcePairTerms μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))) :
    ∃ i j : Fin n, i < j ∧
      weightedSourcePairTerm
        (fun ω => uniformWeight (Ω := Fin n → X) ω *
          (sourceTupleOldEdgeProduct E oldK ω : ℝ))
        (uniformWeight (Ω := Y)) g =
          sourcePairActualQ0Q1Sum μ F E oldK i j := by
  classical
  obtain ⟨i₀, j₀, hij₀, hlen, hmem⟩ :=
    sourcePairAt_mem μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
      g hg
  have hj₀ : j₀ < n := by simpa using hlen
  have hi₀ : i₀ < n := lt_trans hij₀ hj₀
  let i : Fin n := ⟨i₀, hi₀⟩
  let j : Fin n := ⟨j₀, hj₀⟩
  have hij : i < j := by simpa [i, j] using hij₀
  have hmem' : sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
        i.val j.val = some g := by simpa [i, j] using hmem
  refine ⟨i, j, hij, ?_⟩
  simpa [sourcePairActualQ0Q1Sum] using
    weightedSourcePairTerm_actual_Q0_Q1 μ F E oldK i j hij g hmem'

/-- The actual weighted signed pair term is bounded by the finite tilt
prefactor times the U2/G-derived mixed-root cap. The `q₀/q₁` caps, deleted
mass, and exact old-count normalization remain explicit. -/
theorem conditionedPair_actual_weighted_signed_term_bound_from_tests
    {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    [Nonempty X] [Nonempty X'] [Nonempty Y]
    {m : ℕ} (Z : Fin m → Type*) [∀ i, Fintype (Z i)]
    [∀ i, Nonempty (Z i)]
    (k P r : ℕ) (hk : 0 < k) (hP : 0 < P)
    (hPe : Even P) (hr : 4 ≤ r) (hre : Even r)
    (FLeft : X → Y → ℝ) (FRight : X' → Y → ℝ)
    (F : ∀ i : Fin m, Z i → Y → ℝ)
    (isDegree : Fin m → Bool)
    (s δ G : ℝ) (hs2 : 2 < s) (hs4 : s < 4)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G)
    (hbudget : 2 / s + (m : ℝ) / (r : ℝ) ≤ 1)
    (hFLeft : ∀ x y, 0 ≤ FLeft x y)
    (hFRight : ∀ x y, 0 ≤ FRight x y)
    (hF : ∀ i x y, 0 ≤ F i x y)
    (hU2Left :
      (uniformU2Norm P (fun x y => FLeft x y - uniformRowMean FLeft x)) ^ 2 ≤ δ)
    (hU2Right :
      (uniformU2Norm P (fun x y => FRight x y - uniformRowMean FRight x)) ^ 2 ≤ δ)
    (hGridLeft : uniformGridRawNormReal r (k * P) FLeft ≤ G)
    (hGridRight : uniformGridRawNormReal r (k * P) FRight ≤ G)
    (hGrid : ∀ i : Fin m, uniformGridRawNormReal r (k * P) (F i) ≤ G)
    (q₁ : (X × X') → (∀ i, Z i) → NNReal)
    (q₀ : (∀ i, Z i) → NNReal) (B A₀ C Q : NNReal)
    (hq₁ : ∀ xx z, q₁ xx z ≤ B)
    (hq₀ : ∀ z, q₀ z ≤ A₀)
    (hdeleted :
      (∑ z ∈ (Finset.univ : Finset (∀ i, Z i)),
        uniformNNWeight (Ω := ∀ i, Z i) z * q₀ z) ≤ C * Q)
    (hcount :
      (∑ z ∈ (Finset.univ : Finset (∀ i, Z i)),
        uniformNNWeight (Ω := ∀ i, Z i) z * q₀ z *
          (∑ xx ∈ (Finset.univ : Finset (X × X')),
            uniformNNWeight (Ω := X × X') xx * q₁ xx z)) = Q) :
    |∑ z ∈ (Finset.univ : Finset (∀ i, Z i)),
       (uniformNNWeight (Ω := ∀ i, Z i) z : ℝ) * (q₀ z : ℝ) *
         (∑ xx ∈ (Finset.univ : Finset (X × X')),
           (uniformNNWeight (Ω := X × X') xx : ℝ) * (q₁ xx z : ℝ) *
             conditionedPairSummand
               (fun x y => FLeft x y - uniformRowMean FLeft x)
               (fun x y => FRight x y - uniformRowMean FRight x)
               (fun z y => ∏ i : Fin m,
                 (if isDegree i then uniformRowMean (F i) (z i) else F i (z i) y))
               xx.1 xx.2 z)| ≤
      (((B ^ (1 / (P : ℝ)) *
        (A₀ * B ^ (1 - 1 / (P : ℝ))) ^
          ((1 / (P : ℝ)) * (1 / (k : ℝ))) *
        (C ^ (1 / (P : ℝ)) * Q) ^
          (1 - (1 / (P : ℝ)) * (1 / (k : ℝ)))) : NNReal) : ℝ) *
        (G ^ m * (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1)) := by
  classical
  let Zall := ∀ i : Fin m, Z i
  let Xpair := X × X'
  let P₀ : ℝ := ((k * P : ℕ) : ℝ)
  let Pℝ : ℝ := (P : ℝ)
  let rootExp : ℝ := 1 / P₀
  let cap : ℝ := G ^ m * (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1)
  let Tpair : Xpair → Zall → ℝ := fun xx z =>
    conditionedPairSummand
      (fun x y => FLeft x y - uniformRowMean FLeft x)
      (fun x y => FRight x y - uniformRowMean FRight x)
      (fun z y => ∏ i : Fin m,
        (if isDegree i then uniformRowMean (F i) (z i) else F i (z i) y))
      xx.1 xx.2 z
  let V : NNReal :=
    ∑ z : Zall, uniformNNWeight (Ω := Zall) z *
      (∑ xx : Xpair, uniformNNWeight (Ω := Xpair) xx *
        (absToNNReal (Tpair xx z)) ^ Pℝ) ^ (P₀ / Pℝ)
  let M : NNReal :=
    ∑ z : Zall, uniformNNWeight (Ω := Zall) z *
      (∑ xx : Xpair, uniformNNWeight (Ω := Xpair) xx *
        (absToNNReal (Tpair xx z)) ^ (P : ℝ)) ^ k
  let pref : NNReal :=
    B ^ (1 / Pℝ) *
      (A₀ * B ^ (1 - 1 / Pℝ)) ^ rootExp *
        (C ^ (1 / Pℝ) * Q) ^ (1 - rootExp)
  have hP2 : 2 ≤ P := by
    rcases hPe with ⟨j, hj⟩
    omega
  have hk1 : 1 ≤ k := by omega
  have hP₀two : 2 ≤ k * P := by
    calc
      2 ≤ P := hP2
      _ = 1 * P := by simp
      _ ≤ k * P := Nat.mul_le_mul_right P hk1
  have hPgt : 1 < Pℝ := by
    dsimp [Pℝ]
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hP2)
  have hP₀gt : 1 < P₀ := by
    dsimp [P₀]
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hP₀two)
  have hP₀pos : 0 < P₀ := by linarith
  have hPpos : 0 < Pℝ := by linarith
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hratio : P₀ / Pℝ = (k : ℝ) := by
    dsimp [P₀, Pℝ]
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hPpos]
  have hratioExpanded : (k : ℝ) * (P : ℝ) / (P : ℝ) = (k : ℝ) := by
    field_simp [ne_of_gt hPpos]
  have hrootExp_finite : rootExp = (1 / Pℝ) * (1 / (k : ℝ)) := by
    dsimp [P₀, Pℝ, rootExp]
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hPpos, ne_of_gt hkR]
  have hMreal : (M : ℝ) =
      weightedExpect (uniformWeight (Ω := Zall))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := Xpair))
            (fun xx => Tpair xx z ^ P)) ^ k) := by
    simpa [M, Tpair, Zall, Xpair] using
      uniformNN_pair_abs_moment_eq_real k P Tpair hPe
  have hmixed_nonneg :
      0 ≤ weightedExpect (uniformWeight (Ω := Zall))
        (fun z =>
          (weightedExpect (uniformWeight (Ω := Xpair))
            (fun xx => Tpair xx z ^ P)) ^ k) := by
    rw [← hMreal]
    positivity
  have htests := conditionedPair_actual_mixed_root_bound_from_tests
    (Z := Z) k P r hk hP hPe hr hre FLeft FRight F isDegree s δ G
    hs2 hs4 hδ hG hbudget hFLeft hFRight hF hU2Left hU2Right
    hGridLeft hGridRight hGrid
  have hMroot_real : (M : ℝ) ^ rootExp ≤ cap := by
    have htests' := htests
    rw [abs_of_nonneg hmixed_nonneg] at htests'
    rw [← hMreal] at htests'
    simpa [cap, P₀, rootExp] using htests'
  have hcap_nonneg : 0 ≤ cap := by
    dsimp [cap]
    positivity
  have hMroot_nn : M ^ rootExp ≤ cap.toNNReal := by
    have hcast : ((M ^ rootExp : NNReal) : ℝ) ≤ (cap.toNNReal : ℝ) := by
      rw [NNReal.coe_rpow, Real.coe_toNNReal cap hcap_nonneg]
      exact hMroot_real
    exact NNReal.coe_le_coe.mp hcast
  have hμ :
      (∑ xx ∈ (Finset.univ : Finset Xpair), uniformNNWeight (Ω := Xpair) xx) = 1 :=
    uniformNNWeight_sum_eq_one
  have hfinite := finite_conditioned_signed_pair_term_bound_p0
    (Finset.univ : Finset Xpair) (Finset.univ : Finset Zall)
    (uniformNNWeight (Ω := Xpair)) (uniformNNWeight (Ω := Zall))
    q₁ q₀ Tpair (P := Pℝ) (P₀ := P₀) hPgt hP₀gt B A₀ C Q hμ
    (by intro xx hxx z hz; exact hq₁ xx z)
    (by intro z hz; exact hq₀ z) hdeleted hcount
  have hnorm_eq :
      V ^ rootExp = M ^ rootExp := by
    dsimp [V]
    calc
      (∑ z ∈ (Finset.univ : Finset Zall), uniformNNWeight (Ω := Zall) z *
        (∑ xx ∈ (Finset.univ : Finset Xpair),
          uniformNNWeight (Ω := Xpair) xx *
            (absToNNReal (Tpair xx z)) ^ Pℝ) ^ (P₀ / Pℝ)) ^ rootExp =
        (∑ z ∈ (Finset.univ : Finset Zall), uniformNNWeight (Ω := Zall) z *
          (∑ xx ∈ (Finset.univ : Finset Xpair),
            uniformNNWeight (Ω := Xpair) xx *
              (absToNNReal (Tpair xx z)) ^ Pℝ) ^ (k : ℝ)) ^ rootExp := by
          rw [hratio]
      _ = M ^ rootExp := by
        congr 1
        dsimp [M]
        refine Finset.sum_congr rfl ?_
        intro z hz
        congr 1
        exact NNReal.rpow_natCast _ k
  have hfinite_base :
      |∑ z ∈ (Finset.univ : Finset Zall),
        (uniformNNWeight (Ω := Zall) z : ℝ) * (q₀ z : ℝ) *
          (∑ xx ∈ (Finset.univ : Finset Xpair),
            (uniformNNWeight (Ω := Xpair) xx : ℝ) * (q₁ xx z : ℝ) *
              Tpair xx z)| ≤ ((pref * V ^ rootExp : NNReal) : ℝ) := by
    simpa [pref, Pℝ, P₀, hratio, hratioExpanded, hrootExp_finite,
      V] using hfinite
  have hfinite' :
      |∑ z ∈ (Finset.univ : Finset Zall),
        (uniformNNWeight (Ω := Zall) z : ℝ) * (q₀ z : ℝ) *
          (∑ xx ∈ (Finset.univ : Finset Xpair),
            (uniformNNWeight (Ω := Xpair) xx : ℝ) * (q₁ xx z : ℝ) *
              Tpair xx z)| ≤ ((pref * M ^ rootExp : NNReal) : ℝ) := by
    calc
      |∑ z ∈ (Finset.univ : Finset Zall),
          (uniformNNWeight (Ω := Zall) z : ℝ) * (q₀ z : ℝ) *
            (∑ xx ∈ (Finset.univ : Finset Xpair),
              (uniformNNWeight (Ω := Xpair) xx : ℝ) * (q₁ xx z : ℝ) *
                Tpair xx z)| ≤ ((pref * V ^ rootExp : NNReal) : ℝ) := hfinite_base
      _ = ((pref * M ^ rootExp : NNReal) : ℝ) := by rw [hnorm_eq]
  have hprod_nn : pref * M ^ rootExp ≤ pref * cap.toNNReal :=
    mul_le_mul_of_nonneg_left hMroot_nn (by positivity)
  have hprod_real :
      ((pref * M ^ rootExp : NNReal) : ℝ) ≤
        ((pref * cap.toNNReal : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr hprod_nn
  have hcoeff : ((pref * cap.toNNReal : NNReal) : ℝ) =
      (pref : ℝ) * cap := by
    rw [NNReal.coe_mul, Real.coe_toNNReal cap hcap_nonneg]
  simpa [Tpair, Zall, Xpair, pref, Pℝ, cap, hrootExp_finite] using
    (hfinite'.trans (hprod_real.trans_eq hcoeff))

/-- Apply the checked conditioned-pair bound to an actual source-pair term.
    The shared coordinates are reindexed to `Fin (card rest)`, with one
    independent copy of the common finite source type per original coordinate.
    The exact count normalization is supplied by the old-graph count identity. -/
theorem weightedSourcePairTerm_actual_bound_of_tests
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (E : Finset (Fin n × Fin n))
    (oldK : Fin n → Fin n → X → X → NNReal)
    (i j : Fin n) (hij : i < j)
    (g : (Fin n → X) → Y → ℝ)
    (hg : sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
        i.val j.val = some g)
    (k P r : ℕ) (hk : 0 < k) (hP : 0 < P) (hPe : Even P)
    (hr : 4 ≤ r) (hre : Even r)
    (s δ G : ℝ) (hs2 : 2 < s) (hs4 : s < 4)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G)
    (hbudget : 2 / s +
      (Fintype.card ({a : Fin n // a ≠ i ∧ a ≠ j} : Type) : ℝ) / (r : ℝ) ≤ 1)
    (hμ : μ = uniformWeight (Ω := Y))
    (hF : ∀ a x y, 0 ≤ F a x y)
    (hU2i : (uniformU2Norm P
      (fun x y => F i x y - uniformRowMean (F i) x)) ^ 2 ≤ δ)
    (hU2j : (uniformU2Norm P
      (fun x y => F j x y - uniformRowMean (F j) x)) ^ 2 ≤ δ)
    (hGrid : ∀ a : Fin n, uniformGridRawNormReal r (k * P) (F a) ≤ G)
    (A₀ B C : NNReal)
    (hq₀ : ∀ z, sourcePairQ0 E oldK i j z ≤ A₀)
    (hq₁ : ∀ xx z, sourcePairQ1 E oldK i j xx z ≤ B)
    (hdeleted :
      (∑ z : {a : Fin n // a ≠ i ∧ a ≠ j} → X,
        uniformNNWeight (Ω := ({a : Fin n // a ≠ i ∧ a ≠ j} → X)) z *
          sourcePairQ0 E oldK i j z) ≤
        C * sourceTupleOldEdgeCount E oldK) :
    |weightedSourcePairTerm
      (fun ω => uniformWeight (Ω := Fin n → X) ω *
        (sourceTupleOldEdgeProduct E oldK ω : ℝ))
      (uniformWeight (Ω := Y)) g| ≤
      (((B ^ (1 / (P : ℝ)) *
        (A₀ * B ^ (1 - 1 / (P : ℝ))) ^
          ((1 / (P : ℝ)) * (1 / (k : ℝ))) *
        (C ^ (1 / (P : ℝ)) * sourceTupleOldEdgeCount E oldK) ^
          (1 - (1 / (P : ℝ)) * (1 / (k : ℝ)))) : NNReal) : ℝ) *
        (G ^ (Fintype.card ({a : Fin n // a ≠ i ∧ a ≠ j} : Type) : ℕ) *
          (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1)) := by
  classical
  let R : Type := {a : Fin n // a ≠ i ∧ a ≠ j}
  let m : ℕ := Fintype.card R
  let ρ : R ≃ Fin m := Fintype.equivFin R
  let ePi : (R → X) ≃ (Fin m → X) := {
    toFun := fun z b => z (ρ.symm b)
    invFun := fun z a => z (ρ a)
    left_inv := by intro z; funext a; simp
    right_inv := by intro z; funext b; simp }
  let q₀R : (R → X) → NNReal := sourcePairQ0 E oldK i j
  let q₁R : (X × X) → (R → X) → NNReal := sourcePairQ1 E oldK i j
  let q₀ : (Fin m → X) → NNReal := fun z => q₀R (ePi.symm z)
  let q₁ : (X × X) → (Fin m → X) → NNReal := fun xx z => q₁R xx (ePi.symm z)
  let Fshared : Fin m → X → Y → ℝ := fun b => F (ρ.symm b).1
  let isDegree : Fin m → Bool := fun b =>
    if (ρ.symm b).1.val < j.val then true else false
  let UFin : (Fin m → X) → Y → ℝ := fun z y =>
    ∏ b : Fin m,
      (if isDegree b then uniformRowMean (Fshared b) (z b) else Fshared b (z b) y)
  let UR : (R → X) → Y → ℝ := fun z y =>
    ∏ a : R, sourcePairLocalFactor μ F i j a.1 (z a) y
  let Q : NNReal := sourceTupleOldEdgeCount E oldK
  have hcountR := sourceTupleOldEdgeCount_eq_Q0_Q1 E oldK i j (ne_of_lt hij)
  have hcount :
      (∑ z : Fin m → X, uniformNNWeight (Ω := Fin m → X) z * q₀ z *
        ∑ xx : X × X, uniformNNWeight (Ω := X × X) xx * q₁ xx z) = Q := by
    have hweight (z : R → X) :
        uniformNNWeight (Ω := R → X) z =
          uniformNNWeight (Ω := Fin m → X) (ePi z) := by
      apply NNReal.coe_injective
      change uniformWeight (Ω := R → X) z =
        uniformWeight (Ω := Fin m → X) (ePi z)
      unfold uniformWeight
      rw [Fintype.card_congr ePi]
    have hreindex :
        (∑ z : R → X, uniformNNWeight (Ω := R → X) z * q₀R z *
          ∑ xx : X × X, uniformNNWeight (Ω := X × X) xx * q₁R xx z) =
        (∑ z : Fin m → X, uniformNNWeight (Ω := Fin m → X) z * q₀ z *
          ∑ xx : X × X, uniformNNWeight (Ω := X × X) xx * q₁ xx z) := by
      apply Fintype.sum_equiv ePi
      intro z
      simp [q₀, q₁, q₀R, q₁R, hweight z, ePi]
    calc
      (∑ z : Fin m → X, uniformNNWeight (Ω := Fin m → X) z * q₀ z *
        ∑ xx : X × X, uniformNNWeight (Ω := X × X) xx * q₁ xx z) =
        ∑ z : R → X, uniformNNWeight (Ω := R → X) z * q₀R z *
          ∑ xx : X × X, uniformNNWeight (Ω := X × X) xx * q₁R xx z := hreindex.symm
      _ = Q := by simpa [Q, q₀R, q₁R] using hcountR.symm
  have hdeletedFin :
      (∑ z : Fin m → X, uniformNNWeight (Ω := Fin m → X) z * q₀ z) ≤ C * Q := by
    have hreindex :
        (∑ z : R → X, uniformNNWeight (Ω := R → X) z * q₀R z) =
        (∑ z : Fin m → X, uniformNNWeight (Ω := Fin m → X) z * q₀ z) := by
      apply Fintype.sum_equiv ePi
      intro z
      have hweight :
          uniformNNWeight (Ω := R → X) z =
            uniformNNWeight (Ω := Fin m → X) (ePi z) := by
        apply NNReal.coe_injective
        change uniformWeight (Ω := R → X) z =
          uniformWeight (Ω := Fin m → X) (ePi z)
        unfold uniformWeight
        rw [Fintype.card_congr ePi]
      simp [q₀, q₀R, hweight, ePi]
    rw [← hreindex]
    simpa [Q, q₀R] using hdeleted
  have hq₀Fin : ∀ z, q₀ z ≤ A₀ := by
    intro z
    exact hq₀ (ePi.symm z)
  have hq₁Fin : ∀ xx z, q₁ xx z ≤ B := by
    intro xx z
    exact hq₁ xx (ePi.symm z)
  have hFshared : ∀ b x y, 0 ≤ Fshared b x y := by
    intro b x y
    exact hF (ρ.symm b).1 x y
  have hGridShared :
      ∀ b : Fin m, uniformGridRawNormReal r (k * P) (Fshared b) ≤ G := by
    intro b
    exact hGrid (ρ.symm b).1
  have hUR : ∀ z : Fin m → X, ∀ y : Y,
      UR (ePi.symm z) y = UFin z y := by
    intro z y
    have hlocal (a : R) :
        sourcePairLocalFactor μ F i j a.1 (ePi.symm z a) y =
          (if isDegree (ρ a) then
            uniformRowMean (Fshared (ρ a)) (z (ρ a))
           else Fshared (ρ a) (z (ρ a)) y) := by
      by_cases hlt : a.1.val < j.val
      · have hltFin : a.1 < j := Fin.lt_iff_val_lt_val.mpr hlt
        simp [sourcePairLocalFactor, hlt, hltFin, a.2.1, a.2.2,
          isDegree, Fshared, ePi, uniformRowMean, hμ]
      · have hltFin : ¬ a.1 < j := by
          intro h
          exact hlt (Fin.lt_iff_val_lt_val.mp h)
        simp [sourcePairLocalFactor, hlt, hltFin, a.2.1, a.2.2,
          isDegree, Fshared, ePi, uniformRowMean, hμ]
    unfold UR UFin
    exact Fintype.prod_equiv ρ
      (fun a : R => sourcePairLocalFactor μ F i j a.1 (ePi.symm z a) y)
      (fun b : Fin m =>
        if isDegree b then uniformRowMean (Fshared b) (z b) else Fshared b (z b) y)
      hlocal
  have hsum : sourcePairActualQ0Q1Sum μ F E oldK i j =
      (∑ z : Fin m → X,
        (uniformNNWeight (Ω := Fin m → X) z : ℝ) * (q₀ z : ℝ) *
          ∑ xx : X × X,
            (uniformNNWeight (Ω := X × X) xx : ℝ) * (q₁ xx z : ℝ) *
              conditionedPairSummand
                (fun x y => F i x y - weightedExpect μ (F i x))
                (fun x y => F j x y - weightedExpect μ (F j x))
                (fun z y => UFin z y) xx.1 xx.2 z) := by
    unfold sourcePairActualQ0Q1Sum
    apply Fintype.sum_equiv ePi
    intro z
    have hweight : uniformWeight (Ω := R → X) z =
        uniformWeight (Ω := Fin m → X) (ePi z) := by
      unfold uniformWeight
      rw [Fintype.card_congr ePi]
    have hshared : UR z = UFin (ePi z) := by
      funext y
      simpa [ePi] using hUR (ePi z) y
    have hq0 : q₀R z = q₀ (ePi z) := by
      simp [q₀, q₀R, ePi]
    have hq1 (xx : X × X) : q₁R xx z = q₁ xx (ePi z) := by
      simp [q₁, q₁R, ePi]
    have hkernel (xx : X × X) :
        conditionedPairSummand
            (fun x y => F i x y - weightedExpect μ (F i x))
            (fun x y => F j x y - weightedExpect μ (F j x))
            UR xx.1 xx.2 z =
          conditionedPairSummand
            (fun x y => F i x y - weightedExpect μ (F i x))
            (fun x y => F j x y - weightedExpect μ (F j x))
            UFin xx.1 xx.2 (ePi z) := by
      unfold conditionedPairSummand
      rw [hshared]
    change uniformWeight (Ω := R → X) z * (q₀R z : ℝ) *
        (∑ xx : X × X, uniformWeight (Ω := X × X) xx *
          (q₁R xx z : ℝ) *
            conditionedPairSummand
              (fun x y => F i x y - weightedExpect μ (F i x))
              (fun x y => F j x y - weightedExpect μ (F j x))
              UR xx.1 xx.2 z) =
      uniformWeight (Ω := Fin m → X) (ePi z) * (q₀ (ePi z) : ℝ) *
        (∑ xx : X × X, uniformWeight (Ω := X × X) xx *
          (q₁ xx (ePi z) : ℝ) *
            conditionedPairSummand
              (fun x y => F i x y - weightedExpect μ (F i x))
              (fun x y => F j x y - weightedExpect μ (F j x))
              UFin xx.1 xx.2 (ePi z))
    rw [hweight, hq0]
    congr 1
    apply Finset.sum_congr rfl
    intro xx hxx
    rw [hq1, hkernel]
  have hbound := conditionedPair_actual_weighted_signed_term_bound_from_tests
    (Z := fun _ : Fin m => X) k P r hk hP hPe hr hre
    (F i) (F j) Fshared isDegree s δ G hs2 hs4 hδ hG hbudget
    (by intro x y; exact hF i x y)
    (by intro x y; exact hF j x y)
    hFshared hU2i hU2j (hGrid i) (hGrid j) hGridShared
    q₁ q₀ B A₀ C Q hq₁Fin hq₀Fin hdeletedFin hcount
  have hsumUniform : sourcePairActualQ0Q1Sum μ F E oldK i j =
      (∑ z : Fin m → X,
        (uniformNNWeight (Ω := Fin m → X) z : ℝ) * (q₀ z : ℝ) *
          ∑ xx : X × X,
            (uniformNNWeight (Ω := X × X) xx : ℝ) * (q₁ xx z : ℝ) *
              conditionedPairSummand
                (fun x y => F i x y - uniformRowMean (F i) x)
                (fun x y => F j x y - uniformRowMean (F j) x)
                (fun z y => UFin z y) xx.1 xx.2 z) := by
    simpa [hμ, uniformRowMean] using hsum
  have hsourceSum :
      weightedSourcePairTerm
        (fun ω => uniformWeight (Ω := Fin n → X) ω *
          (sourceTupleOldEdgeProduct E oldK ω : ℝ))
        (uniformWeight (Ω := Y)) g = sourcePairActualQ0Q1Sum μ F E oldK i j := by
    simpa [sourcePairActualQ0Q1Sum] using
      weightedSourcePairTerm_actual_Q0_Q1 μ F E oldK i j hij g hg
  calc
    |weightedSourcePairTerm
      (fun ω => uniformWeight (Ω := Fin n → X) ω *
        (sourceTupleOldEdgeProduct E oldK ω : ℝ))
      (uniformWeight (Ω := Y)) g| =
        |sourcePairActualQ0Q1Sum μ F E oldK i j| := by
          exact congrArg abs hsourceSum
    _ =
      |∑ z : Fin m → X,
        (uniformNNWeight (Ω := Fin m → X) z : ℝ) * (q₀ z : ℝ) *
          ∑ xx : X × X,
            (uniformNNWeight (Ω := X × X) xx : ℝ) * (q₁ xx z : ℝ) *
              conditionedPairSummand
                (fun x y => F i x y - uniformRowMean (F i) x)
                (fun x y => F j x y - uniformRowMean (F j) x)
                (fun z y => UFin z y) xx.1 xx.2 z| :=
        congrArg abs hsumUniform
    _ ≤ (((B ^ (1 / (P : ℝ)) *
        (A₀ * B ^ (1 - 1 / (P : ℝ))) ^
          ((1 / (P : ℝ)) * (1 / (k : ℝ))) *
        (C ^ (1 / (P : ℝ)) * Q) ^
          (1 - (1 / (P : ℝ)) * (1 / (k : ℝ)))) : NNReal) : ℝ) *
        (G ^ m * (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1)) := by
          simpa [Q, m, q₀, q₁, Fshared, isDegree, UFin] using hbound

/-- The preceding bound applies to every actual member of the recursive
    `sourcePairTerms` list; membership supplies the centered coordinate pair. -/
theorem sourcePairTerms_actual_bound_of_tests
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {n : ℕ} (μ : Y → ℝ) (F : Fin n → X → Y → ℝ)
    (E : Finset (Fin n × Fin n))
    (oldK : Fin n → Fin n → X → X → NNReal)
    (g : (Fin n → X) → Y → ℝ)
    (hg : g ∈ sourcePairTerms μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y)))
    (k P r : ℕ) (hk : 0 < k) (hP : 0 < P) (hPe : Even P)
    (hr : 4 ≤ r) (hre : Even r)
    (s δ G : ℝ) (hs2 : 2 < s) (hs4 : s < 4)
    (hδ : 0 ≤ δ) (hG : 0 ≤ G)
    (hμ : μ = uniformWeight (Ω := Y))
    (hbudget : ∀ i j : Fin n, i < j →
      2 / s +
        (Fintype.card ({a : Fin n // a ≠ i ∧ a ≠ j} : Type) : ℝ) /
          (r : ℝ) ≤ 1)
    (hF : ∀ a x y, 0 ≤ F a x y)
    (hU2 : ∀ a : Fin n, (uniformU2Norm P
      (fun x y => F a x y - uniformRowMean (F a) x)) ^ 2 ≤ δ)
    (hGrid : ∀ a : Fin n, uniformGridRawNormReal r (k * P) (F a) ≤ G)
    (A₀ B C : NNReal)
    (hq₀ : ∀ i j : Fin n, i < j → ∀ z,
      sourcePairQ0 E oldK i j z ≤ A₀)
    (hq₁ : ∀ i j : Fin n, i < j → ∀ xx z,
      sourcePairQ1 E oldK i j xx z ≤ B)
    (hdeleted : ∀ i j : Fin n, i < j →
      (∑ z : {a : Fin n // a ≠ i ∧ a ≠ j} → X,
        uniformNNWeight (Ω := ({a : Fin n // a ≠ i ∧ a ≠ j} → X)) z *
          sourcePairQ0 E oldK i j z) ≤
        C * sourceTupleOldEdgeCount E oldK) :
    ∃ i j : Fin n, i < j ∧
      |weightedSourcePairTerm
        (fun ω => uniformWeight (Ω := Fin n → X) ω *
          (sourceTupleOldEdgeProduct E oldK ω : ℝ))
        (uniformWeight (Ω := Y)) g| ≤
        (((B ^ (1 / (P : ℝ)) *
          (A₀ * B ^ (1 - 1 / (P : ℝ))) ^
            ((1 / (P : ℝ)) * (1 / (k : ℝ))) *
          (C ^ (1 / (P : ℝ)) * sourceTupleOldEdgeCount E oldK) ^
            (1 - (1 / (P : ℝ)) * (1 / (k : ℝ)))) : NNReal) : ℝ) *
          (G ^ (Fintype.card ({a : Fin n // a ≠ i ∧ a ≠ j} : Type) : ℕ) *
            (2 * G) ^ (2 * (1 - (4 / s - 1))) * δ ^ (4 / s - 1)) := by
  classical
  obtain ⟨i₀, j₀, hij₀, hlen, hmem⟩ :=
    sourcePairAt_mem μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
      g hg
  have hj₀ : j₀ < n := by simpa using hlen
  have hi₀ : i₀ < n := lt_trans hij₀ hj₀
  let i : Fin n := ⟨i₀, hi₀⟩
  let j : Fin n := ⟨j₀, hj₀⟩
  have hij : i < j := by simpa [i, j] using hij₀
  have hmem' : sourcePairAt μ
      (List.ofFn (fun a : Fin n => fun ω : Fin n → X => fun y => F a (ω a) y))
        i.val j.val = some g := by simpa [i, j] using hmem
  refine ⟨i, j, hij, ?_⟩
  exact weightedSourcePairTerm_actual_bound_of_tests μ F E oldK i j hij g hmem'
    k P r hk hP hPe hr hre s δ G hs2 hs4 hδ hG (hbudget i j hij) hμ hF
    (hU2 i) (hU2 j) hGrid A₀ B C (hq₀ i j hij) (hq₁ i j hij)
    (hdeleted i j hij)


end Erdos787Analytic





