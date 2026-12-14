import Erdos787Analytic.Sub297OneStep

/-!
# Sub265 scratch: existence of successive-minima data (GAP-MINK)

Target (excised from Sub297OneStep): from `Γ` nonempty + primitivity
`∃ γ ∈ Γ, addOrderOf γ = N`, produce `SuccMinData264 Γ.card Γ`.

RESULT OF THIS SCRATCH (honest status):
* Frequencies `ξ γ ∈ ZMod N` for `γ : AddChar (ZMod N) ℂ` are constructed
  (`freq265`, `xi265`), with `γ t = exp (2πi * (ξγ * t) / N)`-type formulas
  made precise in `char_eq_exp_of_congr265`.
* The lattice `Λ265 Γ = {w : Γ → ℤ | ∃ t, ∀ γ, (w γ : ZMod N) = ξγ * t}`
  is a `Submodule ℤ (Γ → ℤ)`; its index is computed exactly:
  `[ℤ^Γ : Λ] = N^(d-1)` under primitivity (`indexΛ265`), via
  `AddSubgroup.index_comap_of_surjective` and `AddSubgroup.card_mul_index`.
  (In general, without primitivity, the index is `g * N^(d-1)` with
  `g = gcd(N, ξγ ∀γ)`; primitivity gives `g = 1`.)
* A Blichfeldt box lemma for `Λ` is proved (`exists_ne_zero_memΛ265_of_...`):
  a box `(2M+1)^d > N^(d-1)` contains two points in one `Λ`-coset, whose
  difference is a nonzero vector of `Λ` of sup-norm `≤ 2M`.
* Choosing `M` minimal gives a small vector `v₁ ∈ Λ` (sup `≤ 2M`,
  `(2M-1)^d ≤ N^(d-1)`) and, with the vectors `N • eᵢ` (`i ≠ i*`, where
  `i*` is a coordinate where `v₁ ≠ 0`), an independent family in `Λ`.
  All fields of `SuccMinData264` except the exact product bound are
  proved for this family: independence (`hli`), `tⱼ ∈ Bohr(Γ, 2πλⱼ/N)`
  (`hstepbohr`), and the congruence (`hcong`).

MISSING (flagged, see report `sub265_succmin.md`):
* The exact product bound `∏ λⱼ ≤ N^(d-1)` in `SuccMinData264.hprod`.
  What is proved here is `∏ λⱼ = 2M * N^(d-1)` with `(2M-1)^d ≤ N^(d-1)`,
  i.e. `∏ λⱼ ≤ 2 * N^(d-1) * (N^((d-1)/d) + 1) / 2` roughly
  `≤ 2 * N^(d-1+(d-1)/d)`.  This is Minkowski's *second* theorem for the
  cube, which is NOT in Mathlib (only the first theorem /
  `exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure` and
  Blichfeldt `exists_pair_mem_lattice_not_disjoint_vadd` are), and there
  is no Hermite normal form in Mathlib (`Matrix.hermiteNormalForm` does
  not exist; `Submodule.smithNormalForm` exists but its basis has no
  sup-norm control).  The corrected statement proved here is
  `exists_succMinData264weak265` with `hprod` replaced by
  `(2M-1)^d ≤ N^(d-1) ∧ ∏ λⱼ ≤ 2M * N^(d-1)`.
  Downstream (Sub297 `prod_succLen_ge264`) this gives
  `(ρ/(2πd))^d * N^d / (2M * N^(d-1)) = (ρ/(2πd))^d * N/(2M)`,
  and `N/(2M) ≳ N^(1/d)/2`, instead of the paper's factor `N`.
-/

open Erdos787Analytic Erdos787Analytic.Sub297OneStep

namespace Erdos787Analytic.Sub303SuccMin

open Finset Complex

variable {N : ℕ} [NeZero N]

/-! ## §1. Frequencies of characters of `ZMod N` -/

/-- The standard primitive `N`-th root of unity `exp (2πi/N)`. -/
noncomputable def zeta265 (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem zeta265_prim (N : ℕ) [NeZero N] : IsPrimitiveRoot (zeta265 N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem char_one_pow_eq_one (γ : AddChar (ZMod N) ℂ) : (γ 1) ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have h1 : N • (1 : ZMod N) = 0 := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rw [h1]
  exact AddChar.map_zero_eq_one γ

/-- Every character value at `1` is a power of `zeta265 N`. -/
theorem exists_freq265 (γ : AddChar (ZMod N) ℂ) :
    ∃ k < N, γ 1 = (zeta265 N) ^ k := by
  have h := (zeta265_prim N).eq_pow_of_pow_eq_one (ξ := γ 1) (char_one_pow_eq_one γ)
  obtain ⟨k, hk, hkk⟩ := h
  exact ⟨k, hk, hkk.symm⟩

/-- Chosen frequency exponent of `γ`. -/
noncomputable def freq265 (γ : AddChar (ZMod N) ℂ) : ℕ :=
  Classical.choose (exists_freq265 γ)

theorem freq265_lt (γ : AddChar (ZMod N) ℂ) : freq265 γ < N :=
  (Classical.choose_spec (exists_freq265 γ)).1

theorem char_one_eq_zeta_pow (γ : AddChar (ZMod N) ℂ) :
    γ 1 = (zeta265 N) ^ (freq265 γ) :=
  (Classical.choose_spec (exists_freq265 γ)).2

/-- The frequency of `γ` in `ZMod N`. -/
noncomputable def xi265 (γ : AddChar (ZMod N) ℂ) : ZMod N :=
  (freq265 γ : ZMod N)

theorem char_apply_eq_pow (γ : AddChar (ZMod N) ℂ) (t : ZMod N) :
    γ t = (γ 1) ^ (ZMod.val t) := by
  have ht2 : ((ZMod.val t : ℕ) : ZMod N) = t := by
    rw [ZMod.natCast_val]
    exact ZMod.cast_id N t
  have ht : (ZMod.val t) • (1 : ZMod N) = t := by
    rw [nsmul_eq_mul, mul_one]
    exact ht2
  calc γ t = γ ((ZMod.val t) • (1 : ZMod N)) := by rw [ht]
    _ = (γ 1) ^ (ZMod.val t) := AddChar.map_nsmul_eq_pow γ _ _

/-- `IsPrimitiveRoot (γ 1) N` iff `addOrderOf γ = N` (one direction). -/
theorem isPrimitiveRoot_char_one_of_addOrderOf_eq (γ : AddChar (ZMod N) ℂ)
    (hγ : addOrderOf γ = N) : IsPrimitiveRoot (γ 1) N := by
  refine ⟨char_one_pow_eq_one γ, fun l hl => ?_⟩
  have hzero : l • γ = 0 := by
    ext t
    have h1 : γ t ^ l = ((γ 1) ^ l) ^ (ZMod.val t) := by
      rw [char_apply_eq_pow, ← pow_mul, mul_comm, pow_mul]
    simp only [AddChar.nsmul_apply, AddChar.zero_apply, h1, hl, one_pow]
  have hdvd : addOrderOf γ ∣ l :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hzero
  rwa [hγ] at hdvd

/-- Primitivity: if `addOrderOf γ = N` then `xi265 γ` is a unit of `ZMod N`. -/
theorem isUnit_xi265_of_addOrderOf_eq (γ : AddChar (ZMod N) ℂ)
    (hγ : addOrderOf γ = N) : IsUnit (xi265 γ) := by
  have hprimγ : IsPrimitiveRoot (γ 1) N :=
    isPrimitiveRoot_char_one_of_addOrderOf_eq γ hγ
  have hcop : Nat.Coprime (freq265 γ) N := by
    have h1 : IsPrimitiveRoot ((zeta265 N) ^ (freq265 γ)) N := by
      rw [← char_one_eq_zeta_pow]; exact hprimγ
    exact ((zeta265_prim N).pow_iff_coprime (NeZero.pos N) (freq265 γ)).mp h1
  -- IsUnit (k : ZMod N) ↔ Coprime k N
  rw [xi265, ZMod.isUnit_iff_coprime]
  exact hcop

/-- `zeta265 N ^ m = exp (2πi * m / N)` for `m : ℕ`. -/
theorem zeta265_pow_eq_exp (m : ℕ) :
    (zeta265 N) ^ m = Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold zeta265
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- If `(w : ZMod N) = xi265 γ * t` then `γ t = exp (2πi * w / N)`. -/
theorem char_eq_exp_of_congr265 (γ : AddChar (ZMod N) ℂ) (t : ZMod N) (w : ℤ)
    (hw : (w : ZMod N) = xi265 γ * t) :
    γ t = Complex.exp (((2 * Real.pi * (w : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hN0R : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  -- γ t = zeta^(freq * val t)
  have hγt : γ t = (zeta265 N) ^ (freq265 γ * ZMod.val t) := by
    rw [char_apply_eq_pow, char_one_eq_zeta_pow, ← pow_mul]
  -- congruence in ℤ
  have ht2 : ((ZMod.val t : ℕ) : ZMod N) = t := by
    rw [ZMod.natCast_val]; exact ZMod.cast_id N t
  have hmodeq : ((freq265 γ * ZMod.val t : ℕ) : ℤ) ≡ w [ZMOD N] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hw]
    unfold xi265
    push_cast
    rw [ht2]
  obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd).mp hmodeq
  -- hq : w - freq*val = (N:ℤ) * q
  -- exponent for w differs from exponent for freq*val by q * (2πI)
  have hexp : Complex.exp (((2 * Real.pi * (w : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((freq265 γ * ZMod.val t : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)
          * Complex.I) := by
    have hw_eq : (w : ℂ) = ((freq265 γ * ZMod.val t : ℕ) : ℂ) + (N : ℂ) * (q : ℂ) := by
      have h1 : w - ((freq265 γ * ZMod.val t : ℕ) : ℤ) = (N : ℤ) * q := hq
      have h2 : (w : ℂ) = ((freq265 γ * ZMod.val t : ℕ) : ℂ) + (N : ℂ) * (q : ℂ) := by
        have h3 := congrArg (fun z : ℤ => (z : ℂ)) h1
        push_cast at h3 ⊢
        linear_combination h3
      exact h2
    have harg : (((2 * Real.pi * (w : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((2 * Real.pi * ((freq265 γ * ZMod.val t : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)
            * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hw_eq]
      field_simp
      push_cast
      ring
    rw [harg, Complex.exp_add]
    have hq1 : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩
    rw [hq1, mul_one]
  rw [hγt, zeta265_pow_eq_exp, hexp]

/-- If `exp (2πi * S / N) = 1` for `S : ℤ`, then `N ∣ S`. -/
theorem dvd_of_exp_eq_one265 (S : ℤ)
    (hS : Complex.exp (((2 * Real.pi * (S : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1) :
    (N : ℤ) ∣ S := by
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hS
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_pos.ne']
  have hq2 : (2 * (Real.pi : ℂ) * Complex.I) * ((S : ℂ) / (N : ℂ))
      = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
    push_cast at hq
    linear_combination hq
  have hdiv : (S : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ hpi hq2
  have hSeqC : (S : ℂ) = (N : ℂ) * (q : ℂ) := by
    rw [div_eq_iff hN0C, mul_comm] at hdiv
    exact hdiv
  have hSeq : S = (N : ℤ) * q := by exact_mod_cast hSeqC
  exact ⟨q, hSeq⟩

/-! ## §2. The lattice `Λ` and its index -/

variable {Γ : Finset (AddChar (ZMod N) ℂ)}

/-- The subgroup `H` of `(ZMod N)^Γ` generated by the frequency vector. -/
def H265 (Γ : Finset (AddChar (ZMod N) ℂ)) : AddSubgroup (↥Γ → ZMod N) where
  carrier := {y | ∃ t : ZMod N, ∀ γ : ↥Γ, y γ = xi265 γ.1 * t}
  zero_mem' := ⟨0, fun γ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact ⟨t₁ + t₂, fun γ => by simp [Pi.add_apply, ht₁ γ, ht₂ γ, mul_add]⟩
  neg_mem' := by
    rintro _ ⟨t, ht⟩
    exact ⟨-t, fun γ => by simp [Pi.neg_apply, ht γ, mul_neg]⟩

theorem mem_H265 {y : ↥Γ → ZMod N} :
    y ∈ H265 Γ ↔ ∃ t : ZMod N, ∀ γ : ↥Γ, y γ = xi265 γ.1 * t := Iff.rfl

/-- The lattice `Λ = {w : Γ → ℤ | ∃ t, ∀ γ, (w γ : ZMod N) = ξγ * t}`,
as a `ℤ`-submodule. -/
def Λ265 (Γ : Finset (AddChar (ZMod N) ℂ)) : Submodule ℤ (↥Γ → ℤ) where
  carrier := {w | ∃ t : ZMod N, ∀ γ : ↥Γ, (w γ : ZMod N) = xi265 γ.1 * t}
  zero_mem' := ⟨0, fun γ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨t₁ + t₂, fun γ => ?_⟩
    simp only [Pi.add_apply]
    push_cast [ht₁ γ, ht₂ γ]
    rw [mul_add]
  smul_mem' := by
    intro a _ ⟨t, ht⟩
    refine ⟨a • t, fun γ => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast [ht γ]
    rw [zsmul_eq_mul]
    ring

theorem mem_Λ265 {w : ↥Γ → ℤ} :
    w ∈ Λ265 Γ ↔ ∃ t : ZMod N, ∀ γ : ↥Γ, (w γ : ZMod N) = xi265 γ.1 * t := Iff.rfl

/-- Coordinatewise cast `ℤ^Γ → (ZMod N)^Γ`. -/
def alpha265 (Γ : Finset (AddChar (ZMod N) ℂ)) : (↥Γ → ℤ) →+ (↥Γ → ZMod N) where
  toFun w γ := (w γ : ZMod N)
  map_zero' := by funext γ; simp
  map_add' := by intro x y; funext γ; simp [Pi.add_apply]

theorem alpha265_apply (w : ↥Γ → ℤ) (γ : ↥Γ) :
    alpha265 Γ w γ = (w γ : ZMod N) := rfl

theorem alpha265_surjective : Function.Surjective (alpha265 Γ) := by
  intro y
  refine ⟨fun γ => ((y γ).val : ℤ), funext fun γ => ?_⟩
  have h2 : (((y γ).val : ℕ) : ZMod N) = y γ := by
    rw [ZMod.natCast_val]; exact ZMod.cast_id N _
  show (((y γ).val : ℤ) : ZMod N) = y γ
  rw [Int.cast_natCast]
  exact h2

/-- `Λ` as the comap of `H` under `alpha265`. -/
def lambAdd265 (Γ : Finset (AddChar (ZMod N) ℂ)) : AddSubgroup (↥Γ → ℤ) :=
  (H265 Γ).comap (alpha265 Γ)

theorem lambAdd265_toAddSubgroup :
    (Λ265 Γ).toAddSubgroup = lambAdd265 Γ := by
  ext w
  simp [lambAdd265, mem_Λ265, mem_H265, alpha265_apply]

theorem mem_lambAdd265 {w : ↥Γ → ℤ} :
    w ∈ lambAdd265 Γ ↔ ∃ t : ZMod N, ∀ γ : ↥Γ, (w γ : ZMod N) = xi265 γ.1 * t := by
  simp [lambAdd265, mem_H265, alpha265_apply]

/-- `Nat.card H = N` when some `ξγ₀` is a unit (the map `t ↦ ξ·t` is injective). -/
theorem card_H265 (γ0 : ↥Γ) (hunit : IsUnit (xi265 γ0.1)) :
    Nat.card (H265 Γ) = N := by
  -- equiv ZMod N ≃ H
  let e : ZMod N ≃ (H265 Γ) :=
    { toFun := fun t => ⟨fun γ => xi265 γ.1 * t, ⟨t, fun γ => rfl⟩⟩
      invFun := fun y => Classical.choose y.2
      left_inv := by
        intro t
        have hspec := Classical.choose_spec (⟨t, fun γ => (rfl : xi265 γ.1 * t = xi265 γ.1 * t)⟩ :
          ∃ s : ZMod N, ∀ γ : ↥Γ, xi265 γ.1 * t = xi265 γ.1 * s)
        -- hspec at γ0 gives ξγ₀ * t = ξγ₀ * (choose ...)
        have h0 := hspec γ0
        -- the choose in invFun applied to toFun t is the choose of this existential
        -- (proof irrelevance): identify via injectivity
        have hinj : ∀ s₁ s₂ : ZMod N, xi265 γ0.1 * s₁ = xi265 γ0.1 * s₂ → s₁ = s₂ :=
          fun _ _ h => hunit.mul_left_cancel h
        exact (hinj _ _ h0).symm
      right_inv := by
        intro y
        apply Subtype.ext
        funext γ
        have hspec := Classical.choose_spec y.2
        exact (hspec γ).symm }
  have h1 : Nat.card (H265 Γ) = Nat.card (ZMod N) := (Nat.card_congr e).symm
  rw [h1]
  exact Nat.card_zmod N

/-- Index of `Λ` is exactly `N^(d-1)` under primitivity at `γ0`. -/
theorem index_lambAdd265 (γ0 : ↥Γ) (hunit : IsUnit (xi265 γ0.1)) :
    (lambAdd265 Γ).index = N ^ (Γ.card - 1) := by
  have hΓpos : 1 ≤ Γ.card := by
    have : γ0.1 ∈ Γ := γ0.2
    exact Finset.card_pos.mpr ⟨γ0.1, this⟩
  have hHcard : Nat.card (H265 Γ) = N := card_H265 γ0 hunit
  have hcardG : Nat.card (↥Γ → ZMod N) = N ^ Γ.card := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_pi, ZMod.card N]
  have hmul := (H265 Γ).card_mul_index
  rw [hHcard, hcardG] at hmul
  -- N * H.index = N^card = N * N^(card-1)
  have hpow : N ^ Γ.card = N * N ^ (Γ.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hΓpos]
    rw [pow_succ]
    ring
  rw [hpow] at hmul
  have hHindex : (H265 Γ).index = N ^ (Γ.card - 1) :=
    Nat.mul_left_cancel (NeZero.pos N) hmul
  have hindex := AddSubgroup.index_comap_of_surjective (H := H265 Γ) (f := alpha265 Γ)
    alpha265_surjective
  rw [lambAdd265]
  rw [hindex, hHindex]

/-! ## §3. Blichfeldt box lemma for `Λ`, and a small vector -/

/-- Blichfeldt for `Λ`: if `(2M+1)^d > N^(d-1) = [ℤ^Γ : Λ]`, there is a
nonzero `w ∈ Λ` with `|wγ| ≤ 2M` for all `γ`. -/
theorem exists_ne_zero_mem_lambAdd265 (γ0 : ↥Γ) (hunit : IsUnit (xi265 γ0.1))
    (M : ℕ) (hM : N ^ (Γ.card - 1) < (2 * M + 1) ^ Γ.card) :
    ∃ w ∈ lambAdd265 Γ, w ≠ 0 ∧ ∀ γ : ↥Γ, |(w γ : ℝ)| ≤ 2 * (M : ℝ) := by
  classical
  -- finite quotient
  have hne : (lambAdd265 Γ).index ≠ 0 := by
    rw [index_lambAdd265 γ0 hunit]
    exact pow_ne_zero _ (NeZero.ne N)
  haveI : Finite ((↥Γ → ℤ) ⧸ lambAdd265 Γ) :=
    (AddSubgroup.index_ne_zero_iff_finite).mp hne
  haveI : Fintype ((↥Γ → ℤ) ⧸ lambAdd265 Γ) := Fintype.ofFinite _
  have hcardQ : Fintype.card ((↥Γ → ℤ) ⧸ lambAdd265 Γ) = N ^ (Γ.card - 1) := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card,
      index_lambAdd265 γ0 hunit]
  -- the box, parametrized by `Γ → Fin (2M+1)`
  set toBox : (↥Γ → Fin (2 * M + 1)) → (↥Γ → ℤ) :=
    fun u γ => ((u γ).val : ℤ) - (M : ℤ) with htoBox
  have htoBox_inj : Function.Injective toBox := by
    intro u v huv
    funext γ
    have hγ : ((u γ).val : ℤ) - (M : ℤ) = ((v γ).val : ℤ) - (M : ℤ) := by
      have := congrFun huv γ
      simpa [htoBox] using this
    have hval : (u γ).val = (v γ).val := by
      have : ((u γ).val : ℤ) = ((v γ).val : ℤ) := by linarith [hγ]
      exact_mod_cast this
    exact Fin.ext hval
  have hbound : ∀ (u : ↥Γ → Fin (2 * M + 1)) (γ : ↥Γ),
      |(toBox u γ : ℝ)| ≤ (M : ℝ) := by
    intro u γ
    have hlt : (u γ).val < 2 * M + 1 := (u γ).isLt
    have hmem : (-(M : ℤ)) ≤ toBox u γ ∧ toBox u γ ≤ (M : ℤ) := by
      show (-(M : ℤ)) ≤ ((u γ).val : ℤ) - (M : ℤ) ∧ ((u γ).val : ℤ) - (M : ℤ) ≤ (M : ℤ)
      constructor <;> omega
    rw [abs_le]
    exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  -- pigeonhole
  have hcardα : Fintype.card (↥Γ → Fin (2 * M + 1)) = (2 * M + 1) ^ Γ.card := by
    simp [Fintype.card_pi]
  set f : (↥Γ → Fin (2 * M + 1)) → ((↥Γ → ℤ) ⧸ lambAdd265 Γ) :=
    fun u => QuotientAddGroup.mk' (lambAdd265 Γ) (toBox u) with hf
  have hlt : Fintype.card ((↥Γ → ℤ) ⧸ lambAdd265 Γ)
      < Fintype.card (↥Γ → Fin (2 * M + 1)) := by
    rw [hcardQ, hcardα]
    exact hM
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨toBox x - toBox y, ?_, ?_, fun γ => ?_⟩
  · -- membership in Λ
    have heq : (QuotientAddGroup.mk' (lambAdd265 Γ)) (toBox x)
        = (QuotientAddGroup.mk' (lambAdd265 Γ)) (toBox y) := hfxy
    have hmem : toBox x - toBox y ∈ lambAdd265 Γ := by
      have h := (QuotientAddGroup.eq_iff_sub_mem).mp (by simpa using heq)
      exact h
    exact hmem
  · -- nonzero
    intro hzero
    apply hxy
    apply htoBox_inj
    have : toBox x = toBox y := by
      have h := sub_eq_zero.mp hzero
      exact h
    exact this
  · -- bound
    have hx := hbound x γ
    have hy := hbound y γ
    simp only [Pi.sub_apply]
    push_cast
    calc |((toBox x γ : ℝ)) - ((toBox y γ : ℝ))|
        ≤ |(toBox x γ : ℝ)| + |(toBox y γ : ℝ)| := abs_sub _ _
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add hx hy
      _ = 2 * (M : ℝ) := by ring

/-- A small nonzero vector of `Λ`, with `(2M-1)^d ≤ N^(d-1)`. -/
theorem exists_small_mem_lambAdd265 (γ0 : ↥Γ) (hunit : IsUnit (xi265 γ0.1)) :
    ∃ (M : ℕ) (w : ↥Γ → ℤ), w ∈ lambAdd265 Γ ∧ w ≠ 0 ∧ 1 ≤ M ∧
      (∀ γ : ↥Γ, |(w γ : ℝ)| ≤ 2 * (M : ℝ)) ∧
      (2 * M - 1) ^ Γ.card ≤ N ^ (Γ.card - 1) := by
  have hΓpos : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨γ0.1, γ0.2⟩
  set P : ℕ → Prop := fun M => N ^ (Γ.card - 1) < (2 * M + 1) ^ Γ.card with hP
  have hPne : ∃ M, P M := by
    refine ⟨N ^ Γ.card, ?_⟩
    have h1 : N ^ (Γ.card - 1) ≤ N ^ Γ.card :=
      pow_le_pow_right₀ (NeZero.pos N) (by omega)
    have hXle : (2 * N ^ Γ.card + 1) ≤ (2 * N ^ Γ.card + 1) ^ Γ.card := by
      have h := pow_le_pow_right₀ (show 1 ≤ 2 * N ^ Γ.card + 1 by omega) hΓpos
      simpa using h
    have h2 : N ^ Γ.card < (2 * N ^ Γ.card + 1) ^ Γ.card :=
      lt_of_lt_of_le (by omega) hXle
    exact lt_of_le_of_lt h1 h2
  have hSne : ({M | P M} : Set ℕ).Nonempty := hPne
  have hspecInf : P (sInf {M | P M}) := Nat.sInf_mem hSne
  have hminInf : ∀ m < sInf {M | P M}, ¬ P m :=
    fun m hm hmP =>
      (Nat.not_lt.mpr (Nat.sInf_le hmP)) hm
  obtain ⟨M, hMspec, hMmin⟩ : ∃ M, P M ∧ ∀ m < M, ¬ P m :=
    ⟨sInf {M | P M}, hspecInf, hminInf⟩
  have hMpos : 1 ≤ M := by
    by_contra hc
    push Not at hc
    have hM0 : M = 0 := by omega
    subst hM0
    have hP0 : ¬ P 0 := by
      show ¬ (N ^ (Γ.card - 1) < (2 * 0 + 1) ^ Γ.card)
      simp only [Nat.mul_zero, zero_add, one_pow]
      exact not_lt.mpr (Nat.one_le_pow _ _ (NeZero.pos N))
    exact hP0 hMspec
  have hbound : (2 * M - 1) ^ Γ.card ≤ N ^ (Γ.card - 1) := by
    have hmin := hMmin (M - 1) (by omega)
    -- ¬ P (M-1), and 2*(M-1)+1 = 2*M-1
    have heq : 2 * (M - 1) + 1 = 2 * M - 1 := by omega
    rw [hP] at hmin
    simp only [heq] at hmin
    exact Nat.le_of_not_lt hmin
  obtain ⟨w, hwΛ, hw0, hwbound⟩ :=
    exists_ne_zero_mem_lambAdd265 γ0 hunit M hMspec
  exact ⟨M, w, hwΛ, hw0, hMpos, hwbound, hbound⟩

/-! ## §4. The independent family `w₁, N•eᵢ (i ≠ i*)` in `Λ` -/

/-- The family: `w1` at the distinguished index `iStar`, and `N • eᵢ` elsewhere. -/
noncomputable def vec265 (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (i : ↥Γ) : ↥Γ → ℤ :=
  if i = iStar then w1 else fun γ => if γ = i then (N : ℤ) else 0

/-- Sup-norm bounds for the family. -/
noncomputable def lam265 (M : ℕ) (iStar : ↥Γ) (i : ↥Γ) : ℝ :=
  if i = iStar then 2 * (M : ℝ) else (N : ℝ)

/-- Steps for the family. -/
noncomputable def tstep265 (t1 : ZMod N) (iStar : ↥Γ) (i : ↥Γ) : ZMod N :=
  if i = iStar then t1 else 0

theorem vec265_mem (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (t1 : ZMod N)
    (ht1 : ∀ γ : ↥Γ, (w1 γ : ZMod N) = xi265 γ.1 * t1) (i : ↥Γ) :
    ∀ γ : ↥Γ, ((vec265 w1 iStar i) γ : ZMod N) = xi265 γ.1 * tstep265 t1 iStar i := by
  by_cases hi : i = iStar
  · subst hi
    simp [vec265, tstep265, ht1]
  · intro γ
    simp only [vec265, tstep265, if_neg hi]
    by_cases hγ : γ = i
    · subst hγ
      simp
    · simp [hγ]

theorem vec265_tstep_congr (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (t1 : ZMod N)
    (ht1 : ∀ γ : ↥Γ, (w1 γ : ZMod N) = xi265 γ.1 * t1) (i γ : ↥Γ) :
    ((vec265 w1 iStar i) γ : ZMod N) = xi265 γ.1 * tstep265 t1 iStar i :=
  vec265_mem w1 iStar t1 ht1 i γ

/-- Independence of the family (over `Γ`-indexing). -/
theorem vec265_independent (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (hi : w1 iStar ≠ 0) :
    ∀ m : ↥Γ → ℤ, (∀ γ : ↥Γ, ∑ j : ↥Γ, m j * vec265 w1 iStar j γ = 0) →
      ∀ j : ↥Γ, m j = 0 := by
  intro m hm
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  -- coordinate iStar
  have hstar : m iStar = 0 := by
    have hsum : ∑ j : ↥Γ, m j * vec265 w1 iStar j iStar = m iStar * w1 iStar := by
      have hsum0 := Finset.sum_eq_single_of_mem iStar (Finset.mem_univ iStar)
        (f := fun j : ↥Γ => m j * vec265 w1 iStar j iStar) (by
          intro j _ hj
          have hji : j ≠ iStar := hj
          simp [vec265, if_neg hji, show iStar ≠ j from fun h => hji h.symm])
      simpa [vec265] using hsum0
    have h0 := hm iStar
    rw [hsum] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hi
  intro j
  by_cases hj : j = iStar
  · subst hj; exact hstar
  · -- coordinate j: sum = m iStar * w1 j + m j * N
    have hsum : ∑ k : ↥Γ, m k * vec265 w1 iStar k j
        = m iStar * w1 j + m j * (N : ℤ) := by
      have hpair : ({iStar, j} : Finset ↥Γ).sum (fun k => m k * vec265 w1 iStar k j)
          = m iStar * w1 j + m j * (N : ℤ) := by
        rw [Finset.sum_pair (show iStar ≠ j from fun h => hj h.symm)]
        congr 1
        · simp [vec265]
        · simp [vec265, if_neg hj]
      rw [← hpair]
      refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) ?_)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      push Not at hk
      obtain ⟨hk1, hk2⟩ := hk
      have hkj : k ≠ j := hk2
      have hkstar : k ≠ iStar := hk1
      simp [vec265, if_neg hkstar, show j ≠ k from fun h => hkj h.symm]
    have h0 := hm j
    rw [hsum, hstar] at h0
    simp only [zero_mul, zero_add] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hN0

/-- Sup-norm bound for the family. -/
theorem vec265_norm_le (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (M : ℕ)
    (hw1 : ∀ γ : ↥Γ, |(w1 γ : ℝ)| ≤ 2 * (M : ℝ)) (i γ : ↥Γ) :
    |((vec265 w1 iStar i) γ : ℝ)| ≤ lam265 M iStar i := by
  by_cases hi : i = iStar
  · subst hi
    simp [vec265, lam265, hw1 γ]
  · simp only [vec265, lam265, if_neg hi]
    by_cases hγ : γ = i
    · subst hγ
      simp
    · simp [hγ, abs_nonneg, Nat.cast_nonneg N]

theorem lam265_pos (M : ℕ) (hM : 1 ≤ M) (iStar i : ↥Γ) :
    0 < lam265 M iStar i := by
  by_cases hi : i = iStar
  · simp [lam265, hi]
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  · simp [lam265, hi, NeZero.pos N]

/-! ## §5. Bohr membership and congruence for the family -/

theorem char_sum_finset265 (γ : AddChar (ZMod N) ℂ) {ι : Type*} (s : Finset ι)
    (x : ι → ZMod N) : γ (∑ j ∈ s, x j) = ∏ j ∈ s, γ (x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem exp_zpow265 (arg : ℂ) (m : ℤ) :
    (Complex.exp arg) ^ m = Complex.exp ((m : ℂ) * arg) := by
  rcases m.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, ← Complex.exp_nat_mul]
    congr 1
  · rw [zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring

theorem vec265_step_bohr (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (t1 : ZMod N)
    (ht1 : ∀ γ : ↥Γ, (w1 γ : ZMod N) = xi265 γ.1 * t1) (M : ℕ)
    (hw1 : ∀ γ : ↥Γ, |(w1 γ : ℝ)| ≤ 2 * (M : ℝ)) (i : ↥Γ) :
    tstep265 t1 iStar i ∈ bohrSet Γ (2 * Real.pi * lam265 M iStar i / (N : ℝ)) := by
  rw [mem_bohrSet]
  intro γval hγmem
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcong := vec265_tstep_congr w1 iStar t1 ht1 i ⟨γval, hγmem⟩
  have hexp := char_eq_exp_of_congr265 γval (tstep265 t1 iStar i)
    ((vec265 w1 iStar i) ⟨γval, hγmem⟩) hcong
  rw [hexp]
  have hle := norm_exp_mul_I_sub_one_le
    (2 * Real.pi * (((vec265 w1 iStar i) ⟨γval, hγmem⟩ : ℤ) : ℝ) / (N : ℝ))
  refine le_trans hle ?_
  have hbound := vec265_norm_le w1 iStar M hw1 i ⟨γval, hγmem⟩
  have habs : |2 * Real.pi * (((vec265 w1 iStar i) ⟨γval, hγmem⟩ : ℤ) : ℝ) / (N : ℝ)|
      = (2 * Real.pi) * |(((vec265 w1 iStar i) ⟨γval, hγmem⟩ : ℤ) : ℝ)| / (N : ℝ) := by
    rw [abs_div, abs_mul, abs_mul]
    simp [abs_of_pos Real.pi_pos, abs_of_pos hNposR]
  rw [habs]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  calc (2 * Real.pi) * |(((vec265 w1 iStar i) ⟨γval, hγmem⟩ : ℤ) : ℝ)| / (N : ℝ)
      ≤ (2 * Real.pi) * lam265 M iStar i / (N : ℝ) :=
        by gcongr
    _ = 2 * Real.pi * lam265 M iStar i / (N : ℝ) := by ring

theorem vec265_cong (w1 : ↥Γ → ℤ) (iStar : ↥Γ) (t1 : ZMod N)
    (ht1 : ∀ γ : ↥Γ, (w1 γ : ZMod N) = xi265 γ.1 * t1)
    (m : ↥Γ → ℤ) (hm : ∑ j : ↥Γ, m j • tstep265 t1 iStar j = 0) (γ : ↥Γ) :
    (N : ℤ) ∣ ∑ j : ↥Γ, m j * vec265 w1 iStar j γ := by
  classical
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  set S : ℤ := ∑ j : ↥Γ, m j * vec265 w1 iStar j γ with hSdef
  have hexp1 : Complex.exp (((2 * Real.pi * (S : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hgamma : γ.1 (∑ j : ↥Γ, m j • tstep265 t1 iStar j) = 1 := by
      rw [hm]
      exact AddChar.map_zero_eq_one _
    rw [char_sum_finset265] at hgamma
    have hterm : ∀ j : ↥Γ, γ.1 (m j • tstep265 t1 iStar j)
        = Complex.exp ((m j : ℂ) *
            (((2 * Real.pi * (((vec265 w1 iStar j) γ : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)
              * Complex.I)) := by
      intro j
      rw [AddChar.map_zsmul_eq_zpow,
        char_eq_exp_of_congr265 γ.1 (tstep265 t1 iStar j) ((vec265 w1 iStar j) γ)
          (vec265_tstep_congr w1 iStar t1 ht1 j γ),
        exp_zpow265]
    rw [Finset.prod_congr rfl (fun j _ => hterm j)] at hgamma
    rw [← Complex.exp_sum] at hgamma
    have harg : (∑ j : ↥Γ, (m j : ℂ) *
          (((2 * Real.pi * (((vec265 w1 iStar j) γ : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)
            * Complex.I))
        = (((2 * Real.pi * (S : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hSreal : (S : ℝ) = ∑ j : ↥Γ, (m j : ℝ) * (((vec265 w1 iStar j) γ : ℤ) : ℝ) := by
        simp [hSdef]
      rw [hSreal]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [harg] at hgamma
    exact hgamma
  exact dvd_of_exp_eq_one265 S hexp1

/-! ## §6. Corrected successive-minima data (weak product bound) -/

/-- `SuccMinData264` with `hprod` replaced by the proved weak bound.
This is exactly the structure in `Sub297OneStep.SuccMinData264` except
`hprod : ∏ lam ≤ N^(d-1)` is replaced by `hprodweak` + `hMbound`. -/
structure SuccMinData264weak265 (d : ℕ) (Γ : Finset (AddChar (ZMod N) ℂ)) where
  v : Fin d → ↥Γ → ℤ
  t : Fin d → ZMod N
  lam : Fin d → ℝ
  hdpos : 1 ≤ d
  hdcard : d = Γ.card
  hlampos : ∀ j, 0 < lam j
  hnorm : ∀ j (γ : ↥Γ), |(v j γ : ℝ)| ≤ lam j
  hli : ∀ m : Fin d → ℤ, (∀ γ : ↥Γ, ∑ j, m j * v j γ = 0) → ∀ j, m j = 0
  hstepbohr : ∀ j, t j ∈ bohrSet Γ (2 * Real.pi * lam j / (N : ℝ))
  hcong : ∀ m : Fin d → ℤ, ∑ j, m j • t j = 0 →
    ∀ γ : ↥Γ, (N : ℤ) ∣ ∑ j, m j * v j γ
  M : ℕ
  hM : 1 ≤ M
  hprodweak : ∏ j, lam j ≤ 2 * (M : ℝ) * (N : ℝ) ^ (d - 1)
  hMbound : (2 * M - 1) ^ d ≤ N ^ (d - 1)

/-- **Existence (weak product bound).** From `Γ` nonempty + primitivity,
successive-minima data exists with `∏ lam = 2M * N^(d-1)` exactly and
`(2M-1)^d ≤ N^(d-1)`.  The exact paper bound `∏ lam ≤ N^(d-1)` (i.e.
Minkowski's second theorem for the cube) is NOT proved here; see header. -/
theorem exists_succMinData264weak265 (hΓne : Γ.Nonempty)
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinData264weak265 Γ.card Γ) := by
  classical
  obtain ⟨γ0val, hγ0mem, hγ0ord⟩ := hprim
  set γ0 : ↥Γ := ⟨γ0val, hγ0mem⟩ with hγ0def
  have hunit : IsUnit (xi265 γ0.1) := isUnit_xi265_of_addOrderOf_eq γ0val hγ0ord
  obtain ⟨M, w1, hw1Λ, hw1ne, hMpos, hw1bound, hMbound⟩ :=
    exists_small_mem_lambAdd265 γ0 hunit
  obtain ⟨t1, ht1⟩ := (mem_lambAdd265).mp hw1Λ
  obtain ⟨iStar, hiStar⟩ : ∃ c : ↥Γ, w1 c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw1ne (by funext c; simpa using hc c)
  have hcardι : Fintype.card ↥Γ = Γ.card := by simp
  set e : ↥Γ ≃ Fin Γ.card := Fintype.equivOfCardEq (by simp [hcardι]) with hedef
  refine ⟨{
    v := fun j => vec265 w1 iStar (e.symm j)
    t := fun j => tstep265 t1 iStar (e.symm j)
    lam := fun j => lam265 M iStar (e.symm j)
    hdpos := Finset.card_pos.mpr hΓne
    hdcard := rfl
    hlampos := fun j => lam265_pos M hMpos iStar (e.symm j)
    hnorm := fun j γ => vec265_norm_le w1 iStar M hw1bound (e.symm j) γ
    hli := ?_
    hstepbohr := fun j => vec265_step_bohr w1 iStar t1 ht1 M hw1bound (e.symm j)
    hcong := ?_
    M := M
    hM := hMpos
    hprodweak := ?_
    hMbound := hMbound }⟩
  · -- hli, reindexed
    intro m hm j
    set mι : ↥Γ → ℤ := fun i => m (e i) with hmιdef
    have hmι : ∀ γ : ↥Γ, ∑ i : ↥Γ, mι i * vec265 w1 iStar i γ = 0 := by
      intro γ
      have hsum : ∑ i : ↥Γ, mι i * vec265 w1 iStar i γ
          = ∑ j : Fin Γ.card, m j * vec265 w1 iStar (e.symm j) γ := by
        have h := Equiv.sum_comp e (fun j : Fin Γ.card =>
          m j * vec265 w1 iStar (e.symm j) γ)
        simpa [hmιdef] using h
      rw [hsum]
      exact hm γ
    have h0 := vec265_independent w1 iStar hiStar mι hmι (e.symm j)
    simpa [hmιdef] using h0
  · -- hcong, reindexed
    intro m hm γ
    set mι : ↥Γ → ℤ := fun i => m (e i) with hmιdef
    have hmι : ∑ i : ↥Γ, mι i • tstep265 t1 iStar i = 0 := by
      have hsum : ∑ i : ↥Γ, mι i • tstep265 t1 iStar i
          = ∑ j : Fin Γ.card, m j • tstep265 t1 iStar (e.symm j) := by
        have h := Equiv.sum_comp e (fun j : Fin Γ.card =>
          m j • tstep265 t1 iStar (e.symm j))
        simpa [hmιdef] using h
      rw [hsum]
      exact hm
    have hcongι := vec265_cong w1 iStar t1 ht1 mι hmι γ
    have hsum2 : ∑ i : ↥Γ, mι i * vec265 w1 iStar i γ
        = ∑ j : Fin Γ.card, m j * vec265 w1 iStar (e.symm j) γ := by
      have h := Equiv.sum_comp e (fun j : Fin Γ.card =>
        m j * vec265 w1 iStar (e.symm j) γ)
      simpa [hmιdef] using h
    rw [hsum2] at hcongι
    exact hcongι
  · -- hprodweak: product is exactly 2M * N^(d-1)
    have hprodι : ∏ i : ↥Γ, lam265 M iStar i = 2 * (M : ℝ) * (N : ℝ) ^ (Γ.card - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => lam265 M iStar i)
        (Finset.mem_univ iStar)]
      have herase : ∏ i ∈ Finset.univ.erase iStar, lam265 M iStar i
          = (N : ℝ) ^ (Γ.card - 1) := by
        have hi : ∀ i ∈ Finset.univ.erase iStar, lam265 M iStar i = (N : ℝ) := by
          intro i hi2
          have hne : i ≠ iStar := (Finset.mem_erase.mp hi2).1
          simp [lam265, hne]
        rw [Finset.prod_congr rfl hi, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ, hcardι]
      rw [herase]
      simp [lam265]
    have hprodFin : ∏ j : Fin Γ.card, lam265 M iStar (e.symm j)
        = ∏ i : ↥Γ, lam265 M iStar i :=
      Equiv.prod_comp e.symm _
    rw [hprodFin, hprodι]

end Erdos787Analytic.Sub303SuccMin

#print axioms Erdos787Analytic.Sub303SuccMin.exists_succMinData264weak265
#print axioms Erdos787Analytic.Sub303SuccMin.index_lambAdd265
#print axioms Erdos787Analytic.Sub303SuccMin.exists_small_mem_lambAdd265

