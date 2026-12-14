import Mathlib

/-!
# Sub232: ternary digit set — general-k facts and corrected exclusion

Scratch only: `C:\Temp\opencode\sub232_ternaryexcl.lean`.
Verify with `lake env lean C:\Temp\opencode\sub232_ternaryexcl.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`. No `sorry`,
no `native_decide`, and no `decide` at all: every digit fact below
is proved for general `k` by structured induction.

## Verdict (corrected)

Let `T_k = {Σ_{i<k} εᵢ3ⁱ : ε ∈ {0,1}^k} ⊆ ℤ` and
`N_k = 8·3^k+1`, `S_k` its cast image in `ZMod N_k`. Then (proved
here for general `k`, in particular all `k ≥ 2`):

* `|T_k| = |S_k| = 2^k`, `0 ∈ T_k`, `0 ∈ S_k`;
* midpoint triples in `T_k`, in `S_k`, and in the shift `S_k+1`
  are diagonal only (structured digit induction, peeling the top
  ternary digit);
* `|T_k − T_k|_ℤ = |S_k − S_k|_{ZMod N_k} = 3^k`, and
  `4·3^k < N_k` (the produced embedding scale `4|2X−2X| < N`
  range is *satisfied* by the digit set at this `N_k`);
* the number of midpoint triples in `S_k` is `2^k` (diagonal),
  whereas `|S_k|³/(2N_k) / |S_k| = 4^k/(2N_k) ~ (4/3)^k/16 → ∞`
  (at `k = 12` this is `≈ 1.97 > 1`) — the pure coset inequality
  at `D = univ` fails for large `k` (cf. Sub228 at `k = 3`,
  `ZMod 27`, where the modulus is `3^3` instead of `8·3^3+1`).

**Which produced hypotheses exclude the digit set?**  The integer
lift `N_k + T_k ⊆ ℤ` (all components below with `Xp = X'' = Y0 = Y
= X = N_k + T_k`, `f` = reduction cast `ℤ → ZMod N_k`) satisfies

* `(0:ℤ) ∉ Y`, the ssv87 diagonal condition `∀ a ∈ Xp, a+a ∉ Y`
  (indeed *every* pair sum of elements of `Y` exceeds `max Y`),
* `IsAddFreimanIso 2` of the cast onto `S_k`, and the embedding
  scale bounds `4·|2•Xp − 2•Xp| < N_k ≤ 8·|2•Xp − 2•Xp| + 1`.

So ThresholdData's `0 ∉ Y` field, the diag export, and embedding
scale do **not** exclude it (this corrects an earlier guess).
What excludes this example in a produced package is the
`ThresholdData.hno` field (equivalently stage-failure): every
`kf`-subset of `X` must contain a distinct pair summing into `Y`,
but `N_k + T_k` is sum-free wrt itself, so it is itself a stage
block and `¬ThresholdData232 kf (N_k+T_k) (N_k+T_k) d` for all
`kf, d` (proved here).  At the produced scale the size field
`3·kf ≤ |X|` also fails at digit-length `12` (`|X| = 4096`,
`kf ≥ 115200·C₁²`).

For an abstract Freiman preimage `X''` with `X''image f = S_k`, the
`0 ∉ Y`/diag routes need the extra named transfer hypotheses
`ZeroTransfer` (`f a = 0 → a = 0` on `X''`) resp.
`DoublingTransfer` (`f a + f a = f c → a + a = c` on `X''`):
order-2 Freiman does not imply them (the `N_k`-lift above is a
counterexample for both, at general `k`).  Conditional exclusion
theorems under exactly those hypotheses are proved below, plus the
valid unconditional consequence: diagonal-only midpoints in `X''`.
The remaining genuine link in a produced tuple is therefore the
full hno/stage-failure + `Mr < thr` package for the ambient
`(X, Y, A)`, not the `0 ∉ Y`/diag/scale fields.
-/

open Finset
open scoped Pointwise

namespace Sub232TernaryExcl

/-! ## 1. The integer ternary digit set, by recursion on digits -/

/-- Ternary digit set in `ℕ`: `ternNat 0 = {0}`,
`ternNat (k+1) = ternNat k ∪ (ternNat k + 3^k)` (top digit `0/1`). -/
def ternNat : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ternNat k ∪ (ternNat k).image (fun x => x + 3 ^ k)

theorem zero_mem_ternNat (k : ℕ) : 0 ∈ ternNat k := by
  induction k with
  | zero => simp [ternNat]
  | succ k ih =>
    rw [ternNat]
    exact Finset.mem_union_left _ ih

theorem ternNat_subset_succ (k : ℕ) : ternNat k ⊆ ternNat (k + 1) := by
  intro a ha
  rw [ternNat]
  exact Finset.mem_union_left _ ha

/-- Every element of `ternNat k` is `< 3^k / 2`, in the form
`2a < 3^k`. -/
theorem two_mul_lt_pow_three {k a : ℕ} (ha : a ∈ ternNat k) : 2 * a < 3 ^ k := by
  induction k generalizing a with
  | zero =>
    simp only [ternNat, Finset.mem_singleton] at ha
    subst ha
    norm_num
  | succ k ih =>
    have hpos : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
    rw [ternNat] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · have h1 := ih ha
      have h2 : 3 ^ k ≤ 3 ^ (k + 1) := by
        rw [pow_succ]
        calc 3 ^ k = 3 ^ k * 1 := by ring
          _ ≤ 3 ^ k * 3 := by
              apply Nat.mul_le_mul_left
              norm_num
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have h1 := ih hx
      rw [pow_succ]
      have : 2 * (x + 3 ^ k) = 2 * x + 2 * 3 ^ k := by ring
      omega

theorem lt_pow_three {k a : ℕ} (ha : a ∈ ternNat k) : a < 3 ^ k := by
  have h := two_mul_lt_pow_three ha
  have hpos : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  omega

theorem card_ternNat (k : ℕ) : (ternNat k).card = 2 ^ k := by
  induction k with
  | zero => simp [ternNat]
  | succ k ih =>
    have hdisj : Disjoint (ternNat k) ((ternNat k).image (fun x => x + 3 ^ k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
      have h1 := two_mul_lt_pow_three ha
      omega
    have himg : ((ternNat k).image (fun x => x + 3 ^ k)).card = (ternNat k).card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      simp only at hxy
      omega
    rw [ternNat, Finset.card_union_of_disjoint hdisj, himg, ih, pow_succ]
    ring

/-- Top-digit decomposition: every element of `ternNat (k+1)` is
`a₀ + α·3^k` with `a₀ ∈ ternNat k` and `α ∈ {0,1}`. -/
theorem ternNat_succ_rep {k a : ℕ} (ha : a ∈ ternNat (k + 1)) :
    ∃ a₀ ∈ ternNat k, ∃ α : ℕ, α ≤ 1 ∧ a = a₀ + α * 3 ^ k := by
  rw [ternNat] at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ⟨a, ha, 0, by norm_num, by simp⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x, hx, 1, le_refl 1, by ring⟩

/-- **Diagonal midpoints in `ℕ` (general `k`)**: if `a,b,c` have
base-3 digits `0/1` and `a + b = 2c`, then `a = b = c`.
Digit reason, peeled at the top digit: writing
`a = a₀+αP` etc. with `P = 3^k`, the low parts satisfy
`a₀+b₀ < P` and `2c₀ < P`; so the high parts must agree
(`α = β = γ`, else the two sides differ by a nonzero multiple of
`P` exceeding the low range), and then `a₀+b₀ = 2c₀`, concluding
by induction. -/
theorem ternNat_diag : ∀ (k : ℕ) {a b c : ℕ}, a ∈ ternNat k → b ∈ ternNat k →
    c ∈ ternNat k → a + b = 2 * c → a = c ∧ b = c := by
  intro k
  induction k with
  | zero =>
    intro a b c ha hb hc _
    simp only [ternNat, Finset.mem_singleton] at ha hb hc
    exact ⟨by rw [ha, hc], by rw [hb, hc]⟩
  | succ k ih =>
    intro a b c ha hb hc hsum
    obtain ⟨a₀, ha₀, α, hα, rfl⟩ := ternNat_succ_rep ha
    obtain ⟨b₀, hb₀, β, hβ, rfl⟩ := ternNat_succ_rep hb
    obtain ⟨c₀, hc₀, γ, hγ, rfl⟩ := ternNat_succ_rep hc
    have ha2 := two_mul_lt_pow_three ha₀
    have hb2 := two_mul_lt_pow_three hb₀
    have hc2 := two_mul_lt_pow_three hc₀
    have hP : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
    have key : α = β ∧ β = γ ∧ a₀ + b₀ = 2 * c₀ := by
      have hlow : a₀ + b₀ < 3 ^ k := by omega
      have e1 : (a₀ + α * 3 ^ k) + (b₀ + β * 3 ^ k)
          = (a₀ + b₀) + (α + β) * 3 ^ k := by ring
      have e2 : 2 * (c₀ + γ * 3 ^ k) = (2 * c₀) + (2 * γ) * 3 ^ k := by ring
      rw [e1, e2] at hsum
      have hmod : a₀ + b₀ = 2 * c₀ := by
        have h := congrArg (fun x => x % 3 ^ k) hsum
        have e1' : (a₀ + b₀ + (α + β) * 3 ^ k) % 3 ^ k = a₀ + b₀ := by
          rw [Nat.mul_comm (α + β) (3 ^ k), Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hlow]
        have e2' : (2 * c₀ + (2 * γ) * 3 ^ k) % 3 ^ k = 2 * c₀ := by
          rw [Nat.mul_comm (2 * γ) (3 ^ k), Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hc2]
        rw [e1', e2'] at h
        exact h
      have hhigh : (α + β) * 3 ^ k = (2 * γ) * 3 ^ k := by omega
      have hβα : α + β = 2 * γ := Nat.eq_of_mul_eq_mul_right hP hhigh
      exact ⟨by omega, by omega, hmod⟩
    obtain ⟨rfl, rfl, hlow⟩ := key
    obtain ⟨h1, h2⟩ := ih ha₀ hb₀ hc₀ hlow
    constructor <;> omega

theorem one_mem_ternNat_succ (k : ℕ) : 1 ∈ ternNat (k + 1) := by
  induction k with
  | zero =>
    rw [ternNat]
    apply Finset.mem_union_right
    simp [ternNat]
  | succ k ih => exact ternNat_subset_succ _ ih

theorem three_mem_ternNat_succ_succ (k : ℕ) : 3 ∈ ternNat (k + 2) := by
  induction k with
  | zero =>
    show (3 : ℕ) ∈ ternNat 2
    rw [ternNat]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨0, ?_, by norm_num⟩
    simp [ternNat]
  | succ k ih =>
    have h := ternNat_subset_succ (k + 2) ih
    simpa [show k + 2 + 1 = k + 3 from by ring] using h

/-! ## 2. Integer cast and difference set -/

/-- Integer ternary digit set. -/
def ternInt (k : ℕ) : Finset ℤ := (ternNat k).image (fun a : ℕ => (a : ℤ))

/-- Integer difference set `T_k − T_k`. -/
def diffInt (k : ℕ) : Finset ℤ := ternInt k - ternInt k

theorem zero_mem_ternInt (k : ℕ) : (0 : ℤ) ∈ ternInt k := by
  apply Finset.mem_image.mpr
  exact ⟨0, zero_mem_ternNat k, by simp⟩

theorem ternInt_subset_succ (k : ℕ) : ternInt k ⊆ ternInt (k + 1) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  exact ⟨x, ternNat_subset_succ k hx, rfl⟩

theorem add_pow_mem_ternInt {k : ℕ} {a : ℤ} (ha : a ∈ ternInt k) :
    a + (3 ^ k : ℤ) ∈ ternInt (k + 1) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨x + 3 ^ k, ?_, by push_cast; ring⟩
  rw [ternNat]
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem ternInt_succ_rep {k : ℕ} {a : ℤ} (ha : a ∈ ternInt (k + 1)) :
    ∃ a₀ ∈ ternInt k, ∃ α : ℤ, (α = 0 ∨ α = 1) ∧ a = a₀ + α * (3 ^ k : ℤ) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x₀, hx₀, α, hα, hxeq⟩ := ternNat_succ_rep hx
  refine ⟨(x₀ : ℤ), Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩, (α : ℤ), ?_, ?_⟩
  · interval_cases α
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rw [hxeq]
    push_cast
    ring

/-- Balanced bound: elements of `T_k − T_k` have `2|d| < 3^k`. -/
theorem two_abs_lt_of_mem_diffInt {k : ℕ} {d : ℤ} (hd : d ∈ diffInt k) :
    2 * |d| < (3 ^ k : ℤ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hx2 : (2 : ℤ) * (x : ℤ) < (3 ^ k : ℤ) := by
    exact_mod_cast two_mul_lt_pow_three hx
  have hy2 : (2 : ℤ) * (y : ℤ) < (3 ^ k : ℤ) := by
    exact_mod_cast two_mul_lt_pow_three hy
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
  have hy0 : (0 : ℤ) ≤ (y : ℤ) := Int.natCast_nonneg y
  have key : |(2 : ℤ) * ((x : ℤ) - (y : ℤ))| < (3 ^ k : ℤ) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa [abs_mul] using key

/-- `T_{k+1} − T_{k+1}` is `T_k − T_k` shifted by `−3^k, 0, +3^k`
(top digit of the difference is `−1, 0, 1`). -/
theorem diffInt_succ_eq (k : ℕ) :
    diffInt (k + 1) = diffInt k ∪ (diffInt k).image (fun d => d + (3 ^ k : ℤ))
      ∪ (diffInt k).image (fun d => d - (3 ^ k : ℤ)) := by
  ext d
  constructor
  · intro hd
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hd
    obtain ⟨a₀, ha₀, α, hα, rfl⟩ := ternInt_succ_rep ha
    obtain ⟨b₀, hb₀, β, hβ, rfl⟩ := ternInt_succ_rep hb
    have hd0 : a₀ - b₀ ∈ diffInt k :=
      Finset.mem_sub.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      have hd_eq : d = a₀ - b₀ := by
        rw [← hab]
        simp
      rw [hd_eq]
      exact hd0
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨a₀ - b₀, hd0, ?_⟩
      rw [← hab]
      simp
      ring
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨a₀ - b₀, hd0, ?_⟩
      rw [← hab]
      simp
      ring
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      have hd_eq : d = a₀ - b₀ := by
        rw [← hab]
        simp
      rw [hd_eq]
      exact hd0
  · intro hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_union.mp hd with hd | hd
      · obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.mem_sub.mp hd
        exact Finset.mem_sub.mpr ⟨a₀, ternInt_subset_succ k ha₀,
          b₀, ternInt_subset_succ k hb₀, hab⟩
      · obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.mem_sub.mp hd₀
        apply Finset.mem_sub.mpr
        refine ⟨a₀ + (3 ^ k : ℤ), add_pow_mem_ternInt ha₀,
          b₀, ternInt_subset_succ k hb₀, ?_⟩
        rw [← hab]
        ring
    · obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.mem_sub.mp hd₀
      apply Finset.mem_sub.mpr
      refine ⟨a₀, ternInt_subset_succ k ha₀,
        b₀ + (3 ^ k : ℤ), add_pow_mem_ternInt hb₀, ?_⟩
      rw [← hab]
      ring

/-- `|T_k − T_k| = 3^k`: the three shifted copies in
`diffInt_succ_eq` are disjoint by the balanced bound `2|d| < 3^k`. -/
theorem card_diffInt (k : ℕ) : (diffInt k).card = 3 ^ k := by
  induction k with
  | zero =>
    simp [diffInt, ternInt, ternNat]
  | succ k ih =>
    have hP : (0 : ℤ) < (3 ^ k : ℤ) := by
      exact_mod_cast pow_pos (show (0 : ℕ) < 3 by norm_num) k
    have hInt : ∀ d ∈ diffInt k, -(3 ^ k : ℤ) < 2 * d ∧ 2 * d < (3 ^ k : ℤ) := by
      intro d hd
      have h := two_abs_lt_of_mem_diffInt hd
      have h1 := neg_abs_le d
      have h2 := le_abs_self d
      constructor <;> linarith
    have hPlus : ∀ d ∈ (diffInt k).image (fun d => d + (3 ^ k : ℤ)),
        (3 ^ k : ℤ) < 2 * d ∧ 2 * d < 3 * (3 ^ k : ℤ) := by
      intro d hd
      obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
      have h := hInt d₀ hd₀
      constructor <;> linarith
    have hMinus : ∀ d ∈ (diffInt k).image (fun d => d - (3 ^ k : ℤ)),
        -3 * (3 ^ k : ℤ) < 2 * d ∧ 2 * d < -(3 ^ k : ℤ) := by
      intro d hd
      obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
      have h := hInt d₀ hd₀
      constructor <;> linarith
    have hdisj1 : Disjoint (diffInt k) ((diffInt k).image (fun d => d + (3 ^ k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := hInt d hd1
      have h2 := hPlus d hd2
      linarith
    have hdisj2 : Disjoint (diffInt k ∪ (diffInt k).image (fun d => d + (3 ^ k : ℤ)))
        ((diffInt k).image (fun d => d - (3 ^ k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h2 := hMinus d hd2
      rcases Finset.mem_union.mp hd1 with hd1 | hd1
      · have h1 := hInt d hd1
        linarith
      · have h1 := hPlus d hd1
        linarith
    have himg1 : ((diffInt k).image (fun d => d + (3 ^ k : ℤ))).card = (diffInt k).card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      simp only at hxy
      linarith
    have himg2 : ((diffInt k).image (fun d => d - (3 ^ k : ℤ))).card = (diffInt k).card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      simp only at hxy
      linarith
    rw [diffInt_succ_eq, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, himg1, himg2, ih, pow_succ]
    ring

/-! ## 3. The digit set in `ZMod (8·3^k+1)` -/

/-- The modulus `N_k = 8·3^k + 1`. -/
def modN (k : ℕ) : ℕ := 8 * 3 ^ k + 1

theorem modN_pos (k : ℕ) : 0 < modN k := by
  unfold modN
  omega

theorem pow_three_le_modN (k : ℕ) : 3 ^ k ≤ modN k := by
  unfold modN
  have h : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  omega

theorem pow_three_lt_modN (k : ℕ) : 3 ^ k < modN k := by
  unfold modN
  have h : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  omega

/-- Cast injectivity below the modulus. -/
theorem natCast_eq_of_lt_modN {k x y : ℕ} (hx : x < modN k) (hy : y < modN k)
    (h : (x : ZMod (modN k)) = (y : ZMod (modN k))) : x = y := by
  have h2 := (ZMod.natCast_eq_natCast_iff x y (modN k)).mp h
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
  exact h2

theorem lt_modN_of_mem_ternNat {k a : ℕ} (ha : a ∈ ternNat k) : a < modN k :=
  (lt_pow_three ha).trans (pow_three_lt_modN k)

/-- The ternary digit set `S_k ⊆ ZMod N_k`. -/
def Sk (k : ℕ) : Finset (ZMod (modN k)) :=
  (ternNat k).image (fun a : ℕ => (a : ZMod (modN k)))

theorem card_Sk (k : ℕ) : (Sk k).card = 2 ^ k := by
  unfold Sk
  rw [Finset.card_image_of_injOn, card_ternNat]
  intro a ha b hb hab
  exact natCast_eq_of_lt_modN (lt_modN_of_mem_ternNat (Finset.mem_coe.mp ha))
    (lt_modN_of_mem_ternNat (Finset.mem_coe.mp hb)) hab

theorem zero_mem_Sk (k : ℕ) : (0 : ZMod (modN k)) ∈ Sk k := by
  apply Finset.mem_image.mpr
  exact ⟨0, zero_mem_ternNat k, by simp⟩

theorem one_mem_Sk {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (modN k)) ∈ Sk k := by
  rcases k with _ | m
  · omega
  · apply Finset.mem_image.mpr
    exact ⟨1, one_mem_ternNat_succ m, by simp⟩

theorem three_mem_Sk {k : ℕ} (hk : 2 ≤ k) : (3 : ZMod (modN k)) ∈ Sk k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  apply Finset.mem_image.mpr
  refine ⟨3, ?_, by simp⟩
  have h := three_mem_ternNat_succ_succ m
  have hkm : 2 + m = m + 2 := by ring
  rw [hkm]
  exact h

/-- **Diagonal midpoints in `S_k`** (general `k`): the digit
argument in `ℤ/ℕ` transfers because both sides of `d+e = 2m` have
representatives `< 3^k < N_k`, so no wrap-around in `ZMod N_k`. -/
theorem Sk_diag {k : ℕ} {d e m : ZMod (modN k)} (hd : d ∈ Sk k) (he : e ∈ Sk k)
    (hm : m ∈ Sk k) (hsum : d + e = m + m) : d = m ∧ e = m := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
  have hcast : ((a + b : ℕ) : ZMod (modN k)) = ((c + c : ℕ) : ZMod (modN k)) := by
    push_cast
    exact hsum
  have ha2 := two_mul_lt_pow_three ha
  have hb2 := two_mul_lt_pow_three hb
  have hc2 := two_mul_lt_pow_three hc
  have hablt : a + b < modN k := by
    have h1 : a + b < 3 ^ k := by omega
    exact h1.trans (pow_three_lt_modN k)
  have hcclt : c + c < modN k := by
    have h1 : c + c < 3 ^ k := by omega
    exact h1.trans (pow_three_lt_modN k)
  have hnat : a + b = c + c := natCast_eq_of_lt_modN hablt hcclt hcast
  have hnat2 : a + b = 2 * c := by omega
  obtain ⟨h1, h2⟩ := ternNat_diag k ha hb hc hnat2
  exact ⟨by rw [h1], by rw [h2]⟩

/-- Midpoint triples `(m,d,e) ∈ S_k³` with `d+e = m+m`. -/
def midTriples232 (k : ℕ) :
    Finset (ZMod (modN k) × ZMod (modN k) × ZMod (modN k)) :=
  (Sk k ×ˢ Sk k ×ˢ Sk k).filter (fun p => p.2.1 + p.2.2 = p.1 + p.1)

theorem midTriples232_eq_diag (k : ℕ) :
    midTriples232 k = (Sk k).image (fun m => (m, m, m)) := by
  ext ⟨m, d, e⟩
  simp only [midTriples232, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
  constructor
  · rintro ⟨⟨hm, hd, he⟩, hsum⟩
    obtain ⟨h1, h2⟩ := Sk_diag hd he hm hsum
    exact ⟨m, hm, by rw [h1, h2]⟩
  · rintro ⟨x, hx, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    exact ⟨⟨hx, hx, hx⟩, by abel⟩

/-- **Pair (midpoint-triple) count of `S_k` is `2^k`** (diagonal
only), for general `k`. -/
theorem card_midTriples232 (k : ℕ) : (midTriples232 k).card = 2 ^ k := by
  rw [midTriples232_eq_diag, Finset.card_image_of_injective, card_Sk]
  intro a b hab
  exact congrArg Prod.fst hab

/-- The shifted digit set `S_k + 1 ⊆ ZMod N_k`. -/
def SkShift (k : ℕ) : Finset (ZMod (modN k)) := (Sk k).image (fun z => z + 1)

theorem SkShift_diag {k : ℕ} {d e m : ZMod (modN k)}
    (hd : d ∈ SkShift k) (he : e ∈ SkShift k) (hm : m ∈ SkShift k)
    (hsum : d + e = m + m) : d = m ∧ e = m := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
  have hxy : x + y = z + z := by linear_combination hsum
  obtain ⟨h1, h2⟩ := Sk_diag hx hy hz hxy
  exact ⟨by rw [h1], by rw [h2]⟩

theorem two_mem_SkShift {k : ℕ} (hk : 1 ≤ k) : (2 : ZMod (modN k)) ∈ SkShift k := by
  apply Finset.mem_image.mpr
  refine ⟨1, one_mem_Sk hk, ?_⟩
  norm_num

theorem four_mem_SkShift {k : ℕ} (hk : 2 ≤ k) : (4 : ZMod (modN k)) ∈ SkShift k := by
  apply Finset.mem_image.mpr
  refine ⟨3, three_mem_Sk hk, ?_⟩
  norm_num

theorem one_mem_SkShift (k : ℕ) : (1 : ZMod (modN k)) ∈ SkShift k := by
  apply Finset.mem_image.mpr
  refine ⟨0, zero_mem_Sk k, ?_⟩
  norm_num

/-- `0 ∉ S_k + 1`: there is no zero-preimage in the shifted digit
set (used in the pinning discussion below). -/
theorem zero_not_mem_SkShift (k : ℕ) : (0 : ZMod (modN k)) ∉ SkShift k := by
  intro h0
  obtain ⟨z, hz, hz1⟩ := Finset.mem_image.mp h0
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  have hcast : ((a + 1 : ℕ) : ZMod (modN k)) = ((0 : ℕ) : ZMod (modN k)) := by
    push_cast
    rw [← hz1]
  have halt : a + 1 < modN k := by
    have h1 : a + 1 ≤ 3 ^ k := by
      have h2 := lt_pow_three ha
      omega
    exact h1.trans_lt (pow_three_lt_modN k)
  have hpos : 0 < a + 1 := by omega
  have hzlt : (0 : ℕ) < modN k := modN_pos k
  have heq := natCast_eq_of_lt_modN halt hzlt hcast
  omega

theorem intCast_eq_of_mem_diffInt {k : ℕ} {d e : ℤ}
    (hd : d ∈ diffInt k) (he : e ∈ diffInt k)
    (h : ((d : ℤ) : ZMod (modN k)) = ((e : ℤ) : ZMod (modN k))) : d = e := by
  have h0 : (((d - e : ℤ)) : ZMod (modN k)) = 0 := by
    push_cast
    rw [h, sub_self]
  have hdvd : (((modN k : ℕ)) : ℤ) ∣ d - e :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (d - e) (modN k)).mp h0
  have hbd1 := two_abs_lt_of_mem_diffInt hd
  have hbd2 := two_abs_lt_of_mem_diffInt he
  have hPle : (3 ^ k : ℤ) ≤ ((modN k : ℕ) : ℤ) := by
    exact_mod_cast pow_three_le_modN k
  have hlt : |d - e| < ((modN k : ℕ) : ℤ) := by
    have hle := abs_sub d e
    linarith
  obtain ⟨t, ht⟩ := hdvd
  have hNpos : (0 : ℤ) < ((modN k : ℕ) : ℤ) := by
    exact_mod_cast modN_pos k
  have ht0 : t = 0 := by
    by_contra htne
    have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
    have hge : ((modN k : ℕ) : ℤ) ≤ |d - e| := by
      rw [ht, abs_mul, abs_of_nonneg hNpos.le]
      calc ((modN k : ℕ) : ℤ) = ((modN k : ℕ) : ℤ) * 1 := by ring
        _ ≤ ((modN k : ℕ) : ℤ) * |t| :=
            mul_le_mul_of_nonneg_left h1 hNpos.le
    linarith
  rw [ht0, mul_zero] at ht
  exact sub_eq_zero.mp ht

theorem Sk_sub_eq (k : ℕ) :
    Sk k - Sk k = (diffInt k).image (fun d : ℤ => ((d : ℤ) : ZMod (modN k))) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    refine ⟨(a : ℤ) - (b : ℤ), ?_, ?_⟩
    · exact Finset.mem_sub.mpr ⟨(a : ℤ), Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        (b : ℤ), Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩
    · rw [← hxy]
      push_cast
      ring
  · intro hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_sub.mpr
    refine ⟨(a : ZMod (modN k)), Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (b : ZMod (modN k)), Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [← hxy]
    push_cast
    ring

/-- **`|S_k − S_k| = 3^k`** in `ZMod N_k`, general `k`. -/
theorem card_Sk_sub (k : ℕ) : (Sk k - Sk k).card = 3 ^ k := by
  rw [Sk_sub_eq, Finset.card_image_of_injOn, card_diffInt]
  intro d hd e he hde
  exact intCast_eq_of_mem_diffInt (Finset.mem_coe.mp hd) (Finset.mem_coe.mp he) hde

/-- Produced embedding scale holds for `S_k`: `4·|S_k − S_k| < N_k`. -/
theorem four_mul_card_Sk_sub_lt (k : ℕ) : 4 * (Sk k - Sk k).card < modN k := by
  rw [card_Sk_sub]
  unfold modN
  have h : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  omega

theorem card_ternInt (k : ℕ) : (ternInt k).card = 2 ^ k := by
  unfold ternInt
  rw [Finset.card_image_of_injective, card_ternNat]
  intro a b hab
  have hab' : (a : ℤ) = (b : ℤ) := hab
  exact_mod_cast hab'

theorem ternInt_image_intCast (k : ℕ) :
    (ternInt k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = Sk k := by
  ext z
  simp only [ternInt, Sk, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x : ℤ), ⟨x, hx, rfl⟩, by simp⟩

/-- Integer shifted digit set `T_k + 1 ⊆ ℤ`. -/
def ternIntShift (k : ℕ) : Finset ℤ := (ternInt k).image (fun a => a + 1)

theorem card_ternIntShift (k : ℕ) : (ternIntShift k).card = 2 ^ k := by
  unfold ternIntShift
  rw [Finset.card_image_of_injective, card_ternInt]
  intro a b hab
  simp only at hab
  linarith

theorem ternIntShift_image_intCast (k : ℕ) :
    (ternIntShift k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = SkShift k := by
  ext z
  simp only [ternIntShift, SkShift, ternInt, Sk, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨t, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(x : ZMod (modN k)), ⟨x, hx, rfl⟩, by push_cast; ring⟩
  · rintro ⟨z₀, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : ℤ) + 1, ⟨(x : ℤ), ⟨x, hx, rfl⟩, rfl⟩, by push_cast; ring⟩

theorem ternInt_bounds {k : ℕ} {s : ℤ} (hs : s ∈ ternInt k) :
    0 ≤ s ∧ 2 * s < (3 ^ k : ℤ) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  constructor
  · exact Int.natCast_nonneg x
  · have h1 : ((2 * x : ℕ) : ℤ) < ((3 ^ k : ℕ) : ℤ) := by
      exact_mod_cast two_mul_lt_pow_three hx
    push_cast at h1 ⊢
    exact h1

theorem ternIntShift_bounds {k : ℕ} {s : ℤ} (hs : s ∈ ternIntShift k) :
    0 ≤ s ∧ 2 * s < ((modN k : ℕ) : ℤ) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  have ht' := ternInt_bounds ht
  have hP : (1 : ℤ) ≤ (3 ^ k : ℤ) := by
    exact_mod_cast Nat.one_le_pow k 3 (by norm_num)
  have hN : ((modN k : ℕ) : ℤ) = 8 * (3 ^ k : ℤ) + 1 := by
    unfold modN
    push_cast
    ring
  constructor
  · linarith [ht'.1]
  · rw [hN]
    linarith [ht'.2, hP]

theorem two_mem_ternIntShift {k : ℕ} (hk : 1 ≤ k) : (2 : ℤ) ∈ ternIntShift k := by
  apply Finset.mem_image.mpr
  refine ⟨1, ?_, by norm_num⟩
  rcases k with _ | m
  · omega
  · exact Finset.mem_image.mpr ⟨1, one_mem_ternNat_succ m, by simp⟩

theorem four_mem_ternIntShift {k : ℕ} (hk : 2 ≤ k) : (4 : ℤ) ∈ ternIntShift k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  apply Finset.mem_image.mpr
  refine ⟨3, ?_, by norm_num⟩
  have h := three_mem_ternNat_succ_succ m
  have hkm : 2 + m = m + 2 := by ring
  rw [hkm]
  exact Finset.mem_image.mpr ⟨3, h, by simp⟩

/-! ## 4. The lift by `N_k` in `ℤ`: `N_k + T_k` satisfies
`0 ∉ Y` and diag, but fails `hno` -/

/-- Lift a finset of integers by the modulus `N_k`. -/
def liftN232 (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.image (fun s => s + ((modN k : ℕ) : ℤ))

theorem modN_cast_pos (k : ℕ) : (0 : ℤ) < ((modN k : ℕ) : ℤ) := by
  exact_mod_cast modN_pos k

/-- Every pair sum of elements of the lift exceeds every element
of the lift (both summands are `≥ N_k`, every element is `< 2N_k`
when `2s < N_k` on `S`).  This is the integer-side reason the
lift is sum-free wrt itself. -/
theorem liftN_pair_sum_not_mem {k : ℕ} {S : Finset ℤ}
    (hS0 : ∀ s ∈ S, 0 ≤ s) (hS2 : ∀ s ∈ S, 2 * s < ((modN k : ℕ) : ℤ))
    {a b : ℤ} (ha : a ∈ liftN232 k S) (hb : b ∈ liftN232 k S) :
    a + b ∉ liftN232 k S := by
  intro hsum
  obtain ⟨sa, hsa, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨sb, hsb, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨sc, hsc, hsc_eq⟩ := Finset.mem_image.mp hsum
  have h1 := hS0 sa hsa
  have h2 := hS0 sb hsb
  have h3 := hS0 sc hsc
  have h4 := hS2 sc hsc
  have hN := modN_cast_pos k
  linarith

theorem liftN_diag {k : ℕ} {S : Finset ℤ}
    (hS0 : ∀ s ∈ S, 0 ≤ s) (hS2 : ∀ s ∈ S, 2 * s < ((modN k : ℕ) : ℤ))
    {a : ℤ} (ha : a ∈ liftN232 k S) : a + a ∉ liftN232 k S :=
  liftN_pair_sum_not_mem hS0 hS2 ha ha

theorem liftN_zero_not_mem {k : ℕ} {S : Finset ℤ}
    (hS0 : ∀ s ∈ S, 0 ≤ s) : (0 : ℤ) ∉ liftN232 k S := by
  intro h0
  obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp h0
  have h1 := hS0 s hs
  have hN := modN_cast_pos k
  linarith

theorem card_liftN232 (k : ℕ) (S : Finset ℤ) :
    (liftN232 k S).card = S.card := by
  unfold liftN232
  apply Finset.card_image_of_injective
  intro x y hxy
  simp only at hxy
  linarith

theorem liftN_image_intCast (k : ℕ) (S : Finset ℤ) :
    (liftN232 k S).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))
      = S.image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  ext z
  simp only [liftN232, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    push_cast
    simp
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + ((modN k : ℕ) : ℤ), ⟨s, hs, rfl⟩, ?_⟩
    push_cast
    simp

/-- `ThresholdData` replicated verbatim from
`Sub39FinalAssembly.ThresholdData` (`TuranConflict.lean`, def at
line 11830), local name to avoid importing the whole development.
Fields in order: `0 < kf`, `X ⊆ Y`, `0 ∉ Y`, `3kf ≤ |X|`,
`0 < |Y|`, hno, near-ambient, `(Y∖X).card ≤ d`, `d ≤ |Y|−|X|`,
raw size field, `115200·C₁² ≤ kf`. -/
def ThresholdData232 (kf : ℕ) (X Y : Finset ℤ) (d : ℕ) : Prop :=
  0 < kf ∧ X ⊆ Y ∧ (0 : ℤ) ∉ Y ∧ 3 * kf ≤ X.card ∧ 0 < Y.card ∧
    (∀ K ⊆ X, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
    ((Y.card : ℝ) ≤ (1 + 1 / (kf : ℝ) ^ 29) * (X.card : ℝ)) ∧
    (Y \ X).card ≤ d ∧
    ((d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ)) ∧
    (((3 * (kf : ℝ)) + (d : ℝ))
        * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
        * (kf : ℝ) ^ 28 * 144 ≤ (X.card : ℝ)) ∧
    ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (kf : ℝ))

/-- **The lift fails `ThresholdData` for every `kf, d`**, because
its `hno` field fails: any `kf`-subset (which exists by the size
field `3kf ≤ |X|`) has all pair sums outside `Y = X = lift`. -/
theorem not_thresholdData232_liftN {k kf d : ℕ} {S : Finset ℤ}
    (hS0 : ∀ s ∈ S, 0 ≤ s) (hS2 : ∀ s ∈ S, 2 * s < ((modN k : ℕ) : ℤ)) :
    ¬ ThresholdData232 kf (liftN232 k S) (liftN232 k S) d := by
  intro hdata
  have hsize : 3 * kf ≤ (liftN232 k S).card := hdata.2.2.2.1
  have hno := hdata.2.2.2.2.2.1
  obtain ⟨K, hKsub, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := liftN232 k S) (n := kf) (by omega)
  obtain ⟨a, haK, b, hbK, -, hab⟩ := hno K hKsub hKcard
  exact liftN_pair_sum_not_mem hS0 hS2 (hKsub haK) (hKsub hbK) hab

/-- A stage block: a `kf`-subset of `S` with no distinct pair
summing into `Y`.  Stage-failure (`¬StageBlockExists`) is the
`hno` content of a produced package. -/
def StageBlockExists232 (S Y : Finset ℤ) (kf : ℕ) : Prop :=
  ∃ K ⊆ S, K.card = kf ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → a + b ∉ Y

theorem stageBlock_liftN232 {k kf : ℕ} {S : Finset ℤ}
    (hS0 : ∀ s ∈ S, 0 ≤ s) (hS2 : ∀ s ∈ S, 2 * s < ((modN k : ℕ) : ℤ))
    (hkf : kf ≤ (liftN232 k S).card) :
    StageBlockExists232 (liftN232 k S) (liftN232 k S) kf := by
  obtain ⟨K, hKsub, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := liftN232 k S) (n := kf) hkf
  exact ⟨K, hKsub, hKcard, fun a ha b hb _ =>
    liftN_pair_sum_not_mem hS0 hS2 (hKsub ha) (hKsub hb)⟩

/-- Contrapositive form of stage failure: every `kf`-subset of
`S` has a distinct pair summing into `Y`. -/
theorem pair_in_Y_of_not_stageBlock232 {S Y : Finset ℤ} {kf : ℕ}
    (h : ¬ StageBlockExists232 S Y kf)
    {K : Finset ℤ} (hK : K ⊆ S) (hcard : K.card = kf) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y := by
  by_contra hall
  apply h
  refine ⟨K, hK, hcard, ?_⟩
  intro a ha b hb hab hsum
  exact hall ⟨a, ha, b, hb, hab, hsum⟩

/-! ## 5. Digit splitting and the `2•X − 2•X` scale of the lift -/

theorem ternNat_add_pow_mem {k x : ℕ} (hx : x ∈ ternNat k) :
    x + 3 ^ k ∈ ternNat (k + 1) := by
  rw [ternNat]
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

/-- Every `u < 3^k` splits as a sum of two ternary digit numbers
(base-3 digits `0,1,2` split as `0+0, 1+0, 1+1`). -/
theorem ternNat_add_split : ∀ (k u : ℕ), u < 3 ^ k →
    ∃ s ∈ ternNat k, ∃ t ∈ ternNat k, s + t = u := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨0, by simp [ternNat], 0, by simp [ternNat], rfl⟩
  | succ k ih =>
    intro u hu
    have hP : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
    have hu' : u < 3 ^ k * 3 := by
      rw [pow_succ] at hu
      exact hu
    have hδlt : u / 3 ^ k < 3 := Nat.div_lt_of_lt_mul hu'
    obtain ⟨s₀, hs₀, t₀, ht₀, hsum₀⟩ := ih (u % 3 ^ k) (Nat.mod_lt u hP)
    have hu_eq : u = u % 3 ^ k + (u / 3 ^ k) * 3 ^ k := by
      have h := (Nat.mod_add_div u (3 ^ k)).symm
      rw [Nat.mul_comm] at h
      exact h
    generalize hδgen : u / 3 ^ k = δ at hu_eq hδlt
    interval_cases δ
    · refine ⟨s₀, ternNat_subset_succ k hs₀, t₀, ternNat_subset_succ k ht₀, ?_⟩
      simp at hu_eq
      rw [hsum₀, ← hu_eq]
    · refine ⟨s₀ + 3 ^ k, ternNat_add_pow_mem hs₀, t₀, ternNat_subset_succ k ht₀, ?_⟩
      simp at hu_eq
      have : s₀ + 3 ^ k + t₀ = (s₀ + t₀) + 3 ^ k := by ring
      rw [this, hsum₀, ← hu_eq]
    · refine ⟨s₀ + 3 ^ k, ternNat_add_pow_mem hs₀,
        t₀ + 3 ^ k, ternNat_add_pow_mem ht₀, ?_⟩
      have : s₀ + 3 ^ k + (t₀ + 3 ^ k) = (s₀ + t₀) + 2 * 3 ^ k := by ring
      rw [this, hsum₀, ← hu_eq]

theorem mem_lift_add_tern232 {k : ℕ} {c : ℤ} {x : ℕ} (hx : x ∈ ternNat k) :
    ((x : ℤ) + c) + ((modN k : ℕ) : ℤ)
      ∈ liftN232 k ((ternInt k).image (fun t => t + c)) :=
  Finset.mem_image.mpr ⟨(x : ℤ) + c,
    Finset.mem_image.mpr ⟨(x : ℤ), Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

theorem lift_add_tern_rep232 {k : ℕ} {c : ℤ} {a : ℤ}
    (ha : a ∈ liftN232 k ((ternInt k).image (fun t => t + c))) :
    ∃ x ∈ ternNat k, a = ((x : ℤ) + c) + ((modN k : ℕ) : ℤ) := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨x, hx, rfl⟩

/-- `2•(lift (T_k + c)) − 2•(lift (T_k + c))` is the interval
`[−(3^k−1), 3^k−1]` in `ℤ`: sums of two digit numbers are exactly
`[0, 3^k)`, and the shifts `c` and `N_k` cancel in differences. -/
theorem two_nsmul_sub_two_nsmul_lift_add_eq_Icc {k : ℕ} {c : ℤ} :
    (2 : ℕ) • liftN232 k ((ternInt k).image (fun t => t + c))
      - (2 : ℕ) • liftN232 k ((ternInt k).image (fun t => t + c))
    = Finset.Icc (-((3 ^ k : ℤ) - 1)) ((3 ^ k : ℤ) - 1) := by
  ext d
  constructor
  · intro hd
    obtain ⟨p, hp, q, hq, hd_eq⟩ := Finset.mem_sub.mp hd
    rw [two_nsmul] at hp hq
    obtain ⟨a, ha, b, hb, hp_eq⟩ := Finset.mem_add.mp hp
    obtain ⟨a', ha', b', hb', hq_eq⟩ := Finset.mem_add.mp hq
    obtain ⟨xa, hxa, rfl⟩ := lift_add_tern_rep232 ha
    obtain ⟨xb, hxb, rfl⟩ := lift_add_tern_rep232 hb
    obtain ⟨xc, hxc, rfl⟩ := lift_add_tern_rep232 ha'
    obtain ⟨xd, hxd, rfl⟩ := lift_add_tern_rep232 hb'
    have hd_expr : d = ((xa + xb : ℕ) : ℤ) - ((xc + xd : ℕ) : ℤ) := by
      rw [← hd_eq, ← hp_eq, ← hq_eq]
      push_cast
      ring
    have hsum1 : xa + xb < 3 ^ k := by
      have h1 := two_mul_lt_pow_three hxa
      have h2 := two_mul_lt_pow_three hxb
      omega
    have hsum2 : xc + xd < 3 ^ k := by
      have h1 := two_mul_lt_pow_three hxc
      have h2 := two_mul_lt_pow_three hxd
      omega
    have hc1 : ((xa + xb : ℕ) : ℤ) < (3 ^ k : ℤ) := by exact_mod_cast hsum1
    have hc2 : ((xc + xd : ℕ) : ℤ) < (3 ^ k : ℤ) := by exact_mod_cast hsum2
    have hc10 : (0 : ℤ) ≤ ((xa + xb : ℕ) : ℤ) := by positivity
    have hc20 : (0 : ℤ) ≤ ((xc + xd : ℕ) : ℤ) := by positivity
    rw [Finset.mem_Icc]
    rw [hd_expr]
    constructor <;> linarith
  · intro hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨hlo, hhi⟩ := hd
    obtain ⟨u, v, hu_lt, hv_lt, huv⟩ :
        ∃ u v : ℕ, u < 3 ^ k ∧ v < 3 ^ k ∧ ((u : ℤ) - (v : ℤ)) = d := by
      by_cases hd0 : 0 ≤ d
      · refine ⟨d.toNat, 0, ?_, pow_pos (by norm_num) k, ?_⟩
        · have hcast : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd0
          have hlt : ((d.toNat : ℕ) : ℤ) < (3 ^ k : ℤ) := by
            rw [hcast]
            linarith
          exact_mod_cast hlt
        · simp [Int.toNat_of_nonneg hd0]
      · refine ⟨0, (-d).toNat, pow_pos (by norm_num) k, ?_, ?_⟩
        · have hcast : (((-d).toNat : ℕ) : ℤ) = -d :=
            Int.toNat_of_nonneg (by linarith)
          have hlt : (((-d).toNat : ℕ) : ℤ) < (3 ^ k : ℤ) := by
            rw [hcast]
            linarith
          exact_mod_cast hlt
        · simp [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -d by linarith)]
    obtain ⟨x₁, hx₁, y₁, hy₁, hsplit₁⟩ := ternNat_add_split k u hu_lt
    obtain ⟨x₂, hx₂, y₂, hy₂, hsplit₂⟩ := ternNat_add_split k v hv_lt
    apply Finset.mem_sub.mpr
    set Nint : ℤ := ((modN k : ℕ) : ℤ) with hNint
    refine ⟨(((x₁ : ℤ) + c) + Nint) + (((y₁ : ℤ) + c) + Nint), ?_,
      (((x₂ : ℤ) + c) + Nint) + (((y₂ : ℤ) + c) + Nint), ?_, ?_⟩
    · rw [two_nsmul]
      exact Finset.mem_add.mpr ⟨_, mem_lift_add_tern232 hx₁,
        _, mem_lift_add_tern232 hy₁, rfl⟩
    · rw [two_nsmul]
      exact Finset.mem_add.mpr ⟨_, mem_lift_add_tern232 hx₂,
        _, mem_lift_add_tern232 hy₂, rfl⟩
    · have e1 : ((((x₁ : ℤ) + c) + Nint) + (((y₁ : ℤ) + c) + Nint))
          - ((((x₂ : ℤ) + c) + Nint) + (((y₂ : ℤ) + c) + Nint))
        = (((x₁ + y₁ : ℕ) : ℤ)) - (((x₂ + y₂ : ℕ) : ℤ)) := by
        push_cast
        ring
      rw [e1, hsplit₁, hsplit₂]
      exact huv

theorem card_two_nsmul_sub_two_nsmul_lift_add {k : ℕ} {c : ℤ} :
    ((2 : ℕ) • liftN232 k ((ternInt k).image (fun t => t + c))
      - (2 : ℕ) • liftN232 k ((ternInt k).image (fun t => t + c))).card
    = 2 * 3 ^ k - 1 := by
  rw [two_nsmul_sub_two_nsmul_lift_add_eq_Icc, Int.card_Icc]
  have hPnat : (1 : ℕ) ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have heq : ((3 ^ k : ℤ) - 1 + 1 - -((3 ^ k : ℤ) - 1))
      = (((2 * 3 ^ k - 1 : ℕ)) : ℤ) := by
    have h1 : (((2 * 3 ^ k - 1 : ℕ)) : ℤ) = 2 * (3 ^ k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * 3 ^ k)]
      push_cast
      ring
    rw [h1]
    ring
  rw [heq, Int.toNat_natCast]

/-- The integer lift `N_k + T_k`. -/
def NT232 (k : ℕ) : Finset ℤ := liftN232 k (ternInt k)

/-- The integer lift `N_k + (T_k + 1)`. -/
def NTshift232 (k : ℕ) : Finset ℤ := liftN232 k (ternIntShift k)

theorem NT232_eq_lift_add_zero (k : ℕ) :
    NT232 k = liftN232 k ((ternInt k).image (fun t => t + (0 : ℤ))) := by
  simp [NT232]

theorem card_two_nsmul_sub_two_nsmul_NT232 (k : ℕ) :
    ((2 : ℕ) • NT232 k - (2 : ℕ) • NT232 k).card = 2 * 3 ^ k - 1 := by
  rw [NT232_eq_lift_add_zero]
  exact card_two_nsmul_sub_two_nsmul_lift_add

theorem card_two_nsmul_sub_two_nsmul_NTshift232 (k : ℕ) :
    ((2 : ℕ) • NTshift232 k - (2 : ℕ) • NTshift232 k).card = 2 * 3 ^ k - 1 := by
  unfold NTshift232 ternIntShift
  exact card_two_nsmul_sub_two_nsmul_lift_add

theorem odd_modN232 (k : ℕ) : Odd (modN k) := ⟨4 * 3 ^ k, by unfold modN; ring⟩

/-- Embedding-scale bounds for `NT232 k` in the literal
`ProducedTuple209` shape, at modulus `N_k`:
`4·|2•Xp − 2•Xp| < N` and `N ≤ 8·|2•Xp − 2•Xp| + 1`. -/
theorem NT232_scale_bounds (k : ℕ) :
    4 * ((2 : ℕ) • NT232 k - (2 : ℕ) • NT232 k).card < modN k
    ∧ modN k ≤ 8 * ((2 : ℕ) • NT232 k - (2 : ℕ) • NT232 k).card + 1
    ∧ Odd (modN k) := by
  rw [card_two_nsmul_sub_two_nsmul_NT232]
  unfold modN
  have hP : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  refine ⟨by omega, by omega, odd_modN232 k⟩

theorem NTshift232_scale_bounds (k : ℕ) :
    4 * ((2 : ℕ) • NTshift232 k - (2 : ℕ) • NTshift232 k).card < modN k
    ∧ modN k ≤ 8 * ((2 : ℕ) • NTshift232 k - (2 : ℕ) • NTshift232 k).card + 1
    ∧ Odd (modN k) := by
  rw [card_two_nsmul_sub_two_nsmul_NTshift232]
  unfold modN
  have hP : (0 : ℕ) < 3 ^ k := pow_pos (by norm_num) k
  refine ⟨by omega, by omega, odd_modN232 k⟩

/-! ## 6. The cast `N_k + T_k → S_k` is a Freiman-2 isomorphism -/

theorem intCast_add_modN232 (k : ℕ) (x : ℤ) :
    (((x + ((modN k : ℕ) : ℤ)) : ℤ) : ZMod (modN k))
      = ((x : ℤ) : ZMod (modN k)) := by
  push_cast
  simp

/-- Generic Freiman statement for the cast of a lift: if `S ⊆ ℤ`
has representatives in `[0, N_k)` with pairwise sums `< N_k`
(no wrap-around), then cast is a Freiman-2 iso from the lift
`N_k + S` onto its cast image. -/
theorem liftN_freiman232 {k : ℕ} {S : Finset ℤ}
    (hrep : ∀ s ∈ S, ∃ x : ℕ, s = (x : ℤ) ∧ x < modN k)
    (hsumlt : ∀ s ∈ S, ∀ t ∈ S, s + t < ((modN k : ℕ) : ℤ)) :
    IsAddFreimanIso 2 (↑(liftN232 k S))
      (↑((liftN232 k S).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))))
      (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  have hrep_of_mem : ∀ {a : ℤ}, a ∈ liftN232 k S →
      ∃ x : ℕ, a = (x : ℤ) + ((modN k : ℕ) : ℤ) ∧ x < modN k ∧ (x : ℤ) ∈ S := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x, hxeq, hxlt⟩ := hrep s hs
    exact ⟨x, by rw [hxeq], hxlt, by rw [← hxeq]; exact hs⟩
  rw [isAddFreimanIso_two]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩)
    · intro a ha b hb hab
      obtain ⟨x, hxeq, hxlt, -⟩ := hrep_of_mem (Finset.mem_coe.mp ha)
      obtain ⟨y, hyeq, hylt, -⟩ := hrep_of_mem (Finset.mem_coe.mp hb)
      rw [hxeq, hyeq] at hab ⊢
      dsimp only at hab
      rw [intCast_add_modN232, intCast_add_modN232] at hab
      have hxy : ((x : ℕ) : ZMod (modN k)) = ((y : ℕ) : ZMod (modN k)) := by
        simpa using hab
      have hxy2 : x = y := natCast_eq_of_lt_modN hxlt hylt hxy
      rw [hxy2]
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro a ha b hb c hc d hd
    obtain ⟨xa, hxeqa, hxlt_a, hxaS⟩ := hrep_of_mem (Finset.mem_coe.mp ha)
    obtain ⟨xb, hxeqb, hxlt_b, hxbS⟩ := hrep_of_mem (Finset.mem_coe.mp hb)
    obtain ⟨xc, hxeqc, hxlt_c, hxcS⟩ := hrep_of_mem (Finset.mem_coe.mp hc)
    obtain ⟨xd, hxeqd, hxlt_d, hxdS⟩ := hrep_of_mem (Finset.mem_coe.mp hd)
    have hcast_a : ((((xa : ℤ) + ((modN k : ℕ) : ℤ)) : ℤ) : ZMod (modN k))
        = ((xa : ℕ) : ZMod (modN k)) := by
      rw [intCast_add_modN232]
      simp
    have hcast_b : ((((xb : ℤ) + ((modN k : ℕ) : ℤ)) : ℤ) : ZMod (modN k))
        = ((xb : ℕ) : ZMod (modN k)) := by
      rw [intCast_add_modN232]
      simp
    have hcast_c : ((((xc : ℤ) + ((modN k : ℕ) : ℤ)) : ℤ) : ZMod (modN k))
        = ((xc : ℕ) : ZMod (modN k)) := by
      rw [intCast_add_modN232]
      simp
    have hcast_d : ((((xd : ℤ) + ((modN k : ℕ) : ℤ)) : ℤ) : ZMod (modN k))
        = ((xd : ℕ) : ZMod (modN k)) := by
      rw [intCast_add_modN232]
      simp
    rw [hxeqa, hxeqb, hxeqc, hxeqd]
    rw [hcast_a, hcast_b, hcast_c, hcast_d]
    have habsumLT : xa + xb < modN k := by
      have h := hsumlt _ hxaS _ hxbS
      exact_mod_cast h
    have hcdsumLT : xc + xd < modN k := by
      have h := hsumlt _ hxcS _ hxdS
      exact_mod_cast h
    constructor
    · intro hEq
      have hnatcast : ((xa + xb : ℕ) : ZMod (modN k))
          = ((xc + xd : ℕ) : ZMod (modN k)) := by
        push_cast
        exact hEq
      have hnat : xa + xb = xc + xd :=
        natCast_eq_of_lt_modN habsumLT hcdsumLT hnatcast
      have hnatZ : ((xa + xb : ℕ) : ℤ) = ((xc + xd : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hnatZ
      linarith
    · intro hEqZ
      have hnatZ : ((xa + xb : ℕ) : ℤ) = ((xc + xd : ℕ) : ℤ) := by
        push_cast
        linarith
      have hnat : xa + xb = xc + xd := by exact_mod_cast hnatZ
      have hcast2 : ((xa + xb : ℕ) : ZMod (modN k))
          = ((xc + xd : ℕ) : ZMod (modN k)) := by rw [hnat]
      push_cast at hcast2
      exact hcast2

theorem ternInt_rep232 {k : ℕ} {s : ℤ} (hs : s ∈ ternInt k) :
    ∃ x : ℕ, s = (x : ℤ) ∧ x < modN k := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨x, rfl, lt_modN_of_mem_ternNat hx⟩

theorem ternInt_sum_lt232 {k : ℕ} {s t : ℤ}
    (hs : s ∈ ternInt k) (ht : t ∈ ternInt k) :
    s + t < ((modN k : ℕ) : ℤ) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  have hnat : x + y < modN k := by
    have h1 : x + y < 3 ^ k := by
      have hx2 := two_mul_lt_pow_three hx
      have hy2 := two_mul_lt_pow_three hy
      omega
    exact h1.trans (pow_three_lt_modN k)
  have hcast : (((x + y : ℕ)) : ℤ) < ((modN k : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

theorem ternIntShift_rep232 {k : ℕ} {s : ℤ} (hs : s ∈ ternIntShift k) :
    ∃ x : ℕ, s = (x : ℤ) ∧ x < modN k := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨x + 1, by push_cast; ring, ?_⟩
  have h1 : x < 3 ^ k := lt_pow_three hx
  have h2 : 3 ^ k < modN k := pow_three_lt_modN k
  omega

theorem ternIntShift_sum_lt232 {k : ℕ} {s t : ℤ}
    (hs : s ∈ ternIntShift k) (ht : t ∈ ternIntShift k) :
    s + t < ((modN k : ℕ) : ℤ) := by
  obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
  have hnat : (x + 1) + (y + 1) < modN k := by
    have hxy : x + y < 3 ^ k := by
      have hx2 := two_mul_lt_pow_three hx
      have hy2 := two_mul_lt_pow_three hy
      omega
    have hP : (1 : ℕ) ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    unfold modN
    omega
  have hcast : ((((x + 1) + (y + 1) : ℕ)) : ℤ) < ((modN k : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith [hcast]

theorem NT232_card (k : ℕ) : (NT232 k).card = 2 ^ k := by
  unfold NT232
  rw [card_liftN232, card_ternInt]

theorem NTshift232_card (k : ℕ) : (NTshift232 k).card = 2 ^ k := by
  unfold NTshift232
  rw [card_liftN232, card_ternIntShift]

theorem NT232_image_cast (k : ℕ) :
    (NT232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = Sk k := by
  unfold NT232
  rw [liftN_image_intCast]
  exact ternInt_image_intCast k

theorem NT232_freiman (k : ℕ) :
    IsAddFreimanIso 2 (↑(NT232 k))
      (↑((NT232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))))
      (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  unfold NT232
  exact liftN_freiman232 (fun s hs => ternInt_rep232 hs)
    (fun s hs t ht => ternInt_sum_lt232 hs ht)

theorem NTshift232_image_cast (k : ℕ) :
    (NTshift232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = SkShift k := by
  unfold NTshift232
  rw [liftN_image_intCast]
  exact ternIntShift_image_intCast k

theorem NTshift232_freiman (k : ℕ) :
    IsAddFreimanIso 2 (↑(NTshift232 k))
      (↑((NTshift232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))))
      (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  unfold NTshift232
  exact liftN_freiman232 (fun s hs => ternIntShift_rep232 hs)
    (fun s hs t ht => ternIntShift_sum_lt232 hs ht)

theorem ternInt_bounds232 {k : ℕ} {s : ℤ} (hs : s ∈ ternInt k) :
    0 ≤ s ∧ 2 * s < ((modN k : ℕ) : ℤ) := by
  have h := ternInt_bounds hs
  have hle : (3 ^ k : ℤ) ≤ ((modN k : ℕ) : ℤ) := by
    exact_mod_cast pow_three_le_modN k
  exact ⟨h.1, by linarith [h.2, hle]⟩

/-- `N_k + T_k` satisfies `0 ∉ Y`, diag, Freiman cast onto `S_k`,
and the embedding-scale bounds — but not `ThresholdData`. -/
theorem NT232_components (k : ℕ) :
    (0 : ℤ) ∉ NT232 k
    ∧ (∀ a ∈ NT232 k, a + a ∉ NT232 k)
    ∧ (∀ a ∈ NT232 k, ∀ b ∈ NT232 k, a + b ∉ NT232 k)
    ∧ IsAddFreimanIso 2 (↑(NT232 k))
        (↑((NT232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))))
        (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))
    ∧ (NT232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = Sk k
    ∧ 4 * ((2 : ℕ) • NT232 k - (2 : ℕ) • NT232 k).card < modN k
    ∧ modN k ≤ 8 * ((2 : ℕ) • NT232 k - (2 : ℕ) • NT232 k).card + 1
    ∧ Odd (modN k) := by
  have h0 : ∀ s ∈ ternInt k, 0 ≤ s := fun s hs => (ternInt_bounds232 hs).1
  have h2 : ∀ s ∈ ternInt k, 2 * s < ((modN k : ℕ) : ℤ) :=
    fun s hs => (ternInt_bounds232 hs).2
  obtain ⟨hg, hl, ho⟩ := NT232_scale_bounds k
  refine ⟨?_, ?_, ?_, NT232_freiman k, NT232_image_cast k, hg, hl, ho⟩
  · unfold NT232
    exact liftN_zero_not_mem h0
  · intro a ha
    unfold NT232 at ha ⊢
    exact liftN_diag h0 h2 ha
  · intro a ha b hb
    unfold NT232 at ha hb ⊢
    exact liftN_pair_sum_not_mem h0 h2 ha hb

theorem NTshift232_components (k : ℕ) :
    (0 : ℤ) ∉ NTshift232 k
    ∧ (∀ a ∈ NTshift232 k, a + a ∉ NTshift232 k)
    ∧ (∀ a ∈ NTshift232 k, ∀ b ∈ NTshift232 k, a + b ∉ NTshift232 k)
    ∧ IsAddFreimanIso 2 (↑(NTshift232 k))
        (↑((NTshift232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))))
        (fun a : ℤ => ((a : ℤ) : ZMod (modN k)))
    ∧ (NTshift232 k).image (fun a : ℤ => ((a : ℤ) : ZMod (modN k))) = SkShift k
    ∧ 4 * ((2 : ℕ) • NTshift232 k - (2 : ℕ) • NTshift232 k).card < modN k
    ∧ modN k ≤ 8 * ((2 : ℕ) • NTshift232 k - (2 : ℕ) • NTshift232 k).card + 1
    ∧ Odd (modN k) := by
  have h0 : ∀ s ∈ ternIntShift k, 0 ≤ s := fun s hs => (ternIntShift_bounds hs).1
  have h2 : ∀ s ∈ ternIntShift k, 2 * s < ((modN k : ℕ) : ℤ) :=
    fun s hs => (ternIntShift_bounds hs).2
  obtain ⟨hg, hl, ho⟩ := NTshift232_scale_bounds k
  refine ⟨?_, ?_, ?_, NTshift232_freiman k, NTshift232_image_cast k, hg, hl, ho⟩
  · unfold NTshift232
    exact liftN_zero_not_mem h0
  · intro a ha
    unfold NTshift232 at ha ⊢
    exact liftN_diag h0 h2 ha
  · intro a ha b hb
    unfold NTshift232 at ha hb ⊢
    exact liftN_pair_sum_not_mem h0 h2 ha hb

theorem NT232_not_thresholdData232 (k kf d : ℕ) :
    ¬ ThresholdData232 kf (NT232 k) (NT232 k) d := by
  unfold NT232
  exact not_thresholdData232_liftN
    (fun s hs => (ternInt_bounds232 hs).1) (fun s hs => (ternInt_bounds232 hs).2)

theorem NTshift232_not_thresholdData232 (k kf d : ℕ) :
    ¬ ThresholdData232 kf (NTshift232 k) (NTshift232 k) d := by
  unfold NTshift232
  exact not_thresholdData232_liftN
    (fun s hs => (ternIntShift_bounds hs).1) (fun s hs => (ternIntShift_bounds hs).2)

theorem NT232_stageBlock232 {k kf : ℕ} (hkf : kf ≤ 2 ^ k) :
    StageBlockExists232 (NT232 k) (NT232 k) kf := by
  unfold NT232
  apply stageBlock_liftN232
    (fun s hs => (ternInt_bounds232 hs).1) (fun s hs => (ternInt_bounds232 hs).2)
  rw [card_liftN232, card_ternInt]
  exact hkf

theorem NTshift232_stageBlock232 {k kf : ℕ} (hkf : kf ≤ 2 ^ k) :
    StageBlockExists232 (NTshift232 k) (NTshift232 k) kf := by
  unfold NTshift232
  apply stageBlock_liftN232
    (fun s hs => (ternIntShift_bounds hs).1) (fun s hs => (ternIntShift_bounds hs).2)
  rw [card_liftN232, card_ternIntShift]
  exact hkf

theorem NT232_size_fails_at_12 {kf : ℕ} (hkf : 115200 ≤ kf) :
    ¬ (3 * kf ≤ (NT232 12).card) := by
  rw [NT232_card]
  norm_num
  omega

theorem NT232_size_fails_at_12_of_big {kf : ℕ}
    (hbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (kf : ℝ)) :
    ¬ (3 * kf ≤ (NT232 12).card) := by
  apply NT232_size_fails_at_12
  have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
  have hC1sq : (1 : ℝ) ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 :=
    one_le_pow₀ hC1
  have hkfR : (115200 : ℝ) ≤ (kf : ℝ) := by
    calc (115200 : ℝ) = 115200 * 1 := by ring
      _ ≤ 115200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) :=
          mul_le_mul_of_nonneg_left hC1sq (by norm_num)
      _ ≤ (kf : ℝ) := hbig
  exact_mod_cast hkfR

/-! ## 7. Corrected exclusion: which hypotheses are actually needed -/

/-- Named missing link for the `0 ∉ Y` route: an abstract
Freiman preimage of `0 ∈ S_k` need not be the integer `0`. -/
def ZeroTransfer232 {k : ℕ} {X'' : Finset ℤ} {f : ℤ → ZMod (modN k)} : Prop :=
  ∀ a ∈ X'', f a = 0 → a = 0

/-- Named missing link for the diag route: order-2 Freiman
preserves `a+b = c+d`, not `a+a = c` (the latter needs a
zero-preimage to pad to `a+a = c+e`). -/
def DoublingTransfer232 {k : ℕ} {X'' : Finset ℤ} {f : ℤ → ZMod (modN k)} : Prop :=
  ∀ a ∈ X'', ∀ c ∈ X'', f a + f a = f c → a + a = c

/-- Unshifted exclusion from ThresholdData's `0 ∉ Y` field, under
exactly the extra hypothesis `ZeroTransfer232`. -/
theorem unshifted_excluded_of_zeroTransfer232 {k : ℕ}
    {X'' Xp Y : Finset ℤ} {f : ℤ → ZMod (modN k)}
    (himg : X''.image f = Sk k) (hX''Xp : X'' ⊆ Xp) (hXpY : Xp ⊆ Y)
    (h0Y : (0 : ℤ) ∉ Y) (hzero : ZeroTransfer232 (X'' := X'') (f := f)) :
    False := by
  have h0im : (0 : ZMod (modN k)) ∈ X''.image f := by
    rw [himg]
    exact zero_mem_Sk k
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp h0im
  have ha0 : a = 0 := hzero a ha hfa
  subst ha0
  exact h0Y (hXpY (hX''Xp ha))

/-- Shifted exclusion from the ssv87/diag field, under exactly
the extra hypothesis `DoublingTransfer232` (elements mapping to
`2` and `4`, which exist in `S_k+1` for `k ≥ 2`). -/
theorem shifted_excluded_of_doublingTransfer232 {k : ℕ} (hk : 2 ≤ k)
    {X'' Xp Y : Finset ℤ} {f : ℤ → ZMod (modN k)}
    (himg : X''.image f = SkShift k) (hX''Xp : X'' ⊆ Xp) (hXpY : Xp ⊆ Y)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hdoub : DoublingTransfer232 (X'' := X'') (f := f)) :
    False := by
  have h2im : (2 : ZMod (modN k)) ∈ X''.image f := by
    rw [himg]
    exact two_mem_SkShift (by omega)
  have h4im : (4 : ZMod (modN k)) ∈ X''.image f := by
    rw [himg]
    exact four_mem_SkShift hk
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp h2im
  obtain ⟨c, hc, hfc⟩ := Finset.mem_image.mp h4im
  have hcc : a + a = c := hdoub a ha c hc (by rw [hfa, hfc]; ring)
  exact hdiag a (hX''Xp ha) (by rw [hcc]; exact hXpY (hX''Xp hc))

/-- The hno route, with its missing link named: a digit-image
preimage `X'' ⊆ X` with `|X''| ≥ kf` is excluded by
`ThresholdData.hno` iff `X''` is sum-free wrt `Y` — a property of
the integer lift (pair sums exceed `max Y` for `N_k + T_k`), not
of the digit image alone. -/
theorem sumFreeWrt_excluded_by_thresholdData232 {kf d : ℕ}
    {X Y X'' : Finset ℤ}
    (hdata : ThresholdData232 kf X Y d) (hX''X : X'' ⊆ X)
    (hkf : kf ≤ X''.card)
    (hfree : ∀ a ∈ X'', ∀ b ∈ X'', a ≠ b → a + b ∉ Y) :
    False := by
  have hno := hdata.2.2.2.2.2.1
  obtain ⟨K, hKsub, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := X'') (n := kf) hkf
  obtain ⟨a, haK, b, hbK, hab_ne, hab⟩ := hno K (hKsub.trans hX''X) hKcard
  exact hfree a (hKsub haK) b (hKsub hbK) hab_ne hab

/-- Valid unconditional Freiman consequence: diagonal-only
midpoints in any integer preimage of `S_k`. -/
theorem midpoint_diag_of_freiman_image232 {k : ℕ}
    {X'' : Finset ℤ} {f : ℤ → ZMod (modN k)}
    (hf : IsAddFreimanIso 2 (↑X'') (↑(X''.image f)) f)
    (himg : X''.image f = Sk k)
    {a b c : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hc : c ∈ X'')
    (h : a + b = c + c) : a = c ∧ b = c := by
  have hfab : f a + f b = f c + f c :=
    (hf.add_eq_add (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr hc)).mpr h
  have hfaSk : f a ∈ Sk k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hfbSk : f b ∈ Sk k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hfcSk : f c ∈ Sk k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := Sk_diag hfaSk hfbSk hfcSk hfab
  exact ⟨hf.bijOn.injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hc) h1,
    hf.bijOn.injOn (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) h2⟩

/-- Same for the shifted digit set `S_k + 1`. -/
theorem midpoint_diag_of_freiman_image_shift232 {k : ℕ}
    {X'' : Finset ℤ} {f : ℤ → ZMod (modN k)}
    (hf : IsAddFreimanIso 2 (↑X'') (↑(X''.image f)) f)
    (himg : X''.image f = SkShift k)
    {a b c : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hc : c ∈ X'')
    (h : a + b = c + c) : a = c ∧ b = c := by
  have hfab : f a + f b = f c + f c :=
    (hf.add_eq_add (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr hc)).mpr h
  have hfaSk : f a ∈ SkShift k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hfbSk : f b ∈ SkShift k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hfcSk : f c ∈ SkShift k := by
    rw [← himg]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  obtain ⟨h1, h2⟩ := SkShift_diag hfaSk hfbSk hfcSk hfab
  exact ⟨hf.bijOn.injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hc) h1,
    hf.bijOn.injOn (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) h2⟩

/-- `ZeroTransfer232` is **not** implied by Freiman-2 + image
`= S_k`: the lift `N_k + T_k` itself (cast `f`, a genuine
Freiman iso by `NT232_freiman`) has `f (N_k) = 0` with
`N_k ≠ 0` in `ℤ`. -/
theorem NT232_zeroTransfer_fails (k : ℕ) :
    ¬ ZeroTransfer232 (X'' := NT232 k)
      (f := fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  intro h
  have hNmem : (((modN k : ℕ) : ℤ)) ∈ NT232 k := by
    unfold NT232 liftN232
    apply Finset.mem_image.mpr
    exact ⟨0, zero_mem_ternInt k, by simp⟩
  have hf0 : ((((modN k : ℕ) : ℤ)) : ZMod (modN k)) = 0 := by simp
  have h0 : (((modN k : ℕ) : ℤ)) = 0 := h _ hNmem hf0
  have hpos := modN_cast_pos k
  linarith

/-- `DoublingTransfer232` is **not** implied by Freiman-2 +
image `= S_k + 1`: the lift `N_k + (T_k+1)` (cast `f`, genuine
Freiman iso by `NTshift232_freiman`) has elements mapping to
`2` and `4` whose integer sum `a+a` is not the `4`-element. -/
theorem NTshift232_doublingTransfer_fails {k : ℕ} (hk : 2 ≤ k) :
    ¬ DoublingTransfer232 (X'' := NTshift232 k)
      (f := fun a : ℤ => ((a : ℤ) : ZMod (modN k))) := by
  intro h
  set Nint : ℤ := ((modN k : ℕ) : ℤ) with hNint
  have ha : (2 : ℤ) + Nint ∈ NTshift232 k := by
    unfold NTshift232 liftN232
    exact Finset.mem_image.mpr ⟨2, two_mem_ternIntShift (by omega), rfl⟩
  have hc : (4 : ℤ) + Nint ∈ NTshift232 k := by
    unfold NTshift232 liftN232
    exact Finset.mem_image.mpr ⟨4, four_mem_ternIntShift hk, rfl⟩
  have hfa : (((2 : ℤ) + Nint : ℤ) : ZMod (modN k)) = 2 := by
    rw [hNint]
    push_cast
    simp
  have hfc : (((4 : ℤ) + Nint : ℤ) : ZMod (modN k)) = 4 := by
    rw [hNint]
    push_cast
    simp
  have hsum : (((2 : ℤ) + Nint : ℤ) : ZMod (modN k))
      + (((2 : ℤ) + Nint : ℤ) : ZMod (modN k))
      = (((4 : ℤ) + Nint : ℤ) : ZMod (modN k)) := by
    rw [hfa, hfc]
    ring
  have hcc := h _ ha _ hc hsum
  have hpos : (0 : ℤ) < Nint := modN_cast_pos k
  linarith

end Sub232TernaryExcl

#print axioms Sub232TernaryExcl.ternNat_diag
#print axioms Sub232TernaryExcl.card_diffInt
#print axioms Sub232TernaryExcl.card_Sk_sub
#print axioms Sub232TernaryExcl.card_midTriples232
#print axioms Sub232TernaryExcl.NT232_components
#print axioms Sub232TernaryExcl.NT232_not_thresholdData232
#print axioms Sub232TernaryExcl.NTshift232_not_thresholdData232
#print axioms Sub232TernaryExcl.NT232_stageBlock232
#print axioms Sub232TernaryExcl.NT232_size_fails_at_12_of_big
#print axioms Sub232TernaryExcl.NT232_scale_bounds
#print axioms Sub232TernaryExcl.unshifted_excluded_of_zeroTransfer232
#print axioms Sub232TernaryExcl.shifted_excluded_of_doublingTransfer232
#print axioms Sub232TernaryExcl.NT232_zeroTransfer_fails
#print axioms Sub232TernaryExcl.NTshift232_doublingTransfer_fails
#print axioms Sub232TernaryExcl.midpoint_diag_of_freiman_image232
#print axioms Sub232TernaryExcl.sumFreeWrt_excluded_by_thresholdData232

