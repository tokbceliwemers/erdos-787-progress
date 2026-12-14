import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount

/-!
# Sub148: the dyadic half-step chain in `ZMod p` — realizability (B)

Scratch file only.  Imports are exactly the prompted
`Erdos787Analytic.TuranConflict` and `Erdos787Analytic.MidpointCount`
(Sub143TracedTrichotomy, Sub147StepCount, Sub135DichotomyAssembly,
Sub138LocalizedIncrement, Sub142Equidistribution are all in the latter).

## Question

Can the half-step of `traced_trichotomy143` fire `Θ(log p)` times
consecutively for genuine dissociated `Γᵢ` in `ZMod p` (dyadic chain
`Γᵢ = {γ/2ʲ : j ≤ i}`, `γ` the standard character), with traces
`Bᵢ ⊆ bohrSet Γᵢ ρᵢ` satisfying the half conclusions and the trigger
`‖ĉ_{2ψ_{i+1}}‖ > |Mᵢ|αᵢ²/4` at each step — or does some mechanism
(`ρᵢ`-shrink, the regime `qᵢ = |Mᵢ|αᵢ < 4`, Bohr containment) break
the chain after `O(ℓ)` steps, `ℓ = log(2/α₀)`?

## Answer: (B) — the chain is realizable; no breakage

For every `K` we construct a prime `p` with
`21(K+2)·2^{K+10} < p ≤ 2·21(K+2)·2^{K+10}` (Bertrand), `γ` the
standard character `x ↦ ζ^x`, `ζ = e^{2πi/p}`, dyadic characters
`ψⱼ = (2^{-j} mod p) • γ`, `Γᵢ = {ψⱼ : j ≤ i}`, the *fixed* radius
`ρ* = 1/(21(K+2))` (so also `Bᵢ ⊆ bohrSet Γᵢ ρᵢ` for the shrinking
radius `ρᵢ = 1/(21(|Γᵢ|+1)) = 1/(21(i+2)) ≥ ρ*`), the traced Bohr sets
`B₀ = bohrSet {γ} ρ*`, `B_{i+1} = Bᵢ.filter (0 ≤ Re ψ_{i+1})`, and
`Tᵢ = {2ⁱ·t : t < 2^{K-i}}` (image of an interval under multiplication
by `2ⁱ` in `ZMod p`).  At every `i < K`:

* `Γᵢ` is dissociated (subset sums are binary-distinct modulo `p`),
  `|Γᵢ| = i+1`, `2|Γᵢ|ρ* ≤ 1/8`;
* `ψ_{i+1} ∉ signedSpan108 Γᵢ`, `ψ_{i+1} + ψ_{i+1} = ψᵢ ∈ signedSpan108 Γᵢ`,
  `|signedSpan108 Γᵢ| ≤ 2^{i+3}`;
* `T_{i+1} = Tᵢ.filter (0 ≤ Re ψ_{i+1})` *exactly* (on `Tᵢ`,
  `ψ_{i+1}(2ⁱt) = (-1)ᵗe^{πit/p}`, of nonnegative real part iff `t` even),
  `|T_{i+1}| = |Tᵢ|/2`, `Tᵢ ⊆ Bᵢ`, `βᵢ = |Tᵢ|/|Bᵢ| ≤ 1/2`;
* all numeric half conclusions, including the strong form with
  `|(∑_{Tᵢ} Re ψ_{i+1})/|Tᵢ|| ≤ 1/32` (pair cancellation), and the arc
  side conditions `‖ψ_{i+1}x - 1‖ ≤ ρ*`, `31/32 ≤ Re ψ_{i+1}x` on `B_{i+1}`;
* regime `qᵢ = |Mᵢ|αᵢ < 2 < 4` for all `i` (since
  `qᵢ ≤ 2^{i+3}·2^{K-i}/p ≤ 2^{K+3}/p < 2`) — the `ρ`-shrink and the
  `q`-regime do **not** break the chain;
* both trigger forms at `2ψ_{i+1} = ψᵢ`:
  `|Mᵢ|αᵢ/4 < ‖μ̂_{Tᵢ}(ψᵢ)‖` (density normalization, via
  Sub138's `norm_sub_one_le_and_re_density138`) and
  `|Mᵢ|αᵢ²/4 < ‖ĉ_{Tᵢ}(ψᵢ)‖` (indicator normalization, via Sub108's
  `norm_fourierCoeff_ind40_sub_alpha_le`), since `ψᵢ ≈ 1` on `Tᵢ` with
  deviation `≤ 1/2`.

Terminal alt-1 quantity: `|T_K|²β_K/(4·8^{|Γ_K|}) ≤ (1/8)^{K+1}`, i.e.
loss exponent `(K+1)·log 8`, while `ℓ = log(2/α₀) ≤ 12 + log(K+2)`
(`α₀ = 2^K/p`).  Hence **`length_vs_ell148`**: for every real `C` there
is such a chain of length `K > C·(ℓ+1)` — no bound
`K ≤ C·(ℓ + log(2+|Γ₀|))` (here `|Γ₀| = 1`) can be proved from the
half conclusions + trigger + `β ≤ 1/2` + dissociativity alone.  This
upgrades sub147's abstract numeric obstruction to a genuine
`ZMod p` character/set realization.  (Note the naive interval
`Tᵢ = [0, 2^{K-i})` does **not** work: `ψ₁(1) ≈ -1`, so intervals are
not contained in `B₁`; the `2ⁱ`-scaling is essential.)

## Honesty flags (what is NOT claimed)

* The equidistribution hypotheses of `traced_trichotomy143`
  (`hsmallM143/hErr143/hEq143/hSa2b143/hBsmall143`, Sub142/Sub141 at
  arbitrary `χ ∉ M`) and of `Htrich143` are **not verified** at these
  states; we realize the half-branch *conclusions* (trace filters,
  numeric inequalities, arc side conditions, memberships, regime,
  trigger) simultaneously.  In fact the containment we prove,
  `Bᵢ ⊆ bohrSet Γᵢ ρ*`, is the `z = 0` traced-state invariant.
* The side condition `hMcard8'` / `HMcard8All143`
  (`p ≤ 8^{|Γ|}|M||B'|`) is **not claimed** (it is a named hypothesis
  in sub143, not proved there).
* Consequently this does not contradict `fuel143` (conditional on
  `Htrich143`, `HMcard8All143`): it shows the half-step budget cannot
  be closed from the conclusions above alone; any successful bound
  must additionally use `hMcard8'`-type maintenance or the
  equidistribution inputs at *all* `χ ∉ M`.
-/

namespace Sub148DyadicChain

open Erdos787Analytic
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub138LocalizedIncrement
open Erdos787Analytic.Sub40Midpoint

/-! ## Part 1: generic lemmas -/

/-- `∑_{e<n} 2^e = 2^n - 1`. -/
theorem sum_range_pow_two148 (n : ℕ) :
    ∑ e ∈ Finset.range n, 2 ^ e = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega

/-- Binary uniqueness: subset sums of distinct powers of two over
`range n` are injective. -/
theorem pow_two_sum_inj148 : ∀ {n : ℕ} {A B : Finset ℕ},
    A ⊆ Finset.range n → B ⊆ Finset.range n →
    (∑ e ∈ A, 2 ^ e) = (∑ e ∈ B, 2 ^ e) → A = B := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB _
    simp only [Finset.range_zero] at hA hB
    rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hB]
  | succ n ih =>
    intro A B hA hB hsum
    have hA' : A.erase n ⊆ Finset.range n := by
      intro e he
      have heA : e ∈ A := Finset.mem_of_mem_erase he
      have hne : e ≠ n := Finset.ne_of_mem_erase he
      have hlt : e < n + 1 := Finset.mem_range.mp (hA heA)
      exact Finset.mem_range.mpr (by omega)
    have hB' : B.erase n ⊆ Finset.range n := by
      intro e he
      have heB : e ∈ B := Finset.mem_of_mem_erase he
      have hne : e ≠ n := Finset.ne_of_mem_erase he
      have hlt : e < n + 1 := Finset.mem_range.mp (hB heB)
      exact Finset.mem_range.mpr (by omega)
    have hbdA : (∑ e ∈ A.erase n, 2 ^ e) ≤ 2 ^ n - 1 := by
      calc (∑ e ∈ A.erase n, 2 ^ e) ≤ ∑ e ∈ Finset.range n, 2 ^ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hA' (fun i _ _ => Nat.zero_le _)
        _ = 2 ^ n - 1 := sum_range_pow_two148 n
    have hbdB : (∑ e ∈ B.erase n, 2 ^ e) ≤ 2 ^ n - 1 := by
      calc (∑ e ∈ B.erase n, 2 ^ e) ≤ ∑ e ∈ Finset.range n, 2 ^ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hB' (fun i _ _ => Nat.zero_le _)
        _ = 2 ^ n - 1 := sum_range_pow_two148 n
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B
    · -- both contain `n`
      have hAeq : 2 ^ n + ∑ e ∈ A.erase n, 2 ^ e = ∑ e ∈ A, 2 ^ e :=
        Finset.add_sum_erase A _ hnA
      have hBeq : 2 ^ n + ∑ e ∈ B.erase n, 2 ^ e = ∑ e ∈ B, 2 ^ e :=
        Finset.add_sum_erase B _ hnB
      have hSach : (∑ e ∈ A.erase n, 2 ^ e) = (∑ e ∈ B.erase n, 2 ^ e) := by
        omega
      have hsub : A.erase n = B.erase n := ih hA' hB' hSach
      calc A = insert n (A.erase n) := (Finset.insert_erase hnA).symm
        _ = insert n (B.erase n) := by rw [hsub]
        _ = B := Finset.insert_erase hnB
    · -- `n ∈ A`, `n ∉ B`: contradiction by size
      exfalso
      have hAeq : 2 ^ n + ∑ e ∈ A.erase n, 2 ^ e = ∑ e ∈ A, 2 ^ e :=
        Finset.add_sum_erase A _ hnA
      have hBeq : B = B.erase n := (Finset.erase_eq_of_notMem hnB).symm
      have hsumB : (∑ e ∈ B, 2 ^ e) = (∑ e ∈ B.erase n, 2 ^ e) :=
        congrArg (fun S => ∑ e ∈ S, 2 ^ e) hBeq
      omega
    · -- `n ∉ A`, `n ∈ B`: contradiction by size
      exfalso
      have hAeq : A = A.erase n := (Finset.erase_eq_of_notMem hnA).symm
      have hBeq : 2 ^ n + ∑ e ∈ B.erase n, 2 ^ e = ∑ e ∈ B, 2 ^ e :=
        Finset.add_sum_erase B _ hnB
      have hsumA : (∑ e ∈ A, 2 ^ e) = (∑ e ∈ A.erase n, 2 ^ e) :=
        congrArg (fun S => ∑ e ∈ S, 2 ^ e) hAeq
      omega
    · -- neither contains `n`
      have hAeq : A = A.erase n := (Finset.erase_eq_of_notMem hnA).symm
      have hBeq : B = B.erase n := (Finset.erase_eq_of_notMem hnB).symm
      rw [hAeq, hBeq] at hsum ⊢
      exact ih hA' hB' hsum

/-- Sum of scalar multiples: `∑ j, (f j) • a = (∑ j, f j) • a`. -/
theorem sum_nsmul_apply148 {ι : Type*} [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] (s : Finset ι) (f : ι → ℕ) (a : M) :
    (∑ j ∈ s, f j • a) = (∑ j ∈ s, f j) • a := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ih, Finset.sum_insert hj, add_nsmul]

/-- `‖exp(θi) - 1‖ ≤ |θ|`, from Mathlib's chord bound. -/
theorem norm_exp_sub_one_le148 (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [mul_comm (Complex.I) (θ : ℂ), Real.norm_eq_abs] at h
  exact h

/-- `‖exp(θi)^s - 1‖ ≤ |θ|·s`. -/
theorem norm_exp_pow_sub_one_le148 (θ : ℝ) (s : ℕ) :
    ‖Complex.exp (θ * Complex.I) ^ s - 1‖ ≤ |θ| * (s : ℝ) := by
  rw [← Complex.exp_nat_mul]
  have heq : (s : ℂ) * ((θ : ℂ) * Complex.I) = ((θ * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  refine le_trans (norm_exp_sub_one_le148 _) ?_
  have hs : |(s : ℝ)| = (s : ℝ) := abs_of_nonneg (Nat.cast_nonneg s)
  rw [abs_mul, hs]

/-- Square-root deviation: if `|w| = 1`, `0 ≤ Re w` and `‖w² - 1‖ ≤ δ`,
then `‖w - 1‖ ≤ δ`. -/
theorem norm_sub_one_le_of_sq_sub_one_le148 {w : ℂ} (hw : ‖w‖ = 1)
    (hRe : 0 ≤ w.re) {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖w ^ 2 - 1‖ ≤ δ) :
    ‖w - 1‖ ≤ δ := by
  have hnorm1 : w.re * w.re + w.im * w.im = 1 := by
    have h1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw]; norm_num
    rwa [Complex.normSq_apply] at h1
  have hre1 : w.re ≤ 1 := by
    have hle := Complex.abs_re_le_norm w
    rw [hw] at hle
    exact le_trans (le_abs_self _) hle
  have hA : ‖w - 1‖ ^ 2 = 2 - 2 * w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith [hnorm1]
  have hB : ‖w ^ 2 - 1‖ ^ 2 = 4 * (1 - w.re) * (1 + w.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    nlinarith [hnorm1, sq_nonneg (w.re * w.im), sq_nonneg w.im]
  have hsq : ‖w - 1‖ ^ 2 ≤ δ ^ 2 := by
    have hδnn : (0 : ℝ) ≤ ‖w ^ 2 - 1‖ := norm_nonneg _
    have hle2 : ‖w ^ 2 - 1‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ hδnn h 2
    have hkey : (0 : ℝ) ≤ (1 - w.re) * (1 / 2 + w.re) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hA, hB, hle2, hkey]
  have habs := abs_le_of_sq_le_sq hsq hδ
  exact le_trans (le_abs_self _) habs

/-- Pairing bound: if every pair `g(2s) + g(2s+1)` is `≤ C` in absolute
value, then `|∑_{t < 2m} g t| ≤ m·C`. -/
theorem abs_sum_range_pair_le148 {g : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hpair : ∀ s : ℕ, |g (2 * s) + g (2 * s + 1)| ≤ C) (m : ℕ) :
    |∑ t ∈ Finset.range (2 * m), g t| ≤ (m : ℝ) * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ t ∈ Finset.range (2 * (m + 1)), g t)
        = (∑ t ∈ Finset.range (2 * m), g t) + (g (2 * m) + g (2 * m + 1)) := by
      have e1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [e1, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit]
    calc |(∑ t ∈ Finset.range (2 * m), g t) + (g (2 * m) + g (2 * m + 1))|
        ≤ |∑ t ∈ Finset.range (2 * m), g t| + |g (2 * m) + g (2 * m + 1)| :=
          abs_add_le _ _
      _ ≤ (m : ℝ) * C + C := add_le_add ih (hpair m)
      _ = ((m + 1 : ℕ) : ℝ) * C := by push_cast; ring

/-! ## Part 2: dyadic characters in `ZMod p` -/

section Dyadic148

variable {p : ℕ} [Fact p.Prime] [NeZero p]

/-- The standard root of unity `ζ = e^{2πi/p}`. -/
noncomputable def zeta148 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

theorem zeta148_prim : IsPrimitiveRoot (zeta148 (p := p)) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

/-- The standard character `γ x = ζ^x`. -/
noncomputable def gamma148 : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (zeta148_prim (p := p)).pow_eq_one

theorem gamma148_apply (x : ZMod p) :
    gamma148 (p := p) x = (zeta148 (p := p)) ^ x.val :=
  AddChar.zmodChar_apply _ x

/-- The frequency of `γ/2^j`: `(2^j)⁻¹` in `ZMod p`, as a natural. -/
def freq148 (j : ℕ) : ℕ := (((2 : ZMod p) ^ j)⁻¹).val

/-- The dyadic character `ψⱼ = (2^{-j} mod p) • γ`. -/
noncomputable def dyad148 (j : ℕ) : AddChar (ZMod p) ℂ :=
  (freq148 (p := p) j) • gamma148 (p := p)

theorem two_ne148 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  exact_mod_cast h2

theorem pow_two_ne148 (hp : p ≠ 2) (j : ℕ) : ((2 : ZMod p) ^ j) ≠ 0 :=
  pow_ne_zero j (two_ne148 hp)

theorem freq_cast148 (j : ℕ) :
    ((freq148 (p := p) j : ℕ) : ZMod p) = ((2 : ZMod p) ^ j)⁻¹ :=
  ZMod.natCast_zmod_val _

/-- `ζ^a = ζ^b ↔ a ≡ b [MOD p]` for a primitive `p`-th root. -/
theorem pow_eq_pow_modEq148 {ζ : ℂ} {q : ℕ} (hζ : IsPrimitiveRoot ζ q) (hq : q ≠ 0)
    {a b : ℕ} : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD q] := by
  constructor
  · intro h
    have h2 : ζ ^ (a % q) = ζ ^ (b % q) := by
      rw [← pow_eq_pow_mod a hζ.pow_eq_one, ← pow_eq_pow_mod b hζ.pow_eq_one]
      exact h
    have hlt := Nat.pos_of_ne_zero hq
    exact hζ.pow_inj (Nat.mod_lt _ hlt) (Nat.mod_lt _ hlt) h2
  · intro h
    have h' : a % q = b % q := h
    rw [pow_eq_pow_mod a hζ.pow_eq_one, pow_eq_pow_mod b hζ.pow_eq_one, h']

theorem gamma148_nsmul_p : p • gamma148 (p := p) = 0 := by
  apply AddChar.ext
  intro x
  rw [AddChar.nsmul_apply, gamma148_apply, ← pow_mul, mul_comm x.val p, pow_mul,
    (zeta148_prim (p := p)).pow_eq_one, one_pow]
  simp

/-- Multiples of `γ` by congruent naturals agree. -/
theorem nsmul_gamma_eq148 {a b : ℕ} (h : a ≡ b [MOD p]) :
    a • gamma148 (p := p) = b • gamma148 (p := p) := by
  have hp0 : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).pos.ne'
  have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] := by
    exact_mod_cast h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  -- `hk : ↑b - ↑a = ↑p * k`
  have key : (((a : ℤ) - (b : ℤ))) • gamma148 (p := p) = 0 := by
    have e : ((a : ℤ) - (b : ℤ)) = ((-k) * (p : ℤ)) := by
      have hk' : (b : ℤ) - (a : ℤ) = (p : ℤ) * k := hk
      linear_combination -hk'
    rw [e, mul_zsmul, natCast_zsmul, gamma148_nsmul_p]
    simp
  have hzeq : (a : ℤ) • gamma148 (p := p) = (b : ℤ) • gamma148 (p := p) := by
    rw [sub_zsmul] at key
    have key' : (a : ℤ) • gamma148 (p := p) - (b : ℤ) • gamma148 (p := p) = 0 := by
      rw [sub_eq_add_neg]
      exact key
    exact sub_eq_zero.mp key'
  rwa [natCast_zsmul, natCast_zsmul] at hzeq

theorem dyad_apply148 (j : ℕ) (x : ZMod p) :
    dyad148 (p := p) j x = (zeta148 (p := p)) ^ (freq148 (p := p) j * x.val) := by
  unfold dyad148
  rw [AddChar.nsmul_apply, gamma148_apply, ← pow_mul, mul_comm x.val (freq148 (p := p) j)]

theorem dyad_one148 (j : ℕ) :
    dyad148 (p := p) j 1 = (zeta148 (p := p)) ^ (freq148 (p := p) j) := by
  haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [dyad_apply148, ZMod.val_one, mul_one]

/-- `2ψ_{j+1} = ψⱼ`. -/
theorem dyad_add_self148 (hp : p ≠ 2) (j : ℕ) :
    dyad148 (p := p) (j + 1) + dyad148 (p := p) (j + 1) = dyad148 (p := p) j := by
  have hcong : freq148 (p := p) (j + 1) * 2 ≡ freq148 (p := p) j [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [freq_cast148, freq_cast148, pow_succ, mul_inv_rev]
    have h2 : (2 : ZMod p) ≠ 0 := two_ne148 hp
    field_simp
  unfold dyad148
  have e : (freq148 (p := p) (j + 1)) • gamma148 (p := p)
      + (freq148 (p := p) (j + 1)) • gamma148 (p := p)
      = (freq148 (p := p) (j + 1) * 2) • gamma148 (p := p) := by
    rw [mul_nsmul, ← two_nsmul]
  rw [e]
  have hcong2 : (freq148 (p := p) (j + 1) * 2) • gamma148 (p := p)
      = (freq148 (p := p) j) • gamma148 (p := p) := nsmul_gamma_eq148 hcong
  exact hcong2

/-- `ψⱼ = 2^{i-j} • ψᵢ` for `j ≤ i`. -/
theorem dyad_eq_nsmul148 (hp : p ≠ 2) {j i : ℕ} (hji : j ≤ i) :
    dyad148 (p := p) j = (2 ^ (i - j)) • dyad148 (p := p) i := by
  have hcong : freq148 (p := p) i * 2 ^ (i - j) ≡ freq148 (p := p) j [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [freq_cast148, freq_cast148]
    have h2 : ((2 : ZMod p) ^ i) ≠ 0 := pow_two_ne148 hp i
    have h2j : ((2 : ZMod p) ^ j) ≠ 0 := pow_two_ne148 hp j
    have e1 : ((2 : ZMod p) ^ i)⁻¹ * (2 : ZMod p) ^ (i - j) = ((2 : ZMod p) ^ j)⁻¹ := by
      rw [show i = j + (i - j) by omega, pow_add, mul_inv_rev]
      field_simp
      rw [show j + (i - j) - j = i - j by omega]
      exact div_self (pow_ne_zero _ (two_ne148 hp))
    exact e1
  unfold dyad148
  rw [← mul_nsmul]
  exact (nsmul_gamma_eq148 hcong).symm

theorem dyad_zero148 (hp1 : 1 < p) : dyad148 (p := p) 0 = gamma148 (p := p) := by
  haveI : Fact (1 < p) := ⟨hp1⟩
  have hfreq : freq148 (p := p) 0 = 1 := by
    have hcast : ((freq148 (p := p) 0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [freq_cast148]
      simp
    have hmod : freq148 (p := p) 0 ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    exact Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt _) hp1
  unfold dyad148
  rw [hfreq, one_nsmul]

/-- The dyadic characters `ψ₀, …, ψᵢ` are distinct when `2^i < p`. -/
theorem dyad_inj148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ i < p) :
    ∀ j ≤ i, ∀ k ≤ i, dyad148 (p := p) j = dyad148 (p := p) k → j = k := by
  intro j hj k hk hEq
  have h1 : dyad148 (p := p) j 1 = dyad148 (p := p) k 1 := by rw [hEq]
  rw [dyad_one148, dyad_one148] at h1
  have hcong : freq148 (p := p) j ≡ freq148 (p := p) k [MOD p] :=
    (pow_eq_pow_modEq148 (zeta148_prim (p := p)) (Fact.out : p.Prime).ne_zero).mp h1
  have key : ∀ a b : ℕ, a < b → b ≤ i → freq148 (p := p) a ≡ freq148 (p := p) b [MOD p] →
      False := by
    intro a b hab hb hcong
    have hcast : ((freq148 (p := p) a : ℕ) : ZMod p) * ((2 : ZMod p) ^ b)
        = ((freq148 (p := p) b : ℕ) : ZMod p) * ((2 : ZMod p) ^ b) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong]
    rw [freq_cast148, freq_cast148] at hcast
    have hL : ((2 : ZMod p) ^ a)⁻¹ * ((2 : ZMod p) ^ b) = (2 : ZMod p) ^ (b - a) := by
      have e : (2 : ZMod p) ^ b = (2 : ZMod p) ^ a * (2 : ZMod p) ^ (b - a) := by
        rw [← pow_add, show a + (b - a) = b by omega]
      rw [e, ← mul_assoc, inv_mul_cancel₀ (pow_two_ne148 hp a), one_mul]
    have hR : ((2 : ZMod p) ^ b)⁻¹ * ((2 : ZMod p) ^ b) = 1 :=
      inv_mul_cancel₀ (pow_two_ne148 hp b)
    rw [hL, hR] at hcast
    have hmodeq : 2 ^ (b - a) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact_mod_cast hcast
    have hdvd : p ∣ 2 ^ (b - a) - 1 := by
      have h1le : (1 : ℕ) ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by norm_num)
      exact (Nat.modEq_iff_dvd' h1le).mp hmodeq.symm
    have hle2 : 2 ^ (b - a) ≤ 2 ^ i :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (b - a) - 1 := by
      have h2le : 2 ^ 1 ≤ 2 ^ (b - a) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h2le
      omega
    have hle3 := Nat.le_of_dvd hpos hdvd
    omega
  rcases lt_trichotomy j k with h | h | h
  · exact absurd (key j k h hk hcong) (by simp)
  · exact h
  · exact absurd (key k j h hj hcong.symm) (by simp)

/-- The dyadic frequency set `Γᵢ = {ψⱼ : j ≤ i}`. -/
noncomputable def gammaSet148 (i : ℕ) : Finset (AddChar (ZMod p) ℂ) :=
  (Finset.range (i + 1)).image (dyad148 (p := p))

theorem dyad_mem_gammaSet148 {j i : ℕ} (h : j ≤ i) :
    dyad148 (p := p) j ∈ gammaSet148 (p := p) i := by
  unfold gammaSet148
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

theorem gammaSet_card148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ i < p) :
    (gammaSet148 (p := p) i).card = i + 1 := by
  unfold gammaSet148
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact dyad_inj148 hp hlt a (by
    have := Finset.mem_coe.mp ha
    have := Finset.mem_range.mp this
    omega) b (by
    have := Finset.mem_coe.mp hb
    have := Finset.mem_range.mp this
    omega) hab

theorem gammaSet_insert148 (i : ℕ) :
    gammaSet148 (p := p) (i + 1) = insert (dyad148 (p := p) (i + 1)) (gammaSet148 (p := p) i) := by
  unfold gammaSet148
  have hrng : Finset.range (i + 1 + 1) = insert (i + 1) (Finset.range (i + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hrng, Finset.image_insert]

theorem dyad_succ_notMem_gammaSet148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ (i + 1) < p) :
    dyad148 (p := p) (i + 1) ∉ gammaSet148 (p := p) i := by
  intro hmem
  unfold gammaSet148 at hmem
  obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hmem
  have hjle : j ≤ i + 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hji : j = i + 1 :=
    dyad_inj148 hp hlt j hjle (i + 1) (le_refl _) hEq
  have := Finset.mem_range.mp hj
  omega

/-- Representation of subset sums of `Γᵢ` as multiples of `ψᵢ`, with the
binary bound. -/
theorem sum_gammaSet_repr148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ i < p)
    {S : Finset (AddChar (ZMod p) ℂ)} (hS : S ⊆ gammaSet148 (p := p) i) :
    ∃ Sidx ⊆ Finset.range (i + 1),
      (Sidx.image (dyad148 (p := p)) = S) ∧
      (∑ γ ∈ S, γ) = (∑ j ∈ Sidx, 2 ^ (i - j)) • dyad148 (p := p) i ∧
      (∑ j ∈ Sidx, 2 ^ (i - j)) = ∑ e ∈ Sidx.image (fun j => i - j), 2 ^ e ∧
      (∑ j ∈ Sidx, 2 ^ (i - j)) ≤ 2 ^ (i + 1) - 1 := by
  refine ⟨(Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S),
    Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · -- image = S
    ext γ
    constructor
    · intro hγ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
      exact (Finset.mem_filter.mp hj).2
    · intro hγ
      have hγΓ : γ ∈ gammaSet148 (p := p) i := hS hγ
      unfold gammaSet148 at hγΓ
      obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hγΓ
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjr, hγ⟩, rfl⟩
  · -- sum formula
    have himg : ((Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S)).image
        (dyad148 (p := p)) = S := by
      ext γ
      constructor
      · intro hγ
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
        exact (Finset.mem_filter.mp hj).2
      · intro hγ
        have hγΓ : γ ∈ gammaSet148 (p := p) i := hS hγ
        unfold gammaSet148 at hγΓ
        obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hγΓ
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjr, hγ⟩, rfl⟩
    have hinj : Set.InjOn (dyad148 (p := p))
        ↑((Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S)) := by
      intro x hx y hy hxy
      have hxle : x ≤ i := by
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have := Finset.mem_range.mp hx'.1
        omega
      have hyle : y ≤ i := by
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have := Finset.mem_range.mp hy'.1
        omega
      exact dyad_inj148 hp hlt x hxle y hyle hxy
    calc (∑ γ ∈ S, γ)
        = ∑ j ∈ (Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S),
            dyad148 (p := p) j := by
          conv_lhs => rw [← himg]
          exact Finset.sum_image (f := fun γ : AddChar (ZMod p) ℂ => γ) hinj
      _ = ∑ j ∈ (Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S),
            (2 ^ (i - j)) • dyad148 (p := p) i := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjle : j ≤ i := by
            have := Finset.mem_filter.mp hj
            have := Finset.mem_range.mp this.1
            omega
          exact dyad_eq_nsmul148 hp hjle
      _ = (∑ j ∈ (Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S),
            2 ^ (i - j)) • dyad148 (p := p) i :=
          sum_nsmul_apply148 ((Finset.range (i + 1)).filter
            (fun j => dyad148 (p := p) j ∈ S)) (fun j => 2 ^ (i - j)) (dyad148 (p := p) i)
  · -- binary reindexing
    symm
    apply Finset.sum_image
    intro x hx y hy hxy
    have hxle : x ≤ i := by
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have := Finset.mem_range.mp hx'.1
      omega
    have hyle : y ≤ i := by
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have := Finset.mem_range.mp hy'.1
      omega
    have hxy' : i - x = i - y := hxy
    omega
  · -- bound
    have hsumE : (∑ j ∈ (Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S),
          2 ^ (i - j))
        = ∑ e ∈ ((Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S)).image
            (fun j => i - j), 2 ^ e := by
      symm
      apply Finset.sum_image
      intro x hx y hy hxy
      have hxle : x ≤ i := by
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have := Finset.mem_range.mp hx'.1
        omega
      have hyle : y ≤ i := by
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have := Finset.mem_range.mp hy'.1
        omega
      have hxy' : i - x = i - y := hxy
      omega
    rw [hsumE]
    calc (∑ e ∈ ((Finset.range (i + 1)).filter (fun j => dyad148 (p := p) j ∈ S)).image
            (fun j => i - j), 2 ^ e)
        ≤ ∑ e ∈ Finset.range (i + 1), 2 ^ e := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
            have hjle : j ≤ i := by
              have := Finset.mem_filter.mp hj
              have := Finset.mem_range.mp this.1
              omega
            exact Finset.mem_range.mpr (by omega)
          · intro e _ _
            exact Nat.zero_le _
      _ = 2 ^ (i + 1) - 1 := sum_range_pow_two148 _

/-- `Γᵢ` is dissociated when `2^{i+1} ≤ p`. -/
theorem gammaSet_dissociated148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ (i + 1) ≤ p) :
    DissociatedSet (gammaSet148 (p := p) i) := by
  have hlt' : 2 ^ i < p := by
    have h1 : 2 ^ i < 2 ^ (i + 1) := by
      rw [pow_succ]
      have := pow_pos (show (0 : ℕ) < 2 by norm_num) i
      omega
    omega
  intro S hS T hT hsumEq
  have hSsub : S ⊆ gammaSet148 (p := p) i := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ gammaSet148 (p := p) i := Finset.mem_powerset.mp hT
  obtain ⟨Sidx, hSidxSub, hSimg, hSsum, hSE, hSbd⟩ :=
    sum_gammaSet_repr148 hp hlt' hSsub
  obtain ⟨Tidx, hTidxSub, hTimg, hTsum, hTE, hTbd⟩ :=
    sum_gammaSet_repr148 hp hlt' hTsub
  -- frequency congruence
  have hEq : (∑ j ∈ Sidx, 2 ^ (i - j)) • dyad148 (p := p) i
      = (∑ j ∈ Tidx, 2 ^ (i - j)) • dyad148 (p := p) i := by
    rw [← hSsum, ← hTsum]
    exact hsumEq
  have h1 : dyad148 (p := p) i 1 ^ (∑ j ∈ Sidx, 2 ^ (i - j))
      = dyad148 (p := p) i 1 ^ (∑ j ∈ Tidx, 2 ^ (i - j)) := by
    have h2 : (((∑ j ∈ Sidx, 2 ^ (i - j)) • dyad148 (p := p) i) 1)
        = (((∑ j ∈ Tidx, 2 ^ (i - j)) • dyad148 (p := p) i) 1) := by rw [hEq]
    rwa [AddChar.nsmul_apply, AddChar.nsmul_apply] at h2
  rw [dyad_one148, ← pow_mul, ← pow_mul] at h1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcong1 : freq148 (p := p) i * (∑ j ∈ Sidx, 2 ^ (i - j))
      ≡ freq148 (p := p) i * (∑ j ∈ Tidx, 2 ^ (i - j)) [MOD p] :=
    (pow_eq_pow_modEq148 (zeta148_prim (p := p)) hp0).mp h1
  have hfreqne : ((freq148 (p := p) i : ℕ) : ZMod p) ≠ 0 := by
    rw [freq_cast148]
    exact inv_ne_zero (pow_two_ne148 hp i)
  have hcastEq : ((freq148 (p := p) i * (∑ j ∈ Sidx, 2 ^ (i - j)) : ℕ) : ZMod p)
      = ((freq148 (p := p) i * (∑ j ∈ Tidx, 2 ^ (i - j)) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong1
  have hcastEq2 : ((freq148 (p := p) i : ℕ) : ZMod p)
        * ((∑ j ∈ Sidx, 2 ^ (i - j) : ℕ) : ZMod p)
      = ((freq148 (p := p) i : ℕ) : ZMod p)
        * ((∑ j ∈ Tidx, 2 ^ (i - j) : ℕ) : ZMod p) := by
    push_cast
    push_cast at hcastEq
    exact hcastEq
  have hGeqcast : ((∑ j ∈ Sidx, 2 ^ (i - j) : ℕ) : ZMod p)
      = ((∑ j ∈ Tidx, 2 ^ (i - j) : ℕ) : ZMod p) :=
    mul_left_cancel₀ hfreqne hcastEq2
  have hGmodeq : (∑ j ∈ Sidx, 2 ^ (i - j)) ≡ (∑ j ∈ Tidx, 2 ^ (i - j)) [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hGeqcast
  have hpowpos : 0 < 2 ^ (i + 1) := pow_pos (by norm_num) _
  have hSlt : (∑ j ∈ Sidx, 2 ^ (i - j)) < p := by omega
  have hTlt : (∑ j ∈ Tidx, 2 ^ (i - j)) < p := by omega
  have hGeq : (∑ j ∈ Sidx, 2 ^ (i - j)) = (∑ j ∈ Tidx, 2 ^ (i - j)) :=
    Nat.ModEq.eq_of_lt_of_lt hGmodeq hSlt hTlt
  have hEsubS : Sidx.image (fun j => i - j) ⊆ Finset.range (i + 1) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp (hSidxSub hj)
      omega
    exact Finset.mem_range.mpr (by omega)
  have hEsubT : Tidx.image (fun j => i - j) ⊆ Finset.range (i + 1) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp (hTidxSub hj)
      omega
    exact Finset.mem_range.mpr (by omega)
  have hEeq : Sidx.image (fun j => i - j) = Tidx.image (fun j => i - j) := by
    apply pow_two_sum_inj148 hEsubS hEsubT
    rw [← hSE, ← hTE]
    exact hGeq
  have hidxeq : Sidx = Tidx := by
    ext j
    constructor
    · intro hj
      have hjle : j ≤ i := by
        have := Finset.mem_range.mp (hSidxSub hj)
        omega
      have hmem : i - j ∈ Tidx.image (fun j => i - j) := by
        rw [← hEeq]
        exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      obtain ⟨a, ha, haj⟩ := Finset.mem_image.mp hmem
      have hale : a ≤ i := by
        have := Finset.mem_range.mp (hTidxSub ha)
        omega
      have haj' : a = j := by omega
      rwa [haj'] at ha
    · intro hj
      have hjle : j ≤ i := by
        have := Finset.mem_range.mp (hTidxSub hj)
        omega
      have hmem : i - j ∈ Sidx.image (fun j => i - j) := by
        rw [hEeq]
        exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      obtain ⟨a, ha, haj⟩ := Finset.mem_image.mp hmem
      have hale : a ≤ i := by
        have := Finset.mem_range.mp (hSidxSub ha)
        omega
      have haj' : a = j := by omega
      rwa [haj'] at ha
  rw [← hSimg, ← hTimg, hidxeq]

/-- Every signed sum of `Γᵢ` is a small multiple of `ψᵢ`. -/
theorem signedSum_eq_nsmul148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ i < p)
    {χ : AddChar (ZMod p) ℂ} (hχ : SignedSum (gammaSet148 (p := p) i) χ) :
    ∃ n : ℤ, χ = n • dyad148 (p := p) i ∧ |n| ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := by
  obtain ⟨P, hP, N, hN, -, rfl⟩ := hχ
  obtain ⟨Pidx, -, -, hPsum, -, hPbd⟩ := sum_gammaSet_repr148 hp hlt hP
  obtain ⟨Nidx, -, -, hNsum, -, hNbd⟩ := sum_gammaSet_repr148 hp hlt hN
  refine ⟨((∑ j ∈ Pidx, 2 ^ (i - j) : ℕ) : ℤ) - ((∑ j ∈ Nidx, 2 ^ (i - j) : ℕ) : ℤ), ?_, ?_⟩
  · rw [hPsum, hNsum, sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
  · rw [abs_le]
    have hPb : ((∑ j ∈ Pidx, 2 ^ (i - j) : ℕ) : ℤ) ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := by
      exact_mod_cast hPbd
    have hNb : ((∑ j ∈ Nidx, 2 ^ (i - j) : ℕ) : ℤ) ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := by
      exact_mod_cast hNbd
    have hPnn : (0 : ℤ) ≤ ((∑ j ∈ Pidx, 2 ^ (i - j) : ℕ) : ℤ) := by positivity
    have hNnn : (0 : ℤ) ≤ ((∑ j ∈ Nidx, 2 ^ (i - j) : ℕ) : ℤ) := by positivity
    constructor <;> linarith

/-- Upper bound `|signedSpan108 Γᵢ| ≤ 2^{i+3}`: signed sums are small
multiples of `ψᵢ`. -/
theorem signedSpan_card_le148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ (i + 1) ≤ p) :
    (signedSpan108 (gammaSet148 (p := p) i)).card ≤ 2 ^ (i + 3) := by
  have hlt' : 2 ^ i < p := by
    have h1 : 2 ^ i < 2 ^ (i + 1) := by
      rw [pow_succ]
      have := pow_pos (show (0 : ℕ) < 2 by norm_num) i
      omega
    omega
  have hsub : signedSpan108 (gammaSet148 (p := p) i)
      ⊆ (Finset.Icc (-((2 ^ (i + 1) : ℕ) : ℤ)) (((2 ^ (i + 1) : ℕ) : ℤ))).image
        (fun n : ℤ => n • dyad148 (p := p) i) := by
    intro χ hχ
    obtain ⟨n, hn_eq, hn_abs⟩ :=
      signedSum_eq_nsmul148 hp hlt' (mem_signedSpan108.mp hχ)
    refine Finset.mem_image.mpr ⟨n, ?_, hn_eq.symm⟩
    rw [Finset.mem_Icc]
    have hle : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) ≤ ((2 ^ (i + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_le _ _
    have h2 := abs_le.mp hn_abs
    exact ⟨le_trans (neg_le_neg hle) h2.1, le_trans h2.2 hle⟩
  calc (signedSpan108 (gammaSet148 (p := p) i)).card
      ≤ ((Finset.Icc (-((2 ^ (i + 1) : ℕ) : ℤ)) (((2 ^ (i + 1) : ℕ) : ℤ))).image
          (fun n : ℤ => n • dyad148 (p := p) i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-((2 ^ (i + 1) : ℕ) : ℤ)) (((2 ^ (i + 1) : ℕ) : ℤ))).card :=
        Finset.card_image_le
    _ = 2 ^ (i + 2) + 1 := by
        rw [Int.card_Icc]
        have e : ((2 ^ (i + 1) : ℕ) : ℤ) + 1 - (-((2 ^ (i + 1) : ℕ) : ℤ))
            = ((2 ^ (i + 2) + 1 : ℕ) : ℤ) := by
          push_cast
          have e2 : (2 : ℤ) ^ (i + 2) = (2 : ℤ) ^ (i + 1) * 2 := pow_succ _ _
          rw [e2]; ring
        rw [e, Int.toNat_natCast]
    _ ≤ 2 ^ (i + 3) := by
        have e2 : (2 : ℕ) ^ (i + 3) = (2 : ℕ) ^ (i + 2) * 2 := pow_succ _ _
        have := pow_pos (show (0 : ℕ) < 2 by norm_num) (i + 2)
        omega

/-- `ψ_{i+1} ∉ signedSpan108 Γᵢ` when `2^{i+2} ≤ p`: else
`ψ_{i+1} = n•ψᵢ` with `|n| ≤ 2^{i+1}-1`, forcing `p ∣ 2n-1`, impossible. -/
theorem dyad_succ_notMem_signedSpan148 (hp : p ≠ 2) {i : ℕ} (hlt : 2 ^ (i + 2) ≤ p) :
    dyad148 (p := p) (i + 1) ∉ signedSpan108 (gammaSet148 (p := p) i) := by
  intro hmem
  have hlt' : 2 ^ i < p := by
    have e : (2 : ℕ) ^ (i + 2) = 2 ^ i * 4 := by rw [pow_add]; norm_num
    have := pow_pos (show (0 : ℕ) < 2 by norm_num) i
    omega
  obtain ⟨n, hn_eq, hn_abs⟩ :=
    signedSum_eq_nsmul148 hp hlt' (mem_signedSpan108.mp hmem)
  have h2z : (2 : ℤ) • dyad148 (p := p) (i + 1) = dyad148 (p := p) i := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul, two_nsmul]
    exact dyad_add_self148 hp i
  have key : ((2 * n - 1 : ℤ)) • dyad148 (p := p) i = 0 := by
    have e1 : ((2 * n - 1 : ℤ)) • dyad148 (p := p) i
        = (2 : ℤ) • (n • dyad148 (p := p) i) - dyad148 (p := p) i := by
      rw [sub_zsmul, mul_zsmul, one_zsmul, sub_eq_add_neg]
    rw [e1, ← hn_eq, h2z, sub_self]
  have h1 : (((2 * n - 1 : ℤ)) • dyad148 (p := p) i) 1 = 1 := by
    rw [key]; simp
  rw [AddChar.zsmul_apply, dyad_one148] at h1
  have hpow : ((zeta148 (p := p)) ^ (freq148 (p := p) i)) ^ (2 * n - 1)
      = (zeta148 (p := p)) ^ (((freq148 (p := p) i : ℤ)) * (2 * n - 1)) := by
    rw [← zpow_natCast, ← zpow_mul]
  rw [hpow] at h1
  have hdvd : (p : ℤ) ∣ (freq148 (p := p) i : ℤ) * (2 * n - 1) :=
    ((zeta148_prim (p := p)).zpow_eq_one_iff_dvd _).mp h1
  have hfreq_ndvd : ¬ (p : ℤ) ∣ (freq148 (p := p) i : ℤ) := by
    intro hd
    have hdvdN : p ∣ freq148 (p := p) i := Int.natCast_dvd_natCast.mp hd
    have hcast : ((freq148 (p := p) i : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvdN
    rw [freq_cast148] at hcast
    exact inv_ne_zero (pow_two_ne148 hp i) hcast
  have hprimeZ : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
  have hdvd2 : (p : ℤ) ∣ (2 * n - 1) :=
    ((hprimeZ.dvd_mul).mp hdvd).resolve_left hfreq_ndvd
  have hm0 : (2 * n - 1 : ℤ) ≠ 0 := by
    intro hh; omega
  obtain ⟨k, hk⟩ := hdvd2
  have hk0 : k ≠ 0 := by
    intro hk0
    subst hk0
    simp at hk
    exact hm0 hk
  have hnatAbs : (2 * n - 1 : ℤ).natAbs = p * k.natAbs := by
    rw [hk, Int.natAbs_mul]
    simp
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  have hple : p ≤ (2 * n - 1 : ℤ).natAbs := by
    rw [hnatAbs]
    exact Nat.le_mul_of_pos_right p hkpos
  have hboundZ : |2 * n - 1| ≤ ((2 ^ (i + 2) - 1 : ℕ) : ℤ) := by
    have hb1 : n ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := (abs_le.mp hn_abs).2
    have hb2 : -((2 ^ (i + 1) - 1 : ℕ) : ℤ) ≤ n := (abs_le.mp hn_abs).1
    have e1 : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num : (0 : ℕ) < 2))]
      push_cast
      ring
    have e2 : ((2 ^ (i + 2) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 2) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num : (0 : ℕ) < 2))]
      push_cast
      ring
    have hpow : (2 : ℤ) ^ (i + 2) = 2 * (2 : ℤ) ^ (i + 1) := by
      rw [pow_succ]; ring
    rw [e1] at hb1 hb2
    rw [e2, abs_le]
    constructor <;> linarith
  have hboundN : (2 * n - 1 : ℤ).natAbs ≤ 2 ^ (i + 2) - 1 := by
    have hle : (((2 * n - 1 : ℤ).natAbs : ℕ) : ℤ) ≤ ((2 ^ (i + 2) - 1 : ℕ) : ℤ) := by
      rwa [Int.natCast_natAbs]
    exact_mod_cast hle
  have hpos2 : 0 < 2 ^ (i + 2) := pow_pos (by norm_num) _
  omega

/-- `2ψ_{i+1} = ψᵢ ∈ signedSpan108 Γᵢ`. -/
theorem dyad_succ_double_mem148 (hp : p ≠ 2) (i : ℕ) :
    dyad148 (p := p) (i + 1) + dyad148 (p := p) (i + 1)
      ∈ signedSpan108 (gammaSet148 (p := p) i) := by
  rw [dyad_add_self148 hp]
  exact mem_signedSpan108.mpr ⟨{dyad148 (p := p) i},
    Finset.singleton_subset_iff.mpr (dyad_mem_gammaSet148 (le_refl i)), ∅,
    Finset.empty_subset _, by simp, by simp⟩

end Dyadic148

/-! ## Part 3: the dyadic chain (fixed total length `K`, prime `p` in the
Bertrand window) -/

section Chain148

variable {p : ℕ} [Fact p.Prime] [NeZero p]

/-- The fixed radius `ρ* = 1/(21(K+2))` for a chain of total length `K`. -/
noncomputable def rhoSt148 (K : ℕ) : ℝ := 1 / (21 * ((K : ℝ) + 2))

/-- The traced Bohr sets: `B₀ = bohrSet {γ} ρ*`,
`B_{i+1} = Bᵢ.filter (0 ≤ Re ψ_{i+1})`. -/
noncomputable def Bchain148 (K : ℕ) : ℕ → Finset (ZMod p)
  | 0 => bohrSet ({gamma148 (p := p)} : Finset (AddChar (ZMod p) ℂ)) (rhoSt148 K)
  | i + 1 => (Bchain148 K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re)

theorem Bchain_zero148 (K : ℕ) :
    Bchain148 (p := p) K 0
      = bohrSet ({gamma148 (p := p)} : Finset (AddChar (ZMod p) ℂ)) (rhoSt148 K) := rfl

theorem Bchain_succ148 (K i : ℕ) :
    Bchain148 (p := p) K (i + 1)
      = (Bchain148 (p := p) K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re) := rfl

/-- The structured points `2ⁱ·t` in `ZMod p`. -/
def structElem148 (i t : ℕ) : ZMod p := ((2 : ZMod p) ^ i) * ((t : ℕ) : ZMod p)

/-- Images of intervals under `t ↦ 2ⁱt`. -/
noncomputable def struct148 (i m : ℕ) : Finset (ZMod p) :=
  (Finset.range m).image (structElem148 (p := p) i)

/-- `Tᵢ = {2ⁱt : t < 2^{K-i}}`. -/
noncomputable def T148 (K i : ℕ) : Finset (ZMod p) :=
  struct148 (p := p) i (2 ^ (K - i))

/-- The doubled structured set `Sᵢ = {2ⁱt : t < 2^{K-i+1}} ⊇ Tᵢ`, used for
`βᵢ ≤ 1/2`. -/
noncomputable def S148 (K i : ℕ) : Finset (ZMod p) :=
  struct148 (p := p) i (2 ^ (K - i + 1))

/-- The size window: `21(K+2)·2^{K+10} ≤ p`. -/
theorem two_pow_lt148 {K : ℕ} (h : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) :
    2 ^ (K + 3) < p := by
  have h1 : 2 ^ (K + 3) < 2 ^ (K + 10) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : 2 ^ (K + 10) ≤ 21 * (K + 2) * 2 ^ (K + 10) := by
    calc 2 ^ (K + 10) = 1 * 2 ^ (K + 10) := (one_mul _).symm
      _ ≤ 21 * (K + 2) * 2 ^ (K + 10) := by
        apply Nat.mul_le_mul_right
        omega
  omega

theorem p_ne_two148 {K : ℕ} (h : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) : p ≠ 2 := by
  have h1 : 2 ^ (K + 3) < p := two_pow_lt148 h
  have h2 : 0 < 2 ^ (K + 3) := pow_pos (by norm_num) _
  have h3 : (2 : ℕ) ≤ 2 ^ (K + 3) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  omega

theorem one_lt_p148 {K : ℕ} (h : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) : 1 < p := by
  have h1 : 2 ^ (K + 3) < p := two_pow_lt148 h
  have h3 : (2 : ℕ) ≤ 2 ^ (K + 3) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  omega

theorem rhoSt_pos148 (K : ℕ) : 0 < rhoSt148 K := by
  unfold rhoSt148
  positivity

theorem rhoSt_le148 (K : ℕ) : rhoSt148 K ≤ 1 / 32 := by
  unfold rhoSt148
  apply one_div_le_one_div_of_le (by norm_num)
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  linarith

theorem zeta_exp148 : zeta148 (p := p)
    = Complex.exp (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold zeta148
  congr 1
  push_cast
  ring

theorem gamma_natCast148 (n : ℕ) :
    gamma148 (p := p) ((n : ℕ) : ZMod p) = (zeta148 (p := p)) ^ n :=
  AddChar.zmodChar_apply' _ n

/-- Evaluation of `ψⱼ` on structured points: `ψⱼ(2ⁱt) = ζ^{2^{i-j}t}`. -/
theorem dyad_structElem148 (hp : p ≠ 2) {j i t : ℕ} (hji : j ≤ i) :
    dyad148 (p := p) j (structElem148 (p := p) i t)
      = (zeta148 (p := p)) ^ (2 ^ (i - j) * t) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcongpow : 2 ^ i * freq148 (p := p) j ≡ 2 ^ (i - j) [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [freq_cast148]
    have e : (2 : ZMod p) ^ i = (2 : ZMod p) ^ (i - j) * (2 : ZMod p) ^ j := by
      rw [← pow_add, show (i - j) + j = i by omega]
    rw [e, mul_assoc, mul_inv_cancel₀ (pow_two_ne148 hp j), mul_one]
  unfold structElem148 dyad148
  rw [AddChar.nsmul_apply]
  have ecast : ((2 : ZMod p) ^ i) * ((t : ℕ) : ZMod p)
      = (((2 ^ i * t : ℕ)) : ZMod p) := by
    push_cast
    ring
  rw [ecast, gamma_natCast148, ← pow_mul]
  apply (pow_eq_pow_modEq148 (zeta148_prim (p := p)) hp0).mpr
  have e2 : 2 ^ i * t * freq148 (p := p) j = (2 ^ i * freq148 (p := p) j) * t := by ring
  rw [e2]
  exact Nat.ModEq.mul_right t hcongpow

theorem norm_zeta_pow148 (s : ℕ) :
    ‖(zeta148 (p := p)) ^ s - 1‖ ≤ (2 * Real.pi / (p : ℝ)) * (s : ℝ) := by
  rw [zeta_exp148]
  refine le_trans (norm_exp_pow_sub_one_le148 _ _) ?_
  rw [abs_of_nonneg (by positivity)]

/-- Deviation bound on structured points: `‖ψⱼ(2ⁱt) - 1‖ ≤ ρ*`. -/
theorem dyad_structElem_dev148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {j i t : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ht : t < 2 ^ (K - i + 1)) :
    ‖dyad148 (p := p) j (structElem148 (p := p) i t) - 1‖ ≤ rhoSt148 K := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hboundN : 2 ^ (i - j) * t ≤ 2 ^ (K + 1) := by
    calc 2 ^ (i - j) * t ≤ 2 ^ (i - j) * 2 ^ (K - i + 1) :=
          Nat.mul_le_mul_left _ ht.le
      _ ≤ 2 ^ i * 2 ^ (K - i + 1) :=
          Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = 2 ^ (K + 1) := by
          rw [← pow_add, show i + (K - i + 1) = K + 1 by omega]
  have hboundR : ((2 ^ (i - j) * t : ℕ) : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by
    exact_mod_cast hboundN
  have hpR : (21 : ℝ) * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 10) ≤ (p : ℝ) := by
    exact_mod_cast hbig
  have hple : (21 : ℝ) * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 4) ≤ (p : ℝ) := by
    refine le_trans ?_ hpR
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [dyad_structElem148 hp hji]
  refine le_trans (norm_zeta_pow148 _) ?_
  have hstep : (2 * Real.pi / (p : ℝ)) * ((2 ^ (i - j) * t : ℕ) : ℝ)
      ≤ (2 * Real.pi / (p : ℝ)) * ((2 ^ (K + 1) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hboundR (by positivity)
  refine le_trans hstep ?_
  unfold rhoSt148
  have ecast : ((2 ^ (K + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (K + 1) := by simp
  rw [ecast]
  have e8 : (8 : ℝ) * (2 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (K + 4) := by
    rw [show K + 4 = (K + 1) + 3 by ring, pow_add]
    ring_nf
  have hDpos : (0 : ℝ) < 21 * ((K : ℝ) + 2) := by positivity
  rw [show (2 * Real.pi / (p : ℝ)) * (2 : ℝ) ^ (K + 1)
      = (2 * Real.pi * (2 : ℝ) ^ (K + 1)) / (p : ℝ) by ring,
    div_le_iff₀ hpposR, one_div_mul_eq_div]
  rw [le_div_iff₀ hDpos]
  have step1 : (2 * Real.pi) * (2 : ℝ) ^ (K + 1) ≤ 8 * (2 : ℝ) ^ (K + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four.le]) (pow_nonneg (by norm_num) _)
  have step2 : ((2 * Real.pi) * (2 : ℝ) ^ (K + 1)) * (21 * ((K : ℝ) + 2))
      ≤ (8 * (2 : ℝ) ^ (K + 1)) * (21 * ((K : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_right step1 hDpos.le
  have e8s : (8 * (2 : ℝ) ^ (K + 1)) * (21 * ((K : ℝ) + 2))
      = (21 * ((K : ℝ) + 2)) * (2 : ℝ) ^ (K + 4) := by
    rw [e8]; ring
  linarith [step2, hple, e8s]

theorem struct_injOn148 (hp : p ≠ 2) {i m : ℕ} (hm : m ≤ p) :
    Set.InjOn (structElem148 (p := p) i) ↑(Finset.range m) := by
  intro a ha b hb hab
  have ha_lt : a < m := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb_lt : b < m := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  unfold structElem148 at hab
  have hcast : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) :=
    mul_left_cancel₀ (pow_ne_zero i (two_ne148 hp)) hab
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b p).mp hcast)
    (lt_of_lt_of_le ha_lt hm) (lt_of_lt_of_le hb_lt hm)

theorem struct_card148 (hp : p ≠ 2) {i m : ℕ} (hm : m ≤ p) :
    (struct148 (p := p) i m).card = m := by
  unfold struct148
  rw [Finset.card_image_of_injOn (struct_injOn148 hp hm), Finset.card_range]

/-- Real part is `≥ 1 - δ` when `‖w - 1‖ ≤ δ`. -/
theorem re_ge_of_dev148 {w : ℂ} {δ : ℝ} (h : ‖w - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    1 - δ ≤ w.re ∧ 0 ≤ w.re := by
  have h1 : |w.re - 1| ≤ δ := by
    refine le_trans ?_ h
    simpa using Complex.abs_re_le_norm (w - 1)
  have h2 := (abs_le.mp h1).1
  constructor <;> linarith

/-- Structured points `2ⁱt` (`t < 2^{K-i+1}`) lie in the traced set `Bᵢ`. -/
theorem structElem_mem_Bchain148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i t : ℕ} (hi : i ≤ K) (ht : t < 2 ^ (K - i + 1)) :
    structElem148 (p := p) i t ∈ Bchain148 (p := p) K i := by
  have hp1 : 1 < p := one_lt_p148 hbig
  have key : ∀ j, j ≤ i → structElem148 (p := p) i t ∈ Bchain148 (p := p) K j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Bchain_zero148, mem_bohrSet]
      intro ψ' hψ'
      rw [Finset.mem_singleton] at hψ'
      subst hψ'
      rw [← dyad_zero148 (p := p) hp1]
      exact dyad_structElem_dev148 hbig (Nat.zero_le i) hi ht
    | succ j ihj =>
      intro hj
      rw [Bchain_succ148, Finset.mem_filter]
      refine ⟨ihj (by omega), ?_⟩
      have hdev := dyad_structElem_dev148 hbig hj (i := i) (j := j + 1) hi ht
      exact (re_ge_of_dev148 hdev (le_trans (rhoSt_le148 K) (by norm_num))).2
  exact key i (le_refl i)

/-- The traced sets satisfy `Bᵢ ⊆ bohrSet Γᵢ ρ*`. -/
theorem Bchain_subset_bohr148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) :
    ∀ i, Bchain148 (p := p) K i ⊆ bohrSet (gammaSet148 (p := p) i) (rhoSt148 K) := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hp1 : 1 < p := one_lt_p148 hbig
  intro i
  induction i with
  | zero =>
    have hΓ : gammaSet148 (p := p) 0 = {gamma148 (p := p)} := by
      unfold gammaSet148
      simp only [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.image_singleton]
      rw [dyad_zero148 (p := p) hp1]
    rw [Bchain_zero148, hΓ]
  | succ i ih =>
    intro x hx
    rw [Bchain_succ148] at hx
    obtain ⟨hxB, hRe⟩ := Finset.mem_filter.mp hx
    have hxbohr := ih hxB
    rw [gammaSet_insert148, mem_bohrSet]
    intro ψ' hψ'
    rcases Finset.mem_insert.mp hψ' with rfl | hψ'
    · apply norm_sub_one_le_of_sq_sub_one_le148 (AddChar.norm_apply _ _) hRe
        (rhoSt_pos148 K).le
      have e : (dyad148 (p := p) (i + 1) x) ^ 2 = dyad148 (p := p) i x := by
        rw [pow_two, ← AddChar.add_apply, dyad_add_self148 hp]
      rw [e]
      exact mem_bohrSet.mp hxbohr _ (dyad_mem_gammaSet148 (p := p) (le_refl i))
    · exact mem_bohrSet.mp hxbohr ψ' hψ'

theorem T_subset_Bchain148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : T148 (p := p) K i ⊆ Bchain148 (p := p) K i := by
  intro x hx
  unfold T148 struct148 at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact structElem_mem_Bchain148 hbig hi
    (lt_of_lt_of_le (Finset.mem_range.mp ht)
      (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem S_subset_Bchain148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : S148 (p := p) K i ⊆ Bchain148 (p := p) K i := by
  intro x hx
  unfold S148 struct148 at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact structElem_mem_Bchain148 hbig hi (Finset.mem_range.mp ht)

theorem T_card148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : (T148 (p := p) K i).card = 2 ^ (K - i) := by
  unfold T148
  exact struct_card148 (p_ne_two148 hbig)
    (le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (two_pow_lt148 hbig).le)

theorem S_card148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : (S148 (p := p) K i).card = 2 ^ (K - i + 1) := by
  unfold S148
  exact struct_card148 (p_ne_two148 hbig)
    (le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (two_pow_lt148 hbig).le)

theorem T_card_real148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : ((T148 (p := p) K i).card : ℝ) = (2 : ℝ) ^ (K - i) := by
  rw [T_card148 hbig hi]
  simp

theorem beta_le_half148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    ((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ) ≤ 1 / 2 := by
  have hcardBge : (2 : ℝ) ^ (K - i + 1) ≤ ((Bchain148 (p := p) K i).card : ℝ) := by
    have hle := Finset.card_le_card (S_subset_Bchain148 hbig hi)
    rw [S_card148 hbig hi] at hle
    exact_mod_cast hle
  have hBpos : (0 : ℝ) < ((Bchain148 (p := p) K i).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcardBge
  rw [div_le_iff₀ hBpos, T_card_real148 hbig hi]
  have e : (2 : ℝ) ^ (K - i + 1) = 2 * (2 : ℝ) ^ (K - i) := pow_succ' _ _
  linarith [hcardBge, e]

theorem q_lt_two148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
      * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) < 2 := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardM : ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ) ≤ (2 : ℝ) ^ (i + 3) := by
    have h2le : (2 : ℕ) ^ (i + 1) ≤ 2 ^ (K + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hle := signedSpan_card_le148 hp (le_trans h2le (two_pow_lt148 hbig).le)
    exact_mod_cast hle
  have hαnn : (0 : ℝ) ≤ ((T148 (p := p) K i).card : ℝ) / (p : ℝ) := by positivity
  have hp2K3 : (2 : ℝ) ^ (K + 3) < (p : ℝ) := by exact_mod_cast two_pow_lt148 hbig
  calc ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * (((T148 (p := p) K i).card : ℝ) / (p : ℝ))
      ≤ (2 : ℝ) ^ (i + 3) * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardM hαnn
    _ = (2 : ℝ) ^ (K + 3) / (p : ℝ) := by
        rw [T_card_real148 hbig hi, ← mul_div_assoc]
        congr 1
        rw [← pow_add, show i + 3 + (K - i) = K + 3 by omega]
    _ < 2 := by
        rw [div_lt_iff₀ hpposR]
        linarith [hp2K3, hpposR]

theorem structElem_succ148 (i s : ℕ) :
    structElem148 (p := p) (i + 1) s = structElem148 (p := p) i (2 * s) := by
  unfold structElem148
  push_cast
  rw [pow_succ']
  ring_nf

/-- Key sign formula: `ψ_{i+1}(2ⁱt) = (-e^{πi/p})^t`. -/
theorem dyad_succ_structElem148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    (i t : ℕ) :
    dyad148 (p := p) (i + 1) (structElem148 (p := p) i t)
      = (-Complex.exp (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I)) ^ t := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hζk : (zeta148 (p := p)) ^ (k + 1)
      = -Complex.exp (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_exp148, ← Complex.exp_nat_mul]
    have hreal : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (p : ℝ))
        = Real.pi + Real.pi / (p : ℝ) := by
      have hkR : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hkR]
      have hne : ((2 * (k : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    have eexp : ((k + 1 : ℕ) : ℂ) * (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I)
        = ((Real.pi : ℝ) : ℂ) * Complex.I
          + (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      calc ((k + 1 : ℕ) : ℂ) * (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I)
          = ((((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
        _ = (((Real.pi + Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by rw [hreal]
        _ = ((Real.pi : ℝ) : ℂ) * Complex.I
            + (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [eexp, Complex.exp_add, Complex.exp_pi_mul_I]
    simp
  have hE : (zeta148 (p := p)) ^ (2 ^ i * freq148 (p := p) (i + 1))
      = (zeta148 (p := p)) ^ (k + 1) := by
    apply (pow_eq_pow_modEq148 (zeta148_prim (p := p)) hp0).mpr
    have hcong2 : 2 * (2 ^ i * freq148 (p := p) (i + 1)) ≡ 2 * (k + 1) [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hL : ((2 * (2 ^ i * freq148 (p := p) (i + 1)) : ℕ) : ZMod p) = 1 := by
        push_cast
        rw [freq_cast148]
        have e : (2 : ZMod p) * (2 : ZMod p) ^ i = (2 : ZMod p) ^ (i + 1) :=
          (pow_succ' _ _).symm
        rw [← mul_assoc, e]
        exact mul_inv_cancel₀ (pow_two_ne148 hp (i + 1))
      have hR : ((2 * (k + 1) : ℕ) : ZMod p) = 1 := by
        rw [show 2 * (k + 1) = p + 1 by omega]
        push_cast
        rw [ZMod.natCast_self]
        simp
      rw [hL, hR]
    have hcast : ((2 ^ i * freq148 (p := p) (i + 1) : ℕ) : ZMod p)
        = (((k + 1 : ℕ)) : ZMod p) := by
      apply mul_left_cancel₀ (two_ne148 hp)
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong2
      push_cast
      push_cast at h2
      exact h2
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  unfold dyad148 structElem148
  rw [AddChar.nsmul_apply]
  have ecast : ((2 : ZMod p) ^ i) * ((t : ℕ) : ZMod p)
      = (((2 ^ i * t : ℕ)) : ZMod p) := by
    push_cast; ring
  rw [ecast, gamma_natCast148, ← pow_mul]
  have eexp2 : 2 ^ i * t * freq148 (p := p) (i + 1)
      = (2 ^ i * freq148 (p := p) (i + 1)) * t := by ring
  rw [eexp2, pow_mul, hE, hζk]

/-- The half-power bound `‖e^{πis/p} - 1‖ ≤ 1/2` for `s ≤ 2^{K-i}`. -/
theorem norm_exp_pi_pow_le148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {s : ℕ} (hs : s ≤ 2 ^ K) :
    ‖Complex.exp (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) ^ s - 1‖ ≤ 1 / 2 := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpR : (21 : ℝ) * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 10) ≤ (p : ℝ) := by
    exact_mod_cast hbig
  have hp8 : (8 : ℝ) * (2 : ℝ) ^ K ≤ (p : ℝ) := by
    have e2 : (2 : ℝ) ^ (K + 10) = 1024 * (2 : ℝ) ^ K := by
      rw [pow_add]; ring_nf
    calc (8 : ℝ) * (2 : ℝ) ^ K ≤ 1024 * (2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (K + 10) := e2.symm
      _ ≤ 21 * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 10) := by
          apply le_mul_of_one_le_left (pow_nonneg (by norm_num) _)
          have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          linarith
      _ ≤ (p : ℝ) := hpR
  refine le_trans (norm_exp_pow_sub_one_le148 _ _) ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / (p : ℝ))]
  have hsR : ((s : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hs
  calc (Real.pi / (p : ℝ)) * ((s : ℕ) : ℝ)
      ≤ (Real.pi / (p : ℝ)) * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left hsR (by positivity)
    _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpposR]
        have h1 : Real.pi * (2 : ℝ) ^ K ≤ 4 * (2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right Real.pi_lt_four.le (pow_nonneg (by norm_num) _)
        linarith [h1, hp8]

/-- Exact trace form: `T_{i+1} = Tᵢ.filter (0 ≤ Re ψ_{i+1})`. -/
theorem T_filter148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i < K) :
    T148 (p := p) K (i + 1)
      = (T148 (p := p) K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re) := by
  have e2 : (2 : ℕ) ^ (K - i) = 2 * (2 : ℕ) ^ (K - (i + 1)) := by
    rw [show K - i = (K - (i + 1)) + 1 by omega, pow_succ']
  ext x
  constructor
  · intro hx
    unfold T148 struct148 at hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hslt : s < 2 ^ (K - (i + 1)) := Finset.mem_range.mp hs
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold T148 struct148
      refine Finset.mem_image.mpr ⟨2 * s, Finset.mem_range.mpr ?_, (structElem_succ148 i s).symm⟩
      omega
    · have hdev := dyad_structElem_dev148 hbig (le_refl (i + 1)) (by omega)
        (i := i + 1) (j := i + 1) (t := s)
        (lt_of_lt_of_le hslt (pow_le_pow_right₀ (by norm_num) (by omega)))
      exact (re_ge_of_dev148 hdev (le_trans (rhoSt_le148 K) (by norm_num))).2
  · intro hx
    obtain ⟨hxT, hRe⟩ := Finset.mem_filter.mp hx
    unfold T148 struct148 at hxT
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxT
    have htlt : t < 2 ^ (K - i) := Finset.mem_range.mp ht
    have heven : Even t := by
      by_contra hnev
      have hodd : Odd t := Nat.not_even_iff_odd.mp hnev
      have hform := dyad_succ_structElem148 hbig i t
      rw [hform, hodd.neg_pow] at hRe
      have hbound := norm_exp_pi_pow_le148 hbig
        (s := t) (le_trans htlt.le (pow_le_pow_right₀ (by norm_num) (by omega)))
      have hre := (re_ge_of_dev148 hbound (le_refl _)).1
      rw [Complex.neg_re] at hRe
      linarith
    obtain ⟨s, hs⟩ := heven
    have ht2 : t = 2 * s := by omega
    unfold T148 struct148
    refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [structElem_succ148, ht2]

/- Strong average bound: `|(∑_{Tᵢ} Re ψ_{i+1})/|Tᵢ|| ≤ 1/32`. -/
set_option maxHeartbeats 1600000 in
theorem avg_re_le148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i < K) :
    |(∑ x ∈ T148 (p := p) K i, (dyad148 (p := p) (i + 1) x).re)
      / ((T148 (p := p) K i).card : ℝ)| ≤ 1 / 32 := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have e2 : (2 : ℕ) ^ (K - i) = 2 * (2 : ℕ) ^ (K - (i + 1)) := by
    rw [show K - i = (K - (i + 1)) + 1 by omega, pow_succ']
  set v : ℂ := Complex.exp (((Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) with hvdef
  have hv_norm : ‖v‖ = 1 := by
    rw [hvdef]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum_eq : (∑ x ∈ T148 (p := p) K i, (dyad148 (p := p) (i + 1) x).re)
      = ∑ t ∈ Finset.range (2 * (2 : ℕ) ^ (K - (i + 1))), ((-v) ^ t).re := by
    unfold T148 struct148
    rw [Finset.sum_image (struct_injOn148 hp
      (le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (two_pow_lt148 hbig).le))]
    rw [e2]
    apply Finset.sum_congr rfl
    intro t _
    rw [dyad_succ_structElem148 hbig i t]
  have hv1 : ‖(1 : ℂ) - v‖ ≤ Real.pi / (p : ℝ) := by
    rw [hvdef, norm_sub_rev]
    have h1 := norm_exp_pow_sub_one_le148 (Real.pi / (p : ℝ)) 1
    rw [pow_one] at h1
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ Real.pi / (p : ℝ) by positivity)] using h1
  have hpairbound : ∀ s : ℕ, |((-v) ^ (2 * s)).re + ((-v) ^ (2 * s + 1)).re|
      ≤ Real.pi / (p : ℝ) := by
    intro s
    have hev : Even (2 * s) := ⟨s, by ring⟩
    have hodd : Odd (2 * s + 1) := ⟨s, rfl⟩
    have e1 : ((-v) ^ (2 * s)).re + ((-v) ^ (2 * s + 1)).re
        = (v ^ (2 * s) * (1 - v)).re := by
      rw [← Complex.add_re, hev.neg_pow, hodd.neg_pow, pow_succ]
      congr 1
      ring
    rw [e1]
    refine le_trans (Complex.abs_re_le_norm _) ?_
    rw [norm_mul, norm_pow, hv_norm, one_pow, one_mul]
    exact hv1
  have hsum_abs : |∑ t ∈ Finset.range (2 * (2 : ℕ) ^ (K - (i + 1))), ((-v) ^ t).re|
      ≤ ((2 : ℕ) ^ (K - (i + 1)) : ℝ) * (Real.pi / (p : ℝ)) := by
    have h := abs_sum_range_pair_le148 (g := fun t => ((-v) ^ t).re)
      (C := Real.pi / (p : ℝ)) (by positivity) hpairbound (2 ^ (K - (i + 1)))
    push_cast at h
    exact h
  have hcardR : ((T148 (p := p) K i).card : ℝ)
      = 2 * ((2 : ℕ) ^ (K - (i + 1)) : ℝ) := by
    rw [T_card148 hbig (le_of_lt hi)]
    exact_mod_cast e2
  have hpi16 : Real.pi / (p : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hpposR]
    have hp1024 : (1024 : ℝ) ≤ (p : ℝ) := by
      have h1024 : (1024 : ℕ) ≤ p := by
        calc (1024 : ℕ) = 2 ^ 10 := by norm_num
          _ ≤ 21 * (K + 2) * 2 ^ (K + 10) := by
              calc 2 ^ 10 ≤ 2 ^ (K + 10) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 1 * 2 ^ (K + 10) := (one_mul _).symm
                _ ≤ 21 * (K + 2) * 2 ^ (K + 10) :=
                    Nat.mul_le_mul_right _ (by omega)
          _ ≤ p := hbig
      exact_mod_cast h1024
    linarith [Real.pi_lt_four.le, hp1024]
  rw [hsum_eq, abs_div, hcardR,
    abs_of_pos (a := 2 * ((2 : ℕ) ^ (K - (i + 1)) : ℝ)) (by positivity)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((2 : ℕ) ^ (K - (i + 1)) : ℝ))]
  calc |∑ t ∈ Finset.range (2 * (2 : ℕ) ^ (K - (i + 1))), ((-v) ^ t).re|
      ≤ ((2 : ℕ) ^ (K - (i + 1)) : ℝ) * (Real.pi / (p : ℝ)) := hsum_abs
    _ ≤ ((2 : ℕ) ^ (K - (i + 1)) : ℝ) * (1 / 16) :=
        mul_le_mul_of_nonneg_left hpi16 (by positivity)
    _ = (1 / 32) * (2 * ((2 : ℕ) ^ (K - (i + 1)) : ℝ)) := by ring

theorem T_dev148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    ∀ x ∈ T148 (p := p) K i, ‖dyad148 (p := p) i x - 1‖ ≤ rhoSt148 K := by
  intro x hx
  unfold T148 struct148 at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact dyad_structElem_dev148 hbig (le_refl i) hi
    (lt_of_lt_of_le (Finset.mem_range.mp ht)
      (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem T_nonempty148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) : (T148 (p := p) K i).Nonempty := by
  apply Finset.card_pos.mp
  rw [T_card148 hbig hi]
  exact pow_pos (by norm_num) _

/-- Density-normalized trigger at `ψᵢ = 2ψ_{i+1}`. -/
theorem trigger_den148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) / 4
      < ‖fourierCoeff (densityOfSubset (T148 (p := p) K i)) (dyad148 (p := p) i)‖ := by
  have hdev := T_dev148 hbig hi
  have hre := (norm_sub_one_le_and_re_density138 (T_nonempty148 hbig hi)
    (rhoSt_pos148 K).le hdev).2
  have hnormge : 1 - rhoSt148 K
      ≤ ‖fourierCoeff (densityOfSubset (T148 (p := p) K i)) (dyad148 (p := p) i)‖ :=
    le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hq := q_lt_two148 hbig hi
  have hrho := rhoSt_le148 K
  linarith [hq, hnormge, hrho]

/-- Indicator-normalized trigger `|M|α²/4 < ‖ĉ_{ψᵢ}‖` (the trichotomy's
uniform-failure form at `2ψ_{i+1}`). -/
theorem trigger_ind148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * ((((T148 (p := p) K i).card : ℝ) / (p : ℝ))) ^ 2 / 4
      < ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖ := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcardpos : (0 : ℝ) < ((T148 (p := p) K i).card : ℝ) := by
    rw [T_card_real148 hbig hi]
    positivity
  have hαpos : (0 : ℝ) < ((T148 (p := p) K i).card : ℝ) / (p : ℝ) :=
    div_pos hcardpos hpposR
  have hle := norm_fourierCoeff_ind40_sub_alpha_le (rhoSt_pos148 K).le
    (ψ := dyad148 (p := p) i) (T := T148 (p := p) K i) (δ := rhoSt148 K) (T_dev148 hbig hi)
  have hnormge : ((T148 (p := p) K i).card : ℝ) / (p : ℝ) * (1 - rhoSt148 K)
      ≤ ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖ := by
    have hαle : ((T148 (p := p) K i).card : ℝ) / (p : ℝ)
        ≤ ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖
          + (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) * rhoSt148 K := by
      have h1 : ‖((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)‖
          ≤ ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖
            + ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
                - ((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)‖ := by
        have e : ((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)
            = fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
              - (fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
                - ((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by abel
        calc ‖((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)‖
            = ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
                - (fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
                  - ((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ))‖ :=
              congrArg _ e
          _ ≤ ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖
              + ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)
                  - ((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)‖ :=
              norm_sub_le _ _
      have h2 : ‖((((T148 (p := p) K i).card : ℝ) / (p : ℝ) : ℝ) : ℂ)‖
          = ((T148 (p := p) K i).card : ℝ) / (p : ℝ) := by
        simp [abs_of_nonneg hαpos.le]
      rw [h2] at h1
      linarith [h1, hle]
    have e : ((T148 (p := p) K i).card : ℝ) / (p : ℝ) * (1 - rhoSt148 K)
        = ((T148 (p := p) K i).card : ℝ) / (p : ℝ)
          - (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) * rhoSt148 K := by ring
    rw [e]
    linarith [hαle]
  have hq := q_lt_two148 hbig hi
  have hrho := rhoSt_le148 K
  calc ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * ((((T148 (p := p) K i).card : ℝ) / (p : ℝ))) ^ 2 / 4
      = (((T148 (p := p) K i).card : ℝ) / (p : ℝ))
        * (((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
          * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) / 4) := by ring
    _ < (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) * (1 / 2) :=
        mul_lt_mul_of_pos_left (by linarith [hq]) hαpos
    _ ≤ (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) * (1 - rhoSt148 K) :=
        mul_le_mul_of_nonneg_left (by linarith [hrho]) hαpos.le
    _ ≤ ‖fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖ := hnormge

/-- `2|Γᵢ|ρ* ≤ 1/8` for `i ≤ K`. -/
theorem gamma_card_mul_rho_le148 {K i : ℕ}
    (hcard : (gammaSet148 (p := p) i).card = i + 1) (hi : i ≤ K) :
    2 * (((gammaSet148 (p := p) i).card : ℝ) * rhoSt148 K) ≤ 1 / 8 := by
  have hDpos : (0 : ℝ) < 21 * ((K : ℝ) + 2) := by positivity
  have e : (2 : ℝ) * (((gammaSet148 (p := p) i).card : ℝ) * rhoSt148 K)
      = (2 * ((i : ℝ) + 1)) / (21 * ((K : ℝ) + 2)) := by
    rw [hcard]
    unfold rhoSt148
    push_cast
    rw [mul_one_div, ← mul_div_assoc]
  rw [e, div_le_iff₀ hDpos]
  have hiR : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi
  linarith

/-- `Bᵢ ⊆ bohrSet Γᵢ ρᵢ` for the shrinking radius
`ρᵢ = 1/(21(|Γᵢ|+1)) ≥ ρ*`. -/
theorem Bchain_subset_bohr_rho_i148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    {i : ℕ} (hi : i ≤ K) :
    Bchain148 (p := p) K i ⊆ bohrSet (gammaSet148 (p := p) i)
      (1 / (21 * (((gammaSet148 (p := p) i).card : ℝ) + 1))) := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have h2lt : 2 ^ i < p :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ K + 3))
      (two_pow_lt148 hbig)
  have hcard : (gammaSet148 (p := p) i).card = i + 1 := gammaSet_card148 hp h2lt
  refine subset_trans (Bchain_subset_bohr148 hbig i) (bohrSet_mono ?_)
  have e : (((gammaSet148 (p := p) i).card : ℝ) + 1) = (i : ℝ) + 2 := by
    rw [hcard]
    push_cast
    ring
  rw [e]
  unfold rhoSt148
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 21)
  have hiR : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi
  linarith

/-- Terminal alt-1 quantity at `i = K` is `≤ (1/8)^{K+1}`. -/
theorem alt1_le148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) :
    ((T148 (p := p) K K).card : ℝ) ^ 2
        * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
      / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card)
    ≤ (1 / 8 : ℝ) ^ (K + 1) := by
  have hp : p ≠ 2 := p_ne_two148 hbig
  have h2lt : 2 ^ K < p :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ K + 3))
      (two_pow_lt148 hbig)
  have hcardΓ : (gammaSet148 (p := p) K).card = K + 1 := gammaSet_card148 hp h2lt
  have hT1 : ((T148 (p := p) K K).card : ℝ) = 1 := by
    rw [T_card_real148 hbig (le_refl K)]
    simp
  have hβ : ((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ)
      ≤ 1 / 2 := beta_le_half148 hbig (le_refl K)
  rw [hT1] at hβ
  have hBpos : (0 : ℝ) < ((Bchain148 (p := p) K K).card : ℝ) := by
    have hpos : 0 < (Bchain148 (p := p) K K).card :=
      Finset.card_pos.mpr ((T_nonempty148 hbig (le_refl K)).mono
        (T_subset_Bchain148 hbig (le_refl K)))
    exact_mod_cast hpos
  have h8ne : ((8 : ℝ) ^ (K + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc ((T148 (p := p) K K).card : ℝ) ^ 2
        * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
      / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card)
      = ((1 : ℝ) / ((Bchain148 (p := p) K K).card : ℝ)) / (4 * (8 : ℝ) ^ (K + 1)) := by
        rw [hT1, hcardΓ]
        simp
    _ ≤ (1 / 2) / (4 * (8 : ℝ) ^ (K + 1)) :=
        div_le_div₀ (by norm_num) hβ
          (by positivity) (le_refl _)
    _ = (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (K + 1) := by
        rw [one_div_pow]
        field_simp
        ring
    _ ≤ (1 / 8 : ℝ) ^ (K + 1) := by
        have hz : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (K + 1) := by positivity
        linarith [hz]

/-- The log-loss at `i = K` is at least `(K+1)·log 8`. -/
theorem alt1_log_loss148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p) :
    ((K : ℝ) + 1) * Real.log 8
      ≤ -Real.log (((T148 (p := p) K K).card : ℝ) ^ 2
          * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
        / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card)) := by
  have hle := alt1_le148 hbig
  have hp : p ≠ 2 := p_ne_two148 hbig
  have h2lt : 2 ^ K < p :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ K + 3))
      (two_pow_lt148 hbig)
  have hcardΓ : (gammaSet148 (p := p) K).card = K + 1 := gammaSet_card148 hp h2lt
  have hT1 : ((T148 (p := p) K K).card : ℝ) = 1 := by
    rw [T_card_real148 hbig (le_refl K)]
    simp
  have hBpos : (0 : ℝ) < ((Bchain148 (p := p) K K).card : ℝ) := by
    have hpos : 0 < (Bchain148 (p := p) K K).card :=
      Finset.card_pos.mpr ((T_nonempty148 hbig (le_refl K)).mono
        (T_subset_Bchain148 hbig (le_refl K)))
    exact_mod_cast hpos
  have hEpos : (0 : ℝ) < ((T148 (p := p) K K).card : ℝ) ^ 2
        * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
      / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card) := by
    rw [hT1]
    positivity
  have hlog8 : Real.log (1 / 8 : ℝ) = -Real.log 8 := by
    rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogle := Real.log_le_log hEpos hle
  rw [Real.log_pow, hlog8] at hlogle
  push_cast at hlogle ⊢
  linarith [hlogle]

/-- `ℓ = log(2/α₀) ≤ 12 + log(K+2)` in the Bertrand window. -/
theorem ell_le148 {K : ℕ} (hbig : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    (hsmall : p ≤ 2 * (21 * (K + 2) * 2 ^ (K + 10))) :
    Real.log (2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ)))
      ≤ 12 + Real.log ((K : ℝ) + 2) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcard0 : ((T148 (p := p) K 0).card : ℝ) = (2 : ℝ) ^ K := by
    rw [T_card_real148 hbig (Nat.zero_le K)]
    simp
  have hαpos : (0 : ℝ) < ((T148 (p := p) K 0).card : ℝ) / (p : ℝ) := by
    rw [hcard0]
    positivity
  have e2α : 2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ))
      = 2 * (p : ℝ) / (2 : ℝ) ^ K := by
    rw [hcard0, div_div_eq_mul_div]
  have hpR2 : (p : ℝ) ≤ 2 * (21 * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 10)) := by
    exact_mod_cast hsmall
  have e10 : (2 : ℝ) ^ (K + 10) = (2 : ℝ) ^ K * 1024 := by
    rw [pow_add]
    norm_num
  have hle86016 : 2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ))
      ≤ 86016 * ((K : ℝ) + 2) := by
    rw [e2α, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    calc 2 * (p : ℝ) ≤ 2 * (2 * (21 * ((K : ℝ) + 2) * (2 : ℝ) ^ (K + 10))) :=
          mul_le_mul_of_nonneg_left hpR2 (by norm_num)
      _ = (86016 * ((K : ℝ) + 2)) * (2 : ℝ) ^ K := by
          rw [e10]; ring
  have hlog86016 : Real.log 86016 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (86016 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp 1) ^ 12 :=
          pow_le_pow_left₀ (by norm_num)
            (le_trans (by norm_num) Real.exp_one_gt_d9.le) 12
      _ = Real.exp 12 := by
          rw [← Real.exp_nat_mul]
          simp
  calc Real.log (2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ)))
      ≤ Real.log (86016 * ((K : ℝ) + 2)) :=
        Real.log_le_log (div_pos (by norm_num) hαpos) hle86016
    _ = Real.log 86016 + Real.log ((K : ℝ) + 2) :=
        Real.log_mul (by norm_num) (by positivity)
    _ ≤ 12 + Real.log ((K : ℝ) + 2) := by linarith [hlog86016]

/-- The full dyadic-chain realizability package at total length `K`:
per-step state properties for `i ≤ K`, the half-step bundle for `i < K`
(including both trigger forms at `ψᵢ = 2ψ_{i+1}`), and the terminal
alt-1 / `ℓ` bounds. -/
def ChainProps148 (K : ℕ) : Prop :=
  21 * (K + 2) * 2 ^ (K + 10) ≤ p ∧ p ≤ 2 * (21 * (K + 2) * 2 ^ (K + 10)) ∧
  (∀ i ≤ K, DissociatedSet (gammaSet148 (p := p) i) ∧ (gammaSet148 (p := p) i).card = i + 1 ∧
    2 * (((gammaSet148 (p := p) i).card : ℝ) * rhoSt148 K) ≤ 1 / 8 ∧
    Bchain148 (p := p) K i ⊆ bohrSet (gammaSet148 (p := p) i) (rhoSt148 K) ∧
    Bchain148 (p := p) K i ⊆ bohrSet (gammaSet148 (p := p) i)
      (1 / (21 * (((gammaSet148 (p := p) i).card : ℝ) + 1))) ∧
    T148 (p := p) K i ⊆ Bchain148 (p := p) K i ∧
    ((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ) ≤ 1 / 2 ∧
    (T148 (p := p) K i).card = 2 ^ (K - i) ∧ (T148 (p := p) K i).Nonempty ∧
    (signedSpan108 (gammaSet148 (p := p) i)).card ≤ 2 ^ (i + 3) ∧
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
      * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) < 2 ∧
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * (((T148 (p := p) K i).card : ℝ) / (p : ℝ)) / 4
      < ‖Erdos787Analytic.fourierCoeff (densityOfSubset (T148 (p := p) K i)) (dyad148 (p := p) i)‖ ∧
    ((signedSpan108 (gammaSet148 (p := p) i)).card : ℝ)
        * ((((T148 (p := p) K i).card : ℝ) / (p : ℝ))) ^ 2 / 4
      < ‖Erdos787Analytic.fourierCoeff (ind40 (T148 (p := p) K i)) (dyad148 (p := p) i)‖) ∧
  (∀ i < K, dyad148 (p := p) (i + 1) ∉ signedSpan108 (gammaSet148 (p := p) i) ∧
    dyad148 (p := p) (i + 1) + dyad148 (p := p) (i + 1) ∈ signedSpan108 (gammaSet148 (p := p) i) ∧
    dyad148 (p := p) (i + 1) + dyad148 (p := p) (i + 1) = dyad148 (p := p) i ∧
    T148 (p := p) K (i + 1) = (T148 (p := p) K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re) ∧
    Bchain148 (p := p) K (i + 1)
      = (Bchain148 (p := p) K i).filter (fun x => 0 ≤ (dyad148 (p := p) (i + 1) x).re) ∧
    (∀ x ∈ Bchain148 (p := p) K (i + 1),
      ‖dyad148 (p := p) (i + 1) x - 1‖ ≤ 1 / 4 ∧ 31 / 32 ≤ (dyad148 (p := p) (i + 1) x).re) ∧
    ((T148 (p := p) K i).card : ℝ) / 2 ≤ ((T148 (p := p) K (i + 1)).card : ℝ) ∧
    (((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ))
        * ((Bchain148 (p := p) K i).card : ℝ) / 2 ≤ ((Bchain148 (p := p) K (i + 1)).card : ℝ) ∧
    (((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ)) / 2
      ≤ ((T148 (p := p) K (i + 1)).card : ℝ) / ((Bchain148 (p := p) K (i + 1)).card : ℝ) ∧
    (((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ))
        * (((T148 (p := p) K (i + 1)).card : ℝ) / ((T148 (p := p) K i).card : ℝ))
      ≤ ((T148 (p := p) K (i + 1)).card : ℝ) / ((Bchain148 (p := p) K (i + 1)).card : ℝ) ∧
    (((T148 (p := p) K i).card : ℝ) / ((Bchain148 (p := p) K i).card : ℝ))
        * (31 / 32 + |(∑ x ∈ T148 (p := p) K i, (dyad148 (p := p) (i + 1) x).re)
          / ((T148 (p := p) K i).card : ℝ)|) / 2
      ≤ ((T148 (p := p) K (i + 1)).card : ℝ) / ((Bchain148 (p := p) K (i + 1)).card : ℝ)) ∧
  ((T148 (p := p) K K).card : ℝ) ^ 2
      * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
    / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card) ≤ (1 / 8 : ℝ) ^ (K + 1) ∧
  ((K : ℝ) + 1) * Real.log 8
    ≤ -Real.log (((T148 (p := p) K K).card : ℝ) ^ 2
        * (((T148 (p := p) K K).card : ℝ) / ((Bchain148 (p := p) K K).card : ℝ))
      / (4 * (8 : ℝ) ^ (gammaSet148 (p := p) K).card)) ∧
  Real.log (2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ)))
    ≤ 12 + Real.log ((K : ℝ) + 2)

/-- The dyadic chain exists in the Bertrand window. -/
theorem chainProps_of_bounds148 {K : ℕ}
    (hb1 : 21 * (K + 2) * 2 ^ (K + 10) ≤ p)
    (hb2 : p ≤ 2 * (21 * (K + 2) * 2 ^ (K + 10))) :
    @ChainProps148 p _ _ K := by
  have hp : p ≠ 2 := p_ne_two148 hb1
  refine ⟨hb1, hb2, ?_, ?_, alt1_le148 hb1, alt1_log_loss148 hb1, ell_le148 hb1 hb2⟩
  · intro i hi
    have h2lt : 2 ^ i < p :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ K + 3))
        (two_pow_lt148 hb1)
    have h2le : 2 ^ (i + 1) ≤ p :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : i + 1 ≤ K + 3))
        (two_pow_lt148 hb1).le
    have hcardΓ : (gammaSet148 (p := p) i).card = i + 1 := gammaSet_card148 hp h2lt
    exact ⟨gammaSet_dissociated148 hp h2le, hcardΓ, gamma_card_mul_rho_le148 hcardΓ hi,
      Bchain_subset_bohr148 hb1 i, Bchain_subset_bohr_rho_i148 hb1 hi,
      T_subset_Bchain148 hb1 hi, beta_le_half148 hb1 hi, T_card148 hb1 hi,
      T_nonempty148 hb1 hi, signedSpan_card_le148 hp h2le, q_lt_two148 hb1 hi,
      trigger_den148 hb1 hi, trigger_ind148 hb1 hi⟩
  · intro i hi
    have hiK : i ≤ K := le_of_lt hi
    have hi1K : i + 1 ≤ K := hi
    have h2le2 : (2 : ℕ) ^ (i + 2) ≤ p :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : i + 2 ≤ K + 3))
        (two_pow_lt148 hb1).le
    have hhalf : ((T148 (p := p) K (i + 1)).card : ℝ)
        = ((T148 (p := p) K i).card : ℝ) / 2 := by
      rw [T_card_real148 hb1 hi1K, T_card_real148 hb1 hiK]
      have e2 : (2 : ℝ) ^ (K - i) = 2 * (2 : ℝ) ^ (K - (i + 1)) := by
        rw [show K - i = (K - (i + 1)) + 1 by omega, pow_succ']
      rw [e2]
      ring
    have hTposR : (0 : ℝ) < ((T148 (p := p) K i).card : ℝ) := by
      rw [T_card_real148 hb1 hiK]
      positivity
    have hBposR : (0 : ℝ) < ((Bchain148 (p := p) K i).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ((T_nonempty148 hb1 hiK).mono (T_subset_Bchain148 hb1 hiK))
    have hB'posR : (0 : ℝ) < ((Bchain148 (p := p) K (i + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ((T_nonempty148 hb1 hi1K).mono (T_subset_Bchain148 hb1 hi1K))
    have hBle : ((Bchain148 (p := p) K (i + 1)).card : ℝ)
        ≤ ((Bchain148 (p := p) K i).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (by rw [Bchain_succ148]; exact Finset.filter_subset _ _)
    have hT'leB' : ((T148 (p := p) K (i + 1)).card : ℝ)
        ≤ ((Bchain148 (p := p) K (i + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (T_subset_Bchain148 hb1 hi1K)
    have hβ2 : (((T148 (p := p) K i).card : ℝ)
          / ((Bchain148 (p := p) K i).card : ℝ)) / 2
        ≤ ((T148 (p := p) K (i + 1)).card : ℝ)
          / ((Bchain148 (p := p) K (i + 1)).card : ℝ) := by
      have e : (((T148 (p := p) K i).card : ℝ)
            / ((Bchain148 (p := p) K i).card : ℝ)) / 2
          = (((T148 (p := p) K i).card : ℝ) / 2)
            / ((Bchain148 (p := p) K i).card : ℝ) := by ring
      rw [e, ← hhalf]
      exact div_le_div_of_nonneg_left (by positivity) hB'posR hBle
    have hβnn : (0 : ℝ) ≤ ((T148 (p := p) K i).card : ℝ)
        / ((Bchain148 (p := p) K i).card : ℝ) := by positivity
    have hratio : ((T148 (p := p) K (i + 1)).card : ℝ)
        / ((T148 (p := p) K i).card : ℝ) = 1 / 2 := by
      calc ((T148 (p := p) K (i + 1)).card : ℝ)
            / ((T148 (p := p) K i).card : ℝ)
          = (1 / 2) * (((T148 (p := p) K i).card : ℝ)
              / ((T148 (p := p) K i).card : ℝ)) := by
            rw [hhalf]; ring
        _ = 1 / 2 := by rw [div_self hTposR.ne', mul_one]
    refine ⟨dyad_succ_notMem_signedSpan148 hp h2le2, dyad_succ_double_mem148 hp i,
      dyad_add_self148 hp i, T_filter148 hb1 hi, Bchain_succ148 (p := p) K i, ?_,
      hhalf.ge, ?_, hβ2, ?_, ?_⟩
    · intro x hx
      have hdev : ‖dyad148 (p := p) (i + 1) x - 1‖ ≤ rhoSt148 K :=
        mem_bohrSet.mp (Bchain_subset_bohr148 hb1 (i + 1) hx) _
          (dyad_mem_gammaSet148 (p := p) (le_refl (i + 1)))
      have hre := (re_ge_of_dev148 hdev
        (le_trans (rhoSt_le148 K) (by norm_num))).1
      refine ⟨le_trans hdev (le_trans (rhoSt_le148 K) (by norm_num)), ?_⟩
      have hrho := rhoSt_le148 K
      linarith [hre, hrho]
    · calc (((T148 (p := p) K i).card : ℝ)
            / ((Bchain148 (p := p) K i).card : ℝ))
          * ((Bchain148 (p := p) K i).card : ℝ) / 2
          = ((T148 (p := p) K i).card : ℝ) / 2 := by
            rw [div_mul_cancel₀ _ hBposR.ne']
        _ ≤ ((T148 (p := p) K (i + 1)).card : ℝ) := hhalf.ge
        _ ≤ ((Bchain148 (p := p) K (i + 1)).card : ℝ) := hT'leB'
    · rw [hratio]
      linarith [hβ2]
    · calc (((T148 (p := p) K i).card : ℝ)
            / ((Bchain148 (p := p) K i).card : ℝ))
          * (31 / 32 + |(∑ x ∈ T148 (p := p) K i, (dyad148 (p := p) (i + 1) x).re)
            / ((T148 (p := p) K i).card : ℝ)|) / 2
          = (((T148 (p := p) K i).card : ℝ)
              / ((Bchain148 (p := p) K i).card : ℝ))
            * ((31 / 32 + |(∑ x ∈ T148 (p := p) K i, (dyad148 (p := p) (i + 1) x).re)
              / ((T148 (p := p) K i).card : ℝ)|) / 2) := by ring
        _ ≤ (((T148 (p := p) K i).card : ℝ)
              / ((Bchain148 (p := p) K i).card : ℝ)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith [avg_re_le148 hb1 hi]) hβnn
        _ = (((T148 (p := p) K i).card : ℝ)
              / ((Bchain148 (p := p) K i).card : ℝ)) / 2 := by ring
        _ ≤ ((T148 (p := p) K (i + 1)).card : ℝ)
              / ((Bchain148 (p := p) K (i + 1)).card : ℝ) := hβ2

/-- **Existence (B):** for every `K` there is a prime in the Bertrand
window carrying a dyadic chain of length `K` satisfying
`ChainProps148`. -/
theorem exists_dyadic_chain148 (K : ℕ) :
    ∃ p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @ChainProps148 p hF hNZ K := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul
    (21 * (K + 2) * 2 ^ (K + 10))
    (by positivity : (0 : ℕ) < 21 * (K + 2) * 2 ^ (K + 10)).ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  exact ⟨p, ⟨hp⟩, ⟨hp.pos.ne'⟩, chainProps_of_bounds148 hgt.le hle⟩

/-- **Length vs. `ℓ`:** for every real `C` there is a dyadic chain of
length `K` with `C·(ℓ+1) < K`, `ℓ = log(2/α₀)`, `α₀ = |T₀|/p`.  Hence no
bound `K ≤ C·(ℓ + log(2+|Γ₀|))` follows from the half conclusions,
trigger, dissociativity and `β ≤ 1/2` alone. -/
theorem length_vs_ell148 (C : ℝ) :
    ∃ K p, ∃ hF : Fact p.Prime, ∃ hNZ : NeZero p, @ChainProps148 p hF hNZ K ∧
      C * (Real.log (2 / (((T148 (p := p) K 0).card : ℝ) / (p : ℝ))) + 1) < (K : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |C| + 15)
  have hnC : 2 * |C| + 15 < (n : ℝ) := hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
    have := abs_nonneg C
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨p, hpF, hpNZ, hchain⟩ := exists_dyadic_chain148 (n ^ 2)
  haveI := hpF
  haveI := hpNZ
  have hell := hchain.2.2.2.2.2.2
  refine ⟨n ^ 2, p, hpF, hpNZ, hchain, ?_⟩
  have hKcast : (((n ^ 2 : ℕ)) : ℝ) = (n : ℝ) ^ 2 := by simp
  rw [hKcast]
  have hlog2le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hnpos
  have hn2sq : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul hn2 hn2 (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ (n : ℝ) by linarith)]
  have hlogK : Real.log ((n : ℝ) ^ 2 + 2) ≤ 2 * (n : ℝ) := by
    calc Real.log ((n : ℝ) ^ 2 + 2) ≤ Real.log (2 * (n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by linarith [hn2sq])
      _ = Real.log 2 + 2 * Real.log (n : ℝ) := by
          simp [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
            (pow_ne_zero 2 hnpos.ne'), Real.log_pow]
      _ ≤ 2 * (n : ℝ) := by linarith [hlog2le, hlogn]
  rw [hKcast] at hell
  have hℓ1nn : (0 : ℝ)
      ≤ Real.log (2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ))) + 1 := by
    have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hcardle : ((T148 (p := p) (n ^ 2) 0).card : ℝ) ≤ (p : ℝ) := by
      have hle := Finset.card_le_univ (T148 (p := p) (n ^ 2) 0)
      rw [ZMod.card] at hle
      exact_mod_cast hle
    have hαpos : (0 : ℝ) < ((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ) := by
      apply div_pos _ hpposR
      exact_mod_cast Finset.card_pos.mpr (T_nonempty148 hchain.1 (Nat.zero_le _))
    have hαle : ((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ) ≤ 1 :=
      (div_le_one hpposR).mpr hcardle
    have h2α : (2 : ℝ) ≤ 2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ)) := by
      rw [le_div_iff₀ hαpos]
      linarith [hαle]
    have hlogge : Real.log 2
        ≤ Real.log (2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ))) :=
      Real.log_le_log (by norm_num) h2α
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [hlogge, hlog2nn]
  have hCℓ : C * (Real.log (2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ))) + 1)
      ≤ |C| * (Real.log (2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ))) + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hℓ1nn
  have hℓle : Real.log (2 / (((T148 (p := p) (n ^ 2) 0).card : ℝ) / (p : ℝ))) + 1
      ≤ 13 + 2 * (n : ℝ) := by linarith [hell, hlogK]
  refine lt_of_le_of_lt hCℓ
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hℓle (abs_nonneg C)) ?_)
  have hC1 : |C| ≤ (n : ℝ) := by
    have := abs_nonneg C
    linarith
  have hprod : (n : ℝ) * (2 * |C| + 15) < (n : ℝ) * (n : ℝ) :=
    mul_lt_mul_of_pos_left hnC hnpos
  have h13 : |C| * 13 ≤ (n : ℝ) * 13 :=
    mul_le_mul_of_nonneg_right hC1 (by norm_num)
  nlinarith [hprod, h13, hnpos]

end Chain148

end Sub148DyadicChain
