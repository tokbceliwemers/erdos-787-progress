import Erdos787Analytic.Sub169Hp1Midpoint

/-!
# Sub179: `Mid167Hyp` is FALSE as stated; correct replacement bounds

Scratch file only: `C:\Temp\opencode\sub179_mid167.lean`.
Built against the existing in-tree oleans (`lake env lean` from
`proofs\analytic`); no in-tree file was edited.

## Exact forms read in-tree (not assumed from the task text)

* `Erdos787Analytic.Sub169Hp1Midpoint.Mid167Hyp` (Sub169Hp1Midpoint.lean
  lines 95–101): for every prime `p`, every `Γ B T` with `T ⊆ B` nonempty
  and `Sub159AlignedTrichotomy.AlignInv159 (1/8) Γ B`,

      ((|T|² · (|T|/|B|)) / (8 · 10^{2|Γ|})) ≤ P40 T,
      P40 = Sub40Midpoint.P40 (MidpointCount.lean lines 47–48).

  There is **no** dissociativity, Bohr-shape, ``β ≤ 1/2``, spectrum, or
  uniformity hypothesis in `Mid167Hyp`.
* `Sub159AlignedTrichotomy.AlignInv159` (MidpointCount.lean lines
  26939–26941, **phase form**): `∀ η ∈ signedSpan108 Γ, ∃ φ, ‖φ‖ = 1 ∧
  ∀ y ∈ B, ‖η y − φ‖ ≤ dev`.  This is a different definition from the
  same-named centre form `Sub160AlignedIteration.AlignInv159`
  (`∃ z, ∀ y ∈ B, ∀ η ∈ Γ, ‖η y − η z‖ ≤ dev`, Sub160AlignedIteration.lean
  lines 134–136); `Mid167Hyp` uses the phase form.
* `init160` (Sub160AlignedIteration.lean lines 1481–1503) produces
  `Γ₀` dissociated, `Γ₀ ⊆ Spec_{1/2}(T₀)` with the span property
  `∀ χ, 1/2 < ‖μ̂_{T₀} χ‖ → χ ∈ signedSpan108 Γ₀`, `|Γ₀| ≤ 8ℓ₁₆₀ T₀`,
  centre-form alignment at `1/8` on the translate
  `B_init = (fun b => z₀ + b) '' bohrSet Γ₀ (rho0160 Γ₀)`,
  `β_init ≥ α₀`, `T_init = T₀ ∩ B_init`, and the init floor.
  `hp1_prime169` (Sub169) discards the span property (bound variables
  `_hspec`, `_hmax`) and applies `hMid167` at exactly this init pair.

## Main finding (option (b)): `¬ Mid167Hyp`

`Γ = ∅` satisfies phase-form alignment on **every** `B`
(`signedSpan108 ∅ = {0}`: `signedSpan108_empty179`,
`alignInv159_empty179`).  Take `B = T` = powers of two in `ZMod p` for a
prime `p > 2^k`.  Then `β = |T|/|B| = 1`, `|Γ| = 0`, the required bound
reads `|T|²/8 ≤ P40 T`, but `T` has no nontrivial midpoint
(`2^i + 2^j = 2^{l+1} → i = j = l`: `pow_two_add_eq179`), so
`P40 T = |T| = k` (`pow2Set_P40_179`).  For every `k ≥ 9` the bound
`k²/8 ≤ k` is false (`mid167_fails_family179`).  Concrete instance,
kernel-`decide`-verified: `p = 521`, `T = {1,2,4,8,16,32,64,128,256}`,
`|T| = P40 T = 9`, required `81/8 ≤ 9` false
(`T521lit179_card`, `T521lit179_P40`, `not_mid167Hyp179`).

Hence `Mid167Hyp` cannot be discharged: `hp1_prime169`,
`hp1_169` and `final_conditional169` of Sub169 remain conditional on a
refutable hypothesis.  The `Γ = ∅`, `B = T` family does **not** by
itself refute the init-pair instance (at the init pair with `Γ₀ = ∅`
one would have `B_init = univ`, forced by the Bohr shape and the
span property); it refutes `Mid167Hyp` as stated, whose only
hypotheses are alignment, `T ⊆ B`, nonemptiness.

## Correct replacement bounds that do hold (proved below)

1. **Diagonal/smallness form** (`mid167_of_small179`): the `β`-bound
   holds whenever `β·|T| ≤ 8·10^{2|Γ|}`, from `|T| ≤ P40 T`
   (`Sub40Midpoint.card_le_P40`).  This is sharp in the `Γ = ∅, B = T`
   family: there `β·|T| = k > 8` exactly when the bound fails.
2. **Localized-uniform form** (`mid167_of_localized_uniform179`):
   in-tree `Sub110HMCard.P40_ge_div_pow8_target_of_localized_uniform110`
   gives `|T|²β/(4·8^{|Γ|}) ≤ P40 T` under `B = bohrSet Γ ρ`, small
   width `2|Γ|ρ ≤ 1/8`, `p ≤ 8^{|Γ|}·|M|·|B|` (`M = signedSpan108 Γ`),
   and the uniformity hypothesis `hUnif` on `fourierCoeff (ind40 T)`
   outside `M`.  Since `4·8^{|Γ|} ≤ 8·10^{2|Γ|}`, the required
   `10^{2|Γ|}` precision follows.  The translated Bohr form
   (`mid167_of_localized_uniform_translated179`, the `B_init` shape)
   is proved via translation invariance of `P40`
   (`rep40_image_add179`, `P40_image_add179`, `P40_image_sub179`).
3. At the init radius `rho0160 Γ₀` the small-width hypothesis holds
   (`init_rho_small179`, from `|Γ₀|·ρ₀ ≤ 1/42`).  **Remaining named
   hypotheses for an init-pair discharge via (2):** `hUnif` for the
   translated trace `T_init` and `hMcard8` at `ρ₀`.  Neither is
   supplied by `init160`: its span property controls
   `μ̂_{T₀}` at threshold `1/2`, not `fourierCoeff (ind40 T_init)`
   outside `signedSpan108 Γ₀` at the scale `|M|·α_{T_init}²/4`, and
   no `p ≤ 8^{|Γ₀|}·|M|·|B_init|` bound at radius `ρ₀` is in-tree.
   These are stated, not hidden.

No incomplete proof tactics are used; kernel `decide` is used
only for the two literal `ZMod 521` computations.  `#print axioms`
checks are at the end of the file.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma

namespace Erdos787Analytic.Sub179Mid167

/-! ## Part 1: `Γ = ∅` is aligned on every `B` (phase form) -/

/-- `signedSpan108 ∅ = {0}`: a signed sum of the empty set has
`P = N = ∅`, hence is `0`. -/
theorem signedSpan108_empty179 {p : ℕ} [Fact p.Prime] :
    signedSpan108 (∅ : Finset (AddChar (ZMod p) ℂ)) = {0} := by
  ext ψ
  simp only [mem_signedSpan108, Finset.mem_singleton]
  constructor
  · rintro ⟨P, hP, N, hN, _hdisj, hψ⟩
    have hPeq : P = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      have hxP := hP hx
      simp at hxP)
    have hNeq : N = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      have hxN := hN hx
      simp at hxN)
    rw [hPeq, hNeq] at hψ
    simpa using hψ
  · intro hψ
    rw [hψ]
    exact signedSum_zero ∅

/-- **Empty `Γ` is phase-aligned on every `B`** (the form used by
`Mid167Hyp`, at deviation `1/8`): the only signed sum is `η = 0`, and
`0 y = 1` for all `y`. -/
theorem alignInv159_empty179 {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) :
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8)
      (∅ : Finset (AddChar (ZMod p) ℂ)) B := by
  intro η hη
  rw [signedSpan108_empty179, Finset.mem_singleton] at hη
  refine ⟨1, by norm_num, ?_⟩
  intro y _hy
  rw [hη]
  simp

/-! ## Part 2: powers of two have no nontrivial midpoint -/

/-- **Integer midpoint lemma for powers of two:** `2^i + 2^j = 2^{l+1}`
forces `i = j = l`.  Proof: if `i ≤ j` then
`2^j < 2^{l+1} ≤ 2^{j+1}`, so `l = j`, and then `2^i = 2^j`. -/
theorem pow_two_add_eq179 {i j l : ℕ} (h : 2 ^ i + 2 ^ j = 2 ^ (l + 1)) :
    i = j ∧ j = l := by
  rcases le_total i j with hij | hji
  · have hle : 2 ^ (l + 1) ≤ 2 ^ (j + 1) := by
      calc 2 ^ (l + 1) = 2 ^ i + 2 ^ j := h.symm
        _ ≤ 2 ^ j + 2 ^ j :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hij) _
        _ = 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hle2 : l + 1 ≤ j + 1 := (pow_le_pow_iff_right₀ (by norm_num)).mp hle
    have hlt : 2 ^ j < 2 ^ (l + 1) := by
      calc 2 ^ j < 2 ^ i + 2 ^ j :=
            Nat.lt_add_of_pos_left (pow_pos (by norm_num) i)
        _ = 2 ^ (l + 1) := h
    have hlt2 : j < l + 1 := (pow_lt_pow_iff_right₀ (by norm_num)).mp hlt
    have hjl : j = l := by omega
    subst hjl
    have h2eq : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    have h2 : 2 ^ i = 2 ^ j := by omega
    have hij' : i = j := Nat.pow_right_injective (by norm_num) h2
    exact ⟨hij', rfl⟩
  · have hle : 2 ^ (l + 1) ≤ 2 ^ (i + 1) := by
      calc 2 ^ (l + 1) = 2 ^ i + 2 ^ j := h.symm
        _ ≤ 2 ^ i + 2 ^ i :=
            Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hji) _
        _ = 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hle2 : l + 1 ≤ i + 1 := (pow_le_pow_iff_right₀ (by norm_num)).mp hle
    have hlt : 2 ^ i < 2 ^ (l + 1) := by
      calc 2 ^ i < 2 ^ i + 2 ^ j :=
            Nat.lt_add_of_pos_right (pow_pos (by norm_num) j)
        _ = 2 ^ (l + 1) := h
    have hlt2 : i < l + 1 := (pow_lt_pow_iff_right₀ (by norm_num)).mp hlt
    have hil : i = l := by omega
    subst hil
    have h2eq : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
    have h2 : 2 ^ j = 2 ^ i := by omega
    have hji' : j = i := Nat.pow_right_injective (by norm_num) h2
    exact ⟨hji'.symm, hji'⟩

/-- Powers of two below `2^k`, as a finset in `ZMod p`. -/
def pow2Set179 (p k : ℕ) : Finset (ZMod p) :=
  (Finset.range k).image (fun i => ((2 ^ i : ℕ) : ZMod p))

theorem pow2Set179_card179 {p k : ℕ} (hpk : 2 ^ k ≤ p) :
    (pow2Set179 p k).card = k := by
  unfold pow2Set179
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    have hik : i < k := Finset.mem_range.mp hi
    have hjk : j < k := Finset.mem_range.mp hj
    have hi_lt : 2 ^ i < p :=
      lt_of_lt_of_le ((pow_lt_pow_iff_right₀ (by norm_num)).mpr hik) hpk
    have hj_lt : 2 ^ j < p :=
      lt_of_lt_of_le ((pow_lt_pow_iff_right₀ (by norm_num)).mpr hjk) hpk
    have hnat : 2 ^ i = 2 ^ j := by
      have hmodeq : 2 ^ i ≡ 2 ^ j [MOD p] :=
        (ZMod.natCast_eq_natCast_iff (2 ^ i) (2 ^ j) p).mp hij
      exact hmodeq.eq_of_lt_of_lt hi_lt hj_lt
    exact Nat.pow_right_injective (by norm_num) hnat

/-- **Powers of two in `ZMod p` (`p > 2^k`) are midpoint-free:**
`P40 = |T| = k`.  A mod-`p` midpoint equation lifts to `ℕ` (both sides
`< 2^k < p`) and then `pow_two_add_eq179` forces the diagonal pair. -/
theorem pow2Set179_P40_179 {p k : ℕ} (hk : 1 ≤ k) (hp : 2 ^ k < p) :
    P40 (pow2Set179 p k) = k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hcard : (pow2Set179 p (k' + 1)).card = k' + 1 :=
    pow2Set179_card179 hp.le
  have hrep : ∀ z ∈ pow2Set179 p (k' + 1), rep40 (pow2Set179 p (k' + 1)) (z + z) = 1 := by
    intro z hz
    have hzmem : z ∈ pow2Set179 p (k' + 1) := hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    have hlk : l < k' + 1 := Finset.mem_range.mp hl
    unfold rep40
    have hfilter : ((pow2Set179 p (k' + 1) ×ˢ pow2Set179 p (k' + 1)).filter
        (fun q => q.1 + q.2
          = ((2 ^ l : ℕ) : ZMod p) + ((2 ^ l : ℕ) : ZMod p)))
        = {(((2 ^ l : ℕ) : ZMod p), ((2 ^ l : ℕ) : ZMod p))} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hsum⟩
        obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hq1
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hq2
        have hik : i < k' + 1 := Finset.mem_range.mp hi
        have hjk : j < k' + 1 := Finset.mem_range.mp hj
        have hcast : (((2 ^ i + 2 ^ j : ℕ)) : ZMod p)
            = (((2 ^ l + 2 ^ l : ℕ)) : ZMod p) := by
          simp only [Nat.cast_add]
          rw [hi_eq, hj_eq]
          exact hsum
        have hmodeq : 2 ^ i + 2 ^ j ≡ 2 ^ l + 2 ^ l [MOD p] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        have h2pow : ∀ a : ℕ, a ≤ k' → 2 ^ a ≤ 2 ^ k' :=
          fun a ha => Nat.pow_le_pow_right (by norm_num) ha
        have hlt1 : 2 ^ i + 2 ^ j < p := by
          have hle : 2 ^ i + 2 ^ j ≤ 2 ^ (k' + 1) := by
            have h1 : 2 ^ i ≤ 2 ^ k' := h2pow i (by omega)
            have h2 : 2 ^ j ≤ 2 ^ k' := h2pow j (by omega)
            have heq : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by
              rw [pow_succ]; ring
            omega
          exact lt_of_le_of_lt hle hp
        have hlt2 : 2 ^ l + 2 ^ l < p := by
          have hle : 2 ^ l + 2 ^ l ≤ 2 ^ (k' + 1) := by
            have h1 : 2 ^ l ≤ 2 ^ k' := h2pow l (by omega)
            have heq : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by
              rw [pow_succ]; ring
            omega
          exact lt_of_le_of_lt hle hp
        have hnat : 2 ^ i + 2 ^ j = 2 ^ l + 2 ^ l :=
          hmodeq.eq_of_lt_of_lt hlt1 hlt2
        have hnat2 : 2 ^ i + 2 ^ j = 2 ^ (l + 1) := by
          have heq : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by
            rw [pow_succ]; ring
          omega
        obtain ⟨hij, hjl⟩ := pow_two_add_eq179 hnat2
        have hil : i = l := by omega
        rw [Prod.ext_iff]
        refine ⟨?_, ?_⟩
        · show q.1 = ((2 ^ l : ℕ) : ZMod p)
          rw [← hi_eq, hil]
        · show q.2 = ((2 ^ l : ℕ) : ZMod p)
          rw [← hj_eq, hjl]
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hzmem, hzmem⟩, rfl⟩
    rw [hfilter]
    simp
  calc P40 (pow2Set179 p (k' + 1))
      = ∑ z ∈ pow2Set179 p (k' + 1), 1 := by
        unfold P40
        exact Finset.sum_congr rfl fun z hz => hrep z hz
    _ = (pow2Set179 p (k' + 1)).card := by simp
    _ = k' + 1 := hcard

/-! ## Part 3: concrete instance at `p = 521` (kernel `decide`) -/

instance factPrime521179 : Fact (Nat.Prime 521) := ⟨by norm_num⟩

/-- Literal powers-of-two set in `ZMod 521`. -/
def T521lit179 : Finset (ZMod 521) := {1, 2, 4, 8, 16, 32, 64, 128, 256}

theorem T521lit179_card : T521lit179.card = 9 := by decide

set_option maxRecDepth 100000 in
theorem T521lit179_P40 : P40 T521lit179 = 9 := by decide

theorem T521lit179_nonempty : T521lit179.Nonempty := by
  refine ⟨1, ?_⟩
  decide

/-- **Concrete refutation (`¬ Mid167Hyp`), exact parameters by
`decide`:** `p = 521`, `Γ = ∅`, `B = T = {1,2,4,8,16,32,64,128,256}`,
`|T| = 9`, `P40 T = 9`, alignment vacuous, required bound `81/8 ≤ 9`. -/
theorem not_mid167Hyp179 : ¬ Erdos787Analytic.Sub169Hp1Midpoint.Mid167Hyp := by
  intro h
  have hbound := h (Γ := (∅ : Finset (AddChar (ZMod 521) ℂ)))
    (B := T521lit179) (T := T521lit179) (alignInv159_empty179 T521lit179)
    (Finset.Subset.refl _) T521lit179_nonempty
  rw [T521lit179_card, T521lit179_P40] at hbound
  norm_num at hbound

/-! ## Part 4: counterexample family (arbitrary `k ≥ 9`, prime `p > 2^k`) -/

/-- **Counterexample family:** for every `k ≥ 9` and every prime
`p > 2^k`, the instance `Γ = ∅`, `B = T = pow2Set179 p k` is
phase-aligned at `1/8`, has `|T| = k`, `P40 T = k`, and the
`Mid167Hyp` bound `k²/8 ≤ k` fails.  Failure ratio `k/8 → ∞`. -/
theorem mid167_counterexample179 {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 9 ≤ k) (hp : 2 ^ k < p) :
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8)
        (∅ : Finset (AddChar (ZMod p) ℂ)) (pow2Set179 p k) ∧
      pow2Set179 p k ⊆ pow2Set179 p k ∧ (pow2Set179 p k).Nonempty ∧
      (pow2Set179 p k).card = k ∧ P40 (pow2Set179 p k) = k ∧
      ¬ ((((pow2Set179 p k).card : ℝ) ^ 2
          * (((pow2Set179 p k).card : ℝ) / ((pow2Set179 p k).card : ℝ)))
        / (8 * (10 : ℝ) ^ (2 * (∅ : Finset (AddChar (ZMod p) ℂ)).card))
        ≤ ((P40 (pow2Set179 p k) : ℕ) : ℝ)) := by
  have hcard : (pow2Set179 p k).card = k := pow2Set179_card179 hp.le
  have hP : P40 (pow2Set179 p k) = k :=
    pow2Set179_P40_179 (by omega) hp
  refine ⟨alignInv159_empty179 _, Finset.Subset.refl _, ?_, hcard, hP, ?_⟩
  · exact Finset.card_pos.mp (by rw [hcard]; omega)
  · rw [hcard, hP]
    simp only [Finset.card_empty, mul_zero, pow_zero]
    have hkR : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    rw [div_self hkpos.ne']
    intro hle
    nlinarith [hle, hkR, hkpos]

/-- Existence form of the family: for every `k ≥ 9` some prime
`p > 2^k` (`Nat.exists_infinite_primes`) gives a failing instance.
The alignment/bound components are those of
`mid167_counterexample179` at that prime. -/
theorem mid167_fails_some_prime179 (k : ℕ) (hk : 9 ≤ k) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime,
      2 ^ k < p ∧ (pow2Set179 p k).card = k ∧ P40 (pow2Set179 p k) = k ∧
      ¬ ((((pow2Set179 p k).card : ℝ) ^ 2
          * (((pow2Set179 p k).card : ℝ) / ((pow2Set179 p k).card : ℝ)))
        / (8 * (10 : ℝ) ^ (2 * (∅ : Finset (AddChar (ZMod p) ℂ)).card))
        ≤ ((P40 (pow2Set179 p k) : ℕ) : ℝ)) := by
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (2 ^ k + 1)
  have hpgt : 2 ^ k < p := by omega
  refine ⟨p, ⟨hpprime⟩, hpgt, pow2Set179_card179 hpgt.le,
    pow2Set179_P40_179 (by omega) hpgt, ?_⟩
  haveI : Fact p.Prime := ⟨hpprime⟩
  exact (mid167_counterexample179 hk hpgt).2.2.2.2.2

/-- Corollary: `¬ Mid167Hyp` recovered from the family (choose a prime
`p > 2^9` from `Nat.exists_infinite_primes`). -/
theorem not_mid167Hyp_of_family179 :
    ¬ Erdos787Analytic.Sub169Hp1Midpoint.Mid167Hyp := by
  intro h
  obtain ⟨p, hpinst, hpgt, _hcard, _hP, hnot⟩ :=
    mid167_fails_some_prime179 9 (by norm_num)
  haveI : Fact p.Prime := hpinst
  have hne : (pow2Set179 p 9).Nonempty :=
    (mid167_counterexample179 (p := p) (by norm_num) hpgt).2.2.1
  exact hnot (h (∅ : Finset (AddChar (ZMod p) ℂ)) (pow2Set179 p 9)
    (pow2Set179 p 9) (alignInv159_empty179 _) (Finset.Subset.refl _) hne)

/-! ## Part 5: correct replacement (1) — diagonal/smallness form -/

/-- **Diagonal replacement:** the `β`-bound holds whenever
`β·|T| ≤ 8·10^{2|Γ|}` (with `β = |T|/|B|`), from `|T| ≤ P40 T`.
Sharp in the Part 4 family: there `β·|T| = k > 8 = 8·10^0`. -/
theorem mid167_of_small179 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (_hTB : T ⊆ B) (hTne : T.Nonempty)
    (hsmall : ((T.card : ℝ) / (B.card : ℝ)) * (T.card : ℝ)
      ≤ 8 * (10 : ℝ) ^ (2 * Γ.card)) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((P40 T : ℕ) : ℝ) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hle1 : ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (10 : ℝ) ^ (2 * Γ.card))]
    have heq : (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ))
        = (T.card : ℝ) * (((T.card : ℝ) / (B.card : ℝ)) * (T.card : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsmall hTpos.le
  have hle2 : (T.card : ℝ) ≤ ((P40 T : ℕ) : ℝ) := by
    exact_mod_cast card_le_P40 T
  exact le_trans hle1 hle2

/-! ## Part 6: translation invariance of `P40` -/

/-- Representation counts are translation invariant in `ZMod p`. -/
theorem rep40_image_add179 {p : ℕ} (T : Finset (ZMod p)) (t s : ZMod p) :
    rep40 (T.image (fun x => x + t)) (s + (t + t)) = rep40 T s := by
  unfold rep40
  apply Finset.card_bij (fun q _ => (q.1 - t, q.2 - t))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hsum⟩ := hq
    obtain ⟨a, ha, haeq⟩ := hq1
    obtain ⟨b, hb, hbeq⟩ := hq2
    have e1 : q.1 - t = a := by rw [← haeq, add_sub_cancel_right]
    have e2 : q.2 - t = b := by rw [← hbeq, add_sub_cancel_right]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e1]; exact ha
    · rw [e2]; exact hb
    · linear_combination hsum
  · intro q _ r _ hqr
    simp only [Prod.mk.injEq] at hqr
    obtain ⟨h1, h2⟩ := hqr
    have e1 : q.1 = r.1 := by
      have h := congrArg (· + t) h1
      simpa using h
    have e2 : q.2 = r.2 := by
      have h := congrArg (· + t) h2
      simpa using h
    exact Prod.ext_iff.mpr ⟨e1, e2⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_product] at hw
    obtain ⟨⟨hw1, hw2⟩, hsum⟩ := hw
    refine ⟨(w.1 + t, w.2 + t), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      refine ⟨⟨⟨w.1, hw1, rfl⟩, ⟨w.2, hw2, rfl⟩⟩, ?_⟩
      linear_combination hsum
    · simp

/-- `P40` is invariant under translation by `+t`. -/
theorem P40_image_add179 {p : ℕ} (T : Finset (ZMod p)) (t : ZMod p) :
    P40 (T.image (fun x => x + t)) = P40 T := by
  unfold P40
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro z _
    have h := rep40_image_add179 T t (z + z)
    rwa [show (z + z) + (t + t) = (z + t) + (z + t) by ring] at h
  · intro x _ y _ hxy
    have h2 := congrArg (· - t) hxy
    simpa using h2

/-- `P40` is invariant under translation by `-t`. -/
theorem P40_image_sub179 {p : ℕ} (T : Finset (ZMod p)) (t : ZMod p) :
    P40 (T.image (fun x => x - t)) = P40 T := by
  have e : (fun x : ZMod p => x - t) = (fun x => x + (-t)) := by
    funext x
    rw [sub_eq_add_neg]
  rw [e]
  exact P40_image_add179 T (-t)

/-! ## Part 7: correct replacement (2) — localized-uniform form -/

/-- **Denominator comparison:** `4·8^k ≤ 8·10^{2k}`. -/
theorem four_mul_pow8_le179 (k : ℕ) :
    4 * (8 : ℝ) ^ k ≤ 8 * (10 : ℝ) ^ (2 * k) := by
  have h8le100 : (8 : ℝ) ^ k ≤ (10 : ℝ) ^ (2 * k) := by
    have e : (10 : ℝ) ^ (2 * k) = (100 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hnn : (0 : ℝ) ≤ (8 : ℝ) ^ k := pow_nonneg (by norm_num) _
  linarith [h8le100, hnn]

/-- **Localized-uniform replacement for `Mid167Hyp` (untranslated
Bohr form).**  Under `B = bohrSet Γ ρ`, small width
`2·|Γ|·ρ ≤ 1/8`, the cardinality bound
`p ≤ 8^{|Γ|}·|signedSpan108 Γ|·|B|`, and uniformity `hUnif` of
`fourierCoeff (ind40 T)` outside `signedSpan108 Γ` at scale
`|M|·(|T|/p)²/4`, the required precision
`β|T|²/(8·10^{2|Γ|}) ≤ P40 T` holds.  Proof via in-tree
`Sub110HMCard.P40_ge_div_pow8_target_of_localized_uniform110`
(denominator `4·8^{|Γ|}`) and `four_mul_pow8_le179`. -/
theorem mid167_of_localized_uniform179 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (hBdef : B = bohrSet Γ ρ) (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((signedSpan108 Γ).card : ℝ) *
      (B.card : ℝ))
    (hUnif : ∀ ψ ∉ signedSpan108 Γ,
      ‖fourierCoeff (ind40 T) (ψ + ψ)‖ ≤
        ((signedSpan108 Γ).card : ℝ) * (((T.card : ℝ) / (p : ℝ)) ^ 2) / 4) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((P40 T : ℕ) : ℝ) := by
  have h110 := Erdos787Analytic.Sub110HMCard.P40_ge_div_pow8_target_of_localized_uniform110 hBdef hsub hTne hρ0 hsmall hMcard8 hUnif
  have hnum_nn : (0 : ℝ)
      ≤ (T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdenpos : (0 : ℝ) < 4 * (8 : ℝ) ^ Γ.card := by positivity
  exact le_trans
    (div_le_div_of_nonneg_left hnum_nn hdenpos (four_mul_pow8_le179 Γ.card))
    h110

/-- **Localized-uniform replacement, translated Bohr form (the
`B_init` shape).**  For `B = (fun b => z₀ + b) '' bohrSet Γ ρ`,
`T ⊆ B`, the same bound holds assuming `hMcard8` for
`bohrSet Γ ρ` and uniformity `hUnifT` for the translated-back trace
`T.image (· - z₀)`.  Proof: `P40` translation invariance
(`P40_image_sub179`) plus Part 7.  This is the exact shape produced
by `init160`; the two remaining named hypotheses at the init pair
are `hMcard8` (at radius `ρ`) and `hUnifT` for `T_init`. -/
theorem mid167_of_localized_uniform_translated179 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {ρ : ℝ} {T B : Finset (ZMod p)}
    (z0 : ZMod p)
    (hBdef : B = (bohrSet Γ ρ).image (fun b => z0 + b))
    (hsub : T ⊆ B) (hTne : T.Nonempty)
    (hρ0 : 0 ≤ ρ) (hsmall : 2 * ((Γ.card : ℝ) * ρ) ≤ 1 / 8)
    (hMcard8 : (p : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((signedSpan108 Γ).card : ℝ) *
      ((bohrSet Γ ρ).card : ℝ))
    (hUnifT : ∀ ψ ∉ signedSpan108 Γ,
      ‖fourierCoeff (ind40 (T.image (fun y => y - z0))) (ψ + ψ)‖ ≤
        ((signedSpan108 Γ).card : ℝ) *
          ((((T.image (fun y => y - z0)).card : ℝ) / (p : ℝ)) ^ 2) / 4) :
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (B.card : ℝ)))
      / (8 * (10 : ℝ) ^ (2 * Γ.card)) ≤ ((P40 T : ℕ) : ℝ) := by
  have hT'card : (T.image (fun y => y - z0)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    have h2 := congrArg (· + z0) hab
    simpa using h2
  have hBcard : B.card = (bohrSet Γ ρ).card := by
    rw [hBdef]
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    exact add_left_cancel_iff.mp hab
  have hT'sub : T.image (fun y => y - z0) ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxB : x ∈ B := hsub hx
    rw [hBdef, Finset.mem_image] at hxB
    obtain ⟨b, hb, hbeq⟩ := hxB
    have e : x - z0 = b := by
      rw [← hbeq, add_sub_cancel_left]
    show x - z0 ∈ bohrSet Γ ρ
    rw [e]
    exact hb
  have hT'ne : (T.image (fun y => y - z0)).Nonempty := by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨x - z0, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hP := mid167_of_localized_uniform179 (Γ := Γ) (ρ := ρ)
    (T := T.image (fun y => y - z0)) (B := bohrSet Γ ρ) rfl hT'sub hT'ne
    hρ0 hsmall hMcard8 hUnifT
  rw [hT'card, ← hBcard, P40_image_sub179 T z0] at hP
  exact hP

/-! ## Part 8: init radius satisfies the small-width hypothesis -/

/-- At the init radius `rho0160 Γ = 1/(42(|Γ|+1))` (Sub160),
`|Γ|·ρ₀ ≤ 1/42`, hence `2·|Γ|·ρ₀ ≤ 1/8`: the `hsmall` hypothesis
of Part 7 holds at the init pair.  (The remaining init-pair
hypotheses for Part 7 are `hMcard8` and `hUnifT`, see header.) -/
theorem init_rho_small179 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) :
    2 * ((Γ.card : ℝ)
      * Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) ≤ 1 / 8 := by
  have hle42 : (Γ.card : ℝ)
      * Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ ≤ 1 / 42 := by
    have hpos : (0 : ℝ) < 42 * ((Γ.card : ℝ) + 1) := by positivity
    have heq : (Γ.card : ℝ)
        * Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ
        = (Γ.card : ℝ) / (42 * ((Γ.card : ℝ) + 1)) := by
      unfold Erdos787Analytic.Sub160AlignedIteration.rho0160
      rw [mul_one_div]
    rw [heq, div_le_iff₀ hpos]
    have e : (1 / 42 : ℝ) * (42 * ((Γ.card : ℝ) + 1)) = (Γ.card : ℝ) + 1 := by ring
    rw [e]
    linarith
  linarith [hle42]

end Erdos787Analytic.Sub179Mid167

#print axioms Erdos787Analytic.Sub179Mid167.not_mid167Hyp179
#print axioms Erdos787Analytic.Sub179Mid167.mid167_counterexample179
#print axioms Erdos787Analytic.Sub179Mid167.mid167_of_small179
#print axioms Erdos787Analytic.Sub179Mid167.mid167_of_localized_uniform179
#print axioms Erdos787Analytic.Sub179Mid167.mid167_of_localized_uniform_translated179
#print axioms Erdos787Analytic.Sub179Mid167.init_rho_small179
