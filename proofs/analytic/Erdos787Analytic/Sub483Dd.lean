import Erdos787Analytic.Sub437Scaled435
import Erdos787Analytic.Sub481Ledger

/-!
# Sub482 — `Dd` audit: can the Sub437 endpoint be reproved at first-application density?

Scratch only: `C:\Temp\opencode\sub482_dd.lean` (+ `sub482_dd.md`).
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub482_dd.lean` (retry once). No `sorry`.

## Answer in brief

* The embedding package (`Sub51EmbeddingPackage.embedding_package_of_Nle_real`,
  TuranConflict:16046) is already parametric in the doubling constant `D`:
  density `1/(17*D^4)`, image doubling `2*D`. Instantiating at the
  first-application constant `D1 k = C1*k^13`, `C1 = 2^36*(3/2)^13`
  (Sub437:101-108 `hX1double'`) would give `α ≥ 1/(17*D1^4) ≍ k^{-52}`
  (§2 below, proved). The `17*D^4` loss is Plünnecke
  `|2•Xp-2•Xp| ≤ D^4|Xp|` (`card_two_nsmul_sub_two_nsmul_le_real`,
  TuranConflict:8507) composed with `N ≤ 8|2•Xp-2•Xp|+1`
  (`exists_odd_N_and_embedding`, :9802) and `|Xp| ≤ 2|S|`.
* But the endpoint cannot run on `X1` directly: the pullback
  (`false_of_zmod_pairwise_config_and_no_sumfree`, :9142) needs a set `Y2`
  with `X'' ⊆ Y2` and `∀ y ∈ Y2, y+y ∉ Y`. `X1` has no diagonal avoidance;
  `Y0` (Lemma 5.2 output, Sub437:122-127) has it but `X'' ⊆ X1` is not
  `⊆ Y0`, and `Y0 ∩ X` has no controlled doubling. The second application
  (`second_application_diagonal`, :7555) is exactly the step producing
  `Xp ⊆ Y0 ∩ X` with diagonal avoidance *and* doubling
  `2^30*C2^6*(3k/2)^13`, by re-running Theorem 4.1 on `V = Y0 ∩ X` with
  conflict-sums constant `C = C2` (§3, algebra proved below).
* Even granting the hypothetical `D1` endpoint (§1 generic-`D` lemma,
  proved): `D1 ≍ k^13` (`a=13`) gives gain exponents `e=59` (single-`α`
  G1 form `ε²αδB`, tree constants) / `111` (tree `α²δB` form) /
  `109` (prompt counting `4+2*(4a)+1`), all `> e_max=13` (Sub481
  `emax13_476`). Fitting needs `a ≤ 1` (§4, proved). The tree chain
  `a1 ↦ 6*(2*a1+2)+a1 = 13*a1+12` (Lemma 5.2 `β²` ⇒ `C2`, Theorem 4.1
  `C³` squared by Ruzsa) gives `a=181` at `a1=13` and `≥12` always.

**Verdict:** no endpoint-density fix within this chain rescues the
`αδB`-form gain; an `α`-independent gain (e.g. the G3 benchmark form,
`e=4`, which Sub481 notes is false as stated in its tree form) remains
necessary. The density improvement `181 → 13` is real but insufficient
by a factor of ~4-8 in the exponent.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub483Dd

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Generic-`D` endpoint: density `1/(17*D^4)` suffices,
given a diagonal-good retained set with doubling `D` -/

/-- `ConfigD C D k`: the Sub437 `Config` predicate with the doubling
constant `Dd k` replaced by a generic `D ≥ 1`. For `D = Dd k` this is
Sub437's `Config C k` (proved `configD_of_config437` below). -/
def ConfigD (C D : ℝ) (k : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (_ : Odd N) (S : Finset (ZMod N)),
    (1 / (17 * D ^ 4)) * (N : ℝ) ≤ (S.card : ℝ) →
    oneThirteenthThreshold C k ≤ (N : ℝ) →
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j, i < j → ∃ z ∈ S, a i + a j = z + z

theorem configD_of_config437 {C : ℝ} {k : ℕ}
    (h : Sub437Scaled435.Config C k) :
    ConfigD C (Sub69MdblBound.Dd k) k :=
  h

/-- Monotonicity in `D`: smaller doubling constant ⇒ larger density
floor ⇒ weaker configuration assumption. -/
theorem configD_mono {C D' D : ℝ} {k : ℕ} (hD' : 1 ≤ D') (hDD' : D' ≤ D)
    (h : ConfigD C D k) : ConfigD C D' k := by
  intro N _ hNodd S hS hthr
  have hD'pos : (0 : ℝ) < D' := lt_of_lt_of_le zero_lt_one hD'
  have hle : (1 / (17 * D ^ 4)) * (N : ℝ) ≤ (1 / (17 * D' ^ 4)) * (N : ℝ) := by
    have h41 : (1 : ℝ) ≤ D' ^ 4 := one_le_pow₀ hD'
    have hpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h17 : (0 : ℝ) < 17 * D' ^ 4 := by positivity
    have hle4 : D' ^ 4 ≤ D ^ 4 :=
      pow_le_pow_left₀ hD'pos.le hDD' 4
    have hfrac : 1 / (17 * D ^ 4) ≤ 1 / (17 * D' ^ 4) :=
      one_div_le_one_div_of_le h17 (by linarith [hle4])
    exact mul_le_mul_of_nonneg_right hfrac hpos
  exact h N hNodd S (le_trans hle hS) hthr

/-- **Generic-`D` endpoint (the improved-density form, conditional on the
retained set).** This is Sub437 `no_large` (Sub437:285-331) with
`Dd kf, Xp, Y0` replaced by generic `D, Xp, Xp`.
Hypotheses on the retained set `Xp`: `Xp ⊆ X`, diagonal avoidance
`∀ a ∈ Xp, a+a ∉ Y`, nonempty, doubling `≤ D*|Xp|` (`1 ≤ D`), and size
export `|X| ≤ M*|Xp|`. The threshold hypothesis is in the multiplied-out
form `2*M*threshold ≤ |X|` (supplied in Sub437 by the `absorb` lemma at
`M = 691200*C1^2*k^29` after the constant shift; for a hypothetical
first-application set it would hold with `M = 6*k`, so threshold export
is *not* the obstruction). Conclusion: `False` from `ConfigD C D k`.

The proof is verbatim Sub437's: Plünnecke gives
`N ≤ 8*D^4*|Xp|+1`; `embedding_package_of_Nle_real` at `D` gives
density `1/(17*D^4)`; the pullback uses `Y2 := Xp` (diagonal avoidance
on `Xp` itself, where Sub437 uses `Y0 ⊇ Xp`). -/
theorem false_of_retained_configD {k : ℕ} {X Y Xp : Finset ℤ} {d : ℕ}
    {C D M : ℝ}
    (hdata : Sub39FinalAssembly.ThresholdData k X Y d)
    (hD1 : 1 ≤ D) (hM : 0 < M)
    (hXpsub : Xp ⊆ X) (hXpdiag : ∀ a ∈ Xp, a + a ∉ Y) (hXpne : Xp.Nonempty)
    (hXpdouble : ((Xp + Xp).card : ℝ) ≤ D * (Xp.card : ℝ))
    (hMX : (X.card : ℝ) ≤ M * (Xp.card : ℝ))
    (hthr : 2 * M * oneThirteenthThreshold C k ≤ (X.card : ℝ))
    (hconf : ConfigD C D k) : False := by
  obtain ⟨N, X'', f, hNodd, _hNgt, hNle, hX''sub, hX''card, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have : NeZero N := ⟨hNposNat.ne'⟩
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
  have hNbound : (N : ℝ) ≤ 8 * D ^ 4 * (Xp.card : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * (D ^ 4 * (Xp.card : ℝ)) = 8 * D ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  have hno := hdata.2.2.2.2.2.1
  obtain ⟨_hNoddPkg, _hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
    hdensityD, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne hD1 hXpdouble hNodd hNbound hX''sub hX''card hf
  have hcard : (X''.card : ℝ) ≤ (N : ℝ) := by
    have h1 : (X''.image f).card ≤ N := by
      simpa using Finset.card_le_univ (X''.image f)
    rw [Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)] at h1
    exact_mod_cast h1
  have hN : oneThirteenthThreshold C k ≤ (N : ℝ) := by
    have hXp_le_2N : (Xp.card : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hcard, hX''card]
    have hle : 2 * M * oneThirteenthThreshold C k ≤ 2 * M * (N : ℝ) := by
      calc 2 * M * oneThirteenthThreshold C k ≤ (X.card : ℝ) := hthr
        _ ≤ M * (Xp.card : ℝ) := hMX
        _ ≤ M * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hXp_le_2N hM.le
        _ = 2 * M * (N : ℝ) := by ring
    exact le_of_mul_le_mul_left hle (show (0 : ℝ) < 2 * M by positivity)
  obtain ⟨a, ha, hi, hp⟩ := hconf N hNodd (X''.image f) hdensityD hN
  exact Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    (hX''sub.trans hXpsub) hX''sub hXpdiag hf hno ha hi hp

#print axioms false_of_retained_configD

/-! ## §2. First-application constant `D1`: sharp exponent `a = 13` -/

/-- First-application doubling constant: `D1 k = C1 * k^13` with
`C1 = 2^36*(3/2)^13` (Sub437:101-108, `hX1double'`). -/
noncomputable def D1 (k : ℕ) : ℝ := Sub69MdblBound.C1 * (k : ℝ) ^ 13

theorem D1_eq_two36 {k : ℕ} :
    D1 k = (2 : ℝ) ^ 36 * (3 * (k : ℝ) / 2) ^ 13 := by
  unfold D1 Sub69MdblBound.C1
  ring

theorem one_le_D1 {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ D1 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold D1
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ Sub69MdblBound.C1 * (k : ℝ) ^ 13 :=
        mul_le_mul Sub69MdblBound.C1_ge_one (one_le_pow₀ hk1) zero_le_one
          (le_trans zero_le_one Sub69MdblBound.C1_ge_one)

/-- Lower side: `k^13 ≤ D1 k` (so the exponent `13` is attained, not
just an upper-bound artifact). -/
theorem pow13_le_D1 {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ^ 13 ≤ D1 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  unfold D1
  exact le_mul_of_one_le_left (pow_nonneg hkpos.le 13) Sub69MdblBound.C1_ge_one

/-- Upper side: `D1 k ≤ 2^49 * k^13` (tree `C1 ≤ 2^49`, Sub481
`C1_le_two_pow49`). Hence `D1 ≍ k^13` with `a = 13` exactly. -/
theorem D1_le_two49_pow13 {k : ℕ} (hk : 1 ≤ k) :
    D1 k ≤ (2 : ℝ) ^ 49 * (k : ℝ) ^ 13 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  unfold D1
  exact mul_le_mul_of_nonneg_right Sub481Ledger.C1_le_two_pow49
    (pow_nonneg hkpos.le 13)

/-- Density floor at `D1`: `1/(17*(2^49)^4*k^52) ≤ 1/(17*D1^4)`, i.e.
`α ≥ c*k^{-52}` with `52 = 4*13` (to compare with tree `724 = 4*181`). -/
theorem alphaD1_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (17 * ((2 : ℝ) ^ 49) ^ 4 * (k : ℝ) ^ 52) ≤ 1 / (17 * (D1 k) ^ 4) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  have hD1pos : (0 : ℝ) < D1 k := lt_of_lt_of_le zero_lt_one (one_le_D1 hk)
  have h4 : (D1 k) ^ 4 ≤ ((2 : ℝ) ^ 49) ^ 4 * (k : ℝ) ^ 52 := by
    calc (D1 k) ^ 4 ≤ ((2 : ℝ) ^ 49 * (k : ℝ) ^ 13) ^ 4 :=
          pow_le_pow_left₀ hD1pos.le (D1_le_two49_pow13 hk) 4
      _ = ((2 : ℝ) ^ 49) ^ 4 * (k : ℝ) ^ 52 := by
          rw [mul_pow]
          congr 1
          rw [← pow_mul]
  have hposA : (0 : ℝ) < 17 * (D1 k) ^ 4 :=
    mul_pos (by norm_num) (pow_pos hD1pos 4)
  exact one_div_le_one_div_of_le hposA (by
    have h := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 17 by norm_num)
    linarith [h])

/-! ## §3. Obstructions to running the endpoint on `X1` (and where `C2^6` enters) -/

/-- **Diagonal avoidance is not entailed by the first-application
conclusions.** `X1 = {1,2}`, `Y = {1,2,3,4}`: nonempty, `X1 ⊆ Y`,
doubling ratio `3/2 ≤ 2`, yet `1+1 = 2 ∈ Y`, and filtering `X1` by
diagonal-good points gives `∅`. So no argument using only
(nonempty, subset, doubling) of `X1` can supply the `havoid`
hypothesis of the pullback; `X1` itself may be entirely diagonal-bad. -/
theorem diag_not_entailed_by_doubling :
    ∃ X1 Y : Finset ℤ, X1.Nonempty ∧ X1 ⊆ Y
      ∧ ((X1 + X1).card : ℝ) ≤ 2 * (X1.card : ℝ)
      ∧ ¬ (∀ a ∈ X1, a + a ∉ Y)
      ∧ (X1.filter fun y => y + y ∉ Y) = ∅ := by
  refine ⟨{1, 2}, {1, 2, 3, 4}, ⟨1, by decide⟩, by decide, ?_, ?_, by decide⟩
  · have hcardN : ({1, 2} + {1, 2} : Finset ℤ).card = 3 := by decide
    have h2N : ({1, 2} : Finset ℤ).card = 2 := by decide
    have hcard : (({1, 2} + {1, 2} : Finset ℤ).card : ℝ) = 3 := by exact_mod_cast hcardN
    have h2 : (({1, 2} : Finset ℤ).card : ℝ) = 2 := by exact_mod_cast h2N
    rw [hcard, h2]
    norm_num
  · intro h
    have h1 := h 1 (by decide)
    exact h1 (by decide)

/-- **Subset doubling inheritance costs the retention factor.**
Any `Xs ⊆ X1` satisfies `|Xs+Xs| ≤ D*|X1|`; expressed per `|Xs|` the
coefficient is `D * (|X1|/|Xs|)`. For the retained set `Y0 ∩ X` the
retention factor `|X1|/|Y0∩X|` is uncontrolled (the filtered set can
even be empty, above), which is why the tree does not reuse `X1`'s
doubling and instead recomputes doubling on `Y0 ∩ X`. -/
theorem card_add_le_of_subset {Xs X1 : Finset ℤ} {D : ℝ} (h : Xs ⊆ X1)
    (hD : ((X1 + X1).card : ℝ) ≤ D * (X1.card : ℝ)) :
    ((Xs + Xs).card : ℝ) ≤ D * (X1.card : ℝ) := by
  have hsub : Xs + Xs ⊆ X1 + X1 := Finset.add_subset_add h h
  have hcast : ((Xs + Xs).card : ℝ) ≤ ((X1 + X1).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

theorem card_add_le_of_subset_retention {Xs X1 : Finset ℤ} {D M : ℝ}
    (h : Xs ⊆ X1) (hDnn : 0 ≤ D) (_hMnn : 0 ≤ M)
    (hD : ((X1 + X1).card : ℝ) ≤ D * (X1.card : ℝ))
    (hret : (X1.card : ℝ) ≤ M * (Xs.card : ℝ)) :
    ((Xs + Xs).card : ℝ) ≤ (D * M) * (Xs.card : ℝ) := by
  have h1 := card_add_le_of_subset h hD
  have h2 : D * (X1.card : ℝ) ≤ D * (M * (Xs.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hret hDnn
  have heq : D * (M * (Xs.card : ℝ)) = (D * M) * (Xs.card : ℝ) := by ring
  linarith [h1, h2, heq.le]

/-- **Where `C2^6` enters: Theorem 4.1's `C^3`, squared by Ruzsa.**
`sub22_theorem41` (TuranConflict:6143) gives
`|A'+B'| ≤ 4096*C^3*K^5*n` (the `C^3` is `|T3| ≤ (C*n)^3` at :6266,
divided by the path lower bound `n^2/(4096*K^5)`); Lemma 4.5
(`sub22_card_add_self_le`, :6303) squares it:
`|B'+B'| ≤ |A'+B'|^2/|A'|` with `|A'| ≥ n/(16*K^2)`. The resulting
coefficient is `2^28*C^6*K^12*n`, and `n ≤ 4*K*|B'|` gives
`2^30*C^6*K^13*|B'|` — exactly the calc at :7665-7678 in
`second_application_diagonal`. With `C = C2` (forced by
`|Y| ≤ C2*|Y0∩X|`) this is the `C2^6`. -/
theorem second_app_coeff {C2 K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    (4096 * C2 ^ 3 * K ^ 5 * n) ^ 2 / (n / (16 * K ^ 2))
      = (2 : ℝ) ^ 28 * C2 ^ 6 * K ^ 12 * n := by
  have hKne : K ≠ 0 := hK.ne'
  field_simp [hKne]
  ring

theorem second_app_coeff_le {C2 K n Bp : ℝ} (hK : 0 < K) (hn : 0 < n)
    (_hC2 : 0 ≤ C2) (hB : n ≤ 4 * K * Bp) :
    (4096 * C2 ^ 3 * K ^ 5 * n) ^ 2 / (n / (16 * K ^ 2))
      ≤ ((2 : ℝ) ^ 30 * C2 ^ 6 * K ^ 13) * Bp := by
  rw [second_app_coeff hK hn]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 28 * C2 ^ 6 * K ^ 12 := by positivity
  calc (2 : ℝ) ^ 28 * C2 ^ 6 * K ^ 12 * n
      ≤ (2 : ℝ) ^ 28 * C2 ^ 6 * K ^ 12 * (4 * K * Bp) :=
        mul_le_mul_of_nonneg_left hB hnn
    _ = ((2 : ℝ) ^ 30 * C2 ^ 6 * K ^ 13) * Bp := by ring

/-- **First application is the same mechanism at `C = 2`** (since
`|Y| ≤ 2|X|`): coefficient `2^34*K^12*n`, times `4*K` gives
`2^36*K^13` (TuranConflict:6396-6404). The exponent `13` there comes
from `K^12 * K`; the constant `2` avoids any `C^6` growth. -/
theorem first_app_coeff {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    (4096 * (2 : ℝ) ^ 3 * K ^ 5 * n) ^ 2 / (n / (16 * K ^ 2))
      = (2 : ℝ) ^ 34 * K ^ 12 * n := by
  have hKne : K ≠ 0 := hK.ne'
  field_simp [hKne]
  ring

/-- **Where `C2 ≍ k^28` enters: Lemma 5.2's `β²`.**
`sub24_ssv52_diagonal_k` (:7472) density is
`α²/(400*β²)` at `α = c/k`, `β = C1*k^13`; with `c = 1/12` this is
`((1/12)^2/(400*C1^2))/k^28` (`28 = 2*13+2`). Retention
`|Y0∩X| ≥ B/2` then forces `C2 ≥ ~800*C1^2*k^28/c^2`
(`assembly_hypotheses_of_threshold_explicit`, Sub437:89-91;
`C2 = ⌈115200*C1^2*k^28⌉₊`, Sub69:19652). -/
theorem lemma52_density_eq {C1 k : ℝ} (hk : k ≠ 0) (hC1 : C1 ≠ 0) :
    ((1 / 12 : ℝ) / k) ^ 2 / (400 * (C1 * k ^ 13) ^ 2)
      = ((1 / 12 : ℝ) ^ 2 / (400 * C1 ^ 2)) / k ^ 28 := by
  field_simp [hk, hC1]

/-- Exponent amplification of the tree chain, as a function of the
first-application exponent `a1`: Lemma 5.2 squares `β ~ k^{a1}` and
`α^{-1} ~ k` (`2*a1+2`), `C2^6` multiplies by `6`, and the final
`(3k/2)^13`-type factor contributes `a1`: total `6*(2*a1+2)+a1`.
At `a1 = 13`: `181` (tree `Dd`, Sub481 `pow181_le_Dd`). -/
def DdExpOfFirst (a1 : ℕ) : ℕ := 6 * (2 * a1 + 2) + a1

theorem DdExpOfFirst_eq (a1 : ℕ) : DdExpOfFirst a1 = 13 * a1 + 12 := by
  unfold DdExpOfFirst
  ring

theorem DdExpOfFirst_13 : DdExpOfFirst 13 = 181 := by
  norm_num [DdExpOfFirst]

/-! ## §4. Ledger exponent verdict: `a = 13` (even `a = 2`) fails; `a ≤ 1` needed -/

/-- Gain exponent, single-`α` G1 form `ε²·α·δB` (Sub481 §3):
`ε² ~ k^{-4}`, `α ~ k^{-4a}` (since `α ≥ 1/(17*D'^4)`, `D' ≍ k^a`),
`δB = deltac452 ~ k^{-3}`. Tree: `a=181 ↦ 731 = 4+724+3`. -/
def gainExpG1 (a : ℕ) : ℕ := 4 + 4 * a + 3

/-- Gain exponent, prompt counting `4 + 2*(4a) + 1` (`α²` form with
`δ`-exponent `1`). -/
def gainExpSqPrompt (a : ℕ) : ℕ := 4 + 2 * (4 * a) + 1

/-- Gain exponent, tree `α²δB` form (Sub481 G2 at the polynomial
floor): `ε² ~ k^{-4}`, `α² ~ k^{-8a}`, `δB ~ k^{-3}`. -/
def gainExpSqTree (a : ℕ) : ℕ := 4 + 2 * (4 * a) + 3

theorem gainExpG1_181 : gainExpG1 181 = 731 := by
  norm_num [gainExpG1]

theorem gainExpG1_13 : gainExpG1 13 = 59 := by
  norm_num [gainExpG1]

theorem gainExpSqPrompt_13 : gainExpSqPrompt 13 = 109 := by
  norm_num [gainExpSqPrompt]

theorem gainExpSqTree_13 : gainExpSqTree 13 = 111 := by
  norm_num [gainExpSqTree]

/-- Fitting `e ≤ 13` forces `a ≤ 1` in the G1 and prompt countings
(and `a = 0` in the tree `α²δB` counting, next-but-one). -/
theorem gainExpG1_le13_iff (a : ℕ) : gainExpG1 a ≤ 13 ↔ a ≤ 1 := by
  unfold gainExpG1
  omega

theorem gainExpSqPrompt_le13_iff (a : ℕ) : gainExpSqPrompt a ≤ 13 ↔ a ≤ 1 := by
  unfold gainExpSqPrompt
  omega

/-- Tree `α²δB` counting is stricter: `8a+7 ≤ 13` forces `a = 0`
(at `a=1`, `e=15 > 13`). -/
theorem gainExpSqTree_le13_iff (a : ℕ) : gainExpSqTree a ≤ 13 ↔ a = 0 := by
  unfold gainExpSqTree
  omega

/-- Boundary values: `a=1` is the *only* positive exponent that fits
(`e = 11` G1, `e = 13` prompt-count, `e = 15` tree-`α²` — the latter
already fails at `a=1`; `a=2` fails in all countings). -/
theorem gainExp_boundary :
    gainExpG1 1 = 11 ∧ gainExpG1 2 = 15
      ∧ gainExpSqPrompt 1 = 13 ∧ gainExpSqPrompt 2 = 21
      ∧ gainExpSqTree 1 = 15 := by
  refine ⟨by norm_num [gainExpG1], by norm_num [gainExpG1],
    by norm_num [gainExpSqPrompt], by norm_num [gainExpSqPrompt],
    by norm_num [gainExpSqTree]⟩

/-- **No `a ≥ 13` fits, in any counting.** In particular the
first-application density (`a=13`, `α ≍ k^{-52}`) does not rescue the
`αδB`/`α²δB` gains against Sub481's `e_max = 13`. -/
theorem no_a_ge_13_fits (a : ℕ) (ha : 13 ≤ a) :
    13 < gainExpG1 a ∧ 13 < gainExpSqPrompt a ∧ 13 < gainExpSqTree a := by
  unfold gainExpG1 gainExpSqPrompt gainExpSqTree
  omega

/-- **The tree chain cannot reach `a ≤ 1` at all:** for every
first-application exponent `a1`, the second-application exponent
`13*a1+12` gives G1 gain exponent `52*a1+55 > 13`. Even the
hypothetical `a1 = 0` (constant first doubling) yields `a = 12`,
`e = 55`. -/
theorem Dd_route_always_fails (a1 : ℕ) : 13 < gainExpG1 (DdExpOfFirst a1) := by
  unfold gainExpG1 DdExpOfFirst
  omega

/-- Tree-constant form of `e = 59` at `a = 13`: with the α-floor
`c*k^{-52}` (from `alphaD1_ge`, `c = 1/(17*2^196)` up to the form
`1/(17*2^196*k^52)`), the G1 product `ε²·α·δB` is exactly
`const * k^{-59}` (`59 = 4+52+3`), using Sub481's
`eps452_sq_mul_deltac452_eq` (`ε²δB = 1/(9216²·92160000·k^7)`). -/
theorem gain_exp59 {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    (Sub454Final.eps452 k) ^ 2 * (c / (k : ℝ) ^ 52) * Sub454Final.deltac452 k
      = (c / ((9216 : ℝ) ^ 2 * 92160000)) * (((k : ℝ) ^ 59)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  have h := Sub481Ledger.eps452_sq_mul_deltac452_eq hk
  have heq : (Sub454Final.eps452 k) ^ 2 * (c / (k : ℝ) ^ 52) * Sub454Final.deltac452 k
      = (c / (k : ℝ) ^ 52)
        * ((Sub454Final.eps452 k) ^ 2 * Sub454Final.deltac452 k) := by ring
  rw [heq, h]
  have hpow : (k : ℝ) ^ 52 * (k : ℝ) ^ 7 = (k : ℝ) ^ 59 := by
    rw [← pow_add]
  rw [← hpow]
  field_simp [hkpos.ne', pow_ne_zero 52 hkpos.ne', pow_ne_zero 7 hkpos.ne']

/-- Tree-constant `α²δB` form: `e = 111 = 4+104+3` at `a = 13`
(prompt counting with `δ`-exponent `1` gives `109`; both `> 13`). -/
theorem gain_sq_exp111 {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    (Sub454Final.eps452 k) ^ 2 * (c / (k : ℝ) ^ 52) ^ 2 * Sub454Final.deltac452 k
      = (c ^ 2 / ((9216 : ℝ) ^ 2 * 92160000)) * (((k : ℝ) ^ 111)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
  have h := Sub481Ledger.eps452_sq_mul_deltac452_eq hk
  have heq : (Sub454Final.eps452 k) ^ 2 * (c / (k : ℝ) ^ 52) ^ 2
        * Sub454Final.deltac452 k
      = ((c / (k : ℝ) ^ 52) ^ 2)
        * ((Sub454Final.eps452 k) ^ 2 * Sub454Final.deltac452 k) := by ring
  rw [heq, h]
  have hpow : ((k : ℝ) ^ 52) ^ 2 * (k : ℝ) ^ 7 = (k : ℝ) ^ 111 := by
    rw [← pow_mul, ← pow_add]
  rw [← hpow]
  field_simp [hkpos.ne', pow_ne_zero 52 hkpos.ne', pow_ne_zero 7 hkpos.ne',
    pow_ne_zero 2 (pow_ne_zero 52 hkpos.ne')]

/-- **Final verdict, exponent form.** Achievable exponents in this
chain: tree `a = DdExpOfFirst 13 = 181` (`e = 731`); hypothetical
first-application endpoint `a = 13` (`e = 59`/`109`/`111` depending on
counting); required `a ≤ 1`. Hence *no* endpoint-density fix of the
form `α ≥ 1/(17*D'^4)` with `D' ≍ k^a`, `a ≥ 2` — in particular not
`a = 13` — makes the `αδB`-form gain fit Sub481's budget
(`emax13_476`: `e ≤ 13` necessary and sufficient for the modelled
cost). An `α`-independent gain remains necessary. -/
theorem verdict_exponents :
    DdExpOfFirst 13 = 181
      ∧ gainExpG1 181 = 731 ∧ gainExpG1 13 = 59
      ∧ gainExpSqPrompt 13 = 109 ∧ gainExpSqTree 13 = 111
      ∧ gainExpG1 1 = 11 ∧ gainExpG1 2 = 15
      ∧ (∀ a : ℕ, 13 ≤ a → 13 < gainExpG1 a)
      ∧ (∀ a1 : ℕ, 13 < gainExpG1 (DdExpOfFirst a1)) := by
  refine ⟨DdExpOfFirst_13, gainExpG1_181, gainExpG1_13, gainExpSqPrompt_13,
    gainExpSqTree_13, gainExp_boundary.1, gainExp_boundary.2.1,
    fun a ha => (no_a_ge_13_fits a ha).1, Dd_route_always_fails⟩

#print axioms verdict_exponents
#print axioms diag_not_entailed_by_doubling
#print axioms second_app_coeff_le
#print axioms gain_exp59

end Erdos787Analytic.Sub483Dd
