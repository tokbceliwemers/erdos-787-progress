import Erdos787Analytic.Sub488Sub201

/-!
# Sub498: audit of the Sub488 endpoint assembly (scratch only)

Written only to `C:\Temp\opencode\sub498_endpoint.lean` (+ `.md`).
No file under `proofs/` is edited. No `sorry` / `native_decide`.
Verify from `proofs\analytic` with
`lake env lean C:\Temp\opencode\sub498_endpoint.lean` (retry once on
olean-sharing errors).

## Verdict

`Sub488Sub201.g787_lower_bound483` (`Sub488Sub201.lean:249-254`) has
exactly one hypothesis,

`(hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf)`,

and no KM hypothesis in its statement: its proof obtains
`∃ C, 0 < C ∧ KMInput230le265 C` from `km_uncond483`
(`Sub488Sub201.lean:121-123`), i.e. `Sub412KMFinal.exists_KMInput412`
(`Sub412KMFinal.lean:34-35`, unconditional). So the endpoint is
`hW`-only, with `endpoint498` below a bundled re-export of Sub488's
three theorems (lines 229-254), plus the real-minimiser form that
Sub488 does not name (derived here from the real-host form via
`Sub401Endpoint.B287_le_g787Real_of_forall287`).

Clarifications flagged in the `.md` (no blocking mismatch):

* `g787_lower_bound483` alone is only the integer-minimiser form.
  The integer-host and real-host forms are the preceding two Sub488
  theorems, each with its own `∃ N0`; `endpoint498` bundles them at
  `max` of the three thresholds.
* The interval-host bound `Sub201FinalG.final_lower_bound201`
  (`Sub201FinalG.lean:132-137`) is *not* in the arbitrary-host proof
  chain: it is an unconditional interval-only statement (vacuous
  `ProducedTuple184` route, `Sub488Sub201.lean:79-104`), and the
  arbitrary-host route is `Sub401Endpoint -> Sub366Bridge`
  (`Sub203` prefixes / `Sub206` real transfer). `B287` matches
  Sub201's explicit expression definitionally only
  (`Sub401Endpoint.lean:84-93`).
* `WeightedAt` is needed only eventually (`∃ W, ∀ kf ≥ W`), exactly
  as in every `Sub401Endpoint` hypothesis, not `∀ kf`. The
  `∀ kf` form is Sub233's `WeightedFibreBound233`, identified in
  `Sub488Sub201.lean:134-147`, and is *not* consumed by the endpoint.
* `WeightedAt kf` (`Sub366Bridge.lean:122-157`) imposes no lower or
  upper bound on `kf` in its definition; at a produced tuple the
  antecedent `ThresholdData kf` supplies `hkbig`
  (`115200 * C1^2 ≤ kf`, `TuranConflict.lean:11840`). For the fixed
  plug-in threshold `W498 = ⌈exp (10^90)⌉₊` below, `hkbig` and
  `2 ≤ kf` hold for every `kf ≥ W498` (`hkbig_of_ge_W498`).
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub563Endpoint

/-- Fixed plug-in threshold for the sibling `WeightedAt` proof:
`W498 = ⌈exp (10^90)⌉₊`. Any threshold works for `endpoint498`
(the statement takes `∃ W, ∀ kf ≥ W, WeightedAt kf`); this concrete
`W498` is a sufficient choice, vastly above `115200 * C1^2 ≈ 2^104`. -/
noncomputable def W498 : ℕ :=
  ⌈Real.exp ((10 : ℝ) ^ 90)⌉₊

/-- `2 ≤ W498`, since `W498 ≥ exp (10^90) ≥ 10^90 + 1 ≥ 2`. -/
theorem two_le_W498 : 2 ≤ W498 := by
  have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 90 := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 90) := by
    have h := Real.add_one_le_exp ((10 : ℝ) ^ 90)
    linarith
  have h3 : (2 : ℝ) ≤ ((W498 : ℕ) : ℝ) := le_trans h2 (Nat.le_ceil _)
  exact_mod_cast h3

/-- `kf ≥ W498` implies `2 ≤ kf` (in fact `hkbig` below is far stronger). -/
theorem two_le_of_ge_W498 {kf : ℕ} (hkf : kf ≥ W498) : 2 ≤ kf :=
  le_trans two_le_W498 hkf

/-- **hkbig is automatic at `kf ≥ W498`**:
`115200 * ((2:ℝ)^36 * ((3:ℝ)/2)^13)^2 ≤ (kf:ℝ)`, the last conjunct of
`ThresholdData kf` (`TuranConflict.lean:11840`, with
`C1 = (2:ℝ)^36 * ((3:ℝ)/2)^13`). Numerically the left side is
`≈ 2^104.02` (`Sub501Ytransfer.lean:31-33`), while
`exp (10^90) ≤ (W498:ℝ) ≤ (kf:ℝ)`. Note that inside a `WeightedAt`
proof this bound is anyway supplied by the `ThresholdData`
antecedent (`hdata`); this lemma only records that the fixed
threshold `W498` also dominates it unconditionally. -/
theorem hkbig_of_ge_W498 {kf : ℕ} (hkf : kf ≥ W498) :
    (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (kf : ℝ) := by
  calc (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (10 : ℝ) ^ 90 := by norm_num
    _ ≤ (10 : ℝ) ^ 90 + 1 := by linarith
    _ ≤ Real.exp ((10 : ℝ) ^ 90) := Real.add_one_le_exp _
    _ ≤ ((⌈Real.exp ((10 : ℝ) ^ 90)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    _ = ((W498 : ℕ) : ℝ) := rfl
    _ ≤ (kf : ℝ) := by exact_mod_cast hkf

/-- **KM is unconditional** (re-export; the `C` here is the same `C`
fed to `Sub401Endpoint` inside Sub488's proofs). -/
theorem km498 :
    ∃ C : ℝ, 0 < C ∧ Sub302KmAssembly.KMInput230le265 C :=
  Sub412KMFinal.exists_KMInput412

/-- Counting input re-export: level 0 (`hp1`) from Sub412's KM plus
the eventual budget, levels `r ≥ 1` exactly `WeightedAt`
(`Sub488Sub201.lean:216-220`, via `Sub366Bridge.eventual_count`). -/
theorem counting498
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ K0 : ℕ, ∀ kf ≥ K0, Sub233Assembly.CountingInputProd233 kf :=
  Sub488Sub201.counting_of_km_weighted483 hW

/-- Interval-host bound, unconditional and *separate* from the
arbitrary-host chain (audit check: no `hW`, no KM):
`Sub201FinalG.final_lower_bound201` (`Sub201FinalG.lean:132-137`),
the `∃ N0` form of `final_lower_bound201_explicit` (ibid. 118-121). -/
theorem interval201_498 :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ) :=
  Sub201FinalG.final_lower_bound201

/-- **Integer hosts, exact Sub488 form**
(`Sub488Sub201.forall_int_host_bound483`, lines 229-235): verbatim
wrapper, `hW` its only hypothesis. -/
theorem endpoint498_int483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      Sub401Endpoint.B287 n
        ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
  Sub488Sub201.forall_int_host_bound483 hW

/-- **Real hosts, exact Sub488 form**
(`Sub488Sub201.forall_real_host_bound483`, lines 239-244). -/
theorem endpoint498_real483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ) :=
  Sub488Sub201.forall_real_host_bound483 hW

/-- **Integer minimiser, exact Sub488 form**: this is
`Sub488Sub201.g787_lower_bound483` (lines 249-254) verbatim, i.e.
`endpoint498 := g787_lower_bound483` at minimiser level. -/
theorem endpoint498_g787483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub488Sub201.g787_lower_bound483 hW

/-- **Real minimiser** (not named in Sub488; derived from the
real-host form by `Sub401Endpoint.B287_le_g787Real_of_forall287`,
`Sub401Endpoint.lean:183-190`, the `Nat.sInf_mem` attainment adapter).
No hypothesis beyond `hW`. -/
theorem endpoint498_g787Real483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := endpoint498_real483 hW
  exact ⟨N0, fun n hn =>
    Sub401Endpoint.B287_le_g787Real_of_forall287 (hN0 n hn)⟩

/-- **Bundled endpoint**: one threshold `N0` (the max of the three
Sub488 thresholds) for all four forms simultaneously. This is the
`endpoint498` deliverable; `hW` is its only hypothesis. -/
theorem endpoint498
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (∀ A : Finset ℤ, A.card = n →
        Sub401Endpoint.B287 n
          ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) ∧
      (∀ A : Finset ℝ, A.card = n →
        Sub401Endpoint.B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ)) ∧
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N1, h1⟩ := endpoint498_int483 hW
  obtain ⟨N2, h2⟩ := endpoint498_real483 hW
  obtain ⟨N3, h3⟩ := endpoint498_g787483 hW
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : n ≥ N1 :=
    le_trans (le_trans (le_max_left N1 N2) (le_max_left _ _)) hn
  have hn2 : n ≥ N2 :=
    le_trans (le_trans (le_max_right N1 N2) (le_max_left _ _)) hn
  have hn3 : n ≥ N3 := le_trans (le_max_right _ _) hn
  exact ⟨h1 n hn1, h2 n hn2, h3 n hn3,
    Sub401Endpoint.B287_le_g787Real_of_forall287 (h2 n hn2)⟩

/-- **Explicit-constant bundled endpoint**: `B287 n` unfolded to
`(1/204800) * (log n)^(14/13) * (log log n)^(-(22/13))`
(`Sub401Endpoint.B287_eq287` is `rfl`, `Sub401Endpoint.lean:89-93`),
the target shape of `Sub201FinalG.final_lower_bound201_explicit`
but for arbitrary hosts / both minimisers. -/
theorem endpoint498_explicit
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (∀ A : Finset ℤ, A.card = n →
        (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) ∧
      (∀ A : Finset ℝ, A.card = n →
        (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ)) ∧
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := endpoint498 hW
  refine ⟨N0, fun n hn => ?_⟩
  have hb := hN0 n hn
  simp only [Sub401Endpoint.B287_eq287] at hb
  exact hb

/-- **Plug-in interface (flexible form)**: `endpoint498` already
accepts any existential threshold. A sibling proof of
`∃ W, ∀ kf ≥ W, WeightedAt kf` plugs in directly. -/
theorem hW_of_ge_W498
    (hW498 : ∀ kf ≥ W498, Sub366Bridge.WeightedAt kf) :
    ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf :=
  ⟨W498, hW498⟩

/-- **Plug-in interface (fixed `W498` form)**: the exact statement
the sibling `sub498_weighted` file should prove is

`∀ kf ≥ Erdos787Analytic.Sub563Endpoint.W498, Sub366Bridge.WeightedAt kf`

(with `W498 = ⌈Real.exp ((10:ℝ)^90)⌉₊`); this wrapper converts it
to the bundled explicit endpoint. No upper bound on `kf` and no
relation to the KM constant `C` is required by `WeightedAt` or by
the endpoint (the budget threshold is absorbed by
`Sub366Bridge.eventual_count`, `Sub366Bridge.lean:181`). -/
theorem endpoint498_of_W498
    (hW498 : ∀ kf ≥ W498, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (∀ A : Finset ℤ, A.card = n →
        (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) ∧
      (∀ A : Finset ℝ, A.card = n →
        (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ)) ∧
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  endpoint498_explicit (hW_of_ge_W498 hW498)

end Erdos787Analytic.Sub563Endpoint

#print axioms Erdos787Analytic.Sub563Endpoint.two_le_W498
#print axioms Erdos787Analytic.Sub563Endpoint.two_le_of_ge_W498
#print axioms Erdos787Analytic.Sub563Endpoint.hkbig_of_ge_W498
#print axioms Erdos787Analytic.Sub563Endpoint.km498
#print axioms Erdos787Analytic.Sub563Endpoint.counting498
#print axioms Erdos787Analytic.Sub563Endpoint.interval201_498
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_int483
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_real483
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_g787483
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_g787Real483
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_explicit
#print axioms Erdos787Analytic.Sub563Endpoint.endpoint498_of_W498
