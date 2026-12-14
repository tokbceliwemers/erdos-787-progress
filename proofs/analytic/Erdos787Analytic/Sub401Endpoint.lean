import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub205Gdef
import Erdos787Analytic.Sub206RationalProj
import Erdos787Analytic.Sub200Close

/-!
# Sub287Endpoint: final endpoint glue (scratch only)

Written only to `C:\Temp\opencode\sub287_endpoint.lean`.
No file under `proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`
is edited. No `lake build` is run; verify with
`lake env lean C:\Temp\opencode\sub287_endpoint.lean` from `proofs\analytic`
(retry once on olean-sharing errors).

## What is proved here (pure glue, no new analysis)

Conditional only on `0 < C`, `KMInput230le265 C`
(`Erdos787Analytic.Sub302KmAssembly.KMInput230le265`, the corrected
`t.card ≤ M` form), and eventual `WeightedAt kf`
(`∃ W, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf`).
Neither input is discharged here.

* `B287 n := (1/204800) * (log n)^(14/13) * (log log n)^(-(22/13))`,
  verbatim Sub366's bound expression. Reconciliation: this is *exactly*
  Sub201's explicit shape (`final_lower_bound201_explicit`): same constant
  `1/204800`, same exponents `14/13` and `-(22/13)`. No mismatch and no
  further `eventually ≥` loss is needed (`B287_eq287` is `rfl`).
* `forall_int_host_bound287`: `∃ N0, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
  B287 n ≤ ↑(hostMaxOfHost200 A)`, via Sub366 `eventual_count` +
  `host_bound_intAtScale` + `Sub262AssemblyB.exists_thresholdB257`.
* `forall_real_host_bound287`: the real analogue with
  `Sub205Gdef.hostMaxReal`, via Sub366 `host_bound_realAtScale` and the
  defeq bridge `hostMaxReal205_eq206` below.
* `g787_lower_bound287` / `g787Real_lower_bound287`: the `g787`/`g787Real`
  (Sub205 minimiser) forms. Note on consumption forms, checked verbatim:
  Sub366 `integer_bound` is already in `g787` form (not `∀` hosts), and
  Sub205 `le_g787_of_forall` is `ℕ`-typed
  (`∀ A, A.card = n → B ≤ hostMaxOfHost200 A ⊢ B ≤ g787 n` for `B : ℕ`),
  while `B287` is real. So the real-cast adapter used here is `Nat.sInf_mem`
  attainment (`B287_le_g787_of_forall287`, `B287_le_g787Real_of_forall287`),
  the same pattern Sub366 uses internally; a literal-`ceil` version
  consuming `le_g787_of_forall`/`le_g787Real_of_forall` is also proved
  (`ceil_B287_le_g787287`, `ceil_B287_le_g787Real287`).
  Sub366 `real_bound` is only `∃ c > 0, …` at statement level (its proof
  instantiates `c = 1/204800`, see `g787Real_lower_boundAtScale_of_ge`);
  the `∀`-host route here recovers the explicit `c = 1/204800` form.
* Defeq glue (PROOF_STATUS §3 item 3), proved by `rfl`:
  `hostMaxReal205_eq206`, `hostMaxInt200_eq206` (and `…_gen206` variants).
  Both families are `powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
  a + b ∉ A)` and both maxima are `Finset.max'` of the image card finset,
  so the three definitions (`Sub200Close.hostMaxOfHost200`,
  `Sub205Gdef.hostMaxReal`, `Sub206RationalProj.hostMaxGen`/
  `hostMaxReal`/`hostMaxInt`) agree definitionally.
  With the glue, Sub206's unconditional projection is also consumed in
  Sub205 form: `bound_le_hostMaxReal205_uncond287` (with the `(n-1)/2`
  sign loss that Sub206 alone carries; Sub366's real-at-scale theorem
  absorbs that loss via `f_ratio233`, giving the full-`n` `B287` form).
* Attainment: `exists_large_sumFree287` (integer hosts) and
  `exists_large_sumFreeReal287` (real hosts): some `S ⊆ A` with the
  distinct-pair predicate `∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A` and
  `B287 n ≤ ↑S.card`, from `max'` attainment
  (`Sub200Close.exists_card_eq_hostMaxOfHost200` /
  `Sub206RationalProj.exists_card_eq_hostMaxGen`).

## Sum-free convention caveat

Every `sum-free` here is the tree's distinct-pair convention:
`∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A`. Pairs `a = b` are allowed
(`a + a ∈ A` is permitted). Equivalence to any convention also forbidding
`x + x = z` is not proved anywhere in this file.

## Final existential-`C` forms

`g787_of_KM_and_weighted287`, `g787Real_of_KM_and_weighted287`, and the
combined `g787_and_g787Real_of_KM_and_weighted287` take
`(∃ C, 0 < C ∧ KMInput230le265 C)` and `(∃ W, ∀ kf ≥ W, WeightedAt kf)`.
-/

namespace Erdos787Analytic.Sub401Endpoint

/-- **The Sub366 bound, verbatim**: `(1/204800) * (log n)^(14/13) *
(log log n)^(-(22/13))`. This is also exactly Sub201's explicit bound
expression (`final_lower_bound201_explicit`). -/
noncomputable def B287 (n : ℕ) : ℝ :=
  (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
    * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)

/-- `B287` is definitionally the Sub201/Sub366 expression; no loss. -/
theorem B287_eq287 (n : ℕ) :
    B287 n =
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ) :=
  rfl

/-- `n ≥ ⌈exp t⌉₊` implies `t ≤ log n` (Sub233 pattern). -/
theorem log_ge_of_ge_ceil_exp287 {t : ℝ} {n : ℕ}
    (hn : ⌈Real.exp t⌉₊ ≤ n) : t ≤ Real.log (n : ℝ) := by
  have hnR : Real.exp t ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h := Real.log_le_log (Real.exp_pos t) hnR
  rwa [Real.log_exp] at h

/-! ## Defeq glue between Sub205 / Sub200 / Sub206 host maxima -/

/-- Sub205 real host maximum = Sub206 real host maximum, by `rfl`:
both are `Finset.max'` of the cards of `powerset.filter` families with
the same distinct-pair predicate (PROOF_STATUS §3 item 3, discharged). -/
theorem hostMaxReal205_eq206 (A : Finset ℝ) :
    Sub205Gdef.hostMaxReal A = Sub206RationalProj.hostMaxReal A :=
  rfl

/-- Sub205 real host maximum = Sub206 generic host maximum, by `rfl`. -/
theorem hostMaxReal205_eq_gen206 (A : Finset ℝ) :
    Sub205Gdef.hostMaxReal A = Sub206RationalProj.hostMaxGen A :=
  rfl

/-- Sub200 integer host maximum = Sub206 integer host maximum, by `rfl`. -/
theorem hostMaxInt200_eq206 (A : Finset ℤ) :
    Erdos787Analytic.Sub200Close.hostMaxOfHost200 A
      = Sub206RationalProj.hostMaxInt A :=
  rfl

/-- Sub200 integer host maximum = Sub206 generic host maximum, by `rfl`. -/
theorem hostMaxInt200_eq_gen206 (A : Finset ℤ) :
    Erdos787Analytic.Sub200Close.hostMaxOfHost200 A
      = Sub206RationalProj.hostMaxGen A :=
  rfl

/-- Sub206's unconditional real→integer projection, transported to the
Sub205 `hostMaxReal` form via the defeq glue. Carries Sub206's own
`(A.card - 1) / 2` sign-reduction loss (a `ℕ`-bound statement); contrast
`forall_real_host_bound287` below, where Sub366 absorbs the loss and
gives the full-`n` bound `B287 n`. -/
theorem bound_le_hostMaxReal205_uncond287 {bound : ℕ → ℕ}
    (hmono : Monotone bound)
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m →
      bound m ≤ Erdos787Analytic.Sub200Close.hostMaxOfHost200 B)
    (A : Finset ℝ) :
    bound ((A.card - 1) / 2) ≤ Sub205Gdef.hostMaxReal A
      ∧ bound (max (Sub206RationalProj.posPart206 A).card
          (Sub206RationalProj.negPart206 A).card)
        ≤ Sub205Gdef.hostMaxReal A := by
  have hint206 : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m →
      bound m ≤ Sub206RationalProj.hostMaxInt B := by
    intro m B hB
    rw [← hostMaxInt200_eq206 B]
    exact hint m B hB
  have h := Sub206RationalProj.bound_le_hostMaxReal_uncond206 hmono hint206 A
  rwa [← hostMaxReal205_eq206 A] at h

/-- Positive-host form of the Sub206 projection in Sub205 dress
(no sign loss for positive real hosts, `ℕ`-bound form). -/
theorem bound_le_hostMaxReal205_of_positive287 {bound : ℕ → ℕ}
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m →
      bound m ≤ Erdos787Analytic.Sub200Close.hostMaxOfHost200 B)
    {P : Finset ℝ} (hpos : ∀ a ∈ P, 0 < a) :
    bound P.card ≤ Sub205Gdef.hostMaxReal P := by
  have hint206 : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m →
      bound m ≤ Sub206RationalProj.hostMaxInt B := by
    intro m B hB
    rw [← hostMaxInt200_eq206 B]
    exact hint m B hB
  have h := Sub206RationalProj.bound_le_hostMaxReal_of_positive_uncond206
    hint206 hpos
  rwa [← hostMaxReal205_eq206 P] at h

/-! ## Real-cast `sInf` adapters (the `B287`-consumption form of Sub205) -/

/-- Real-cast bridge: a real bound valid at *every* integer host of card
`n` is `≤ ↑(g787 n)`. (Sub205 `le_g787_of_forall` is the `ℕ`-typed
analogue with `B : ℕ`; for real `B287 n` the minimiser-attainment form
`Nat.sInf_mem` is used, as in Sub366.) -/
theorem B287_le_g787_of_forall287 {n : ℕ}
    (h : ∀ A : Finset ℤ, A.card = n →
      B287 n ≤ ((Erdos787Analytic.Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) :
    B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨A, hAcard, hAeq⟩ :=
    Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
  have hb := h A hAcard
  rwa [hAeq] at hb

/-- Real-host analogue of `B287_le_g787_of_forall287`. -/
theorem B287_le_g787Real_of_forall287 {n : ℕ}
    (h : ∀ A : Finset ℝ, A.card = n →
      B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ)) :
    B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨A, hAcard, hAeq⟩ :=
    Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
  have hb := h A hAcard
  rwa [hAeq] at hb

/-! ## `∀`-host forms (the input Sub205's bridges consume) -/

/-- **Every integer host**: `B287 n ≤ ↑(hostMaxOfHost200 A)` for all
`A` of card `n`, eventually in `n`. Via Sub366 `eventual_count`
(`KMInput230le265 C` + eventual `WeightedAt` only) and
`host_bound_intAtScale` at the `Sub262AssemblyB` threshold. -/
theorem forall_int_host_bound287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      B287 n ≤ ((Erdos787Analytic.Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨K0, hU⟩ :=
    Erdos787Analytic.Sub366Bridge.eventual_count hC hKM hW
  obtain ⟨X0, hX0⟩ :=
    Erdos787Analytic.Sub262AssemblyB.exists_thresholdB257 K0
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, fun n hn A hAcard => ?_⟩
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) := log_ge_of_ge_ceil_exp287 hn
  have hb := Erdos787Analytic.Sub366Bridge.host_bound_intAtScale hU hX0
    (A := A) (by rw [hAcard]; exact hlogn)
  rw [hAcard] at hb
  exact hb

/-- **Every real host**: `B287 n ≤ ↑(hostMaxReal A)` (Sub205 form) for all
real `A` of card `n`, eventually in `n`. Via Sub366
`host_bound_realAtScale` (whose conclusion is in Sub206 `hostMaxReal`
form) rewritten by the defeq glue `hostMaxReal205_eq206`. -/
theorem forall_real_host_bound287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ) := by
  obtain ⟨K0, hU⟩ :=
    Erdos787Analytic.Sub366Bridge.eventual_count hC hKM hW
  obtain ⟨X0, hX0⟩ :=
    Erdos787Analytic.Sub262AssemblyB.exists_thresholdB257 K0
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, fun n hn A hAcard => ?_⟩
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) := log_ge_of_ge_ceil_exp287 hn
  have hb := Erdos787Analytic.Sub366Bridge.host_bound_realAtScale hU hX0
    (A := A) (by rw [hAcard]; exact hlogn)
  rw [hAcard, ← hostMaxReal205_eq206 A] at hb
  exact hb

/-! ## Main endpoint theorems -/

/-- **Integer endpoint**: `(KMInput230le265 C) + (∃ W, ∀ kf ≥ W, WeightedAt kf)
⇒ ∃ N0, ∀ n ≥ N0, B287 n ≤ ↑(g787 n)` (`g787` = Sub205 integer minimiser). -/
theorem g787_lower_bound287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := forall_int_host_bound287 hC hKM hW
  exact ⟨N0, fun n hn => B287_le_g787_of_forall287 (hN0 n hn)⟩

/-- **Real endpoint**: same hypotheses `⇒ ∃ N0, ∀ n ≥ N0,
B287 n ≤ ↑(g787Real n)` (`g787Real` = Sub205 real minimiser), with the
explicit constant `1/204800` (not merely Sub366 `real_bound`'s
statement-level `∃ c > 0`). -/
theorem g787Real_lower_bound287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := forall_real_host_bound287 hC hKM hW
  exact ⟨N0, fun n hn => B287_le_g787Real_of_forall287 (hN0 n hn)⟩

/-- Cross-check: Sub366 `integer_bound` already has exactly this
conclusion (`B287` unfolded); the `∀`-host route above reproves it and
additionally yields the per-host and attainment forms. -/
theorem g787_lower_bound287_via366 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Erdos787Analytic.Sub366Bridge.integer_bound hC hKM hW

/-- Cross-check: Sub366 `real_bound` in its statement-level `∃ c > 0`
form (the explicit `c = 1/204800` refinement is `g787Real_lower_bound287`
above / Sub366 `g787Real_lower_boundAtScale_of_ge`). -/
theorem g787Real_bound287_cform {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  Erdos787Analytic.Sub366Bridge.real_bound hC hKM hW

/-- Literal `ℕ`-typed consumption of Sub205 `le_g787_of_forall`:
`⌈B287 n⌉₊ ≤ g787 n` eventually. -/
theorem ceil_B287_le_g787287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ⌈B287 n⌉₊ ≤ Sub205Gdef.g787 n := by
  obtain ⟨N0, hN0⟩ := forall_int_host_bound287 hC hKM hW
  refine ⟨N0, fun n hn => ?_⟩
  apply Sub205Gdef.le_g787_of_forall
  intro A hAcard
  rw [Nat.ceil_le]
  exact hN0 n hn A hAcard

/-- Literal `ℕ`-typed consumption of Sub205 `le_g787Real_of_forall`. -/
theorem ceil_B287_le_g787Real287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ⌈B287 n⌉₊ ≤ Sub205Gdef.g787Real n := by
  obtain ⟨N0, hN0⟩ := forall_real_host_bound287 hC hKM hW
  refine ⟨N0, fun n hn => ?_⟩
  apply Sub205Gdef.le_g787Real_of_forall
  intro A hAcard
  rw [Nat.ceil_le]
  exact hN0 n hn A hAcard

/-! ## Ω-form corollaries (explicit eventual inequalities) -/

/-- Ω-form, integer: eventually
`(1/204800)(log n)^(14/13)(log log n)^(-22/13) ≤ ↑(g787 n)`.
No constant/exponent loss relative to `B287` (`B287_eq287` is `rfl`). -/
theorem omega_g787287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := g787_lower_bound287 hC hKM hW
  exact Filter.eventually_atTop.mpr ⟨N0, fun n hn => hN0 n hn⟩

/-- Ω-form, real: eventually
`(1/204800)(log n)^(14/13)(log log n)^(-22/13) ≤ ↑(g787Real n)`. -/
theorem omega_g787Real287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := g787Real_lower_bound287 hC hKM hW
  exact Filter.eventually_atTop.mpr ⟨N0, fun n hn => hN0 n hn⟩

/-! ## Attainment forms -/

/-- **Attainment, integer hosts**: every integer host `A` of card `n`
(large `n`) contains `S ⊆ A`, distinct-pair sum-free w.r.t. `A`, with
`B287 n ≤ ↑S.card`. From `max'` attainment
(`Sub200Close.exists_card_eq_hostMaxOfHost200`). -/
theorem exists_large_sumFree287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      ∃ S : Finset ℤ, S ⊆ A
        ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A)
        ∧ B287 n ≤ ((S.card : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := forall_int_host_bound287 hC hKM hW
  refine ⟨N0, fun n hn A hAcard => ?_⟩
  obtain ⟨S, hsub, hfree, hcard⟩ :=
    Erdos787Analytic.Sub200Close.exists_card_eq_hostMaxOfHost200 A
  refine ⟨S, hsub, hfree, ?_⟩
  have hb := hN0 n hn A hAcard
  rw [hcard]
  exact hb

/-- **Attainment, real hosts**: every real host `A` of card `n`
(large `n`) contains `S ⊆ A`, distinct-pair sum-free w.r.t. `A`, with
`B287 n ≤ ↑S.card`. From `max'` attainment in Sub206 generic form,
transported to Sub205 `hostMaxReal` by the defeq glue. -/
theorem exists_large_sumFreeReal287 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      ∃ S : Finset ℝ, S ⊆ A
        ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A)
        ∧ B287 n ≤ ((S.card : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := forall_real_host_bound287 hC hKM hW
  refine ⟨N0, fun n hn A hAcard => ?_⟩
  obtain ⟨S, hsub, hfree, hcard⟩ :=
    Sub206RationalProj.exists_card_eq_hostMaxGen A
  refine ⟨S, hsub, hfree, ?_⟩
  have hb := hN0 n hn A hAcard
  rw [hostMaxReal205_eq_gen206 A] at hb
  rw [hcard]
  exact hb

/-! ## Final existential-`C` forms -/

/-- **Final integer form**: `(∃ C > 0, KMInput230le265 C) →
(∃ W, ∀ kf ≥ W, WeightedAt kf) → ∃ N0, ∀ n ≥ N0, B287 n ≤ ↑(g787 n)`. -/
theorem g787_of_KM_and_weighted287
    (hKMex : ∃ C : ℝ, 0 < C
      ∧ Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := hKMex
  exact g787_lower_bound287 hC hKM hW

/-- **Final real form**: existential-`C` version of
`g787Real_lower_bound287`. -/
theorem g787Real_of_KM_and_weighted287
    (hKMex : ∃ C : ℝ, 0 < C
      ∧ Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := hKMex
  exact g787Real_lower_bound287 hC hKM hW

/-- **Combined final form**: one `N0` for both minimisers. -/
theorem g787_and_g787Real_of_KM_and_weighted287
    (hKMex : ∃ C : ℝ, 0 < C
      ∧ Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C)
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Erdos787Analytic.Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := hKMex
  obtain ⟨N1, hN1⟩ := g787_lower_bound287 hC hKM hW
  obtain ⟨N2, hN2⟩ := g787Real_lower_bound287 hC hKM hW
  refine ⟨max N1 N2, fun n hn => ⟨hN1 n ((le_max_left _ _).trans hn),
    hN2 n ((le_max_right _ _).trans hn)⟩⟩

end Erdos787Analytic.Sub401Endpoint

#print axioms Erdos787Analytic.Sub401Endpoint.B287_eq287
#print axioms Erdos787Analytic.Sub401Endpoint.hostMaxReal205_eq206
#print axioms Erdos787Analytic.Sub401Endpoint.hostMaxInt200_eq206
#print axioms Erdos787Analytic.Sub401Endpoint.bound_le_hostMaxReal205_uncond287
#print axioms Erdos787Analytic.Sub401Endpoint.forall_int_host_bound287
#print axioms Erdos787Analytic.Sub401Endpoint.forall_real_host_bound287
#print axioms Erdos787Analytic.Sub401Endpoint.g787_lower_bound287
#print axioms Erdos787Analytic.Sub401Endpoint.g787Real_lower_bound287
#print axioms Erdos787Analytic.Sub401Endpoint.g787_lower_bound287_via366
#print axioms Erdos787Analytic.Sub401Endpoint.ceil_B287_le_g787287
#print axioms Erdos787Analytic.Sub401Endpoint.ceil_B287_le_g787Real287
#print axioms Erdos787Analytic.Sub401Endpoint.omega_g787287
#print axioms Erdos787Analytic.Sub401Endpoint.omega_g787Real287
#print axioms Erdos787Analytic.Sub401Endpoint.exists_large_sumFree287
#print axioms Erdos787Analytic.Sub401Endpoint.exists_large_sumFreeReal287
#print axioms Erdos787Analytic.Sub401Endpoint.g787_of_KM_and_weighted287
#print axioms Erdos787Analytic.Sub401Endpoint.g787Real_of_KM_and_weighted287
#print axioms Erdos787Analytic.Sub401Endpoint.g787_and_g787Real_of_KM_and_weighted287
