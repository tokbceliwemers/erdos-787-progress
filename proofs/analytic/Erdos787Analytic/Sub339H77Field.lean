import Erdos787Analytic.Sub323H77Weak
import Erdos787Analytic.Sub319SuccMinC
import Erdos787Analytic.Sub322KmRecord2

/-!
# Sub273: discharge of the `hProp77C269` field of Sub322 `KmInputs269`

Scratch only: `C:\Temp\opencode\sub273_h77field.lean` (+ report
`C:\Temp\opencode\sub273_h77field.md`). No edits to `proofs/`. Verify with
`lake env lean C:\Temp\opencode\sub273_h77field.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim field (Sub322KmRecord2.lean:216-225)

Single-cyclic ambient `ZMod Nmon`, rank `R` (any `R ≥ Γc.card`), containment
at the same `ρ0`, size with `2π` base and the loss **frozen at the initial
rank** `Γc.card`:

```
∀ {Nmon} [NeZero Nmon] {Γc} {R} {ρ0},
  Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
  0 ≤ ρ0 → ρ0 ≤ 1 →
  ∃ P a c L, P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
    P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
    (ρ0 / (2πR))^R · Nmon / 2^(Γc.card - 1) ≤ #P
```

Consumption: `step269` (Sub322:911-921) sets `h77 := h.hProp77C269` and
passes it as the second `∀`-argument to `h.hB3stage3` (whose field type,
Sub322:350-359, is verbatim the same statement); the conclusion of
`hB3stage3` (Sub322:371-378) is the record `sbound` clause.

## Verdict on the constant mismatch

The field does **not** demand the `4π`-with-`2` bound
`(ρ0/(4πR))^R·(2·Nmon)` of Sub323 `prop77Field4π810_proved`, nor the exact
bound `(ρ0/(2πR))^R·Nmon`. Writing `E` = exact bound, `D` = demanded bound,
`F` = 4π-with-2 bound at rank `R`:

* `E = 2^(R-1)·F` (Sub323 `exact_bound_eq_fourPi270`),
* `D = 2^(R-Γc.card)·F` (proved below, `demanded_eq_pow_mul_fourPi273`),
  hence `F ≤ D ≤ E` for `ρ0 ≥ 0`, with `F < D` strictly when
  `Γc.card < R`, `ρ0 > 0`, `Nmon > 0` (`fourPi2N_lt_demanded273`); the
  bound-level non-implication `fourPi2N_not_imply_demanded273` shows the
  Sub323 4π field alone does **not** yield `D` at padded ranks.
* At `R = Γc.card`, `D = F` exactly, and Sub323 alone discharges
  (`hProp77C269_of_fourPi_when_card_eq273`).
* In general `D` is verbatim Sub319 `prop77C269_fixed` (loss frozen at
  `2^(Γc.card-1)`), so the field is discharged unconditionally by
  `hProp77C269_proved273`, stronger than the 4π form at padded ranks.
  Conversely `D` implies the 4π field
  (`prop77Field4π810_of_demanded273`), which is the input shape of
  Sub323 `stage3_core4π270` / `exists_properProg_product4π270`.

`sbound` consumption (§4): under the enlarged constants of Sub323
`exponent_domination4π270` (`2·K63 ≤ C10`, `2 ≤ Cd2`), the record
left-hand side `N·2^{-E}` is `≤` the plain 4π bound by Sub323
`record_sbound_le4π270`, hence `≤ D ≤ #P` cyclically, and `≤ #P` also for
the CRT product progression of Sub323
`exists_properProg_product4π270` (rank `Γ'.card+1`, the inserted primitive
character; the transport loss `2^(Γc.card-1) ≤ 2^(Γ'.card)` is the single
`2π→4π` reshaping, Sub323 `transport_pow_loss_le270`). The enlarged
constants are a genuine remaining requirement for the `sbound` clause
with the 4π/demanded size (Sub323 `ge_one_budget_insufficient270`); they
are not needed for the `hProp77C269` field itself.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub319SuccMinC
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub323H77Weak

namespace Erdos787Analytic.Sub339H77Field

/-! ## §1. The Sub322 field, verbatim -/

/-- The `hProp77C269` field of Sub322 `KmInputs269`
(Sub322KmRecord2.lean:216-225), copied verbatim: single-cyclic ambient
`ZMod Nmon`, rank `R ≥ Γc.card`, containment at `ρ0`, `2π` size with loss
frozen at `2^(Γc.card-1)`. -/
def Prop77FieldC273 : Prop :=
  ∀ {Nmon : ℕ} [NeZero Nmon]
    {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
      (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) / (2 : ℝ) ^ (Γc.card - 1)
        ≤ (P.card : ℝ)

/-! ## §2. Constant bookkeeping: demanded vs 4π-with-2 vs exact -/

/-- **The mismatch, exactly**: demanded bound (loss frozen at `c-1`)
equals `2^(R-c)` times the Sub323 4π-with-2 bound at rank `R`
(`1 ≤ c ≤ R`). At `R = c` the factor is `1`. -/
theorem demanded_eq_pow_mul_fourPi273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hc1 : 1 ≤ c) (hcR : c ≤ R) :
    (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1)
      = (2 : ℝ) ^ (R - c)
        * ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) := by
  have hR1 : 1 ≤ R := le_trans hc1 hcR
  have heq := Sub323H77Weak.exact_bound_eq_fourPi270 (d := R) hR1
    (ρ := ρ) (N := N)
  have hpow : (2 : ℝ) ^ (R - 1) = (2 : ℝ) ^ (R - c) * (2 : ℝ) ^ (c - 1) := by
    rw [show R - 1 = (R - c) + (c - 1) by omega, pow_add]
  have hne : ((2 : ℝ) ^ (c - 1)) ≠ 0 := by positivity
  rw [div_eq_iff hne, heq, hpow]
  ring

/-- The 4π-with-2 bound is `≤` the demanded bound (`ρ ≥ 0`): the Sub323
field is weaker than the Sub322 field at padded ranks. -/
theorem fourPi2N_le_demanded273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hρ : 0 ≤ ρ) (hc1 : 1 ≤ c) (hcR : c ≤ R) :
    (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))
      ≤ (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1) := by
  have hFnn : (0 : ℝ) ≤ (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ)) := by
    apply mul_nonneg _ (by positivity)
    apply pow_nonneg
    apply div_nonneg hρ
    positivity
  have hfact : (1 : ℝ) ≤ (2 : ℝ) ^ (R - c) := one_le_pow₀ (by norm_num)
  rw [demanded_eq_pow_mul_fourPi273 hc1 hcR]
  calc (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))
      = 1 * ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) :=
        (one_mul _).symm
    _ ≤ (2 : ℝ) ^ (R - c)
        * ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hfact hFnn

/-- The plain 4π bound (factor 2 dropped, Sub323
`sbound_le_of_exponent_domination4π270` form) is also `≤` the demanded
bound. This is the form the record `sbound` left-hand side is dominated
by in §4. -/
theorem plain4π_le_demanded273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hρ : 0 ≤ ρ) (hc1 : 1 ≤ c) (hcR : c ≤ R) :
    (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (N : ℝ)
      ≤ (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1) := by
  have hbase : (0 : ℝ) ≤ (ρ / (4 * Real.pi * (R : ℝ))) ^ R :=
    pow_nonneg (div_nonneg hρ (by positivity)) _
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hle : (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (N : ℝ)
      ≤ (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hbase
  exact le_trans hle (fourPi2N_le_demanded273 hρ hc1 hcR)

/-- The demanded bound is `≤` the exact `2π` bound: it is strictly
intermediate between the 4π-with-2 bound and the exact bound when
`1 < c ≤ R` (cf. Sub319 `c_bound_lt_exact269` for the unfixed form). -/
theorem demanded_le_exact273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hρ : 0 ≤ ρ) (_hc1 : 1 ≤ c) (_hcR : c ≤ R) :
    (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1)
      ≤ (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) := by
  refine div_le_self ?_ (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num))
  exact mul_nonneg
    (pow_nonneg (div_nonneg hρ (by positivity)) _) (Nat.cast_nonneg _)

/-- Strictness at padded ranks: if `c < R`, `ρ > 0`, `N > 0`, the
demanded bound is **strictly larger** than the 4π-with-2 bound, by the
factor `2^(R-c) > 1`. -/
theorem fourPi2N_lt_demanded273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hc1 : 1 ≤ c) (hcR : c < R) (hρ : 0 < ρ) (hN : 0 < N) :
    (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))
      < (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1) := by
  have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 4 * Real.pi * (R : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hRposR
  have hFpos : (0 : ℝ)
      < (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ)) :=
    mul_pos (pow_pos (div_pos hρ hden) _) (mul_pos (by norm_num) hNR)
  have hfact : (1 : ℝ) < (2 : ℝ) ^ (R - c) :=
    one_lt_pow₀ (by norm_num) (by omega)
  rw [demanded_eq_pow_mul_fourPi273 hc1 hcR.le]
  calc (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))
      = 1 * ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) :=
        (one_mul _).symm
    _ < (2 : ℝ) ^ (R - c)
        * ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) :=
        mul_lt_mul_of_pos_right hfact hFpos

/-- Bound-level non-implication: the value `x =` 4π-with-2 bound
satisfies the Sub323 `prop77Field4π810_proved` size bound but violates
the demanded Sub322 bound at padded ranks. Hence Sub323 alone cannot
discharge the general field; the frozen-loss Sub319 theorem is needed
(and suffices, §3). -/
theorem fourPi2N_not_imply_demanded273 {c R : ℕ} {ρ : ℝ} {N : ℕ}
    (hc1 : 1 ≤ c) (hcR : c < R) (hρ : 0 < ρ) (hN : 0 < N) :
    ¬ ∀ x : ℝ,
      (ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ)) ≤ x →
      (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) / (2 : ℝ) ^ (c - 1) ≤ x := by
  intro h
  have hle := h ((ρ / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ))) le_rfl
  have hlt := fourPi2N_lt_demanded273 hc1 hcR hρ hN
  linarith

/-! ## §3. Discharge of the field -/

/-- **Discharge of `hProp77C269`**: the demanded statement is verbatim
Sub319 `prop77C269_fixed` (size loss frozen at `2^(Γc.card-1)` at every
padded rank `R ≥ Γc.card`), so the field holds unconditionally, clause
by clause with the same GAP: properness, containment at `ρ0`, positive
lengths, and the demanded size. -/
theorem hProp77C269_proved273 : Prop77FieldC273 := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  exact Sub319SuccMinC.prop77C269_fixed hΓcne hprim hcardle hρ0nn hρ1le

/-- The discharge in the field's own `∀`-form, ready to paste as the
value of the `hProp77C269` field of `KmInputs269` (record patch):
the type below is syntactically the Sub322 field type. -/
theorem hProp77C269_field273 : ∀ {Nmon : ℕ} [NeZero Nmon]
    {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
      (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) / (2 : ℝ) ^ (Γc.card - 1)
        ≤ (P.card : ℝ) :=
  hProp77C269_proved273

/-- Shape check: the `hProp77C269` projection of any Sub322 record has
exactly the type `Prop77FieldC273` discharged above. -/
theorem field_of_kmInputs269273 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs269 K63 Cprog Csize C10 Cd2 Cr Css) :
    Prop77FieldC273 :=
  h.hProp77C269

/-- Record patch: replace the `hProp77C269` field of any Sub322 record
by the discharged proof (all other fields unchanged). -/
theorem kmInputs269_patch273 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs269 K63 Cprog Csize C10 Cd2 Cr Css) :
    KmInputs269 K63 Cprog Csize C10 Cd2 Cr Css :=
  { h with hProp77C269 := hProp77C269_proved273 }

/-- The patched record's `hProp77C269` field, extracted in field shape:
applying the shape-check lemma to the patched record. -/
theorem kmInputs269_patch_field273 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs269 K63 Cprog Csize C10 Cd2 Cr Css) :
    Prop77FieldC273 :=
  field_of_kmInputs269273 (kmInputs269_patch273 h)

/-- The demanded field implies Sub323's 4π field (same GAP, weaker
size bound): this is the input shape consumed by Sub323
`stage3_core4π270` and `exists_properProg_product4π_of_field270` when a
`hB3stage3` discharger converts the record's `h77` argument. -/
theorem prop77Field4π810_of_demanded273 (h : Prop77FieldC273) :
    Sub323H77Weak.Prop77Field4π810 := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨P, a, steps, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    h hΓcne hprim hcardle hρ0nn hρ1le
  refine ⟨P, a, steps, L, hP, hproper, hsub, hLpos, ?_⟩
  refine le_trans ?_ hsize
  exact fourPi2N_le_demanded273 hρ0nn (Finset.card_pos.mpr hΓcne) hcardle

/-- Special case `R = Γc.card`: here demanded `=` 4π-with-2 bound, so
Sub323 `prop77Field4π810_proved` alone discharges the field. This
isolates exactly where the Sub323-only route breaks (`R > Γc.card`). -/
theorem hProp77C269_of_fourPi_when_card_eq273 :
    ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      Γc.card = R → 0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)
          / (2 : ℝ) ^ (Γc.card - 1) ≤ (P.card : ℝ) := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hcardeq hρ0nn hρ1le
  obtain ⟨P, a, steps, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    Sub323H77Weak.prop77Field4π810_proved hΓcne hprim hcardle hρ0nn hρ1le
  refine ⟨P, a, steps, L, hP, hproper, hsub, hLpos, ?_⟩
  have hc1 : 1 ≤ Γc.card := Finset.card_pos.mpr hΓcne
  rw [demanded_eq_pow_mul_fourPi273 hc1 hcardle,
    show R - Γc.card = 0 by omega]
  simpa using hsize

/-! ## §4. `sbound` consumption -/

/-- Record `sbound` left-hand side dominated by the **demanded** bound:
Sub323 `record_sbound_le4π270` (via `exponent_domination4π270`, enlarged
constants `2·K63 ≤ C10`, `2 ≤ Cd2`) bounds it by the plain 4π bound,
which is `≤` the demanded bound by `plain4π_le_demanded273`. -/
theorem sbound_le_demanded273 {C10 Cd2 Cr d0 ρ' : ℝ}
    {K63 : ℕ} {r' R c : ℕ} {Nn : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hc1 : 1 ≤ c) (hcR : c ≤ R)
    (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2) :
    (Nn : ℝ) * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (2 * Real.pi * (R : ℝ))) ^ R * (Nn : ℝ)
        / (2 : ℝ) ^ (c - 1) := by
  have hplain := Sub323H77Weak.record_sbound_le4π270 (ρ' := ρ') (R := R)
    (N := (Nn : ℝ)) hρ' hRpos (Nat.cast_nonneg _)
    (Sub323H77Weak.exponent_domination4π270 hd0 hC10 hCd2 hCr hR hρ' hRpos
      hlog)
  exact le_trans hplain (plain4π_le_demanded273 hρ'.le hc1 hcR)

/-- **Cyclic `sbound` consumption**: the GAP supplied by the discharged
field has `#P ≥` demanded bound `≥` record `sbound` left-hand side
(under the enlarged-constants exponent domination). This is the
`sbound ≤ #P` clause shape needed downstream of `hB3stage3`. -/
theorem exists_gap_sbound_le_card273 {C10 Cd2 Cr d0 : ℝ} {K63 r' : ℕ}
    (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    {Nmon : ℕ} [NeZero Nmon]
    {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ}
    (hΓcne : Γc.Nonempty) (hprim : ∃ γ ∈ Γc, addOrderOf γ = Nmon)
    (hcardle : Γc.card ≤ R) (hρpos : 0 < ρ0) (hρ1le : ρ0 ≤ 1)
    (hRbound : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ0) ≤ (d0 + 2) ^ 2) :
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
      (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)
        / (2 : ℝ) ^ (Γc.card - 1) ≤ (P.card : ℝ) ∧
      (Nmon : ℝ) * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
          + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  obtain ⟨P, a, steps, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    hProp77C269_proved273 hΓcne hprim hcardle hρpos.le hρ1le
  have hc1 : 1 ≤ Γc.card := Finset.card_pos.mpr hΓcne
  have hRpos : 0 < R := lt_of_lt_of_le (Finset.card_pos.mpr hΓcne) hcardle
  have hsb := sbound_le_demanded273 (c := Γc.card) (R := R) (Nn := Nmon)
    hρpos hRpos hc1 hcardle hd0 hC10 hCd2 hCr hRbound hlog
  exact ⟨P, a, steps, L, hP, hproper, hsub, hLpos, hsize, le_trans hsb hsize⟩

/-- **Product `sbound` consumption** (the `stage3_core268`/`stage3_core4π270`
site): the CRT product progression of Sub323
`exists_properProg_product4π270` (rank `R = Γ'.card + 1`, one inserted
primitive character) has `#P ≥` 4π-with-2 bound `≥` plain 4π bound `≥`
record `sbound` left-hand side at `N = ∏ Ns' i`, under the same enlarged
constants. -/
theorem exists_product_sbound_le_card273 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ' : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ' : ℝ}
    (hρnn : 0 ≤ ρ') (hρpos : 0 < ρ') (hρ1 : ρ' ≤ 1)
    {C10 Cd2 Cr d0 : ℝ} {K63 rrec : ℕ}
    (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hRbound : ((Γ'.card + 1 : ℕ) : ℝ)
      ≤ ((rrec : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * ((Γ'.card + 1 : ℕ) : ℝ) / ρ')
      ≤ (d0 + 2) ^ 2) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      IsProperProg262 P R ∧ P ⊆ bohrSet Γ' ρ' ∧ R = Γ'.card + 1 ∧
      (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * (2 * ((∏ i, Ns' i : ℕ) : ℝ))
        ≤ (P.card : ℝ) ∧
      ((∏ i, Ns' i : ℕ) : ℝ)
        * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
            + Cd2 * (d0 + 2) ^ 2 * ((rrec : ℝ) + 1)
            + Cr * ((rrec : ℝ) + 1) * Real.logb 2 ((rrec : ℝ) + 1)))
        ≤ (P.card : ℝ) := by
  obtain ⟨P, R, hprog, hsub, hReq, hsize⟩ :=
    Sub323H77Weak.exists_properProg_product4π270 hprime hinj hρnn hρ1
  subst hReq
  have hplain := Sub323H77Weak.record_sbound_le4π270 (ρ' := ρ')
    (R := Γ'.card + 1) (N := ((∏ i, Ns' i : ℕ) : ℝ)) hρpos
    (Nat.succ_pos _) (Nat.cast_nonneg _)
    (Sub323H77Weak.exponent_domination4π270 hd0 hC10 hCd2 hCr hRbound
      hρpos (Nat.succ_pos _) hlog)
  have hbase : (0 : ℝ)
      ≤ (ρ' / (4 * Real.pi * ((Γ'.card + 1 : ℕ) : ℝ))) ^ (Γ'.card + 1) :=
    pow_nonneg (div_nonneg hρnn (by positivity)) _
  have hNnn : (0 : ℝ) ≤ ((∏ i, Ns' i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hplain_le : (ρ' / (4 * Real.pi * ((Γ'.card + 1 : ℕ) : ℝ))) ^ (Γ'.card + 1)
        * ((∏ i, Ns' i : ℕ) : ℝ)
      ≤ (ρ' / (4 * Real.pi * ((Γ'.card + 1 : ℕ) : ℝ))) ^ (Γ'.card + 1)
        * (2 * ((∏ i, Ns' i : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hbase
  exact ⟨P, Γ'.card + 1, hprog, hsub, rfl, hsize,
    le_trans hplain (le_trans hplain_le hsize)⟩

end Erdos787Analytic.Sub339H77Field

#print axioms Erdos787Analytic.Sub339H77Field.demanded_eq_pow_mul_fourPi273
#print axioms Erdos787Analytic.Sub339H77Field.fourPi2N_lt_demanded273
#print axioms Erdos787Analytic.Sub339H77Field.hProp77C269_proved273
#print axioms Erdos787Analytic.Sub339H77Field.kmInputs269_patch_field273
#print axioms Erdos787Analytic.Sub339H77Field.prop77Field4π810_of_demanded273
#print axioms Erdos787Analytic.Sub339H77Field.sbound_le_demanded273
#print axioms Erdos787Analytic.Sub339H77Field.exists_gap_sbound_le_card273
#print axioms Erdos787Analytic.Sub339H77Field.exists_product_sbound_le_card273
