import Erdos787Analytic.Sub319SuccMinC
import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub316B3

/-!
# Sub270: weaken the three exact-h77 sites to 4π-form

Scratch only: `C:\Temp\opencode\sub270_h77weak.lean` (+ report
`C:\Temp\opencode\sub270_h77weak.md`). No edits to `proofs/`, no `sorry`.
Namespace `Erdos787Analytic.Sub323H77Weak`.

Contents:
* §1 Structural 4π analogue of Sub294 `Prop77Gap810`:
  `ProdDirichlet4π270`, `OneStep4π270`, `Prop77Gap4π810`, with size
  `(ρ/(4πR))^R · (2N)` (the factor 2 is the retained `c_bound_eq269`
  factor: C-bound at rank `R` equals `2·(ρ/(4πR))^R·N`), and the
  implication `prop77_of_gap4π810` (mirrors Sub294 `prop77_of_gap810`).
* §2 The field actually consumed at the three sites (Sub302
  `hB3stage3` 2nd ∀-arg :302-310; Sub312 bridge `h77` :720-728;
  Sub316 `h77` :878-886): `Prop77Field4π810`, discharged
  unconditionally (`prop77Field4π810_proved`) from Sub319
  `prop77C269` + `c_bound_eq269`. Dropping the factor 2 gives
  Sub319 `Prop77Field4π269` verbatim (`prop77Field4π269_of_810`).
* §3 Loss accounting vs exact 2π (`exact_bound_eq_fourPi270`,
  `fourPi2N_le_exact270`, transport `2^(Γc.card-1) ≤ 2^(Γ'.card)`)
  and the prefix one-step discharge `onestep4π_of_succMinC270`
  (the only one-step form successive minima give; the ∀-GAP
  structural form remains a hypothesis, exactly as in Sub294/Sub297).
* §4 Product transport `exists_properProg_product4π_of_field270`
  (Sub312 `exists_properProg_product267` proof with the weakened
  `h77`) and unconditional `exists_properProg_product4π270`.
* §5 `sbound` reproof with 4π size: `record_sbound_le4π270`,
  `logb2_fourPi_eq270` (loss exactly `+R` bits), strengthened
  `exponent_domination4π270` / `sbound_le_of_exponent_domination4π270`
  (constants `2·K63 ≤ C10`, `2 ≤ Cd2`, obtainable from Sub316
  `exists_kmInputs268_ge268`; `ge_one_budget_insufficient270` shows
  `1 ≤ C10, Cd2, Cr` alone do not suffice), enlarged-constants
  corollary `exists_kmInputs268_strong270`, iteration bookkeeping
  `iterated_extra_loss270` / `extra_total_le270`, and the patched
  stage-3 core `stage3_core4π270`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub289Km77
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub319SuccMinC
open scoped Function

namespace Erdos787Analytic.Sub323H77Weak

/-! ## §1. Structural 4π analogue of Sub294 `Prop77Gap810` -/

/-- 4π analogue of Sub289 `ProdDirichlet263`, retaining the factor 2
from `Sub319SuccMinC.c_bound_eq269`: size `(ρ/(4πr))^r · (2N)`. -/
def ProdDirichlet4π270 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) : Prop :=
  ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
    (∀ i, 0 < L i)
      ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
      ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
      ∧ (ρ / (4 * Real.pi * (r : ℝ))) ^ r * (2 * (N : ℝ)) ≤ ∏ i, (L i : ℝ)

/-- 4π analogue of Sub289 `OneStep263`, retaining the factor 2. -/
def OneStep4π270 {N r : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρa ρb ρ : ℝ) (c : Fin r → ZMod N) (L : Fin r → ℕ) : Prop :=
  ∃ (y : ZMod N) (L' : ℕ), 0 < L' ∧ Sep263 c L y L' ∧
    (∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) ∧ ρa + ρb ≤ ρ ∧
    (ρ / (4 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (2 * (N : ℝ)) ≤
      (∏ i, (L i : ℝ)) * (L' : ℝ)

/-- **4π analogue of Sub294 `Prop77Gap810`** (Sub294Km810.lean:503-509):
rank-1 4π product base at `σ 1` and the 4π one-step at every rank,
for every GAP. This structural ∀-GAP form is *not* discharged here
(same flaw as the exact version, Sub297OneStep.lean:35-39); §3 gives
the prefix one-step that successive minima do give. What Sub302 /
Sub312 / Sub316 consume is the field form of §2. -/
def Prop77Gap4π810 {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (σ σb : ℕ → ℝ) : Prop :=
  ProdDirichlet4π270 (N := N) (r := 1) Γ (σ 1)
    ∧ ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStep4π270 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L

/-- Induction step `r → r+1` for the 4π form (proof as Sub289
`prodDirichlet_succ263`). -/
theorem prodDirichlet4π_succ270 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    {c : Fin r → ZMod N} {y : ZMod N} {L : Fin r → ℕ} {L' : ℕ}
    (hLpos : ∀ i, 0 < L i)
    (hinj : Set.InjOn (gapEval262 c) ↑(gapBox262 L))
    (hcont : ∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa)
    (hL'pos : 0 < L') (hsep : Sep263 c L y L')
    (hy : ∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) (hρ : ρa + ρb ≤ ρ)
    (hnum : (ρ / (4 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1)
        * (2 * (N : ℝ)) ≤ (∏ i, (L i : ℝ)) * (L' : ℝ)) :
    ProdDirichlet4π270 (N := N) (r := r + 1) Γ ρ := by
  refine ⟨Fin.snoc c y, Fin.snoc L L', ?_, injOn_snoc263 hinj hsep,
    gapEval_snoc_mem_bohr263 hρ hcont hy, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hL'pos
    · intro i
      simpa [Fin.snoc_castSucc] using hLpos i
  · rw [prod_snoc263]
    exact hnum

/-- Packaged 4π induction step (as Sub289 `prodDirichlet_succ_of_onestep263`). -/
theorem prodDirichlet4π_succ_of_onestep270 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    (hProd : ProdDirichlet4π270 (N := N) (r := r) Γ ρa)
    (hstep : ∀ (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa) →
      OneStep4π270 (N := N) (r := r) Γ ρa ρb ρ c L) :
    ProdDirichlet4π270 (N := N) (r := r + 1) Γ ρ := by
  obtain ⟨c, L, hLpos, hinj, hcont, _hprod⟩ := hProd
  obtain ⟨y, L', hL'pos, hsep, hy, hρ, hnum⟩ := hstep c L hLpos hinj hcont
  exact prodDirichlet4π_succ270 hLpos hinj hcont hL'pos hsep hy hρ hnum

/-- 4π iterate from the structural hypotheses (as Sub289
`prodDirichlet_iterate263`; no target monotonicity is needed). -/
theorem prodDirichlet4π_iterate270 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ σb : ℕ → ℝ}
    (hbase : ProdDirichlet4π270 (N := N) (r := 1) Γ (σ 1))
    (hstep : ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStep4π270 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L) :
    ∀ r, 1 ≤ r → ProdDirichlet4π270 (N := N) (r := r) Γ (σ r) := by
  have key : ∀ k, ProdDirichlet4π270 (N := N) (r := 1 + k) Γ (σ (1 + k)) := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
        have h := prodDirichlet4π_succ_of_onestep270 ih
          (fun c L hp hi hc => hstep (1 + k) c L hp hi hc)
        have e : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [e]
        exact h
  intro r hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  rw [hk]
  exact key k

/-- Prop 7.7 conclusion from 4π-ProdDirichlet (proof as Sub319
`prop77C_of_prodDirichletC269`). -/
theorem prop77_of_prodDirichlet4π270 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hDir : ProdDirichlet4π270 (N := N) (r := r) Γ ρ) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin r → ZMod N) (L : Fin r → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (ρ / (4 * Real.pi * (r : ℝ))) ^ r * (2 * (N : ℝ)) ≤ (P.card : ℝ) := by
  classical
  obtain ⟨c, L, hLpos, hInj, hcont, hprod⟩ := hDir
  have hproper : IsProperGap262 (0 : ZMod N) c L := by
    simpa [IsProperGap262] using hInj
  have hsubset : gapSet262 (0 : ZMod N) c L ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_gapSet262.mp hy
    have hxbox : x ∈ gapBox262 L := mem_gapBox262.mpr hx
    rw [← hxy]
    simpa using hcont x hxbox
  have hcardR : ((gapSet262 (0 : ZMod N) c L).card : ℝ) = ∏ i, (L i : ℝ) := by
    rw [card_gapSet262 hproper]
    push_cast
    rfl
  exact ⟨gapSet262 0 c L, 0, c, L, rfl, hproper, hsubset, hLpos,
    hcardR ▸ hprod⟩

/-- **4π analogue of Sub294 `prop77_of_gap810`**: the structural
hypothesis gives, at every `R ≥ 1`, a proper rank-`R` GAP in
`Bohr(Γ, σ R)` of size `≥ (σ R/(4πR))^R · (2N)`. -/
theorem prop77_of_gap4π810 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ σb : ℕ → ℝ}
    (hgap : Prop77Gap4π810 Γ σ σb) :
    ∀ R, 1 ≤ R →
      ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin R → ZMod N) (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ (σ R) ∧
        (∀ i, 0 < L i) ∧
        (σ R / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (N : ℝ)) ≤ (P.card : ℝ) :=
  fun R hR => prop77_of_prodDirichlet4π270
    (prodDirichlet4π_iterate270 hgap.1 hgap.2 R hR)

/-! ## §2. The consumed field, weakened to 4π, and its discharge -/

/-- The Sub302 `h77` field shape (Sub302KmAssembly.lean:302-310, also
Sub312Bridges.lean:720-728 and Sub316B3.lean:878-886) with `4π` for
`2π` and the factor `2` retained: size
`(ρ0/(4πR))^R · (2·Nmon) ≤ #P`, containment still at `ρ0`. -/
def Prop77Field4π810 : Prop :=
  ∀ {Nmon : ℕ} [NeZero Nmon] {Γc : Finset (AddChar (ZMod Nmon) ℂ)}
    {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon)
      (c : Fin R → ZMod Nmon) (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (Nmon : ℝ))
        ≤ (P.card : ℝ)

/-- **Discharge of the weakened field**: from Sub319 `prop77C269`
(C-form, denominator `2^(R-1)`) via `c_bound_eq269`, which identifies
the C-bound at rank `R` with `2·(ρ0/(4πR))^R·Nmon` exactly. -/
theorem prop77Field4π810_proved : Prop77Field4π810 := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨P, a, c, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    Sub319SuccMinC.prop77C269 hΓcne hprim hcardle hρ0nn hρ1le
  have hR1 : 1 ≤ R := le_trans (Finset.card_pos.mpr hΓcne) hcardle
  have heq := Sub319SuccMinC.c_bound_eq269 (d := R) hR1 (ρ := ρ0) (N := Nmon)
  refine ⟨P, a, c, L, hP, hproper, hsub, hLpos, ?_⟩
  rw [heq] at hsize
  have hring : (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (Nmon : ℝ))
      = 2 * ((ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)) := by ring
  rw [hring]
  exact hsize

/-- Dropping the retained factor 2 gives Sub319 `Prop77Field4π269`
verbatim (Sub319SuccMinC.lean:687-696): size
`(ρ0/(4πR))^R · Nmon ≤ #P`. -/
theorem prop77Field4π269_of_810 (h : Prop77Field4π810) :
    Sub319SuccMinC.Prop77Field4π269 := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨P, a, c, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    h hΓcne hprim hcardle hρ0nn hρ1le
  refine ⟨P, a, c, L, hP, hproper, hsub, hLpos, ?_⟩
  have hbase : (0 : ℝ) ≤ (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R := by
    apply pow_nonneg
    apply div_nonneg hρ0nn
    positivity
  have hle : (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)
      ≤ (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (Nmon : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hbase
    have hNnn : (0 : ℝ) ≤ (Nmon : ℝ) := Nat.cast_nonneg _
    linarith
  exact le_trans hle hsize

/-- The verbatim Sub319 4π field, reproved. -/
theorem prop77Field4π269_reproved : Sub319SuccMinC.Prop77Field4π269 :=
  prop77Field4π269_of_810 prop77Field4π810_proved

/-! ## §3. Loss accounting and the prefix one-step -/

/-- Exact 2π bound = `2^(R-1)` × 4π-with-factor-2 bound: the C-loss
`2^(R-1)` *is* the `2π → 4π` reshaping, not an additional loss. -/
theorem exact_bound_eq_fourPi270 {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} {N : ℕ} :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)
      = (2 : ℝ) ^ (d - 1)
        * ((ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ))) := by
  have heq := Sub319SuccMinC.c_bound_eq269 (d := d) hd (ρ := ρ) (N := N)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have heq2 : (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)
      = (2 * ((ρ / (4 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)))
        * (2 : ℝ) ^ (d - 1) := (div_eq_iff hpos.ne').mp heq
  rw [heq2]
  ring

/-- The 4π-with-factor-2 bound is `≤` the exact bound (`ρ ≥ 0`):
log₂-loss vs exact at rank `R` is exactly `R-1` bits. -/
theorem fourPi2N_le_exact270 {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {N : ℕ} :
    (ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ))
      ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) := by
  have hnn : (0 : ℝ) ≤ (ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ)) := by
    apply mul_nonneg _ (by positivity)
    apply pow_nonneg
    apply div_nonneg hρ
    positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℕ) := by simp
      _ ≤ (2 : ℝ) ^ (d - 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
  rw [exact_bound_eq_fourPi270 hd]
  calc (ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ))
      = 1 * ((ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ))) :=
        (one_mul _).symm
    _ ≤ (2 : ℝ) ^ (d - 1)
        * ((ρ / (4 * Real.pi * (d : ℝ))) ^ d * (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 hnn

/-- Transport rank loss: `Γc.card ≤ Γ'.card + 1` (Sub312 CRT insert)
gives `Γc.card - 1 ≤ Γ'.card`, i.e. C-loss `2^(Γc.card-1) ≤ 2^(Γ'.card)`. -/
theorem transport_pow_loss_le270 {Γc_card Γ'_card : ℕ}
    (h : Γc_card ≤ Γ'_card + 1) :
    (2 : ℝ) ^ (Γc_card - 1) ≤ (2 : ℝ) ^ Γ'_card :=
  pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Prefix one-step, 4π form**: Sub319 `onestepC_of_succMinC269`
converted by `c_bound_eq269` at `d = r+1` (denominator `2^r` is
exactly the reshaping). This is the one-step successive minima give;
the ∀-GAP form in `Prop77Gap4π810` is not claimed. -/
theorem onestep4π_of_succMinC270 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) (r + 1) Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    OneStep4π270 (N := N) (r := r) Γ
      ((r : ℝ) * ρ / ((r + 1 : ℕ) : ℝ)) (ρ / ((r + 1 : ℕ) : ℝ)) ρ
      (fun i => data.t i.castSucc)
      (fun i => succLen264 N ρ data.lam i.castSucc) := by
  obtain ⟨y, L', hL'pos, hsep, hy, hρsum, hprod⟩ :=
    Sub319SuccMinC.onestepC_of_succMinC269 data hρ0 hρ1
  refine ⟨y, L', hL'pos, hsep, hy, hρsum, ?_⟩
  have heq := Sub319SuccMinC.c_bound_eq269 (d := r + 1) (Nat.succ_pos r)
    (ρ := ρ) (N := N)
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub] at heq
  rw [heq] at hprod
  have hring : (ρ / (4 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1)
        * (2 * (N : ℝ))
      = 2 * ((ρ / (4 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ)) := by
    ring
  rw [hring]
  exact hprod

/-! ## §4. Product transport (Sub312 bridge with weakened `h77`) -/

/-- **Prop. 7.7 transported to the product group, 4π form**: Sub312
`exists_properProg_product267` (Sub312Bridges.lean:717-770) with the
`h77` hypothesis weakened to `Prop77Field4π810` shape; proof body
unchanged. Rank `R = Γ'.card + 1` (one extra rank for the inserted
primitive `stdAddChar`); transport itself is lossless (CRT injective,
card preserved), so the total log₂-loss vs the exact 2π bound at the
same rank `R` is `R-1 = Γ'.card` bits — the single C-loss reshaped,
not `2^R · 2^R`. -/
theorem exists_properProg_product4π_of_field270 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    (h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (Nmon : ℝ))
          ≤ (P.card : ℝ))
    {Γ' : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hρ0nn : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      IsProperProg262 P R ∧ P ⊆ bohrSet Γ' ρ0 ∧
      R = Γ'.card + 1 ∧
      (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * ((∏ i, Ns' i : ℕ) : ℝ))
        ≤ (P.card : ℝ) := by
  classical
  haveI : NeZero (∏ i, Ns' i) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (Ns' i))⟩
  have hco := pairwise_coprime_of_prime_inj hprime hinj
  -- Cyclic frequency set: transported product chars + primitive char.
  set Γc : Finset (AddChar (ZMod (∏ i, Ns' i)) ℂ) :=
    insert ZMod.stdAddChar
      (Γ'.image (fun γ => γ.compAddMonoidHom crtAdd267)) with hΓcdef
  have hΓcne : Γc.Nonempty :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _⟩
  have hprim : ∃ γ ∈ Γc, addOrderOf γ = ∏ i, Ns' i :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _, addOrderOf_stdAddChar267⟩
  have hcardΓc : Γc.card ≤ Γ'.card + 1 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    have h1 : (Γ'.image (fun γ => γ.compAddMonoidHom crtAdd267)).card
        ≤ Γ'.card := Finset.card_image_le
    omega
  obtain ⟨Pcyc, a, c, L, hPeq, hproper, hPsub, hLpos, hsize⟩ :=
    h77 hΓcne hprim hcardΓc hρ0nn hρ1
  refine ⟨Pcyc.image crtAdd267, Γ'.card + 1, ?_, ?_, rfl, ?_⟩
  · rw [hPeq]
    exact image_isProperProg267 crtAdd267 (crtAdd267_injective hco) hLpos hproper
  · intro w hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    have hsbohr : s ∈ bohrSet Γc ρ0 := hPsub hs
    rw [mem_bohrSet] at hsbohr ⊢
    intro γ' hγ'
    have hmem : γ'.compAddMonoidHom crtAdd267 ∈ Γc :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨γ', hγ', rfl⟩)
    have h := hsbohr _ hmem
    simpa using h
  · have hcardeq : (Pcyc.image crtAdd267).card = Pcyc.card :=
      Finset.card_image_of_injective Pcyc (crtAdd267_injective hco)
    rw [hcardeq]
    exact hsize

/-- Unconditional 4π product transport (field discharged by §2). -/
theorem exists_properProg_product4π270 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ' : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hρ0nn : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      IsProperProg262 P R ∧ P ⊆ bohrSet Γ' ρ0 ∧
      R = Γ'.card + 1 ∧
      (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * ((∏ i, Ns' i : ℕ) : ℝ))
        ≤ (P.card : ℝ) :=
  exists_properProg_product4π_of_field270 hprime hinj
    prop77Field4π810_proved hρ0nn hρ1

/-- Plain (factor-2 dropped) product form, matching the Sub316 site
shape at :892-893 with `4π` for `2π`. -/
theorem exists_properProg_product4π_plain270 {r' : ℕ} {Ns' : Fin r' → ℕ}
    [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ' : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hρ0nn : 0 ≤ ρ0) (hρ1 : ρ0 ≤ 1) :
    ∃ (P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      IsProperProg262 P R ∧ P ⊆ bohrSet Γ' ρ0 ∧
      R = Γ'.card + 1 ∧
      (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * ((∏ i, Ns' i : ℕ) : ℝ)
        ≤ (P.card : ℝ) := by
  obtain ⟨P, R, hprog, hsub, hReq, hsize⟩ :=
    exists_properProg_product4π270 hprime hinj hρ0nn hρ1
  refine ⟨P, R, hprog, hsub, hReq, ?_⟩
  have hbase : (0 : ℝ) ≤ (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R := by
    apply pow_nonneg
    apply div_nonneg hρ0nn
    positivity
  have hle : (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * ((∏ i, Ns' i : ℕ) : ℝ)
      ≤ (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R
        * (2 * ((∏ i, Ns' i : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hbase
    have hNnn : (0 : ℝ) ≤ ((∏ i, Ns' i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact le_trans hle hsize

/-! ## §5. `sbound` reproof with 4π size -/

/-- Record `sbound` dominated by the 4π Prop. 7.7 size (Sub312
`record_sbound_le267` with `4π` for `2π`; proof unchanged). -/
theorem record_sbound_le4π270 {ρ' : ℝ} {R : ℕ} {N E : ℝ}
    (hρ' : 0 < ρ') (hR : 0 < R) (hN : 0 ≤ N)
    (hE : (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ') ≤ E) :
    N * (2 : ℝ) ^ (-E) ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * N := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have ha : (0 : ℝ) < 4 * Real.pi * (R : ℝ) / ρ' := by
    apply div_pos _ hρ'
    positivity
  have haR : (4 * Real.pi * (R : ℝ) / ρ') ^ R
      = (2 : ℝ) ^ ((R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')) := by
    calc (4 * Real.pi * (R : ℝ) / ρ') ^ R
        = (4 * Real.pi * (R : ℝ) / ρ') ^ ((R : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ'))) ^ ((R : ℕ) : ℝ) := by
          rw [Real.rpow_logb (show (0 : ℝ) < 2 by norm_num)
            (show (2 : ℝ) ≠ 1 by norm_num) ha]
      _ = (2 : ℝ) ^ (Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ') * (R : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ ((R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')) := by
          rw [mul_comm]
  have hpowle : (2 : ℝ) ^ (-E)
      ≤ (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ'))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hpowle hN
  have hEq : (ρ' / (4 * Real.pi * (R : ℝ))) ^ R
      = (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ'))) := by
    rw [← inv_div, inv_pow, haR, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hEq]
  calc N * (2 : ℝ) ^ (-E) = (2 : ℝ) ^ (-E) * N := by ring
    _ ≤ (2 : ℝ) ^ (-((R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ'))) * N := hmul

/-- The `2π → 4π` log-size loss is exactly `+1` bit per unit rank:
`logb₂(4πR/ρ') = logb₂(2πR/ρ') + 1`. -/
theorem logb2_fourPi_eq270 {ρ' : ℝ} (hρ' : 0 < ρ') {R : ℕ} (hR : 0 < R) :
    Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      = Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') + 1 := by
  have hRposR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have harg : (0 : ℝ) < 2 * Real.pi * (R : ℝ) / ρ' :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hRposR) hρ'
  have heq : 4 * Real.pi * (R : ℝ) / ρ'
      = 2 * (2 * Real.pi * (R : ℝ) / ρ') := by ring
  rw [heq, Real.logb_mul (by norm_num) harg.ne',
    Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num), add_comm]

/-- Per-application log-size loss: `R·logb₂(4πR/ρ')` exceeds
`R·logb₂(2πR/ρ')` by exactly `R` (`R·log 2` in natural log). -/
theorem logb2_fourPi_mul_eq270 {ρ' : ℝ} (hρ' : 0 < ρ') {R : ℕ} (hR : 0 < R) :
    (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      = (R : ℝ) * Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') + (R : ℝ) := by
  rw [logb2_fourPi_eq270 hρ' hR]
  ring

/-- The `≥ 1` constants of `KmInputs268` do *not* absorb the loss:
at `d0 = 0, K63 = C10 = 16, Cd2 = Cr = 1, r' = 1` the record rank
bound gives `R = 4098`, `logb₂(2πR/ρ') = (d0+2)² = 4`, and
`R·(4+1) = 20490 > 16394 = E`. So the 4π exponent domination needs
the enlarged constants of the next theorem (obtainable by the
Sub316 WLOG `exists_kmInputs268_ge268`). -/
theorem ge_one_budget_insufficient270 :
    ¬ (4098 : ℝ) * 5 ≤ 16 * 2 ^ 10 + 1 * 2 ^ 2 * 2 + 1 * 2 * Real.logb 2 2 := by
  rw [Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
  norm_num

/-- **4π exponent domination** (Sub316 `exponent_domination268` with
the loss absorbed): with `2·K63 ≤ C10`, `2 ≤ Cd2`, `0 ≤ Cr`,
`0 ≤ d0`, `R ≤ (r'+1) + K63·(d0+2)^8` and
`logb₂(2πR/ρ') ≤ (d0+2)²`, one has
`R·logb₂(4πR/ρ') ≤ E(C10,Cd2,Cr)`. The extra `+R` (from
`logb2_fourPi_mul_eq270`) splits as `(r'+1)` absorbed by doubling
the `Cd2` term (`(d0+2)² ≥ 1`) and `K63·(d0+2)^8` absorbed by
doubling the `C10` term (`(d0+2)^8 ≤ (d0+2)^10`). -/
theorem exponent_domination4π270 {C10 Cd2 Cr d0 ρ' : ℝ} {K63 : ℕ} {r' R : ℕ}
    (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hρ' : 0 < ρ') (hRpos : 0 < R)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2) :
    (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
  classical
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hX2nn : (0 : ℝ) ≤ (d0 + 2) ^ 2 := by positivity
  have hX2ge1 : (1 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ d0 + 2 by linarith) 2
    simpa using h
  have hlog4 : Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2 + 1 := by
    rw [logb2_fourPi_eq270 hρ' hRpos]
    linarith [hlog]
  have hterm3 : (0 : ℝ)
      ≤ Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg hCr (by positivity))
    exact Real.logb_nonneg (by norm_num)
      (by have hnn := Nat.cast_nonneg (α := ℝ) r'; linarith)
  -- (r'+1)-part: ((r'+1)·((d0+2)²+1) ≤ Cd2·(d0+2)²·(r'+1)).
  have hA1 : (d0 + 2) ^ 2 + 1 ≤ Cd2 * (d0 + 2) ^ 2 := by
    calc (d0 + 2) ^ 2 + 1 ≤ (d0 + 2) ^ 2 + (d0 + 2) ^ 2 := by linarith [hX2ge1]
      _ = 2 * (d0 + 2) ^ 2 := by ring
      _ ≤ Cd2 * (d0 + 2) ^ 2 := mul_le_mul_of_nonneg_right hCd2 hX2nn
  have hA : ((r' : ℝ) + 1) * ((d0 + 2) ^ 2 + 1)
      ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) := by
    calc ((r' : ℝ) + 1) * ((d0 + 2) ^ 2 + 1)
        ≤ ((r' : ℝ) + 1) * (Cd2 * (d0 + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) := by ring
  -- K63-part: K63·(d0+2)^8·((d0+2)²+1) ≤ C10·(d0+2)^10.
  have hpow8le10 : (d0 + 2) ^ 8 ≤ (d0 + 2) ^ 10 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hB : ((K63 : ℝ) * (d0 + 2) ^ 8) * ((d0 + 2) ^ 2 + 1)
      ≤ C10 * (d0 + 2) ^ 10 := by
    have hpow10 : (d0 + 2) ^ 8 * (d0 + 2) ^ 2 = (d0 + 2) ^ 10 := by
      rw [← pow_add]
    have hXle : (d0 + 2) ^ 10 + (d0 + 2) ^ 8 ≤ 2 * (d0 + 2) ^ 10 := by
      linarith [hpow8le10]
    calc ((K63 : ℝ) * (d0 + 2) ^ 8) * ((d0 + 2) ^ 2 + 1)
        = (K63 : ℝ) * ((d0 + 2) ^ 8 * (d0 + 2) ^ 2 + (d0 + 2) ^ 8) := by ring
      _ = (K63 : ℝ) * ((d0 + 2) ^ 10 + (d0 + 2) ^ 8) := by rw [hpow10]
      _ ≤ (K63 : ℝ) * (2 * (d0 + 2) ^ 10) :=
          mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg _)
      _ = (2 * (K63 : ℝ)) * (d0 + 2) ^ 10 := by ring
      _ ≤ C10 * (d0 + 2) ^ 10 :=
          mul_le_mul_of_nonneg_right hC10 (by positivity)
  calc (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ (R : ℝ) * ((d0 + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hlog4 hRnn
    _ ≤ (((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8) * ((d0 + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right hR (by linarith [hX2nn])
    _ = ((r' : ℝ) + 1) * ((d0 + 2) ^ 2 + 1)
        + ((K63 : ℝ) * (d0 + 2) ^ 8) * ((d0 + 2) ^ 2 + 1) := by ring
    _ ≤ Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1) + C10 * (d0 + 2) ^ 10 :=
        add_le_add hA hB
    _ ≤ C10 * (d0 + 2) ^ 10 + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
        linarith [hterm3]

/-- Record `sbound` from the 4π Prop. 7.7 size (Sub316
`sbound_le_of_exponent_domination268` with 4π and enlarged
constants composed). -/
theorem sbound_le_of_exponent_domination4π270 {C10 Cd2 Cr d0 ρ' N : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hN : 0 ≤ N) (hd0 : 0 ≤ d0)
    (hC10 : 2 * (K63 : ℝ) ≤ C10) (hCd2 : 2 ≤ Cd2) (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ') ≤ (d0 + 2) ^ 2) :
    N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
        + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * N :=
  record_sbound_le4π270 hρ' hRpos hN
    (exponent_domination4π270 hd0 hC10 hCd2 hCr hR hρ' hRpos hlog)

/-- Enlarged constants are available from any Sub302 record: Sub316
`exists_kmInputs268_ge268` at `L = max (2·K63) 2` gives a
`KmInputs268` with `2·K63 ≤ C10'`, `2 ≤ Cd2'`, `0 ≤ Cr'` — exactly
the hypotheses of `exponent_domination4π270`. -/
theorem exists_kmInputs268_strong270
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css) :
    ∃ C10' Cd2' Cr' : ℝ,
      KmInputs268 K63 Cprog Csize C10' Cd2' Cr' Css
        ∧ 2 * (K63 : ℝ) ≤ C10' ∧ 2 ≤ Cd2' ∧ 0 ≤ Cr' ∧ 1 ≤ Cr' := by
  obtain ⟨C10', Cd2', Cr', hkm, _h1, hC10ge, _h2, hCd2ge, hCrge1, _h3⟩ :=
    exists_kmInputs268_ge268 h (max (2 * (K63 : ℝ)) 2)
  exact ⟨C10', Cd2', Cr', hkm, le_trans (le_max_left _ _) hC10ge,
    le_trans (le_max_right _ _) hCd2ge, by linarith [hCrge1], hCrge1⟩

/-- Iteration bookkeeping (Sub294 `logsize_iter_prefix810` at loss
`L + Rextra`): if each of `n` steps loses `≤ L + Rextra` in log-size,
the total loss is `≤ n·(L + Rextra)`. -/
theorem iterated_extra_loss270 {s : ℕ → ℝ} {L Rextra : ℝ} {n : ℕ}
    (hstep : ∀ i, i < n → s i - (L + Rextra) ≤ s (i + 1)) :
    s 0 - (n : ℝ) * (L + Rextra) ≤ s n :=
  Erdos787Analytic.Sub294Km810.logsize_iter_prefix810 n hstep

/-- Total extra loss over `n ≤ Cstep·d0` iterations: `n·Rextra` is
bounded by `Cstep·d0·((r'+1) + K63·(d0+2)^8)` when
`Rextra ≤ (r'+1) + K63·(d0+2)^8`. (Note: this is *not* `O(d0²)` in
general — the record rank bound is `O(K63·d0^8)`, not `O(d0)`; the
absorption used above is per-application via enlarged constants,
inside the existing `n·L_paper` term of Sub294
`size_bound_paper810`.) -/
theorem extra_total_le270 {Rextra Cstep d0 : ℝ} {K63 : ℕ} {r' n : ℕ}
    (hd0 : 0 ≤ d0) (hCstep : 0 ≤ Cstep) (hRextra : 0 ≤ Rextra)
    (hn : (n : ℝ) ≤ Cstep * d0)
    (hR : Rextra ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8) :
    (n : ℝ) * Rextra
      ≤ (Cstep * d0) * (((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8) :=
  mul_le_mul hn hR hRextra (mul_nonneg hCstep hd0)

/-- **Stage-3 core, 4π form** (Sub316 `stage3_core268` with `h77`
weakened to the 4π field and the exported Prop. 7.7 size clause
`(ρ'/(4πR))^R · (2·∏Ns') ≤ #P`; proof identical except the bridge
call). -/
theorem stage3_core4π270
    {K63 : ℕ} {Css : ℝ} (hCss : 0 ≤ Css)
    (hK63ge : 512 * Css + 16 ≤ (K63 : ℝ))
    {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2)
    (hinj : Function.Injective Ns')
    {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
    (hreg0 : IsRegularBohr Γ0 ρ0) (hρ0pos : 0 < ρ0) (hρ0le1 : ρ0 ≤ 1)
    (hΓ0card : 1 ≤ Γ0.card)
    {A2 Mm Ll : Finset (∀ i, ZMod (Ns' i))}
    (hA2 : A2.Nonempty) (hMm : Mm.Nonempty) (hLl : Ll.Nonempty)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Dpar : ℕ} (hDpar : (Dpar : ℝ) ≤ d0)
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (Mm.card : ℝ) / (Ll.card : ℝ))
    (h85 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ}
      {ε ν η Dexp D263 : ℝ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      M.Nonempty → L.Nonempty → 0 ≤ ε → 0 < ν → ν ≤ 1 →
      η = (M.card : ℝ) / (L.card : ℝ) → ν ≤ ε * Real.sqrt η →
      2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η →
      Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
        k ε Dexp →
      2 * Dexp + 4 * Real.log 2 ≤ D263 →
      ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ)
        (T X : Finset (∀ i, ZMod (Ns' i))) (z : ∀ i, ZMod (Ns' i)),
        T ⊆ bohrSet Γ0 ρ0 ∧ X = T.image (· - z) ∧ z ∈ T ∧
        0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
        ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ) + 4 * D263 ∧
        (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
            (1000000 * (Γ0.card : ℝ) ^ 2 * (1 + D263))) ≤ 2 * ρ') ∧
        (((ρ' / 10) ^ (Γ0 ∪ Δ).card) *
            ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) ≤
          ((bohrSet (Γ0 ∪ Δ) ρ').card : ℝ)) ∧
        (∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
              ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
        (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
          ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            4 * ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (∀ x,
          ‖convExp (iterConv (densityOfSubset X) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
            convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            ε * (((A.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
              ((M.card : ℝ) /
                ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
        (2 * Real.log ((2 * ((bohrSet Γ0 ρ0).card : ℝ)) / (T.card : ℝ)) +
          2 * Real.log 2 ≤ D263))
    (hSS51 : ∀ {Γ0 : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ0 : ℝ}
      {A M L : Finset (∀ i, ZMod (Ns' i))} {k : ℕ} {ε : ℝ} {Dpar : ℕ},
      0 < ρ0 → ρ0 ≤ 2 → IsRegularBohr Γ0 ρ0 → 0 < (Γ0.card : ℝ) →
      A.Nonempty → M.Nonempty → L.Nonempty → 0 ≤ ε →
      (k : ℝ) ≤ (Dpar : ℝ) + 2 → (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε →
      (∃ K : ℝ, 0 < K ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar) →
      (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (M.card : ℝ) / (L.card : ℝ) →
      ∃ Dexp : ℝ, Dexp ≤ Css * ((Dpar : ℝ) + 2) ^ 6 ∧
        Ss51Output264 (Γ₀ := Γ0) (ρ := ρ0) (A := A) (M := M) (L := L)
          k ε Dexp)
    (h77 : ∀ {Nmon : ℕ} [NeZero Nmon]
      {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
      Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
      0 ≤ ρ0 → ρ0 ≤ 1 →
      ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon) (c : Fin R → ZMod Nmon)
        (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
        P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
        (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (2 * (Nmon : ℝ))
          ≤ (P.card : ℝ)) :
    ∃ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' ε ν : ℝ) (k : ℕ)
      (XT P : Finset (∀ i, ZMod (Ns' i))) (R : ℕ),
      0 < ρ' ∧ ρ' ≤ ρ0 ∧ IsRegularBohr (Γ0 ∪ Δ) ρ' ∧
      IsProperProg262 P R ∧ P ⊆ bohrSet (Γ0 ∪ Δ) ρ' ∧ P ⊆ bohrSet Γ0 ρ0 ∧
      (R : ℝ) ≤ (Γ0.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
      (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * (2 * ((∏ i, Ns' i : ℕ) : ℝ))
        ≤ (P.card : ℝ) ∧
      ((Γ0 ∪ Δ).card : ℝ) ≤ (Γ0.card : ℝ)
        + 4 * (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2) ∧
      0 < ν ∧ ν ≤ 1 ∧ ν ≤ ε * Real.sqrt ((Mm.card : ℝ) / (Ll.card : ℝ))
      ∧ Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 4 ≤ ν ∧
      0 ≤ ε ∧ (1 : ℝ) / ((Dpar : ℝ) + 2) ≤ ε ∧ (k : ℝ) ≤ (Dpar : ℝ) + 2
      ∧ 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt ((Mm.card : ℝ) / (Ll.card : ℝ)) ∧
      (((ρ0 * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ0.card : ℝ) ^ 2
            * (1 + (2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2)))) ≤ 2 * ρ') ∧
      (∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ∀ x,
        ‖convExp (convExp (indFun263 A2) (indFun263 Mm)) (indFun263 Ll) (x + t) -
          convExp (convExp (indFun263 A2) (indFun263 Mm)) (indFun263 Ll) x‖ ≤
          4 * ε * (((A2.card : ℝ) /
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)) *
            ((Mm.card : ℝ) /
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ)))) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar (∀ i, ZMod (Ns' i)) ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset XT) ψ‖),
        ∀ t ∈ bohrSet (Γ0 ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) := by
  classical
  have hΓ0pos : 0 < (Γ0.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ0card)
  have hηpos : 0 < (Mm.card : ℝ) / (Ll.card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hMm)
      (by exact_mod_cast Finset.card_pos.mpr hLl)
  obtain ⟨ε1, ν, k, hε0, hεge, hkle, hν0, hν1, hνle, hνlow, hdecay, hKex⟩ :=
    exists_params268 hηpos hηfit
  obtain ⟨Dexp, hDexp, hSS⟩ :=
    hSS51 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hA2 hMm hLl hε0 hkle hεge hKex hηfit
  have hD263bd : 2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css * ((Dpar : ℝ) + 2) ^ 6 + 4 * Real.log 2 := by
    linarith [hDexp]
  obtain ⟨Δ, ρ', _T, XT, _z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    hrank', hfloor, _hsizeB', hclose, hinvar, _hcs, _hD263T⟩ :=
    h85 hρ0pos (le_trans hρ0le1 (by norm_num)) hreg0 hΓ0pos
      hMm hLl hε0 hν0 hν1 rfl hνle hdecay hSS hD263bd
  have hρ'le1 : ρ' ≤ 1 := le_trans hρ'le hρ0le1
  obtain ⟨P, R, hPprog, hPsubB', hR_eq, hPsize⟩ :=
    exists_properProg_product4π_of_field270 (Ns' := Ns') hprime hinj h77
      (Γ' := Γ0 ∪ Δ) hρ'pos.le hρ'le1
  have hPsubΓ0 : P ⊆ bohrSet Γ0 ρ0 := by
    intro x hx
    have hxB' : x ∈ bohrSet (Γ0 ∪ Δ) ρ' := hPsubB' hx
    rw [mem_bohrSet] at hxB' ⊢
    intro γ hγ
    have h := hxB' γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le]
  have hRcast : (R : ℝ) = ((Γ0 ∪ Δ).card : ℝ) + 1 := by
    rw [hR_eq]
    push_cast
    ring
  have hbudget := rankBudget267 (K63n := K63) hCss hK63ge hd0 hDpar
  have hRbound : (R : ℝ) ≤ (Γ0.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 := by
    rw [hRcast]
    linarith [hrank', hbudget]
  exact ⟨Δ, ρ', ε1, ν, k, XT, P, R, hρ'pos, hρ'le, hreg', hPprog, hPsubB',
    hPsubΓ0, hRbound, hPsize, hrank', hν0, hν1, hνle, hνlow, hε0, hεge, hkle,
    hdecay, hfloor, hinvar, hclose⟩

end Erdos787Analytic.Sub323H77Weak

#print axioms Erdos787Analytic.Sub323H77Weak.prop77Field4π810_proved
#print axioms Erdos787Analytic.Sub323H77Weak.prop77_of_gap4π810
#print axioms Erdos787Analytic.Sub323H77Weak.onestep4π_of_succMinC270
#print axioms Erdos787Analytic.Sub323H77Weak.exists_properProg_product4π270
#print axioms Erdos787Analytic.Sub323H77Weak.exponent_domination4π270
#print axioms Erdos787Analytic.Sub323H77Weak.sbound_le_of_exponent_domination4π270
#print axioms Erdos787Analytic.Sub323H77Weak.exists_kmInputs268_strong270
#print axioms Erdos787Analytic.Sub323H77Weak.stage3_core4π270
