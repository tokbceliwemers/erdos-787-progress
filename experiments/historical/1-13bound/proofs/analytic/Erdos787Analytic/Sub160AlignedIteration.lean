import Erdos787Analytic.TuranConflict
import Erdos787Analytic.MidpointCount
import Erdos787Analytic.Sub154FreshGamma

/-!
# Sub160: aligned iteration with NO cap on `|Γ|` (deviation budget `Σρⱼ/2 ≤ ρ₀`)

Scratch file only: `C:\Temp\opencode\sub160_aligned_iteration.lean`.

Setting (as in the task): `p` prime odd, `Γ₀` maximal dissociated in
`Spec_{1/2}(T₀)` (in-tree `Sub154FreshGamma.exists_maximal_dissociated_spec_span154`),
`ρ₀ := 1/(42(|Γ₀|+1))`, `α₀ := |T₀|/p`, `ℓ := log(2/α₀) ≥ 1`.
Bernstein (`Sub146SectorSpec.card_mul_sq_le_of_dissociated146` at `η = 1/2`)
gives `|Γ₀| ≤ 8 log(p/|T₀|) ≤ 8ℓ` (proved in `init160` below).

**Alignment invariant** (`AlignInv159`, the sub159 form): there is a centre
`z` with `‖ηy − ηz‖ ≤ dev` for all `y ∈ B`, `η ∈ Γ`.  Init: `dev = 1/8`
(`≤ ρ₀ ≤ 1/42` on `B_init`); maintained: `dev ≤ 1/4` (successor clause of
`Hstep160`).  No cap on `|Γ|` is imposed anywhere: the deviation budget
`Σⱼ ρⱼ/2 ≤ ρ₀` (with `ρⱼ = ρ₀/2^{γⱼ−γ₀}`) is what replaces the cap, and
`AlignInv159 (1/4)` maintenance in `Hstep160` is where that budget is spent
(sub159's `sector_trichotomy159`/`trace_align159` package).

Sub159 is not integrated in-tree and no `sub159_aligned_trichotomy.lean`
scratch file was present at the time of writing, so — exactly per the task
instructions — its conclusions are taken here as the **named hypothesis
`Hstep160`**, stated to match:
* **Alt1(fixed-threshold aligned):** `|T|²·α·|M|/8 ≤ P40 T` (terminal);
* **Sector:** trigger `m := ‖μ̂_Tψ‖ > α₀|M|/4`, trace at radius `1/2`,
  `β(1+m/16) ≤ β'`, shrink `βα₀|B|/1024 ≤ |B'|` (sub157 `shrink_logloss157`
  form: log-loss `≤ 11 + ℓ_β + ℓ − log|M| ≤ 11 + ℓ_β + ℓ`);
* **Spec:** `1/2 < ‖μ̂_Tψ‖`, `1/8 < ‖μ̂_Bψ‖`, trace at radius `ρᵢ/2`,
  `β/2 ≤ β'`, shrink `(ρᵢ/4)|B| ≤ |B'|` (log-loss `≤ log(4/ρᵢ) + ℓ_β`);
* **Half:** `ψ+ψ ∈ M` trace data at radius `1/2`, `|T|/2 ≤ |T'|`,
  `β|B|/2 ≤ |B'|`, `β/4 ≤ β'` (from
  `β(1−ρᵢ/2)(31/32+|Re μ̂_ψ|)/2 ≥ β/4` for `ρᵢ ≤ 1/42`).

## Fuel attempt (the derivation that does NOT close, and `hN160`)

Attempt: every step inserts, so `N = |Γ_N| − |Γ₀| ≤ |Γ_N|`.  By
constancy/persistence (deliverable 1), `Γ_N ⊆ Spec_{1/2}(T_N)`, so Bernstein
(`card_dissociated_spec_le146`-family) gives
`|Γ_N| ≤ 128·log(p/|T_N|) ≤ 128(log(1/β_N) + log(1/κ_N))`.
Now `log(1/β_N) ≤ ℓ + N·log 2` (half/spec decay) and
`log(1/κ_N) ≤ Loss_N + log(p/|B_init|)`, with `Loss_N ≤ Σᵢ O(ℓ + γᵢ)`
(the spec-step radius loss `log(1/ρᵢ) ≲ γᵢ`), i.e. `Loss_N = O(N(ℓ+N))`.
Hence `N ≤ 128(ℓ + N·O(ℓ+N))`: circular — the bound on `N` is in terms of
`N` itself with coefficient `> 1`.

Attempt via β-growth only: sector steps give
`Σ_sector log(1+mⱼ/16) ≤ log(2/β_init) + #half·log 2 ≤ ℓ + 0.7N`, and
`log(1+m/16) ≥ m/32 > α₀|Mⱼ|/128` with `|Mⱼ| ≥ 2^{γⱼ}`; the sector `γ`'s are
`≥ γ₀, γ₀+1, …`, so `α₀2^{γ₀}(2^g −1)/128 ≤ ℓ + 0.7N`, i.e.
`g ≤ log₂(128(ℓ+0.7N)/α₀) − γ₀ ≈ 1.45ℓ + log₂(ℓ+N) + 7`.  This bounds only
the *sector* count `g`; `N = g + #spec + #half` still needs bounds on the
spec and half counts.  Spec inserts lie in `Spec_{1/8}(Bⱼ)` (varying `Bⱼ`),
half inserts are controlled only through β-decay
(`β_N ≥ α₀2^{−h} ≥ 1/p` gives `h = O(log p)`, not `O(ℓ)`), and closing via
Bernstein at `T_N` reintroduces `log(1/α_N) ≤ ℓ + O(N(ℓ+N))` (circular, as
above).  This is precisely Sanders' step bound: the missing ingredient is
that the *aligned* process (deviation budget `Σρⱼ/2 ≤ ρ₀`) has only
`O(ℓ²)` steps.  We therefore isolate it as the **named hypothesis `hN160`**:
on the abstract step sequences, `∀ n ≤ N, (n:ℝ) ≤ 1000(ℓ+1)²`; in
`iteration160`, every aligned reachable state has step count
`s ≤ 1000(ℓ+1)²`.  (At the fuel boundary `s = ⌊1000(ℓ+1)²⌋₊`, `hN160`
applied to a hypothetical insert successor gives `s+1 ≤ 1000(ℓ+1)²`,
contradicting `s+1 > 1000(ℓ+1)²`; hence Alt1 is forced there — the same
reachability device as sub149.)

## Deliverables

1. **`init160`**: `Γ₀` maximal dissociated in `Spec_{1/2}(T₀)` (sub154),
   `|Γ₀| ≤ 8ℓ` (sub146 Bernstein at `η = 1/2`), `z₀` maximising
   `|T₀ ∩ (z₀+B₀)|` (double count `Σ_z|T₀∩(z+B₀)| = |T₀||B₀|`, so some
   `α₀ ≤ density`), `AlignInv159 (1/8) Γ₀ B_init`, `β_init ≥ α₀`,
   `α_init ≤ α₀`, and the init floor
   `|T₀|·exp(−1000(ℓ+1)²) ≤ |T_init|` (Bohr size bound
   `pow_card_mul_le_card_bohrSet`).
   **`constancy_persistence160`**: inserted characters `ψⱼ` and all
   `Γ₀`-characters satisfy `‖μ̂_{Tᵢ}ψ‖ ≥ 3/4 ≥ 1/2` for every later `i`
   (from `AlignInv159 (1/4)` at state `i`, `Γ` monotone, `Tᵢ ⊆ Bᵢ`);
   **`trace_constancy_persistence160`**: the same persistence from the
   radius-`1/2` trace at insertion time alone (nested `Tᵢ`), via the
   in-tree sub154 lemma `muHat_norm_ge_three_quarter_of_trace154`;
   **`gamma_subset_spec160`**: `Γᵢ ⊆ spec146 Tᵢ (1/2)` at every aligned
   state (the induction on steps collapses to the maintained
   `AlignInv159` clause).
2. **`bookkeeping160`** (with `invariants160`, `StepRel160`): abstract
   step sequences with `hN160`, per-step loss `Y160 ℓ i = 40 + 3ℓ + 5i`
   (`≤ 11 + ℓ_β + ℓ + log(1/ρᵢ)` clamped by `ℓ_β ≤ ℓ + 4i + 1` and
   `log(8/ρᵢ)`), total `Loss160 ℓ = 5100000(ℓ+1)⁴`:
   `exp(−Loss160) ≤ κ_N`, `α₀exp(−Loss160) ≤ α_N`; β-floor/log bound,
   sector trigger sum `α₀(2^{γ₀+g}−2^{γ₀})/128 ≤ ℓ + 4N + 1`.
   **`fuel_bound160_cond`**: `N ≤ 1000(ℓ+1)²` conditional on `hN160`.
3. **`iteration160`**: fuel induction on `(fuelNat − s)` conditional on
   `Hstep160` and `hN160`; conclusion (sub149 form, `/8`):
   `|T₀|²exp(−E160 ℓ)/8 ≤ P40 T₀ ∨ |T₀|exp(−E160 ℓ) ≤ P40 T₀`,
   `E160 ℓ := 4·Loss160 ℓ + ℓ + 5`.
   **`budget160`**: `E160 (log(2/α₀)) ≤ 363k` under exactly the sub117
   inputs, via `(ℓ+1)⁴ ≤ 16ℓ⁴` and sub149's `budget149_ineq`
   (`C_eff = 326400006 ≤ 1.4e9`).

**No `hlogp`, no `hSpecCmp`, no `hMcard8'`, no `hNS`, no `hLoss`
hypotheses.**  No `sorry`/`admit`/`axiom`/`native_decide` is used.
The single remaining gap is `hN160` (Sanders' step bound), isolated above.
-/

namespace Erdos787Analytic.Sub160AlignedIteration

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub146SectorSpec

/-! ## Part 0: radius, alignment invariant, elementary helpers -/

/-- Fixed radius `ρ₀ = 1/(42(|Γ₀|+1))`. -/
noncomputable def rho0160 {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : ℝ :=
  1 / (42 * ((Γ0.card : ℝ) + 1))

/-- Step radius `ρᵢ = ρ₀ / 2^{|Γ|−|Γ₀|}` (deviation budget `Σρⱼ/2 ≤ ρ₀`). -/
noncomputable def radius160 {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : ℝ :=
  rho0160 Γ0 / (2 : ℝ) ^ (Γ.card - Γ0.card)

/-- `ℓ(T₀) = log(2/α₀)`, `α₀ = |T₀|/p`. -/
noncomputable def ℓ160 {p : ℕ} [Fact p.Prime] (T0 : Finset (ZMod p)) : ℝ :=
  Real.log (2 / ((T0.card : ℝ) / (p : ℝ)))

/-- **Alignment invariant `AlignInv159`** (sub159 form): some centre `z`
with `‖ηy − ηz‖ ≤ dev` for all `y ∈ B`, `η ∈ Γ`. -/
def AlignInv159 {p : ℕ} [Fact p.Prime] (dev : ℝ)
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B : Finset (ZMod p)) : Prop :=
  ∃ z : ZMod p, ∀ y ∈ B, ∀ η ∈ Γ, ‖η y - η z‖ ≤ dev

theorem rho0160_pos {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : 0 < rho0160 Γ0 := by
  unfold rho0160
  positivity

theorem rho0160_nonneg {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : 0 ≤ rho0160 Γ0 :=
  (rho0160_pos Γ0).le

theorem rho0160_le_one_div_42 {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : rho0160 Γ0 ≤ 1 / 42 := by
  unfold rho0160
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 42)
  have hk : (0 : ℝ) ≤ (Γ0.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hk]

theorem rho0160_le_one_div_eight {p : ℕ} [Fact p.Prime]
    (Γ0 : Finset (AddChar (ZMod p) ℂ)) : rho0160 Γ0 ≤ 1 / 8 :=
  le_trans (rho0160_le_one_div_42 Γ0) (by norm_num)

theorem radius160_pos {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : 0 < radius160 Γ0 Γ := by
  unfold radius160
  exact div_pos (rho0160_pos Γ0) (pow_pos (by norm_num) _)

theorem radius160_nonneg {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : 0 ≤ radius160 Γ0 Γ :=
  (radius160_pos Γ0 Γ).le

theorem radius160_le_rho0 {p : ℕ} [Fact p.Prime]
    (Γ0 Γ : Finset (AddChar (ZMod p) ℂ)) : radius160 Γ0 Γ ≤ rho0160 Γ0 := by
  unfold radius160
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Γ.card - Γ0.card) :=
    one_le_pow₀ (by norm_num)
  calc rho0160 Γ0 / (2 : ℝ) ^ (Γ.card - Γ0.card)
      ≤ rho0160 Γ0 / 1 :=
        div_le_div_of_nonneg_left (rho0160_nonneg Γ0) (by norm_num) h1
    _ = rho0160 Γ0 := div_one _

theorem alignInv159_mono {p : ℕ} [Fact p.Prime] {dev dev' : ℝ}
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B : Finset (ZMod p)}
    (hdev : dev ≤ dev') (h : AlignInv159 dev Γ B) :
    AlignInv159 dev' Γ B := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun y hy η hη => le_trans (hz y hy η hη) hdev⟩

theorem log_two_le_one160 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `2^n ≤ exp n` (induction via `exp 1 ≥ 2`). -/
theorem exp_nat_ge_two_pow160 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ); linarith
    have e : Real.exp (((n + 1 : ℕ) : ℝ)) = Real.exp (n : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, pow_succ]
    exact mul_le_mul ih h1 (by norm_num) (Real.exp_pos _).le

/-- `exp(−11) ≤ 1/1024` (via the in-tree `exp(−7) ≤ 1/1024`). -/
theorem exp_neg_eleven_le160 : Real.exp (-11 : ℝ) ≤ 1 / 1024 := by
  have h7 := Erdos787Analytic.Sub143TracedTrichotomy.exp_neg_seven_le143.1
  exact le_trans (Real.exp_le_exp.mpr (by norm_num : (-11 : ℝ) ≤ -7)) h7

/-- `exp(−1) ≤ 1/2` (from `exp 1 ≥ 2`). -/
theorem exp_neg_one_le_half160 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr h1
  rw [show ((2 : ℝ))⁻¹ = 1 / 2 by norm_num, ← Real.exp_neg] at h
  exact h

/-- `log(1+t) ≥ t/2` for `0 ≤ t ≤ 1`. -/
theorem half_le_log_one_add160 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have hpos : (0 : ℝ) < 1 + t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : (1 : ℝ) - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp
    ring
  have hle : t / 2 ≤ t / (1 + t) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hle2 : (1 + t) ≤ 2 := by linarith
    exact div_le_div_of_nonneg_left ht0 hpos hle2
  linarith [h, heq.le, hle]

/-- `2^n ≤ X ⇒ n·log 2 ≤ log X`. -/
theorem mul_log_two_le_log_of_pow_two_le160 {n : ℕ} {X : ℝ}
    (_hX : 0 < X) (h : (2 : ℝ) ^ n ≤ X) :
    (n : ℝ) * Real.log 2 ≤ Real.log X := by
  have h1 := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) n) h
  rwa [Real.log_pow] at h1

/-- `exp(−(2e)) ≤ (1/4)^e` (since `exp(−2) ≤ 1/4`, as `exp 2 ≥ 4`). -/
theorem exp_neg_two_mul_cast_le_quarter_pow160 (e : ℕ) :
    Real.exp (-(2 * (e : ℝ))) ≤ (1 / 4 : ℝ) ^ e := by
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := exp_nat_ge_two_pow160 2
    norm_num at h
    exact h
  have hneg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h := (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 4)).mpr hexp2
    rw [show ((4 : ℝ))⁻¹ = 1 / 4 by norm_num, ← Real.exp_neg] at h
    exact h
  have heqexp : Real.exp (-(2 * (e : ℝ))) = (Real.exp (-2 : ℝ)) ^ e := by
    rw [show (-(2 * (e : ℝ))) = (e : ℝ) * (-2) by ring, Real.exp_nat_mul]
  rw [heqexp]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hneg2 e

/-- `log 4 ≤ 2`. -/
theorem log_four_le_two160 : Real.log 4 ≤ 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [log_two_le_one160]

/-! ## Part 1: constancy / persistence and `Γ ⊆ Spec_{1/2}` -/

/-- **Aligned spectrum bound.**  Under `AlignInv159 dev Γ B` with
`dev ≤ 1/2`, `T ⊆ B` nonempty, every `ψ ∈ Γ` has `3/4 ≤ ‖μ̂_T ψ‖`:
rotate by `ψz`; each rotated term `ψ(z−y)` is within `dev ≤ 1/2` of `1`,
so the in-tree sub154 trace lemma applies. -/
theorem muHat_ge_of_align160 {p : ℕ} [Fact p.Prime] {dev : ℝ}
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    {ψ : AddChar (ZMod p) ℂ}
    (hdev : dev ≤ 1 / 2) (hAlign : AlignInv159 dev Γ B)
    (hTB : T ⊆ B) (hTne : T.Nonempty) (hψ : ψ ∈ Γ) :
    (3 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset T) ψ‖ := by
  obtain ⟨z, hz⟩ := hAlign
  apply Sub154FreshGamma.muHat_norm_ge_three_quarter_of_trace154 hTne
  intro y hy
  rw [mem_bohrSet]
  intro η hη
  rw [Finset.mem_singleton] at hη
  rw [hη]
  have hψy : ‖ψ y - ψ z‖ ≤ dev := hz y (hTB hy) ψ hψ
  have hne : ψ y ≠ 0 := by
    have h := AddChar.norm_apply ψ y
    exact fun h0 => by rw [h0] at h; simp at h
  have e : ψ (z - y) - 1 = (ψ z - ψ y) / ψ y := by
    have h1 : ψ (z - y) = ψ z * (ψ y)⁻¹ := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    rw [h1]
    field_simp
  rw [e, norm_div, AddChar.norm_apply, div_one, norm_sub_rev]
  exact le_trans hψy hdev

/-- **Constancy/persistence (`constancy_persistence160`).**  For a nested
aligned sequence (`AlignInv159 (1/4)` at every state, `Γ` monotone,
`ψⱼ` inserted at step `j`, `Γ₀ ⊆ Γᵢ` for all `i`):
`‖μ̂_{Tᵢ}ψⱼ‖ ≥ 1/2` for all `i > j` (in fact `≥ 3/4`), and
`‖μ̂_{Tᵢ}ψ‖ ≥ 1/2` for all `ψ ∈ Γ₀`, all `i`.  This is immediate from
`muHat_ge_of_align160` at state `i`, since `ψⱼ ∈ Γ_{j+1} ⊆ Γᵢ` and
`Γ₀ ⊆ Γᵢ`; the deviation budget is spent in the successor (maintenance)
clause of `Hstep160`, not here. -/
theorem constancy_persistence160 {p : ℕ} [Fact p.Prime]
    {Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)}
    {Tseq Bseq : ℕ → Finset (ZMod p)}
    {ψseq : ℕ → AddChar (ZMod p) ℂ} {Γ0 : Finset (AddChar (ZMod p) ℂ)}
    (hAlign : ∀ i, AlignInv159 (1 / 4) (Γseq i) (Bseq i))
    (hTB : ∀ i, Tseq i ⊆ Bseq i) (hTne : ∀ i, (Tseq i).Nonempty)
    (hΓmono : ∀ a b : ℕ, a ≤ b → Γseq a ⊆ Γseq b)
    (hIns : ∀ j, ψseq j ∈ Γseq (j + 1))
    (hΓ0sub : ∀ i, Γ0 ⊆ Γseq i) :
    (∀ j i : ℕ, j < i → (1 / 2 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset (Tseq i)) (ψseq j)‖) ∧
    (∀ i : ℕ, ∀ ψ ∈ Γ0, (1 / 2 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset (Tseq i)) ψ‖) := by
  constructor
  · intro j i hji
    have hmem : ψseq j ∈ Γseq i := hΓmono (j + 1) i hji (hIns j)
    have h := muHat_ge_of_align160 (by norm_num) (hAlign i) (hTB i) (hTne i) hmem
    linarith
  · intro i ψ hψ
    have h := muHat_ge_of_align160 (by norm_num) (hAlign i) (hTB i) (hTne i)
      (hΓ0sub i hψ)
    linarith

/-- **Trace persistence (`trace_constancy_persistence160`).**  The same
persistence from the insertion-time trace alone: if `T_{j+1}` lies in the
radius-`1/2` trace `{y | zⱼ − y ∈ bohrSet {ψⱼ} (1/2)}` and the `Tᵢ` are
nested, then `‖μ̂_{Tᵢ}ψⱼ‖ ≥ 3/4` for all `i > j` (sub154 trace lemma,
as in `half_distinct154`). -/
theorem trace_constancy_persistence160 {p : ℕ} [Fact p.Prime]
    {Tseq : ℕ → Finset (ZMod p)} {ψseq : ℕ → AddChar (ZMod p) ℂ}
    {zseq : ℕ → ZMod p}
    (hTne : ∀ i, (Tseq i).Nonempty)
    (hTrace : ∀ j, ∀ y ∈ Tseq (j + 1),
      zseq j - y ∈ bohrSet {ψseq j} (1 / 2 : ℝ))
    (hNest : ∀ a b : ℕ, a ≤ b → Tseq b ⊆ Tseq a) :
    ∀ j i : ℕ, j < i → (3 / 4 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset (Tseq i)) (ψseq j)‖ := by
  intro j i hji
  refine Sub154FreshGamma.muHat_norm_ge_three_quarter_of_trace154 (hTne i)
    (ψ := ψseq j) (z := zseq j) ?_
  intro y hy
  exact hTrace j y (hNest (j + 1) i hji hy)

/-- **`Γ ⊆ Spec_{1/2}(T)` at an aligned state (`gamma_subset_spec160`).**
The induction-on-steps invariant: aligned maintenance (`AlignInv159 (1/4)`
at every state) gives `Γᵢ ⊆ spec146 Tᵢ (1/2)` directly, with no separate
step induction needed. -/
theorem gamma_subset_spec160 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {B T : Finset (ZMod p)}
    (hAlign : AlignInv159 (1 / 4) Γ B) (hTB : T ⊆ B) (hTne : T.Nonempty) :
    Γ ⊆ spec146 T (1 / 2) := by
  intro ψ hψ
  rw [mem_spec146]
  have h := muHat_ge_of_align160 (by norm_num) hAlign hTB hTne hψ
  linarith

/-- Sequential form: `Γᵢ ⊆ spec146 Tᵢ (1/2)` for every `i` in an aligned
sequence (corollary of `gamma_subset_spec160` at each state). -/
theorem gamma_subset_spec160_seq {p : ℕ} [Fact p.Prime]
    {Γseq : ℕ → Finset (AddChar (ZMod p) ℂ)}
    {Tseq Bseq : ℕ → Finset (ZMod p)}
    (hAlign : ∀ i, AlignInv159 (1 / 4) (Γseq i) (Bseq i))
    (hTB : ∀ i, Tseq i ⊆ Bseq i) (hTne : ∀ i, (Tseq i).Nonempty) :
    ∀ i, Γseq i ⊆ spec146 (Tseq i) (1 / 2) :=
  fun i => gamma_subset_spec160 (hAlign i) (hTB i) (hTne i)

/-! ## Part 2: loss functions and per-step factor bounds -/

/-- Per-step log-loss `Y160 ℓ i = 40 + 3ℓ + 5i` (clamping
`11 + ℓ_β + ℓ + log(1/ρᵢ)` with `ℓ_β ≤ ℓ + 4i + 1`, `log(1/ρᵢ) ≤ 16 + ℓ + i`). -/
noncomputable def Y160 (ℓ i : ℝ) : ℝ := 40 + 3 * ℓ + 5 * i

/-- Total loss `Loss160 ℓ = 5100000(ℓ+1)⁴`. -/
noncomputable def Loss160 (ℓ : ℝ) : ℝ := 5100000 * (ℓ + 1) ^ 4

/-- Terminal exponent `E160 = 4·Loss160 + ℓ + 5`. -/
noncomputable def E160 (ℓ : ℝ) : ℝ := 4 * Loss160 ℓ + ℓ + 5

/-- Nat fuel bound `⌊1000(ℓ+1)²⌋₊` (the `hN160` bound, Nat form). -/
noncomputable def fuelNat160 (ℓ : ℝ) : ℕ := ⌊1000 * (ℓ + 1) ^ 2⌋₊

theorem Y160_nonneg {ℓ i : ℝ} (hℓ : 0 ≤ ℓ) (hi : 0 ≤ i) : 0 ≤ Y160 ℓ i := by
  unfold Y160; linarith

theorem Loss160_nonneg (ℓ : ℝ) : 0 ≤ Loss160 ℓ := by
  unfold Loss160; positivity

/-- `s·(40+3ℓ+5s) ≤ 5043000(ℓ+1)⁴` for `s ≤ 1000(ℓ+1)²`, `ℓ ≥ 1`. -/
theorem steps_mul_Y160_le {ℓ s : ℝ}
    (hℓ : 1 ≤ ℓ) (hsnn : 0 ≤ s) (hs : s ≤ 1000 * (ℓ + 1) ^ 2) :
    s * (40 + 3 * ℓ + 5 * s) ≤ 5043000 * (ℓ + 1) ^ 4 := by
  have hYnn : (0 : ℝ) ≤ 40 + 3 * ℓ + 5 * s := by linarith
  have hYle : 40 + 3 * ℓ + 5 * s ≤ 5043 * (ℓ + 1) ^ 2 := by
    nlinarith [hs, sq_nonneg ℓ, hℓ]
  have hprod : s * (40 + 3 * ℓ + 5 * s)
      ≤ (1000 * (ℓ + 1) ^ 2) * (5043 * (ℓ + 1) ^ 2) :=
    mul_le_mul hs hYle hYnn (by positivity)
  have heq : (1000 * (ℓ + 1) ^ 2) * (5043 * (ℓ + 1) ^ 2)
      = 5043000 * (ℓ + 1) ^ 4 := by ring
  rwa [heq] at hprod

/-- Accumulated loss `D ≤ 1000(ℓ+1)² + s(40+3ℓ+5s)` (init allowance plus
per-step losses up to step `s`) implies `D ≤ Loss160 ℓ`. -/
theorem D_le_Loss160_of {ℓ s D : ℝ}
    (hℓ : 1 ≤ ℓ) (hsnn : 0 ≤ s) (hs : s ≤ 1000 * (ℓ + 1) ^ 2)
    (hD : D ≤ 1000 * (ℓ + 1) ^ 2 + s * (40 + 3 * ℓ + 5 * s)) :
    D ≤ Loss160 ℓ := by
  have hsteps := steps_mul_Y160_le hℓ hsnn hs
  have hpow : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 4 := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ ℓ + 1 by linarith)
      (show 2 ≤ 4 by norm_num)
    simpa using h
  unfold Loss160
  nlinarith [hsteps, hpow, hD]

/-- `Σ_{j<N} Y160 ℓ j ≤ Loss160 ℓ` under `hN160` at `N`. -/
theorem sum_Y160_le_loss160 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {N : ℕ}
    (hN : (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2) :
    ∑ j ∈ Finset.range N, Y160 ℓ (j : ℝ) ≤ Loss160 ℓ := by
  have hbound : ∀ j ∈ Finset.range N, Y160 ℓ (j : ℝ) ≤ 40 + 3 * ℓ + 5 * (N : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
    unfold Y160; linarith
  have hsum := Finset.sum_le_card_nsmul (Finset.range N)
    (fun j => Y160 ℓ (j : ℝ)) (40 + 3 * ℓ + 5 * (N : ℝ)) hbound
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have hsteps := steps_mul_Y160_le hℓ (Nat.cast_nonneg N) hN
  have hpow4 : (0 : ℝ) ≤ (ℓ + 1) ^ 4 := by positivity
  unfold Loss160
  linarith [hsum, hsteps, hpow4]

/-- Sector factor: `exp(−Y160 ℓ n) ≤ β·α₀/1024` from
`exp(−(ℓ+4n)) ≤ β` and `exp(−ℓ) ≤ α₀`. -/
theorem exp_neg_Y160_le_sector_factor160 {ℓ n β α0 : ℝ}
    (hℓ : 0 ≤ ℓ) (hnn : 0 ≤ n)
    (hβ : Real.exp (-(ℓ + 4 * n)) ≤ β) (hα0 : Real.exp (-ℓ) ≤ α0)
    (hβnn : 0 ≤ β) (hα0nn : 0 ≤ α0) :
    Real.exp (-(Y160 ℓ n)) ≤ β * α0 / 1024 := by
  have e : Real.exp (-(Y160 ℓ n))
      = Real.exp (-(ℓ + 4 * n)) * Real.exp (-ℓ) * Real.exp (-(40 + ℓ + n)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Y160; ring
  have h1024 : Real.exp (-(40 + ℓ + n)) ≤ 1 / 1024 := by
    calc Real.exp (-(40 + ℓ + n)) ≤ Real.exp (-11 : ℝ) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 1024 := exp_neg_eleven_le160
  have hαexp : (0 : ℝ) ≤ Real.exp (-ℓ) := (Real.exp_pos _).le
  have h1 : Real.exp (-(ℓ + 4 * n)) * Real.exp (-ℓ) * Real.exp (-(40 + ℓ + n))
      ≤ β * α0 * (1 / 1024) := by
    have hstep : Real.exp (-(ℓ + 4 * n)) * Real.exp (-ℓ) ≤ β * α0 :=
      mul_le_mul hβ hα0 hαexp hβnn
    exact mul_le_mul hstep h1024 (Real.exp_pos _).le
      (mul_nonneg hβnn hα0nn)
  rw [e]
  have heq : β * α0 * (1 / 1024) = β * α0 / 1024 := by ring
  rwa [heq] at h1

/-- `exp(−Y160 ℓ n) ≤ 1/2` for `ℓ, n ≥ 0` (since `Y160 ≥ 40 ≥ 11`). -/
theorem exp_neg_Y160_le_half160 {ℓ n : ℝ} (hℓ : 0 ≤ ℓ) (hnn : 0 ≤ n) :
    Real.exp (-(Y160 ℓ n)) ≤ 1 / 2 := by
  have hY : (11 : ℝ) ≤ Y160 ℓ n := by unfold Y160; linarith
  calc Real.exp (-(Y160 ℓ n)) ≤ Real.exp (-11 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 1024 := exp_neg_eleven_le160
    _ ≤ 1 / 2 := by norm_num

/-- Half factor: `exp(−Y160 ℓ n) ≤ β/2` from `exp(−(ℓ+4n)) ≤ β`. -/
theorem exp_neg_Y160_le_beta_half160 {ℓ n β : ℝ}
    (hℓ : 0 ≤ ℓ) (hnn : 0 ≤ n)
    (hβ : Real.exp (-(ℓ + 4 * n)) ≤ β) :
    Real.exp (-(Y160 ℓ n)) ≤ β / 2 := by
  have h1 : Real.exp (-(Y160 ℓ n)) ≤ Real.exp (-(ℓ + 4 * n)) * Real.exp (-1 : ℝ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold Y160; linarith
  have h2 : Real.exp (-(ℓ + 4 * n)) * Real.exp (-1 : ℝ) ≤ β * (1 / 2) :=
    mul_le_mul hβ exp_neg_one_le_half160 (Real.exp_pos _).le
      (le_trans (Real.exp_pos _).le hβ)
  have e : β * (1 / 2) = β / 2 := by ring
  rw [e] at h2
  exact le_trans h1 h2

/-- **Spec factor:** `exp(−Y160 ℓ s) ≤ radius160 Γ₀ Γ / 8` where
`s = |Γ| − |Γ₀|`, given `|Γ₀| ≤ 8ℓ`, `ℓ ≥ 1`.  (Via `exp(Y) ≥ 336(|Γ₀|+1)2^s`:
`exp(12) ≥ 4096`, `exp ℓ ≥ (|Γ₀|+1)/9`, `exp s ≥ 2^s`.) -/
theorem exp_neg_Y160_le_radius160_div_eight {p : ℕ} [Fact p.Prime]
    {Γ0 Γ : Finset (AddChar (ZMod p) ℂ)} {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) (hΓ0 : (Γ0.card : ℝ) ≤ 8 * ℓ) :
    Real.exp (-(Y160 ℓ ((Γ.card - Γ0.card : ℕ) : ℝ)))
      ≤ radius160 Γ0 Γ / 8 := by
  set s : ℕ := Γ.card - Γ0.card with hsdef
  set k : ℝ := (Γ0.card : ℝ) with hkdef
  have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hknn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hexpℓ : ℓ ≤ Real.exp ℓ := by
    have h := Real.add_one_le_exp ℓ; linarith
  have hk9 : k + 1 ≤ 9 * Real.exp ℓ := by
    have h1 : k + 1 ≤ 9 * ℓ := by linarith [hΓ0, hℓ]
    linarith [h1, hexpℓ]
  have hexp12 : (4096 : ℝ) ≤ Real.exp 12 := by
    have h := exp_nat_ge_two_pow160 12
    norm_num at h
    exact h
  have h336 : 336 * (k + 1) ≤ 4096 * Real.exp ℓ := by
    nlinarith [hk9, (Real.exp_pos ℓ).le, hknn]
  have hexps : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := exp_nat_ge_two_pow160 s
  have hkey : 336 * (k + 1) * (2 : ℝ) ^ s ≤ Real.exp (Y160 ℓ (s : ℝ)) := by
    have hYge : (12 : ℝ) + ℓ + (s : ℝ) ≤ Y160 ℓ (s : ℝ) := by
      unfold Y160; linarith [hℓ, hsnn]
    have hexpY : Real.exp (12 + ℓ + (s : ℝ)) ≤ Real.exp (Y160 ℓ (s : ℝ)) :=
      Real.exp_le_exp.mpr hYge
    have hprod : 336 * (k + 1) * (2 : ℝ) ^ s
        ≤ Real.exp 12 * Real.exp ℓ * Real.exp (s : ℝ) := by
      calc 336 * (k + 1) * (2 : ℝ) ^ s = (336 * (k + 1)) * (2 : ℝ) ^ s := by ring
        _ ≤ (4096 * Real.exp ℓ) * Real.exp (s : ℝ) :=
            mul_le_mul h336 hexps (pow_nonneg (by norm_num) _)
              (by positivity)
        _ ≤ (Real.exp 12 * Real.exp ℓ) * Real.exp (s : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp12 (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp 12 * Real.exp ℓ * Real.exp (s : ℝ) := by ring
    have heq : Real.exp (12 + ℓ + (s : ℝ))
        = Real.exp 12 * Real.exp ℓ * Real.exp (s : ℝ) := by
      rw [show (12 + ℓ + (s : ℝ)) = 12 + (ℓ + (s : ℝ)) by ring,
        Real.exp_add, Real.exp_add, mul_assoc]
    rw [heq] at hexpY
    exact le_trans hprod hexpY
  have hpos336 : (0 : ℝ) < 336 * (k + 1) * (2 : ℝ) ^ s := by
    have h1 : (0 : ℝ) < k + 1 := by linarith [hknn]
    positivity
  have heqrad : radius160 Γ0 Γ / 8 = (336 * (k + 1) * (2 : ℝ) ^ s)⁻¹ := by
    unfold radius160 rho0160
    rw [hsdef, hkdef]
    have h1 : (2 : ℝ) ^ (Γ.card - Γ0.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (42 : ℝ) * ((Γ0.card : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [heqrad]
  -- `exp(−Y) = (exp Y)⁻¹ ≤ (336…)⁻¹`.
  have hflip : Real.exp (-(Y160 ℓ (s : ℝ)))
      ≤ (336 * (k + 1) * (2 : ℝ) ^ s)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hpos336).mpr hkey
  exact hflip

/-! ## Part 3: abstract step sequences (`StepRel160`) and bookkeeping -/

/-- **Abstract step relation `StepRel160`** at index `i` (numeric forms of
the `Hstep160` conclusions; sector/spec/half all insert exactly one
character, `γ(i+1) = γ i + 1`). -/
def StepRel160 (α0 : ℝ) (ρseq : ℕ → ℝ) (β α κ m M ssum tsum : ℕ → ℝ)
    (γ g sp h : ℕ → ℕ) (i : ℕ) : Prop :=
  0 ≤ β i ∧ 0 ≤ α i ∧ 0 ≤ κ i ∧ 0 ≤ m i ∧ m i ≤ 1 ∧ 1 ≤ M i ∧ 0 ≤ α0 ∧
  ((α0 * M i / 4 < m i ∧ β i * (1 + m i / 16) ≤ β (i + 1) ∧
      κ i * (β i * α0 / 1024) ≤ κ (i + 1) ∧ α (i + 1) ≤ α i ∧
      γ (i + 1) = γ i + 1 ∧ g (i + 1) = g i + 1 ∧ sp (i + 1) = sp i ∧
      h (i + 1) = h i ∧
      ssum (i + 1) = ssum i + Real.log (1 + m i / 16) ∧
      tsum (i + 1) = tsum i + α0 * M i / 128)
    ∨ (β i / 2 ≤ β (i + 1) ∧ κ i * (ρseq i / 4) ≤ κ (i + 1) ∧
      α i * (ρseq i / 8) ≤ α (i + 1) ∧ α (i + 1) ≤ α i ∧
      γ (i + 1) = γ i + 1 ∧ g (i + 1) = g i ∧ sp (i + 1) = sp i + 1 ∧
      h (i + 1) = h i ∧ ssum (i + 1) = ssum i ∧ tsum (i + 1) = tsum i)
    ∨ (β i / 4 ≤ β (i + 1) ∧ α i / 2 ≤ α (i + 1) ∧ α (i + 1) ≤ α i ∧
      κ i * (β i / 2) ≤ κ (i + 1) ∧
      γ (i + 1) = γ i + 1 ∧ g (i + 1) = g i ∧ sp (i + 1) = sp i ∧
      h (i + 1) = h i + 1 ∧ ssum (i + 1) = ssum i ∧ tsum (i + 1) = tsum i))

/-- **Combined abstract invariants (`invariants160`).**  By induction:
`γ n = γ 0 + n`, `g n + sp n + h n = n`, the β-floor
`β₀(1/4)^{sp n + 2h n} ≤ β n`, the sector product
`β₀(1/4)^{sp n + 2h n}·exp(ssum n) ≤ β n`, and the exponential trigger sum
`α₀(2^{γ₀+g n} − 2^{γ₀})/128 ≤ tsum n ≤ ssum n`. -/
theorem invariants160 {α0 : ℝ} {ρseq : ℕ → ℝ} {β α κ m M ssum tsum : ℕ → ℝ}
    {γ g sp h : ℕ → ℕ} {N : ℕ}
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hstep : ∀ i, i < N → StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    ∀ n, n ≤ N →
      γ n = γ 0 + n ∧ g n + sp n + h n = n ∧ h n ≤ n ∧
      β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) ≤ β n ∧
      β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) * Real.exp (ssum n) ≤ β n ∧
      0 ≤ ssum n ∧ 0 ≤ tsum n ∧ tsum n ≤ ssum n ∧
      α0 * ((2 : ℝ) ^ (γ 0 + g n) - (2 : ℝ) ^ (γ 0)) / 128 ≤ tsum n := by
  intro n hn
  induction n with
  | zero =>
    rw [hg0, hsp0, hh0, hssum0, htsum0] at *
    refine ⟨by simp, by simp, by simp, by simp, by simp, by norm_num,
      by norm_num, by norm_num, by simp⟩
  | succ n ih =>
    have ih' := ih (by omega)
    obtain ⟨hγ, hcnt, hhn, hβfloor, hprod, hssum, htsum, htsumle, htexp⟩ := ih'
    have hstepn := hstep n (by omega)
    obtain ⟨hβnn, _hαnn, _hκnn, hmnn, hm1, _hM1, hα0nn, hcase⟩ := hstepn
    have hβposn : 0 < β n :=
      lt_of_lt_of_le (mul_pos hβ0 (pow_pos (by norm_num) _)) hβfloor
    rcases hcase with hSec | hSpec | hHalf
    · -- Sector step.
      obtain ⟨htrig, hβsec, _hκsec, _hαsec, hγsec, hgsec, hspsec, hhsec,
        hssumsec, htsumsec⟩ := hSec
      have hfac1 : (1 : ℝ) ≤ 1 + m n / 16 := by linarith [hmnn]
      have hlogge : α0 * M n / 128 ≤ Real.log (1 + m n / 16) := by
        have h1 := half_le_log_one_add160 (show (0 : ℝ) ≤ m n / 16 by linarith)
          (show m n / 16 ≤ 1 by linarith [hm1])
        have h2 : (m n / 16) / 2 ≤ Real.log (1 + m n / 16) := h1
        have h3 : α0 * M n / 128 ≤ (m n / 16) / 2 := by linarith [htrig]
        exact le_trans h3 h2
      have htexp' : α0 * ((2 : ℝ) ^ (γ 0 + g (n + 1)) - (2 : ℝ) ^ (γ 0)) / 128
          ≤ tsum (n + 1) := by
        rw [hgsec, htsumsec]
        have hgn : g n ≤ n := by omega
        have hγgn : γ 0 + g n ≤ γ n := by omega
        have hpowle : (2 : ℝ) ^ (γ 0 + g n) ≤ M n :=
          le_trans (pow_le_pow_right₀ (by norm_num) hγgn) (hMpow n)
        have hinc : α0 * (2 : ℝ) ^ (γ 0 + g n) / 128 ≤ α0 * M n / 128 := by
          have := mul_le_mul_of_nonneg_left hpowle hα0nn
          linarith [this]
        have e : γ 0 + (g n + 1) = (γ 0 + g n) + 1 := by omega
        rw [e, pow_succ]
        have e2 : α0 * (((2 : ℝ) ^ (γ 0 + g n)) * 2 - (2 : ℝ) ^ (γ 0)) / 128
            = α0 * ((2 : ℝ) ^ (γ 0 + g n) - (2 : ℝ) ^ (γ 0)) / 128
              + α0 * (2 : ℝ) ^ (γ 0 + g n) / 128 := by ring
        rw [e2]
        linarith [htexp, hinc]
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, htexp'⟩
      · rw [hhsec, hspsec]
        refine le_trans hβfloor (le_trans ?_ hβsec)
        calc β n = β n * 1 := (mul_one _).symm
          _ ≤ β n * (1 + m n / 16) :=
              mul_le_mul_of_nonneg_left hfac1 hβposn.le
      · rw [hhsec, hspsec, hssumsec, Real.exp_add,
          Real.exp_log (by linarith [hmnn] : (0 : ℝ) < 1 + m n / 16)]
        refine le_trans ?_ hβsec
        have e : β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n)
            * (Real.exp (ssum n) * (1 + m n / 16))
            = (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) * Real.exp (ssum n))
              * (1 + m n / 16) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hprod (by linarith [hmnn])
      · rw [hssumsec]
        have hlognn : (0 : ℝ) ≤ Real.log (1 + m n / 16) :=
          Real.log_nonneg hfac1
        linarith [hssum, hlognn]
      · rw [htsumsec]
        have hMnn : (0 : ℝ) ≤ M n := by linarith [_hM1]
        have : (0 : ℝ) ≤ α0 * M n / 128 := by positivity
        linarith [htsum, this]
      · rw [htsumsec, hssumsec]
        linarith [htsumle, hlogge]
    · -- Spec step.
      obtain ⟨hβspec, _hκspec, _hαspec, _hαle, hγspec, hgspec, hspspec, hhspec,
        hssumspec, htsumspec⟩ := hSpec
      refine ⟨by omega, by omega, by omega, ?_, ?_, by rw [hssumspec]; exact hssum,
        by rw [htsumspec]; exact htsum, by rw [htsumspec, hssumspec]; exact htsumle,
        by rw [hgspec, htsumspec]; exact htexp⟩
      · rw [hspspec, hhspec]
        have eexp : sp n + 1 + 2 * h n = (sp n + 2 * h n) + 1 := by omega
        rw [eexp, pow_succ]
        have e : β 0 * ((1 / 4 : ℝ) ^ (sp n + 2 * h n) * (1 / 4))
            = (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n)) / 4 := by ring
        rw [e]
        linarith [hβfloor, hβspec, hβnn]
      · rw [hspspec, hhspec, hssumspec]
        have eexp : sp n + 1 + 2 * h n = (sp n + 2 * h n) + 1 := by omega
        rw [eexp, pow_succ]
        have e : β 0 * ((1 / 4 : ℝ) ^ (sp n + 2 * h n) * (1 / 4)) * Real.exp (ssum n)
            = (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) * Real.exp (ssum n)) / 4 := by ring
        rw [e]
        linarith [hprod, hβspec, hβnn]
    · -- Half step.
      obtain ⟨hβhalf, _hαhalf, _hαle, _hκhalf, hγhalf, hghalf, hsphalf,
        hhhalf, hssumhalf, htsumhalf⟩ := hHalf
      refine ⟨by omega, by omega, by omega, ?_, ?_,
        by rw [hssumhalf]; exact hssum, by rw [htsumhalf]; exact htsum,
        by rw [htsumhalf, hssumhalf]; exact htsumle,
        by rw [hghalf, htsumhalf]; exact htexp⟩
      · rw [hsphalf, hhhalf]
        have eexp : sp n + 2 * (h n + 1) = (sp n + 2 * h n) + 2 := by omega
        rw [eexp, pow_add]
        have e : β 0 * ((1 / 4 : ℝ) ^ (sp n + 2 * h n) * (1 / 4) ^ 2)
            = (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n)) / 16 := by ring
        rw [e]
        linarith [hβfloor, hβhalf, hβnn]
      · rw [hsphalf, hhhalf, hssumhalf]
        have eexp : sp n + 2 * (h n + 1) = (sp n + 2 * h n) + 2 := by omega
        rw [eexp, pow_add]
        have e : β 0 * ((1 / 4 : ℝ) ^ (sp n + 2 * h n) * (1 / 4) ^ 2)
              * Real.exp (ssum n)
            = (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) * Real.exp (ssum n)) / 16 := by ring
        rw [e]
        linarith [hprod, hβhalf, hβnn]

/-- **β-floor, exponential form (`beta_exp_floor160`):**
`exp(−(ℓ+4i)) ≤ β i` for `i ≤ N`. -/
theorem beta_exp_floor160 {α0 : ℝ} {ρseq : ℕ → ℝ} {β α κ m M ssum tsum : ℕ → ℝ}
    {γ g sp h : ℕ → ℕ} {N : ℕ} {ℓ : ℝ}
    (hβ0 : 0 < β 0) (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hα0eq : α0 = 2 * Real.exp (-ℓ)) (hβ0ge : α0 ≤ β 0)
    (hstep : ∀ i, i < N → StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    ∀ i, i ≤ N → Real.exp (-(ℓ + 4 * (i : ℝ))) ≤ β i := by
  intro i hi
  have hinv := invariants160 hβ0 hg0 hsp0 hh0 hssum0 htsum0 hMpow hstep i hi
  obtain ⟨_hγ, hcnt, _hh, hfloor, _hprod, _hssum, _htsum, _htsumle, _htexp⟩ := hinv
  have he_le : sp i + 2 * h i ≤ 2 * i := by omega
  have hexple : Real.exp (-(4 * (i : ℝ))) ≤ (1 / 4 : ℝ) ^ (sp i + 2 * h i) := by
    have h1 : Real.exp (-(4 * (i : ℝ))) ≤ Real.exp (-(2 * ((sp i + 2 * h i : ℕ) : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have h2 : ((sp i + 2 * h i : ℕ) : ℝ) ≤ 2 * (i : ℝ) := by
        exact_mod_cast he_le
      linarith [h2]
    exact le_trans h1 (exp_neg_two_mul_cast_le_quarter_pow160 _)
  have hβ0ge' : Real.exp (-ℓ) ≤ β 0 := by
    rw [hα0eq] at hβ0ge
    have : Real.exp (-ℓ) ≤ 2 * Real.exp (-ℓ) := by
      linarith [(Real.exp_pos (-ℓ)).le]
    exact le_trans this hβ0ge
  calc Real.exp (-(ℓ + 4 * (i : ℝ)))
      = Real.exp (-ℓ) * Real.exp (-(4 * (i : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ β 0 * (1 / 4 : ℝ) ^ (sp i + 2 * h i) :=
        mul_le_mul hβ0ge' hexple (Real.exp_pos _).le hβ0.le
    _ ≤ β i := hfloor

/-- **Bookkeeping (`bookkeeping160`).**  Under `StepRel160`, `α i = β i·κ i`,
`κ 0 = 1`, `2^{γ i} ≤ M i`, `α₀ = 2exp(−ℓ) ≤ 1/2`, `β₀ ≥ α₀`, `β N ≤ 1/2`,
the spec-factor hypothesis `exp(−Y160 ℓ i) ≤ ρseq i / 8`, and **`hN160`**:
`∀ n ≤ N, (n:ℝ) ≤ 1000(ℓ+1)²`:
(a) β-floor and `log(2/β n) ≤ ℓ + 4n + 1`;
(b) `ssum N ≤ ℓ + 4N + 1`, exponential trigger sum
`α₀(2^{γ₀+g N} − 2^{γ₀})/128 ≤ ℓ + 4N + 1` with its `log 2` conversion;
(c) `exp(−Σ_{j<N}Y160 ℓ j) ≤ κ N`, `α₀exp(−Σ) ≤ α N`, and the
`Loss160`-forms `exp(−Loss160 ℓ) ≤ κ N`, `α₀·exp(−Loss160 ℓ) ≤ α N`. -/
theorem bookkeeping160 {α0 : ℝ} {ρseq : ℕ → ℝ} {β α κ m M ssum tsum : ℕ → ℝ}
    {γ g sp h : ℕ → ℕ} {N : ℕ} {ℓ : ℝ}
    (hα0pos : 0 < α0) (hα0le : α0 ≤ 1 / 2) (hα0eq : α0 = 2 * Real.exp (-ℓ))
    (hℓ1 : 1 ≤ ℓ)
    (hβ0 : 0 < β 0) (hβ0ge : α0 ≤ β 0) (_hβ0le : β 0 ≤ 1 / 2)
    (hg0 : g 0 = 0) (hsp0 : sp 0 = 0) (hh0 : h 0 = 0)
    (hssum0 : ssum 0 = 0) (htsum0 : tsum 0 = 0) (hκ0 : κ 0 = 1)
    (hMpow : ∀ i, (2 : ℝ) ^ (γ i) ≤ M i)
    (hαβκ : ∀ i, α i = β i * κ i)
    (hρnn : ∀ i, 0 ≤ ρseq i)
    (hρspec : ∀ i, i ≤ N → Real.exp (-(Y160 ℓ (i : ℝ))) ≤ ρseq i / 8)
    (hβNle : β N ≤ 1 / 2)
    (hN160 : ∀ n : ℕ, n ≤ N → (n : ℝ) ≤ 1000 * (ℓ + 1) ^ 2)
    (hstep : ∀ i, i < N → StepRel160 α0 ρseq β α κ m M ssum tsum γ g sp h i) :
    (∀ n, n ≤ N → β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) ≤ β n) ∧
    (∀ n, n ≤ N → Real.log (2 / β n) ≤ ℓ + 4 * (n : ℝ) + 1) ∧
    ssum N ≤ ℓ + 4 * (N : ℝ) + 1 ∧
    α0 * ((2 : ℝ) ^ (γ 0 + g N) - (2 : ℝ) ^ (γ 0)) / 128 ≤ ℓ + 4 * (N : ℝ) + 1 ∧
    ((γ 0 + g N : ℕ) : ℝ) * Real.log 2
      ≤ Real.log (128 * (ℓ + 4 * (N : ℝ) + 1) / α0 + (2 : ℝ) ^ (γ 0)) ∧
    (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 ∧
    Real.exp (-(∑ j ∈ Finset.range N, Y160 ℓ (j : ℝ))) ≤ κ N ∧
    α0 * Real.exp (-(∑ j ∈ Finset.range N, Y160 ℓ (j : ℝ))) ≤ α N ∧
    Real.exp (-(Loss160 ℓ)) ≤ κ N ∧
    α0 * Real.exp (-(Loss160 ℓ)) ≤ α N := by
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hinv : ∀ n, n ≤ N →
      γ n = γ 0 + n ∧ g n + sp n + h n = n ∧ h n ≤ n ∧
      β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) ≤ β n ∧
      β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) * Real.exp (ssum n) ≤ β n ∧
      0 ≤ ssum n ∧ 0 ≤ tsum n ∧ tsum n ≤ ssum n ∧
      α0 * ((2 : ℝ) ^ (γ 0 + g n) - (2 : ℝ) ^ (γ 0)) / 128 ≤ tsum n :=
    invariants160 hβ0 hg0 hsp0 hh0 hssum0 htsum0 hMpow hstep
  have hβfloors : ∀ i, i ≤ N → Real.exp (-(ℓ + 4 * (i : ℝ))) ≤ β i :=
    beta_exp_floor160 hβ0 hg0 hsp0 hh0 hssum0 htsum0 hMpow hα0eq hβ0ge hstep
  have hlogβ0le : Real.log (2 / β 0) ≤ ℓ := by
    have h2α : (2 : ℝ) / α0 = Real.exp ℓ := by
      rw [hα0eq, Real.exp_neg]
      field_simp
    have hle : (2 : ℝ) / β 0 ≤ (2 : ℝ) / α0 := by
      exact div_le_div_of_nonneg_left (by norm_num) hα0pos hβ0ge
    have h := Real.log_le_log (div_pos (by norm_num) hβ0) hle
    rw [h2α, Real.log_exp] at h
    exact h
  have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [show ((1 / 4 : ℝ)) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have he_le : ∀ n, n ≤ N → sp n + 2 * h n ≤ 2 * n := by
    intro n hn
    have hcnt := (hinv n hn).2.1
    omega
  have hℓβ : ∀ n, n ≤ N → Real.log (2 / β n) ≤ ℓ + 4 * (n : ℝ) + 1 := by
    intro n hn
    have hfloor := (hinv n hn).2.2.2.1
    have hβnpos : 0 < β n :=
      lt_of_lt_of_le (mul_pos hβ0 (pow_pos (by norm_num) _)) hfloor
    have hdenpos : (0 : ℝ) < β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n) := by positivity
    have hle : (2 : ℝ) / β n ≤ 2 / (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n)) :=
      div_le_div_of_nonneg_left (by norm_num) hdenpos hfloor
    have hlogle := Real.log_le_log (div_pos (by norm_num) hβnpos) hle
    have heq : Real.log (2 / (β 0 * (1 / 4 : ℝ) ^ (sp n + 2 * h n)))
        = Real.log (2 / β 0) + ((sp n + 2 * h n : ℕ) : ℝ) * Real.log 4 := by
      rw [Real.log_div (by norm_num) (ne_of_gt hdenpos),
        Real.log_mul hβ0.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow, hlog14,
        Real.log_div (by norm_num) hβ0.ne']
      ring
    have hhlog : ((sp n + 2 * h n : ℕ) : ℝ) * Real.log 4 ≤ 4 * (n : ℝ) := by
      have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hcast : ((sp n + 2 * h n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast he_le n hn
      calc ((sp n + 2 * h n : ℕ) : ℝ) * Real.log 4
          ≤ (2 * (n : ℝ)) * Real.log 4 :=
            mul_le_mul_of_nonneg_right hcast hlog4nn
        _ ≤ (2 * (n : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left log_four_le_two160 (by positivity)
        _ = 4 * (n : ℝ) := by ring
    linarith [hlogle, heq.le, hlogβ0le, hhlog]
  -- ssum bound from the product invariant at N.
  have hinvN := hinv N le_rfl
  obtain ⟨_hγN, _hcntN, _hhN, _hfloorN, hprodN, _hssumNnn, _htsumNnn, htsumleN,
    htexpN⟩ := hinvN
  have hβNpos : 0 < β N :=
    lt_of_lt_of_le (mul_pos hβ0 (pow_pos (by norm_num) _)) _hfloorN
  have hssum_le : ssum N ≤ ℓ + 4 * (N : ℝ) + 1 := by
    have hLHSpos : (0 : ℝ) < β 0 * (1 / 4 : ℝ) ^ (sp N + 2 * h N)
        * Real.exp (ssum N) := by positivity
    have hlogle := Real.log_le_log hLHSpos hprodN
    have hlogβN : Real.log (β N) ≤ Real.log (1 / 2 : ℝ) :=
      Real.log_le_log hβNpos hβNle
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show ((1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlogLHS : Real.log (β 0 * (1 / 4 : ℝ) ^ (sp N + 2 * h N)
          * Real.exp (ssum N))
        = Real.log (β 0) - ((sp N + 2 * h N : ℕ) : ℝ) * Real.log 4 + ssum N := by
      rw [Real.log_mul (by positivity : β 0 * (1 / 4 : ℝ) ^ (sp N + 2 * h N) ≠ 0)
        (Real.exp_ne_zero _),
        Real.log_mul hβ0.ne' (pow_ne_zero _ (by norm_num)),
        Real.log_pow, hlog14, Real.log_exp]
      ring
    have hlog2β0 : Real.log (2 / β 0) = Real.log 2 - Real.log (β 0) :=
      Real.log_div (by norm_num) hβ0.ne'
    have hhlog : ((sp N + 2 * h N : ℕ) : ℝ) * Real.log 4 ≤ 4 * (N : ℝ) := by
      have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hcast : ((sp N + 2 * h N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast he_le N le_rfl
      calc ((sp N + 2 * h N : ℕ) : ℝ) * Real.log 4
          ≤ (2 * (N : ℝ)) * Real.log 4 :=
            mul_le_mul_of_nonneg_right hcast hlog4nn
        _ ≤ (2 * (N : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left log_four_le_two160 (by positivity)
        _ = 4 * (N : ℝ) := by ring
    rw [hlogLHS] at hlogle
    rw [hloghalf] at hlogβN
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [hlogle, hlogβN, hlogβ0le, hhlog, hlog2nn, hlog2β0]
  have htexp_le : α0 * ((2 : ℝ) ^ (γ 0 + g N) - (2 : ℝ) ^ (γ 0)) / 128
      ≤ ℓ + 4 * (N : ℝ) + 1 :=
    le_trans htexpN (le_trans htsumleN hssum_le)
  -- log-2 conversion for the exponential sector sum.
  have hpowle : (2 : ℝ) ^ (γ 0 + g N)
      ≤ 128 * (ℓ + 4 * (N : ℝ) + 1) / α0 + (2 : ℝ) ^ (γ 0) := by
    have hmul : α0 * ((2 : ℝ) ^ (γ 0 + g N) - (2 : ℝ) ^ (γ 0))
        ≤ 128 * (ℓ + 4 * (N : ℝ) + 1) := by linarith [htexp_le]
    have h1 : (2 : ℝ) ^ (γ 0 + g N)
        ≤ (128 * (ℓ + 4 * (N : ℝ) + 1) + α0 * (2 : ℝ) ^ (γ 0)) / α0 := by
      rw [le_div_iff₀ hα0pos]
      have e : (2 : ℝ) ^ (γ 0 + g N) * α0
          = α0 * (2 : ℝ) ^ (γ 0 + g N) := by ring
      rw [e]
      linarith [hmul]
    have heq : (128 * (ℓ + 4 * (N : ℝ) + 1) + α0 * (2 : ℝ) ^ (γ 0)) / α0
        = 128 * (ℓ + 4 * (N : ℝ) + 1) / α0 + (2 : ℝ) ^ (γ 0) := by field_simp
    rwa [heq] at h1
  have hXpos : (0 : ℝ) < 128 * (ℓ + 4 * (N : ℝ) + 1) / α0 + (2 : ℝ) ^ (γ 0) := by
    have h1 : (0 : ℝ) ≤ 128 * (ℓ + 4 * (N : ℝ) + 1) / α0 := by
      apply div_nonneg _ hα0pos.le
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      linarith [hℓnn, hNnn]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (γ 0) := by positivity
    linarith
  have hlogpow : ((γ 0 + g N : ℕ) : ℝ) * Real.log 2
      ≤ Real.log (128 * (ℓ + 4 * (N : ℝ) + 1) / α0 + (2 : ℝ) ^ (γ 0)) :=
    mul_log_two_le_log_of_pow_two_le160 hXpos hpowle
  -- κ/α loss by induction, with `Σ_{j<n} Y160 ℓ j`.
  have hfacSec : ∀ i, i ≤ N →
      Real.exp (-(Y160 ℓ (i : ℝ))) ≤ β i * α0 / 1024 := by
    intro i hi
    have hβi := hβfloors i hi
    have hαexp : Real.exp (-ℓ) ≤ α0 := by
      rw [hα0eq]; linarith [(Real.exp_pos (-ℓ)).le]
    have hβinn : (0 : ℝ) ≤ β i := le_trans (Real.exp_pos _).le hβi
    exact exp_neg_Y160_le_sector_factor160 hℓnn (Nat.cast_nonneg i) hβi hαexp
      hβinn hα0pos.le
  have hfacHalf : ∀ i, i ≤ N → Real.exp (-(Y160 ℓ (i : ℝ))) ≤ β i / 2 := by
    intro i hi
    exact exp_neg_Y160_le_beta_half160 hℓnn (Nat.cast_nonneg i) (hβfloors i hi)
  have hYnn : ∀ i : ℕ, (0 : ℝ) ≤ Y160 ℓ (i : ℝ) :=
    fun i => Y160_nonneg hℓnn (Nat.cast_nonneg i)
  have hloss : ∀ n, n ≤ N →
      Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))) ≤ κ n ∧
      α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))) ≤ α n := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero]
      constructor
      · rw [hκ0]
      · rw [hαβκ 0, hκ0, mul_one, mul_one]
        exact hβ0ge
    | succ n ih =>
      have ih' := ih (by omega)
      obtain ⟨ihκ, ihα⟩ := ih'
      have hstepn := hstep n (by omega)
      obtain ⟨hβnn, _hαnn, hκnn, _hmnn, _hm1, _hM1, _hα0nn, hcase⟩ := hstepn
      have hαnpos : (0 : ℝ) ≤ α n := _hαnn
      have eexp : Real.exp (-(∑ j ∈ Finset.range (n + 1), Y160 ℓ (j : ℝ)))
          = Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
            * Real.exp (-(Y160 ℓ (n : ℝ))) := by
        rw [Finset.sum_range_succ, ← Real.exp_add]
        congr 1
        ring
      have hfac1 : Real.exp (-(Y160 ℓ (n : ℝ))) ≤ 1 := by
        calc Real.exp (-(Y160 ℓ (n : ℝ))) ≤ 1 / 2 :=
              exp_neg_Y160_le_half160 hℓnn (Nat.cast_nonneg n)
          _ ≤ 1 := by norm_num
      rcases hcase with hSec | hSpec | hHalf
      · obtain ⟨_htrig, hβsec, hκsec, _hαsec, _⟩ := hSec
        have hβmono : β n ≤ β (n + 1) := by
          have hmnn : (0 : ℝ) ≤ m n := _hmnn
          calc β n = β n * 1 := (mul_one _).symm
            _ ≤ β n * (1 + m n / 16) :=
                mul_le_mul_of_nonneg_left (by linarith [hmnn]) hβnn
            _ ≤ β (n + 1) := hβsec
        have hκ' : Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
              * Real.exp (-(Y160 ℓ (n : ℝ))) ≤ κ (n + 1) :=
          le_trans (mul_le_mul ihκ (hfacSec n (by omega)) (Real.exp_pos _).le
            hκnn) hκsec
        have hα' : α0 * (Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
              * Real.exp (-(Y160 ℓ (n : ℝ)))) ≤ α (n + 1) := by
          rw [hαβκ (n + 1)]
          have h1 : (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ)))
              ≤ (β n * κ n) * (β n * α0 / 1024) := by
            have h2 : α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
                ≤ β n * κ n := by
              rw [← hαβκ n]; exact ihα
            exact mul_le_mul h2 (hfacSec n (by omega)) (Real.exp_pos _).le
              (mul_nonneg hβnn hκnn)
          have h4 : (β n * κ n) * (β n * α0 / 1024) ≤ β (n + 1) * κ (n + 1) := by
            have e : (β n * κ n) * (β n * α0 / 1024)
                = β n * (κ n * (β n * α0 / 1024)) := by ring
            rw [e]
            exact mul_le_mul hβmono hκsec
              (mul_nonneg hκnn (div_nonneg (mul_nonneg hβnn hα0pos.le) (by norm_num)))
              (le_trans hβnn hβmono)
          have e2 : α0 * (Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
                * Real.exp (-(Y160 ℓ (n : ℝ))))
              = (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ))) := by ring
          rw [e2]
          exact le_trans h1 h4
        rw [eexp]
        exact ⟨hκ', by linarith [hα']⟩
      · obtain ⟨_hβspec, hκspec, hαspec, _⟩ := hSpec
        have hρ4 : Real.exp (-(Y160 ℓ (n : ℝ))) ≤ ρseq n / 4 := by
          have h1 := hρspec n (by omega)
          have h2 : ρseq n / 8 ≤ ρseq n / 4 := by linarith [hρnn n]
          exact le_trans h1 h2
        rw [eexp]
        constructor
        · exact le_trans (mul_le_mul ihκ hρ4 (Real.exp_pos _).le hκnn) hκspec
        · have h1 : (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ)))
              ≤ α n * (ρseq n / 8) :=
            mul_le_mul ihα (hρspec n (by omega)) (Real.exp_pos _).le hαnpos
          have e2 : α0 * (Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
                * Real.exp (-(Y160 ℓ (n : ℝ))))
              = (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ))) := by ring
          rw [e2]
          exact le_trans h1 hαspec
      · obtain ⟨_hβhalf, hαhalf, _hαle, hκhalf, _⟩ := hHalf
        rw [eexp]
        constructor
        · exact le_trans (mul_le_mul ihκ (hfacHalf n (by omega))
            (Real.exp_pos _).le hκnn) hκhalf
        · have h1 : (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ)))
              ≤ α n * (1 / 2) :=
            mul_le_mul ihα (exp_neg_Y160_le_half160 hℓnn (Nat.cast_nonneg n))
              (Real.exp_pos _).le hαnpos
          have e : α n * (1 / 2) = α n / 2 := by ring
          have e2 : α0 * (Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ)))
                * Real.exp (-(Y160 ℓ (n : ℝ))))
              = (α0 * Real.exp (-(∑ j ∈ Finset.range n, Y160 ℓ (j : ℝ))))
                * Real.exp (-(Y160 ℓ (n : ℝ))) := by ring
          rw [e2]
          exact le_trans h1 (by rw [e]; exact hαhalf)
  have hlossN := hloss N le_rfl
  have hsumLoss : (∑ j ∈ Finset.range N, Y160 ℓ (j : ℝ)) ≤ Loss160 ℓ :=
    sum_Y160_le_loss160 hℓ1 (hN160 N le_rfl)
  have hexpLossκ : Real.exp (-(Loss160 ℓ)) ≤ κ N :=
    le_trans (Real.exp_le_exp.mpr (by linarith [hsumLoss])) hlossN.1
  have hexpLossα : α0 * Real.exp (-(Loss160 ℓ)) ≤ α N := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show (-(Loss160 ℓ) : ℝ)
        ≤ -(∑ j ∈ Finset.range N, Y160 ℓ (j : ℝ)) by linarith [hsumLoss])) hα0pos.le
    exact le_trans h1 hlossN.2
  exact ⟨fun n hn => (hinv n hn).2.2.2.1, hℓβ, hssum_le, htexp_le, hlogpow,
    hN160 N le_rfl, hlossN.1, hlossN.2, hexpLossκ, hexpLossα⟩

/-- **Fuel bound conditional on `hN160` (`fuel_bound160_cond`).**
`N ≤ 1000(ℓ+1)²` is exactly the named hypothesis `hN160` (Sanders' step
bound); the Bernstein/β-growth derivation attempt in the file header is
circular, so this implication is the honest form of the fuel bound. -/
theorem fuel_bound160_cond {ℓ : ℝ} {N : ℕ}
    (hN160 : ∀ n : ℕ, n ≤ N → (n : ℝ) ≤ 1000 * (ℓ + 1) ^ 2) :
    (N : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
  hN160 N le_rfl

/-! ## Part 4: concrete state, `Hstep160`, and the aligned iteration -/

/-- **Iteration invariant `Inv160`**: `Γ` dissociated, `Γ₀ ⊆ Γ`, and
`AlignInv159 (1/4) Γ B` (maintained deviation `≤ 1/4`; no cap on `|Γ|`). -/
def Inv160 {p : ℕ} [Fact p.Prime] (Γ0 Γ : Finset (AddChar (ZMod p) ℂ))
    (B : Finset (ZMod p)) : Prop :=
  DissociatedSet Γ ∧ Γ0 ⊆ Γ ∧ AlignInv159 (1 / 4) Γ B

/-- **Named step hypothesis `Hstep160`** (the sub159
`sector_trichotomy159`/`alt1_aligned159`/`trace_align159` package): at every
aligned state (`Inv160`, `T ⊆ B`, `T ⊆ T₀`, `T` nonempty,
`β = |T|/|B| ≤ 1/2`, fixed threshold `α₀ = |T₀|/p`), one of Alt1 / Sector /
Spec / Half, with `Inv160` maintenance at `insert ψ Γ` (deviation budget
`Σρⱼ/2 ≤ ρ₀` spent in the successor `AlignInv159 (1/4)` clause). -/
def Hstep160 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], Odd p →
    ∀ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (T0 : Finset (ZMod p))
      (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)),
    Inv160 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
    ((T.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 →
    ((T.card : ℝ) ^ 2 * ((T.card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ) / 8 ≤ ((P40 T : ℕ) : ℝ))
    ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (T' B' : Finset (ZMod p)) (z : ZMod p),
        ψ ∉ signedSpan108 Γ ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
          ‖fourierCoeff (densityOfSubset T) ψ‖ ∧
        B' = B.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ)) ∧
        T' = T.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ)) ∧
        T' ⊆ T ∧ B' ⊆ B ∧ T' ⊆ B' ∧ T'.Nonempty ∧
        ((T.card : ℝ) / (B.card : ℝ)) *
            (1 + ‖fourierCoeff (densityOfSubset T) ψ‖ / 16)
          ≤ (T'.card : ℝ) / (B'.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) * ((T0.card : ℝ) / (p : ℝ))
          * (B.card : ℝ) / 1024 ≤ (B'.card : ℝ) ∧
        ((P40 T' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv160 Γ0 (insert ψ Γ) B')
    ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (T' B' : Finset (ZMod p)) (z : ZMod p),
        ψ ∉ signedSpan108 Γ ∧
        ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) / 4 <
          ‖fourierCoeff (densityOfSubset T) ψ‖ ∧
        (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T) ψ‖ ∧
        (1 / 8 : ℝ) < ‖fourierCoeff (densityOfSubset B) ψ‖ ∧
        B' = B.filter (fun y => z - y ∈
          bohrSet {ψ} (radius160 Γ0 Γ / 2)) ∧
        T' = T.filter (fun y => z - y ∈
          bohrSet {ψ} (radius160 Γ0 Γ / 2)) ∧
        T' ⊆ T ∧ B' ⊆ B ∧ T' ⊆ B' ∧ T'.Nonempty ∧
        ((T.card : ℝ) / (B.card : ℝ)) / 2 ≤ (T'.card : ℝ) / (B'.card : ℝ) ∧
        (B.card : ℝ) * (radius160 Γ0 Γ / 4) ≤ (B'.card : ℝ) ∧
        ((P40 T' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv160 Γ0 (insert ψ Γ) B')
    ∨ (∃ (ψ : AddChar (ZMod p) ℂ) (B' T' : Finset (ZMod p)) (z : ZMod p),
        ψ ∉ signedSpan108 Γ ∧ ψ + ψ ∈ signedSpan108 Γ ∧
        B' ⊆ B.filter (fun y => z - y ∈ bohrSet {ψ} (1 / 2 : ℝ)) ∧
        T' ⊆ T ∧ B' ⊆ B ∧ T' ⊆ B' ∧ T'.Nonempty ∧ B'.Nonempty ∧
        (T.card : ℝ) / 2 ≤ (T'.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) / 2 ≤ (B'.card : ℝ) ∧
        ((T.card : ℝ) / (B.card : ℝ)) / 4 ≤ (T'.card : ℝ) / (B'.card : ℝ) ∧
        ((P40 T' : ℕ) : ℝ) ≤ ((P40 T : ℕ) : ℝ) ∧
        Inv160 Γ0 (insert ψ Γ) B')

/-- **Dense/second stop (`second_stop160`):** from `|T₀|exp(−D) ≤ |Tᵢ|`,
`Tᵢ ⊆ T₀`, `D ≤ E`: `|T₀|exp(−E) ≤ P40 T₀`. -/
theorem second_stop160 {p : ℕ} [Fact p.Prime]
    {T0 Ti : Finset (ZMod p)} {D E : ℝ}
    (hTsub : Ti ⊆ T0)
    (hTfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Ti.card : ℝ))
    (hDE : D ≤ E) :
    (T0.card : ℝ) * Real.exp (-E) ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hP40mono : ((P40 Ti : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTsub
  calc (T0.card : ℝ) * Real.exp (-E)
      ≤ (T0.card : ℝ) * Real.exp (-D) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hDE]))
          (Nat.cast_nonneg _)
    _ ≤ (Ti.card : ℝ) := hTfloor
    _ ≤ ((P40 Ti : ℕ) : ℝ) := by exact_mod_cast card_le_P40 Ti
    _ ≤ ((P40 T0 : ℕ) : ℝ) := hP40mono

/-- **Alt1 stop (`alt1_stop160`):** from `|T₀|exp(−D) ≤ |Tᵢ|`,
`αᵢ ≥ α₀exp(−D)`, `|M| ≥ 1`, `3D + ℓ ≤ E` and the Alt1 inequality
`|Tᵢ|²αᵢ|M|/8 ≤ P40 Tᵢ ≤ P40 T₀`: `|T₀|²exp(−E)/8 ≤ P40 T₀`. -/
theorem alt1_stop160 {p : ℕ} [Fact p.Prime]
    {T0 Ti : Finset (ZMod p)} {Γ : Finset (AddChar (ZMod p) ℂ)}
    {ℓ D E : ℝ}
    (hTsub : Ti ⊆ T0)
    (hα0eq : ((T0.card : ℝ) / (p : ℝ)) = 2 * Real.exp (-ℓ))
    (hTfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Ti.card : ℝ))
    (hE : 3 * D + ℓ ≤ E)
    (hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ))
    (halt1 : (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ)) *
        ((signedSpan108 Γ).card : ℝ) / 8 ≤ ((P40 Ti : ℕ) : ℝ)) :
    (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8 ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hαge : ((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D) ≤ (Ti.card : ℝ) / (p : ℝ) := by
    have h1 : ((T0.card : ℝ) * Real.exp (-D)) / (p : ℝ) ≤ (Ti.card : ℝ) / (p : ℝ) :=
      (div_le_div_iff_of_pos_right hpposR).mpr hTfloor
    have e : ((T0.card : ℝ) * Real.exp (-D)) / (p : ℝ)
        = ((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D) := by ring
    rwa [e] at h1
  have hT2 : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) ≤ (Ti.card : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hTfloor 2
    have e : ((T0.card : ℝ) * Real.exp (-D)) ^ 2
        = (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) := by
      have e2 : (Real.exp (-D)) ^ 2 = Real.exp (-(2 * D)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, e2]
    rwa [e] at h1
  have hprod : ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))
      ≤ (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ)) :=
    mul_le_mul hT2 hαge (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpposR.le)
      (Real.exp_pos _).le) (sq_nonneg _)
  have hM : (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))
      ≤ (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))
        * ((signedSpan108 Γ).card : ℝ) := by
    calc (Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))
        = ((Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))) * 1 := (mul_one _).symm
      _ ≤ ((Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ)))
          * ((signedSpan108 Γ).card : ℝ) :=
          mul_le_mul_of_nonneg_left hM1
            (mul_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) hpposR.le))
  have htarget : (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8
      ≤ (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))) / 8 := by
    rw [hα0eq]
    have eexp : Real.exp (-(2 * D)) * Real.exp (-ℓ) * Real.exp (-D)
        = Real.exp (-(3 * D + ℓ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-E) ≤ Real.exp (-(3 * D + ℓ)) :=
      Real.exp_le_exp.mpr (by linarith [hE])
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((T0.card : ℝ)))
    have e2 : (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
          * ((2 * Real.exp (-ℓ)) * Real.exp (-D))) / 8
        = ((T0.card : ℝ) ^ 2 * Real.exp (-(3 * D + ℓ))) / 4 := by
      have e3 : ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
            * ((2 * Real.exp (-ℓ)) * Real.exp (-D))
          = (T0.card : ℝ) ^ 2 * (Real.exp (-(2 * D)) * Real.exp (-ℓ) * Real.exp (-D)) * 2 := by
        ring
      rw [e3, eexp]; ring
    rw [e2]
    have hBnn : (0 : ℝ) ≤ (T0.card : ℝ) ^ 2 * Real.exp (-(3 * D + ℓ)) := by positivity
    linarith [hmul, hBnn]
  have hP40mono : ((P40 Ti : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTsub
  calc (T0.card : ℝ) ^ 2 * Real.exp (-E) / 8
      ≤ (((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)))
        * (((T0.card : ℝ) / (p : ℝ)) * Real.exp (-D))) / 8 := htarget
    _ ≤ ((Ti.card : ℝ) ^ 2 * ((Ti.card : ℝ) / (p : ℝ))
        * ((signedSpan108 Γ).card : ℝ)) / 8 := by
        have h := le_trans hprod hM
        linarith [h]
    _ ≤ ((P40 Ti : ℕ) : ℝ) := halt1
    _ ≤ ((P40 T0 : ℕ) : ℝ) := hP40mono

set_option maxHeartbeats 1600000 in
/-- **Aligned iteration (`iteration160`).**  Fuel induction on
`m = fuelNat160 ℓ − s` (every step inserts; at fuel exhaustion Alt1 is
forced by `hN160` applied to a hypothetical insert successor).
Conditional on `Hstep160`, `hN160` (Sanders' step bound — the isolated
missing ingredient), and the init hypotheses (`Γ₀` dissociated,
`|Γ₀| ≤ 8ℓ`, `AlignInv159 (1/4) Γ₀ Binit`, `Tinit ⊆ Binit ∩ T₀`,
`β_init ≥ α₀`, `|T₀|exp(−1000(ℓ+1)²) ≤ |Tinit|`).
Conclusion: `|T₀|²exp(−E160 ℓ)/8 ≤ P40 T₀ ∨ |T₀|exp(−E160 ℓ) ≤ P40 T₀`. -/
theorem iteration160 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (hΓ0dis : DissociatedSet Γ0)
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hΓ0le : (Γ0.card : ℝ) ≤ 8 * ℓ160 T0)
    (hAlignInit : AlignInv159 (1 / 4) Γ0 Binit)
    (hTinitB : Tinit ⊆ Binit) (hTinitT0 : Tinit ⊆ T0) (hTinitne : Tinit.Nonempty)
    (hβinit : ((T0.card : ℝ) / (p : ℝ)) ≤ (Tinit.card : ℝ) / (Binit.card : ℝ))
    (hInitFloor : (T0.card : ℝ) * Real.exp (-(1000 * (ℓ160 T0 + 1) ^ 2))
      ≤ (Tinit.card : ℝ))
    (hHstep : Hstep160)
    (hN160 : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ),
      Γ.card = Γ0.card + s → Inv160 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      (s : ℝ) ≤ 1000 * (ℓ160 T0 + 1) ^ 2) :
    ((T0.card : ℝ) ^ 2 * Real.exp (-(E160 (ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ))
    ∨ ((T0.card : ℝ) * Real.exp (-(E160 (ℓ160 T0))) ≤ ((P40 T0 : ℕ) : ℝ)) := by
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  set α0 : ℝ := (T0.card : ℝ) / (p : ℝ) with hα0def
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓeq : ℓ160 T0 = ℓ := rfl
  set F : ℕ := ⌊1000 * (ℓ + 1) ^ 2⌋₊ with hFdef
  set βinit : ℝ := (Tinit.card : ℝ) / (Binit.card : ℝ) with hβinitdef
  have hΓ0le' : (Γ0.card : ℝ) ≤ 8 * ℓ := hΓ0le
  have hInitFloor' : (T0.card : ℝ) * Real.exp (-(1000 * (ℓ + 1) ^ 2))
      ≤ (Tinit.card : ℝ) := hInitFloor
  have hα0pos : (0 : ℝ) < α0 := div_pos hT0posR hpposR
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hα0pos hα0le
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hα0eq : α0 = 2 * Real.exp (-ℓ) := by
    have hexpℓ : Real.exp ℓ = 2 / α0 := by
      rw [hℓdef]; exact Real.exp_log (div_pos (by norm_num) hα0pos)
    have hhalf : α0 / 2 = Real.exp (-ℓ) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hFle : (F : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
    Nat.floor_le (by positivity)
  have hβinit' : α0 ≤ βinit := hβinit
  have hcard_insert : ∀ (Γ : Finset (AddChar (ZMod p) ℂ)) (ψ : AddChar (ZMod p) ℂ),
      ψ ∉ signedSpan108 Γ → (insert ψ Γ).card = Γ.card + 1 := by
    intro Γ ψ hψ
    have hψΓ : ψ ∉ Γ :=
      fun h => hψ (Sub143TracedTrichotomy.subset_signedSpan108143 Γ h)
    exact Finset.card_insert_of_notMem hψΓ
  -- Successor step count bound from `hN160` (any insert successor).
  have hs1F_of : ∀ (Γ' : Finset (AddChar (ZMod p) ℂ)) (B' T' : Finset (ZMod p))
      (s : ℕ), Γ'.card = Γ0.card + (s + 1) → Inv160 Γ0 Γ' B' → T' ⊆ B' →
      T' ⊆ T0 → T'.Nonempty → s + 1 ≤ F := by
    intro Γ' B' T' s hcard hInv hTB hTT0 hTne
    have hs1R : ((s + 1 : ℕ) : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
      hN160 Γ' B' T' (s + 1) hcard hInv hTB hTT0 hTne
    exact (Nat.le_floor_iff (by positivity)).mpr hs1R
  -- Fuel induction on `m = F − s`.
  have fuel : ∀ m : ℕ, ∀ (Γ : Finset (AddChar (ZMod p) ℂ))
      (B T : Finset (ZMod p)) (s e : ℕ) (D : ℝ),
      Γ.card + m = Γ0.card + F →
      Γ.card = Γ0.card + s →
      s ≤ F → e ≤ 2 * s →
      Inv160 Γ0 Γ B → T ⊆ B → T ⊆ T0 → T.Nonempty →
      βinit * (1 / 4 : ℝ) ^ e ≤ (T.card : ℝ) / (B.card : ℝ) →
      (T0.card : ℝ) * Real.exp (-D) ≤ (T.card : ℝ) →
      D ≤ 1000 * (ℓ + 1) ^ 2 + (s : ℝ) * (40 + 3 * ℓ + 5 * (s : ℝ)) →
      ((T0.card : ℝ) ^ 2 * Real.exp (-(E160 ℓ)) / 8 ≤ ((P40 T0 : ℕ) : ℝ))
      ∨ ((T0.card : ℝ) * Real.exp (-(E160 ℓ)) ≤ ((P40 T0 : ℕ) : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Γ B T s e D hfuel hΓeq hsF he hInv hTB hTT0 hTne hβinv hTfloor hDform
      have hBne : B.Nonempty := hTne.mono hTB
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hBne
      have hTpos : (0 : ℝ) < (T.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hTne
      have hβnn : (0 : ℝ) ≤ (T.card : ℝ) / (B.card : ℝ) :=
        div_nonneg hTpos.le hBpos.le
      have hβpos : (0 : ℝ) < (T.card : ℝ) / (B.card : ℝ) := div_pos hTpos hBpos
      have hsR : (s : ℝ) ≤ 1000 * (ℓ + 1) ^ 2 :=
        le_trans (by exact_mod_cast hsF) hFle
      have hDle : D ≤ Loss160 ℓ := D_le_Loss160_of hℓ1 (Nat.cast_nonneg s) hsR hDform
      -- β exponential floor at this state: `exp(−(ℓ+4s)) ≤ β`.
      have hβexp : Real.exp (-(ℓ + 4 * (s : ℝ))) ≤ (T.card : ℝ) / (B.card : ℝ) := by
        have hexple : Real.exp (-(4 * (s : ℝ))) ≤ (1 / 4 : ℝ) ^ e := by
          have h1 : Real.exp (-(4 * (s : ℝ)))
              ≤ Real.exp (-(2 * (e : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have h2 : (e : ℝ) ≤ 2 * (s : ℝ) := by
              have h' : (e : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast he
              push_cast at h'
              linarith [h']
            linarith [h2]
          exact le_trans h1 (exp_neg_two_mul_cast_le_quarter_pow160 e)
        have hβinitge : Real.exp (-ℓ) ≤ βinit := by
          have h1 : Real.exp (-ℓ) ≤ α0 := by
            rw [hα0eq]; linarith [(Real.exp_pos (-ℓ)).le]
          exact le_trans h1 hβinit'
        calc Real.exp (-(ℓ + 4 * (s : ℝ)))
            = Real.exp (-ℓ) * Real.exp (-(4 * (s : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ βinit * (1 / 4 : ℝ) ^ e :=
              mul_le_mul hβinitge hexple (Real.exp_pos _).le
                (le_trans hα0pos.le hβinit')
          _ ≤ (T.card : ℝ) / (B.card : ℝ) := hβinv
      have hfactorSec : Real.exp (-(Y160 ℓ (s : ℝ)))
          ≤ ((T.card : ℝ) / (B.card : ℝ)) * α0 / 1024 := by
        have hαexp : Real.exp (-ℓ) ≤ α0 := by
          rw [hα0eq]; linarith [(Real.exp_pos (-ℓ)).le]
        exact exp_neg_Y160_le_sector_factor160 hℓnn (Nat.cast_nonneg s)
          hβexp hαexp hβnn hα0pos.le
      have hfactorSpec : Real.exp (-(Y160 ℓ (s : ℝ)))
          ≤ radius160 Γ0 Γ / 8 := by
        have h : Real.exp (-(Y160 ℓ ((Γ.card - Γ0.card : ℕ) : ℝ)))
            ≤ radius160 Γ0 Γ / 8 :=
          exp_neg_Y160_le_radius160_div_eight hℓ1 hΓ0le'
        have hseq : Γ.card - Γ0.card = s := by omega
        rwa [hseq] at h
      have hTfloor_succ : ∀ T' : Finset (ZMod p),
          (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ))) ≤ (T'.card : ℝ) →
          (T0.card : ℝ) * Real.exp (-(D + Y160 ℓ (s : ℝ))) ≤ (T'.card : ℝ) := by
        intro T' hstep'
        have e : Real.exp (-(D + Y160 ℓ (s : ℝ)))
            = Real.exp (-D) * Real.exp (-(Y160 ℓ (s : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (T0.card : ℝ) * Real.exp (-(D + Y160 ℓ (s : ℝ)))
            = ((T0.card : ℝ) * Real.exp (-D)) * Real.exp (-(Y160 ℓ (s : ℝ))) := by
              rw [e]; ring
          _ ≤ (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ))) :=
              mul_le_mul_of_nonneg_right hTfloor (Real.exp_pos _).le
          _ ≤ (T'.card : ℝ) := hstep'
      have hDsucc : D + Y160 ℓ (s : ℝ)
          ≤ 1000 * (ℓ + 1) ^ 2
            + ((s + 1 : ℕ) : ℝ) * (40 + 3 * ℓ + 5 * ((s + 1 : ℕ) : ℝ)) := by
        have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        unfold Y160
        push_cast
        nlinarith [hDform, hsnn]
      by_cases hdense : (1 / 2 : ℝ) < (T.card : ℝ) / (B.card : ℝ)
      · refine Or.inr ?_
        apply second_stop160 hTT0 hTfloor
        unfold E160
        have hLnn := Loss160_nonneg ℓ
        linarith [hDle, hLnn, hℓnn]
      · have hβle : ((T.card : ℝ) / (B.card : ℝ)) ≤ 1 / 2 := not_lt.mp hdense
        -- Sector-step closure.
        have sector_step : ∀ (ψ : AddChar (ZMod p) ℂ) (T' B' : Finset (ZMod p))
            (mψ : ℝ),
            ψ ∉ signedSpan108 Γ → 0 ≤ mψ →
            ((T.card : ℝ) / (B.card : ℝ)) * (1 + mψ / 16)
              ≤ (T'.card : ℝ) / (B'.card : ℝ) →
            ((T.card : ℝ) / (B.card : ℝ)) * α0 * (B.card : ℝ) / 1024
              ≤ (B'.card : ℝ) →
            T' ⊆ T → T' ⊆ B' → T'.Nonempty →
            Inv160 Γ0 (insert ψ Γ) B' →
            ((T0.card : ℝ) ^ 2 * Real.exp (-(E160 ℓ)) / 8 ≤ ((P40 T0 : ℕ) : ℝ))
            ∨ ((T0.card : ℝ) * Real.exp (-(E160 ℓ)) ≤ ((P40 T0 : ℕ) : ℝ)) := by
          intro ψ T' B' mψ hψ hmψnn hβ' hBshrink hT'T hT'B' hT'ne hInv'
          have hB'ne : B'.Nonempty := hT'ne.mono hT'B'
          have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hB'ne
          have hβmono : ((T.card : ℝ) / (B.card : ℝ))
              ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
            calc ((T.card : ℝ) / (B.card : ℝ))
                = ((T.card : ℝ) / (B.card : ℝ)) * 1 := (mul_one _).symm
              _ ≤ ((T.card : ℝ) / (B.card : ℝ)) * (1 + mψ / 16) :=
                  mul_le_mul_of_nonneg_left (by linarith [hmψnn]) hβnn
              _ ≤ (T'.card : ℝ) / (B'.card : ℝ) := hβ'
          have hTeq : ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ) = (T.card : ℝ) :=
            div_mul_cancel₀ _ hBpos.ne'
          have hT'eq : ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) = (T'.card : ℝ) :=
            div_mul_cancel₀ _ hB'pos.ne'
          have hstepT : (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ))) ≤ (T'.card : ℝ) := by
            calc (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ)))
                ≤ (T.card : ℝ)
                    * (((T.card : ℝ) / (B.card : ℝ)) * α0 / 1024) :=
                  mul_le_mul_of_nonneg_left hfactorSec (Nat.cast_nonneg _)
              _ = ((T.card : ℝ) / (B.card : ℝ))
                  * (((T.card : ℝ) / (B.card : ℝ)) * α0 * (B.card : ℝ) / 1024) := by
                  nth_rewrite 1 [← hTeq]; ring
              _ ≤ ((T.card : ℝ) / (B.card : ℝ)) * (B'.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hBshrink hβnn
              _ ≤ ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hβmono (Nat.cast_nonneg _)
              _ = (T'.card : ℝ) := hT'eq
          have hTfloor' := hTfloor_succ T' hstepT
          have hβinv' : βinit * (1 / 4 : ℝ) ^ e
              ≤ (T'.card : ℝ) / (B'.card : ℝ) := le_trans hβinv hβmono
          have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
            rw [hcard_insert Γ ψ hψ, hΓeq]; omega
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
          exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) e
            (D + Y160 ℓ (s : ℝ))
            (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
            hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
        obtain hstepout := hHstep hpodd Γ0 T0 Γ B T hInv hTB hTT0 hTne hβle
        rcases hstepout with halt1 | hSec | hSpec | hHalf
        · refine Or.inl ?_
          have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
            have h0mem : (signedSpan108 Γ).card ≠ 0 :=
              (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
          apply alt1_stop160 (ℓ := ℓ) (D := D) (E := E160 ℓ)
            hTT0 hα0eq hTfloor _ hM1 halt1
          unfold E160
          have hLnn := Loss160_nonneg ℓ
          linarith [hDle, hLnn, hℓnn]
        · obtain ⟨ψ, T', B', _z, hψ, _htrig, _hB'eq, _hT'eq, hT'T,
            _hB'B, hT'B', hT'ne, hβinc, hBshrink, _hPle, hInv'⟩ := hSec
          exact sector_step ψ T' B' _ hψ (norm_nonneg _) hβinc hBshrink
            hT'T hT'B' hT'ne hInv'
        · obtain ⟨ψ, T', B', _z, hψ, _htrig, _hm1, _hm2, _hB'eq, _hT'eq,
            hT'T, _hB'B, hT'B', hT'ne, hβspec', hBshrink, _hPle, hInv'⟩ := hSpec
          have hB'ne : B'.Nonempty := hT'ne.mono hT'B'
          have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hB'ne
          have hstepT : (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ)))
              ≤ (T'.card : ℝ) := by
            calc (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ)))
                ≤ (T.card : ℝ) * (radius160 Γ0 Γ / 8) :=
                  mul_le_mul_of_nonneg_left hfactorSpec (Nat.cast_nonneg _)
              _ = ((T.card : ℝ) / (B.card : ℝ)) * (B.card : ℝ)
                    * (radius160 Γ0 Γ / 8) := by
                  rw [div_mul_cancel₀ _ hBpos.ne']
              _ = (((T.card : ℝ) / (B.card : ℝ)) / 2)
                    * ((B.card : ℝ) * (radius160 Γ0 Γ / 4)) := by ring
              _ ≤ ((T'.card : ℝ) / (B'.card : ℝ)) * (B'.card : ℝ) :=
                  mul_le_mul hβspec' hBshrink
                    (mul_nonneg (Nat.cast_nonneg _)
                      (div_nonneg (radius160_nonneg Γ0 Γ) (by norm_num)))
                    (by linarith [hβnn])
              _ = (T'.card : ℝ) := div_mul_cancel₀ _ hB'pos.ne'
          have hTfloor' := hTfloor_succ T' hstepT
          have hβinv' : βinit * (1 / 4 : ℝ) ^ (e + 1)
              ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
            calc βinit * (1 / 4 : ℝ) ^ (e + 1)
                = (βinit * (1 / 4 : ℝ) ^ e) / 4 := by
                  rw [pow_succ]; ring
              _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 4 := by linarith [hβinv]
              _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 2 := by linarith [hβnn]
              _ ≤ (T'.card : ℝ) / (B'.card : ℝ) := hβspec'
          have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
            rw [hcard_insert Γ ψ hψ, hΓeq]; omega
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
          exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) (e + 1)
            (D + Y160 ℓ (s : ℝ))
            (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
            hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
        · obtain ⟨ψ, B', T', _z, hψ, _hψψ, _hB'trace, hT'T, _hB'B,
            hT'B', hT'ne, _hB'ne, hTcard, _hBcard, hβhalf, _hPle, hInv'⟩ := hHalf
          have hTfloor' : (T0.card : ℝ)
              * Real.exp (-(D + Y160 ℓ (s : ℝ))) ≤ (T'.card : ℝ) := by
            apply hTfloor_succ
            calc (T.card : ℝ) * Real.exp (-(Y160 ℓ (s : ℝ)))
                ≤ (T.card : ℝ) * (1 / 2) :=
                  mul_le_mul_of_nonneg_left
                    (exp_neg_Y160_le_half160 hℓnn (Nat.cast_nonneg s))
                    (Nat.cast_nonneg _)
              _ = (T.card : ℝ) / 2 := by ring
              _ ≤ (T'.card : ℝ) := hTcard
          have hβinv' : βinit * (1 / 4 : ℝ) ^ (e + 2)
              ≤ (T'.card : ℝ) / (B'.card : ℝ) := by
            calc βinit * (1 / 4 : ℝ) ^ (e + 2)
                = (βinit * (1 / 4 : ℝ) ^ e) / 16 := by
                  rw [pow_add]; ring
              _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 16 := by linarith [hβinv]
              _ ≤ (((T.card : ℝ) / (B.card : ℝ))) / 4 := by linarith [hβnn]
              _ ≤ (T'.card : ℝ) / (B'.card : ℝ) := hβhalf
          have hΓ'card : (insert ψ Γ).card = Γ0.card + (s + 1) := by
            rw [hcard_insert Γ ψ hψ, hΓeq]; omega
          have hs1F : s + 1 ≤ F :=
            hs1F_of (insert ψ Γ) B' T' s hΓ'card hInv' hT'B'
              (hT'T.trans hTT0) hT'ne
          exact ih (m - 1) (by omega) (insert ψ Γ) B' T' (s + 1) (e + 2)
            (D + Y160 ℓ (s : ℝ))
            (by rw [hcard_insert Γ ψ hψ]; omega) hΓ'card hs1F (by omega)
            hInv' hT'B' (hT'T.trans hTT0) hT'ne hβinv' hTfloor' hDsucc
  have hInvInit : Inv160 Γ0 Γ0 Binit :=
    ⟨hΓ0dis, Finset.Subset.refl Γ0, hAlignInit⟩
  have hfin := fuel F Γ0 Binit Tinit 0 0 (1000 * (ℓ + 1) ^ 2)
    (by omega) (by simp) (Nat.zero_le F) (by simp) hInvInit hTinitB
    hTinitT0 hTinitne (by simp [hβinitdef]) hInitFloor' (by simp)
  rwa [hℓeq]

/-! ## Part 5: init (`init160`) -/

/-- **Init (`init160`).**  `Γ₀` maximal dissociated in `Spec_{1/2}(T₀)`
(sub154), `|Γ₀| ≤ 8ℓ` (sub146 Bernstein at `η = 1/2`), a maximizing
translate `z₀` (double count), `AlignInv159 (1/8) Γ₀ B_init`,
`β_init ≥ α₀`, `α_init ≤ α₀`, `T_init ⊆ B_init ∩ T₀` nonempty, and the
init floor `|T₀|·exp(−1000(ℓ+1)²) ≤ |T_init|`. -/
theorem init160 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      DissociatedSet Γ0 ∧
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) ∧
      (Γ0.card : ℝ) ≤ 8 * ℓ160 T0 ∧
      AlignInv159 (1 / 8) Γ0
        ((bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)) ∧
      ((T0.card : ℝ) / (p : ℝ))
        ≤ ((T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ∧
      (((T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)
        / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) ∧
      (T0.card : ℝ) * Real.exp (-(1000 * (ℓ160 T0 + 1) ^ 2))
        ≤ ((T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ∧
      (T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
        ⊆ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b) ∧
      (T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 ∧
      (T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).Nonempty := by
  classical
  obtain ⟨Γ0, hdis, hspec, hmax⟩ :=
    Sub154FreshGamma.exists_maximal_dissociated_spec_span154 (T := T0)
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  set α0 : ℝ := (T0.card : ℝ) / (p : ℝ) with hα0def
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓeq : ℓ160 T0 = ℓ := rfl
  set B0 : Finset (ZMod p) := bohrSet Γ0 (rho0160 Γ0) with hB0def
  have hα0pos : (0 : ℝ) < α0 := div_pos hT0posR hpposR
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hα0pos hα0le
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  -- `|Γ₀| ≤ 8ℓ` via Bernstein at `η = 1/2`.
  have hcardle : (Γ0.card : ℝ) ≤ 8 * ℓ := by
    have hσ := card_mul_sq_le_of_dissociated146 hT0ne hdis
      (η := 1 / 2) (by norm_num) (fun γ hγ => (hspec γ hγ).le)
    have hlogle : Real.log ((p : ℝ) / (T0.card : ℝ)) ≤ ℓ := by
      have heq1 : (p : ℝ) / (T0.card : ℝ) = 1 / α0 := by
        rw [hα0def]; field_simp
      have hle : (1 : ℝ) / α0 ≤ 2 / α0 :=
        (div_le_div_iff_of_pos_right hα0pos).mpr (by norm_num)
      have h := Real.log_le_log (by positivity : (0 : ℝ) < 1 / α0) hle
      rwa [← heq1] at h
    have hquarter : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [hquarter] at hσ
    linarith [hσ, hlogle]
  -- Double count: `Σ_z |T₀ ∩ (z+B₀)| = |T₀|·|B₀|`.
  have hB0ne : B0.Nonempty :=
    ⟨0, zero_mem_bohrSet (rho0160_nonneg Γ0)⟩
  have hB0posR : (0 : ℝ) < (B0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB0ne
  have hScard : ∀ z : ZMod p,
      ((T0.filter (fun t => t - z ∈ B0)).card : ℝ)
        = ∑ t ∈ T0, (if t - z ∈ B0 then (1 : ℝ) else 0) := by
    intro z
    rw [Finset.card_filter]
    simp
  have hinner : ∀ t : ZMod p,
      (∑ z ∈ Finset.univ, (if t - z ∈ B0 then (1 : ℝ) else 0)) = (B0.card : ℝ) := by
    intro t
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij (fun z _ => t - z)
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro a _ b _ hab
      calc a = t - (t - a) := by abel
        _ = t - (t - b) := by rw [hab]
        _ = b := by abel
    · intro b hb
      refine ⟨t - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have e : t - (t - b) = b := by abel
        rw [e]; exact hb
      · have e : t - (t - b) = b := by abel
        exact e
  have hsum_eq : (∑ z ∈ Finset.univ,
        ((T0.filter (fun t => t - z ∈ B0)).card : ℝ))
      = (T0.card : ℝ) * (B0.card : ℝ) := by
    calc (∑ z ∈ Finset.univ, ((T0.filter (fun t => t - z ∈ B0)).card : ℝ))
        = ∑ z ∈ Finset.univ, ∑ t ∈ T0,
            (if t - z ∈ B0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun z _ => hScard z
      _ = ∑ t ∈ T0, ∑ z ∈ Finset.univ,
            (if t - z ∈ B0 then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _t ∈ T0, (B0.card : ℝ) :=
          Finset.sum_congr rfl fun t _ => hinner t
      _ = (T0.card : ℝ) * (B0.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSeq : ∀ z : ZMod p, T0.filter (fun t => t - z ∈ B0)
      = T0 ∩ B0.image (fun b => z + b) := by
    intro z
    ext t
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨ht, hb⟩
      exact ⟨ht, t - z, hb, by abel⟩
    · rintro ⟨ht, b, hb, rfl⟩
      refine ⟨ht, ?_⟩
      have e : z + b - z = b := add_sub_cancel_left z b
      rwa [e]
  obtain ⟨z0, hz0⟩ : ∃ z : ZMod p, α0 * (B0.card : ℝ)
      ≤ ((T0.filter (fun t => t - z ∈ B0)).card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    have hlt : (∑ z ∈ Finset.univ,
          ((T0.filter (fun t => t - z ∈ B0)).card : ℝ))
        < ∑ _z ∈ Finset.univ, (α0 * (B0.card : ℝ)) :=
      Finset.sum_lt_sum (fun z _ => (hcon z).le)
        ⟨0, Finset.mem_univ 0, hcon 0⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul] at hlt
    have heq : (p : ℝ) * (α0 * (B0.card : ℝ))
        = (T0.card : ℝ) * (B0.card : ℝ) := by
      rw [hα0def]; field_simp
    rw [heq] at hlt
    linarith [hsum_eq, hlt]
  rw [hSeq z0] at hz0
  -- `B_init = image (z₀ + ·) B₀`, `T_init = T₀ ∩ B_init`.
  have hBinitcard : (B0.image (fun b => z0 + b)).card = B0.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    exact add_left_cancel_iff.mp hab
  have hAlign : AlignInv159 (1 / 8) Γ0 (B0.image (fun b => z0 + b)) := by
    refine ⟨z0, ?_⟩
    intro y hy η hη
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
    change z0 + b = y at hby
    subst hby
    have hb' : b ∈ bohrSet Γ0 (rho0160 Γ0) := hb
    have hdev : ‖η b - 1‖ ≤ rho0160 Γ0 := mem_bohrSet.mp hb' η hη
    have e : η (z0 + b) - η z0 = η z0 * (η b - 1) := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [e, norm_mul, AddChar.norm_apply, one_mul]
    exact le_trans hdev (rho0160_le_one_div_eight Γ0)
  have hβinit : α0 ≤ ((T0 ∩ B0.image (fun b => z0 + b)).card : ℝ)
      / ((B0.image (fun b => z0 + b)).card : ℝ) := by
    rw [hBinitcard, le_div_iff₀ hB0posR]
    exact hz0
  have hαinit : (((T0 ∩ B0.image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ α0 := by
    rw [hα0def]
    exact (div_le_div_iff_of_pos_right hpposR).mpr
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
  -- Init floor via the Bohr size bound.
  have hB0ge : ((rho0160 Γ0 / 10) ^ Γ0.card) * (p : ℝ) ≤ (B0.card : ℝ) := by
    have h := pow_card_mul_le_card_bohrSet (Γ := Γ0) (ρ := rho0160 Γ0)
      (rho0160_nonneg Γ0)
      (le_trans (rho0160_le_one_div_42 Γ0) (by norm_num))
    rwa [ZMod.card p] at h
  have hfloor : (T0.card : ℝ) * Real.exp (-(1000 * (ℓ + 1) ^ 2))
      ≤ ((T0 ∩ B0.image (fun b => z0 + b)).card : ℝ) := by
    have hlog10rho : Real.log (10 / rho0160 Γ0) ≤ 13 + ℓ := by
      have e10 : (10 : ℝ) / rho0160 Γ0 = 420 * ((Γ0.card : ℝ) + 1) := by
        unfold rho0160
        have hk : (0 : ℝ) < 42 * ((Γ0.card : ℝ) + 1) := by positivity
        field_simp
        ring
      have hlog420 : Real.log (420 : ℝ) ≤ 9 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h9 := exp_nat_ge_two_pow160 9
        norm_num at h9
        push_cast at h9
        linarith [h9]
      have hlog9 : Real.log (9 : ℝ) ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h4 := exp_nat_ge_two_pow160 4
        norm_num at h4
        push_cast at h4
        linarith [h4]
      have hlogℓ : Real.log ℓ ≤ ℓ := by
        have h := Real.log_le_sub_one_of_pos hℓpos
        linarith
      have hlogk1 : Real.log ((Γ0.card : ℝ) + 1) ≤ 4 + ℓ := by
        have hkle : (Γ0.card : ℝ) + 1 ≤ 9 * ℓ := by linarith [hcardle, hℓ1]
        have h1 : Real.log ((Γ0.card : ℝ) + 1) ≤ Real.log (9 * ℓ) :=
          Real.log_le_log (by positivity) hkle
        have h2 : Real.log (9 * ℓ) = Real.log 9 + Real.log ℓ :=
          Real.log_mul (by norm_num) hℓpos.ne'
        linarith [h1, h2.le, hlog9, hlogℓ]
      rw [e10, Real.log_mul (by norm_num) (by positivity : ((Γ0.card : ℝ) + 1) ≠ 0)]
      linarith [hlog420, hlogk1]
    have hkmul : (Γ0.card : ℝ) * Real.log (10 / rho0160 Γ0)
        ≤ 1000 * (ℓ + 1) ^ 2 := by
      have hlognn : (0 : ℝ) ≤ Real.log (10 / rho0160 Γ0) := by
        apply Real.log_nonneg
        have hρ := rho0160_pos Γ0
        rw [one_le_div hρ]
        calc rho0160 Γ0 ≤ 1 / 42 := rho0160_le_one_div_42 Γ0
          _ ≤ 10 := by norm_num
      calc (Γ0.card : ℝ) * Real.log (10 / rho0160 Γ0)
          ≤ (8 * ℓ) * (13 + ℓ) :=
            mul_le_mul hcardle hlog10rho hlognn (by linarith [hℓ1])
        _ ≤ 1000 * (ℓ + 1) ^ 2 := by nlinarith [sq_nonneg ℓ, hℓ1]
    have hexple : Real.exp (-(1000 * (ℓ + 1) ^ 2))
        ≤ (rho0160 Γ0 / 10) ^ Γ0.card := by
      have hpos : (0 : ℝ) < rho0160 Γ0 / 10 := by
        have := rho0160_pos Γ0; positivity
      have hlogeq : Real.log (rho0160 Γ0 / 10) = -Real.log (10 / rho0160 Γ0) := by
        have e : rho0160 Γ0 / 10 = (10 / rho0160 Γ0)⁻¹ := by rw [inv_div]
        rw [e, Real.log_inv]
      have heqpow : (rho0160 Γ0 / 10) ^ Γ0.card
          = Real.exp (-((Γ0.card : ℝ) * Real.log (10 / rho0160 Γ0))) := by
        rw [← Real.exp_log hpos, ← Real.exp_nat_mul, hlogeq]
        congr 1
        ring
      rw [heqpow]
      exact Real.exp_le_exp.mpr (by linarith [hkmul])
    calc (T0.card : ℝ) * Real.exp (-(1000 * (ℓ + 1) ^ 2))
        ≤ (T0.card : ℝ) * (rho0160 Γ0 / 10) ^ Γ0.card :=
          mul_le_mul_of_nonneg_left hexple (Nat.cast_nonneg _)
      _ = α0 * (((rho0160 Γ0 / 10) ^ Γ0.card) * (p : ℝ)) := by
          rw [hα0def]
          field_simp
      _ ≤ α0 * (B0.card : ℝ) :=
          mul_le_mul_of_nonneg_left hB0ge hα0pos.le
      _ ≤ ((T0 ∩ B0.image (fun b => z0 + b)).card : ℝ) := hz0
  have hTinitne : (T0 ∩ B0.image (fun b => z0 + b)).Nonempty := by
    have hpos : (0 : ℝ) < ((T0 ∩ B0.image (fun b => z0 + b)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hα0pos hB0posR) hz0
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨Γ0, z0, hdis, hspec, hmax, ?_, hAlign, hβinit, hαinit, ?_,
    Finset.inter_subset_right, Finset.inter_subset_left, hTinitne⟩
  · rwa [hℓeq]
  · rw [hℓeq]; exact hfloor

/-! ## Part 6: budget (`budget160`, no `hlogp`) -/

/-- **Budget (`budget160`):** `E160 (log(2/α₀)) ≤ 363k` under exactly the
sub117 inputs (`hk88`, `hk2`, `hMdbl1`, `hlogMdbl`, `α₀ ≥ 1/(34Mdbl⁴)`,
`0 < α₀ ≤ 1/2`).  **No `hlogp` hypothesis.**  Proof: `ℓ ≥ 1`,
`(ℓ+1)⁴ ≤ 16ℓ⁴`, `ℓ + 5 ≤ 6ℓ⁴`, so `E160 ℓ ≤ 326400006·ℓ⁴`, and
sub149's `budget149_ineq` (`C ≤ 1.4e9`) gives `≤ 363k`. -/
theorem budget160 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    E160 (Real.log (2 / α0)) ≤ 363 * k := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := by
    have h := one_le_pow₀ hℓ1 (n := 4)
    exact h
  have hℓle : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : E160 ℓ ≤ 326400006 * ℓ ^ 4 := by
    unfold E160 Loss160
    nlinarith [hpow4, hℓ4ge1, hℓle]
  refine le_trans hEle ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

end Erdos787Analytic.Sub160AlignedIteration
