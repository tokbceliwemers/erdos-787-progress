import Erdos787Analytic.Sub479KM
import Erdos787Analytic.Sub446Cor

/-!
# Sub482: FibreLoss476 on good fibres — disproof (universal), produced `E = S` fit,
# `r ≥ 1` budget obstruction from `tau44`, and the discNorm442 ↔ pairSet translation

Scratch only: `C:\Temp\opencode\sub482_fibre.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub482_fibre.lean` (retry once on olean errors).
No `sorry` / `native_decide`. Namespace `Erdos787Analytic.Sub486Fibre`.

## Exact objects read (quoted in §0 by `Iff.rfl`/`rfl`)

* `FibreLoss476` (Sub479KM:594-600): for **every** `N, S, E ⊆ S` nonempty with
  `E = S` or `E = extSet38 S r y`, `y ∈ goodPrefixes S (tau44 τ₁ (8exp(363kf))) r`
  (**no** produced/density/`r < kf` hypothesis anywhere),
  `exp(CKM·ℓ_E¹²) ≤ 8·exp(363kf)`, `ℓ_E = log(2N/|E|)`.
* `KMInput230le265 C` (Sub302): integers `T ⊆ [0,M]`, `0 < |T| ≤ M`,
  `|T|²·exp(-C·log(2M/|T|)¹²) ≤ midRepInt T`. At `M = N` via representatives
  Sub479 `km_pairSet_subset476` gives, for `E ⊆ S ⊆ ZMod N` (`N` odd),
  `|E|²·exp(-CKM·ℓ_E¹²) ≤ pairSet241c S E`. Hence KM + `FibreLoss476` ⇒
  `FibreUniformInt255` ⇒ `WeightedAt` is Sub479's skeleton; the question is
  whether `FibreLoss476` itself can be proved on good fibres.
* `pairSet241c S U = #{(a,b) ∈ U×U : a+b ∈ 2S}` (Sub241c:127-129; **both**
  coordinates in `U`, the `2S` is from the first argument). Sub252 transfer:
  `pairSet241c (X''.image f) V = intPairCount X'' (preimage V)`,
  `intPairCount X A = #{(a,b) ∈ A×A : a+b ∈ {z+z : z ∈ X}}`.
* `tau44 τ₁ K r = τ₁/(2K)^(r-1)` (Sub44Propagation, TuranConflict:14059);
  `τ₁ = tau1Canon S = midRepSum44 S/(2|S|)` (Sub57FinalAssembly:17102).
  Good fibres satisfy only `τ_r ≤ |E_y|` (`tau44_le_card_..._of_mem_goodPrefixes`).
* `discNorm442 B W X' T = (Σ_{x∈T,y∈X'} [x+y∈W]·(|W|/|B|)⁻¹)/(|T||X'|)`
  (Sub446Cor:334-337). **Correction to the assignment's premise:**
  `discNorm442 ≤ 1-1/d` (the trim *carrier* branch, Sub438 `trim438`) is an
  **upper** bound on the pair count `Σ[x+y∈W] ≤ (1-1/d)·γ_W·|T||X'|`, not a
  lower bound. The lower bound `(1-1/d)·γ_W·|T||X'| ≤ Σ[x+y∈W]` is the
  *kept-row* branch (`rowMean438 ≥ 1-1/d` on `kept438`). §5 formalises both
  directions for `B = univ`, `W = 2S`, `T = X' = U`, where the pair count is
  exactly `pairSet241c S U`.

## Verdicts proved

1. **Universal `FibreLoss476` is false** for every `CKM > 0` and every `kf`
   (`not_fibreLoss476_482`, §2): already its `E = S` clause, with
   `S = {0} ⊆ ZMod (2^m)`, `m` large, gives `ℓ_S = (m+1)·log 2` with
   `CKM·ℓ_S¹² > 363kf + log 8`. The definition has no produced/density input,
   so no proof from KM (or anything) exists; Sub479's implication
   `KM + FibreLoss476 ⇒ WeightedAt` is vacuous as stated. A produced-tuple
   restriction is essential and is absent from `FibreLoss476`.
2. **Produced `E = S` fits eventually** (`budget_at_S482`, §3): at a
   `ProducedTuple209` with `2 ≤ kf`, Sub230 `density34_min230` +
   `log_two_mul_div_le230` give `0 ≤ ℓ_S ≤ 1000·log kf + 3000`
   (i.e. `ℓ_S = O(log kf)`, **not** `O(kf²)`; the prompt's
   `ℓ ≥ log(34·Dd⁴) ≈ 724·log kf` is the matching lower scale from
   `|S| ≤ N/(17Dd⁴)`-type density, and `kf ≫ (log kf)¹²` is exactly why the
   budget `CKM·ℓ_S¹² ≤ 363kf + log 8` eventually holds, via Sub230
   `exists_kf0_km230`). Also `τ₁ ≥ |S|/(2K)` from KM + this budget
   (`tau1Canon_ge_of_km_budget482`).
3. **`r ≥ 1` fibres: the `tau44` size guarantee overshoots the budget**
   (§4). From `|E_y| ≥ τ_r` alone one gets only
   `ℓ_{E_y} ≤ log(2N/τ_r) = ℓ_S + log(|S|/τ₁) + (r-1)·log(2K) ≤ ℓ_S + r·log(2K)`
   (KM + §3(2) for the `τ₁` step). Already the threshold
   `L_2 = log(2N/τ_2) ≥ 363kf + log 16` (r = 2, unconditional from
   `τ₁ ≤ |S|`), and `ℓ_S + r·log(2K) ≥ 363kf` for every `r ≥ 1`, so
   eventually in `kf` (any fixed `CKM > 0`; at `CKM ≥ 1` by Sub257
   `km_budget_fail_rge1_256` for all `kf ≥ 2`) `exp(CKM·L¹²) > K`:
   the `τ_r`-implied ℓ-bound **violates** the FibreLoss budget.
   FibreLoss at level `r ≥ 1` would require
   `ℓ_{E_y} ≲ ((363kf+log 8)/CKM)^{1/12} ≈ kf^{1/12}`, i.e. a fibre-size
   lower bound `|E_y| ≥ 2N·exp(-O(kf^{1/12}))`, vastly stronger than
   `|E_y| ≥ τ_r = τ₁/(2K)^{r-1}` whose log-scale loses `log(2K) ≈ 363kf`
   **per level**. So KM + `tau44` + produced `ℓ_S` cannot prove FibreLoss
   for `r ≥ 1`; this is a proof-obstruction, not a disproof of the
   produced-restricted statement (actual fibres may exceed `τ_r`).
   `ell_good_obstruction482` packages: eventually at produced tuples,
   `ℓ_{E_y} ≤ ℓ_S + r·log(2K)` **and** `exp(CKM·(ℓ_S + r·log(2K))¹²) > K`.
4. **discNorm ↔ pairSet** (§5): `pairSet241c S U = γ·|U|²·discNorm442 univ (2S) U U`
   with `γ = |2S|/N`. Kept-branch lower bound `disc ≥ 1-ε` gives
   `|U|² ≤ K·pairSet S U` whenever `1 ≤ K(1-ε)γ`
   (`fibre_sq_le_of_disc_ge482`), hence (Sub479 modular→integer bridge)
   `WeightedAt` from disc lower bounds on `S` and good fibres
   (`weightedAt_of_disc482`) — KM unused. The trim carrier branch
   `disc ≤ 1-1/d` gives the **opposite** inequality
   `pairSet S U ≤ (1-1/d)·γ·|U|²` (`pairSet_le_of_disc_le482`), which cannot
   feed FibreUniform; in-tree it is consumed as a density gain (Sub435
   iterator), not as a pair-count lower bound. KM itself is the disc lower
   bound `disc ≥ exp(-CKM·ℓ_U¹²)/γ` (`disc_ge_of_km482`), which is
   `≥ 1/(Kγ)` iff the §2/§3 budget — the same circle as Sub479 §4.
   At produced tuples `K(1-1/(9216kf²))γ ≥ 1` eventually
   (`exists_kf0_Kgamma482`, via `density34` + Sub230 eventual budget), so
   the kept branch *would* close the route if it held for fibres
   `E_y × E_y`; trim438 does not provide it (carrier alternative).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub479KM
open scoped Pointwise

namespace Erdos787Analytic.Sub486Fibre

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Exact specifications -/

/-- `FibreLoss476` quoted precisely (Sub479KM:594-600). Note: no produced,
density, or `r < kf` hypothesis — this is the source of §2. -/
theorem fibreLoss476_spec482 (CKM : ℝ) (kf : ℕ) :
    FibreLoss476 CKM kf ↔
      ∀ {N : ℕ} [NeZero N] {S E : Finset (ZMod N)}, E ⊆ S → E.Nonempty →
        (E = S ∨ ∃ r y, y ∈ goodPrefixes S
            (tau44 (Sub57FinalAssembly.tau1Canon S) (8 * Real.exp (363 * (kf : ℝ)))) r
            ∧ E = extSet38 S r y) →
        Real.exp (CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)
          ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
  Iff.rfl

/-- `KMInput230le265` quoted (Sub302KmAssembly:83-88, cf. Sub479 §0). -/
theorem kmInput230le265_spec482 (C : ℝ) :
    KMInput230le265 C ↔
      ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
        T.card ≤ M →
        (T.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
          ≤ midRepInt T :=
  Iff.rfl

/-- `discNorm442` quoted (Sub446Cor:334-337). -/
theorem discNorm442_spec482 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B W X' T : Finset G) :
    Sub446Cor.discNorm442 B W X' T =
      (∑ x ∈ T, ∑ y ∈ X',
          if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
        (((T.card : ℝ)) * ((X'.card : ℝ))) :=
  rfl

/-- `pairSet241c` quoted (Sub241cPairstep:127-129): pairs in `U × U`. -/
theorem pairSet241c_spec482 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) :
    pairSet241c S U =
      ((((U ×ˢ U).filter
        (fun q => q.1 + q.2 ∈ twoS38 S)).card : ℝ)) :=
  rfl

/-- `tau44` closed form (Sub44Propagation, TuranConflict:14059). -/
theorem tau44_spec482 (τ₁ K : ℝ) (r : ℕ) :
    tau44 τ₁ K r = τ₁ / (2 * K) ^ (r - 1) :=
  rfl

/-- `tau1Canon` quoted (Sub57FinalAssembly, TuranConflict:17102). -/
theorem tau1Canon_spec482 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Sub57FinalAssembly.tau1Canon S =
      Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) :=
  rfl

/-- Sub252 transfer quoted (Sub252MainTerm:198-204), the integer side of the
discNorm mapping in §5. -/
theorem pairSet_transfer_spec482 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hVS : V ⊆ X''.image f) :
    pairSet241c (X''.image f) V
        = Sub252MainTerm.intPairCount X'' (X''.filter (fun a => f a ∈ V))
      ∧ (V.card : ℝ) = (((X''.filter (fun a => f a ∈ V)).card : ℝ)) :=
  Sub252MainTerm.pairSet_eq_intPairCount_preimage252 hf hVS

/-! ## §1. Budget algebra -/

/-- The uniform loss `K = 8·exp(363·kf)`. -/
noncomputable def K482 (kf : ℕ) : ℝ := 8 * Real.exp (363 * (kf : ℝ))

theorem K482_pos (kf : ℕ) : 0 < K482 kf := by
  unfold K482; positivity

theorem K482_eq_exp (kf : ℕ) :
    K482 kf = Real.exp (363 * (kf : ℝ) + Real.log 8) := by
  have h8 : Real.exp (Real.log 8) = (8 : ℝ) := Real.exp_log (by norm_num)
  unfold K482
  calc (8 : ℝ) * Real.exp (363 * (kf : ℝ))
      = Real.exp (Real.log 8) * Real.exp (363 * (kf : ℝ)) := by rw [h8]
    _ = Real.exp (363 * (kf : ℝ) + Real.log 8) := by
        rw [← Real.exp_add]; congr 1; ring

/-- FibreLoss at a single `E` is the budget `CKM·ℓ_E¹² ≤ 363kf + log 8`. -/
theorem exp_le_K482_iff482 {CKM ℓ : ℝ} {kf : ℕ} :
    Real.exp (CKM * ℓ ^ 12) ≤ K482 kf ↔
      CKM * ℓ ^ 12 ≤ 363 * (kf : ℝ) + Real.log 8 := by
  rw [K482_eq_exp]
  exact Real.exp_le_exp

theorem log_two_mul_K482 (kf : ℕ) :
    Real.log (2 * K482 kf) = 363 * (kf : ℝ) + Real.log 16 := by
  unfold K482
  have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
      = 16 * Real.exp (363 * (kf : ℝ)) := by ring
  rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log8_lt_363 : Real.log 8 < 363 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [Real.log_two_lt_d9]

/-- **Budget failure for large `L` (any `CKM > 0`, eventually in `kf`).**
If `L ≥ 363kf` then `CKM·L¹² > 363kf + log 8`, i.e.
`exp(CKM·L¹²) > K482 kf`: an ℓ-bound of size `≥ 363kf` cannot fit the
FibreLoss budget. (Cf. Sub257 `km_budget_fail_rge1_256` at `CKM ≥ 1`.) -/
theorem budget_fail_gt482 {CKM : ℝ} (hC : 0 < CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → ∀ L : ℝ, 363 * (kf : ℝ) ≤ L →
      363 * (kf : ℝ) + Real.log 8 < CKM * L ^ 12 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (363 * CKM))
  refine ⟨max n 1, fun kf hkf L hL => ?_⟩
  have hkf1 : 1 ≤ kf := le_trans (le_max_right n 1) hkf
  have hkn : n ≤ kf := le_trans (le_max_left n 1) hkf
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hkf1
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf1
  have hnR : 2 / (363 * CKM) < (kf : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast hkn)
  have h363C : (0 : ℝ) < 363 * CKM := mul_pos (by norm_num) hC
  have h2lt : 2 < CKM * (363 * (kf : ℝ)) := by
    have h := (div_lt_iff₀ h363C).mp hnR
    have h' : (2 : ℝ) < (kf : ℝ) * (363 * CKM) := h
    calc (2 : ℝ) < (kf : ℝ) * (363 * CKM) := h'
      _ = CKM * (363 * (kf : ℝ)) := by ring
  have hx : (363 : ℝ) ≤ 363 * (kf : ℝ) := by
    calc (363 : ℝ) = 363 * 1 := by ring
      _ ≤ 363 * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hkf1R (by norm_num)
  have hx1 : (1 : ℝ) ≤ 363 * (kf : ℝ) := by linarith
  have hLnn : (0 : ℝ) ≤ 363 * (kf : ℝ) := by linarith
  have hpowL : (363 * (kf : ℝ)) ^ 12 ≤ L ^ 12 :=
    pow_le_pow_left₀ hLnn hL 12
  have h11 : 363 * (kf : ℝ) ≤ (363 * (kf : ℝ)) ^ 11 := by
    calc (363 * (kf : ℝ)) = (363 * (kf : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (363 * (kf : ℝ)) ^ 11 := pow_le_pow_right₀ hx1 (by norm_num)
  have hstep : (363 * (kf : ℝ)) * (CKM * (363 * (kf : ℝ)))
      ≤ CKM * L ^ 12 := by
    calc (363 * (kf : ℝ)) * (CKM * (363 * (kf : ℝ)))
        = (CKM * (363 * (kf : ℝ))) * (363 * (kf : ℝ)) := by ring
      _ ≤ (CKM * (363 * (kf : ℝ))) * (363 * (kf : ℝ)) ^ 11 :=
          mul_le_mul_of_nonneg_left h11
            (mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ 363 * (kf : ℝ)))
      _ = CKM * (363 * (kf : ℝ)) ^ 12 := by
          rw [pow_succ']; ring
      _ ≤ CKM * L ^ 12 := mul_le_mul_of_nonneg_left hpowL hC.le
  have hgt : (363 * (kf : ℝ)) * 2
      < (363 * (kf : ℝ)) * (CKM * (363 * (kf : ℝ))) :=
    mul_lt_mul_of_pos_left h2lt (by linarith : (0 : ℝ) < 363 * (kf : ℝ))
  have hlog8 : Real.log 8 ≤ 363 * (kf : ℝ) := le_trans log8_lt_363.le hx
  linarith [hstep, hgt, hlog8]

theorem exp_gt_K482482 {CKM : ℝ} (hC : 0 < CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → ∀ L : ℝ, 363 * (kf : ℝ) ≤ L →
      K482 kf < Real.exp (CKM * L ^ 12) := by
  obtain ⟨kf0, hkf0⟩ := budget_fail_gt482 hC
  refine ⟨kf0, fun kf hkf L hL => ?_⟩
  have h := hkf0 kf hkf L hL
  rw [K482_eq_exp]
  exact Real.exp_lt_exp.mpr h

/-! ## §2. Universal `FibreLoss476` is false (its `E = S` clause alone) -/

/-- The `E = S` projection of `FibreLoss476`. -/
theorem fibreLoss476_at_S482 {CKM : ℝ} {kf : ℕ} (hLoss : FibreLoss476 CKM kf)
    {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (hS : S.Nonempty) :
    Real.exp (CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12) ≤ K482 kf :=
  hLoss (Finset.Subset.refl S) hS (Or.inl rfl)

/-- **Universal `FibreLoss476` is false** for every `CKM > 0`, every `kf`.
Counterexample: `S = E = {0} ⊆ ZMod (2^m)`, `m` large; then
`ℓ_E = (m+1)·log 2 ≥ m/2` and `CKM·ℓ_E¹² ≥ CKM·m/2 > 363kf + log 8`.
No produced/density hypothesis is available to exclude this — the
definition quantifies over all ambient `N`. -/
theorem not_fibreLoss476_482 {CKM : ℝ} (hC : 0 < CKM) (kf : ℕ) :
    ¬ FibreLoss476 CKM kf := by
  intro hLoss
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max (2 * ((363 * (kf : ℝ) + Real.log 8) / CKM)) 2)
  have hm2 : (2 : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm
  have hmA : 2 * ((363 * (kf : ℝ) + Real.log 8) / CKM) < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hm
  haveI : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have h1 := fibreLoss476_at_S482 hLoss ({0} : Finset (ZMod (2 ^ m)))
    (Finset.singleton_nonempty 0)
  -- ℓ for this counterexample: log(2·2^m/1) = (m+1)·log 2.
  have hlogeq : Real.log (2 * ((2 ^ m : ℕ) : ℝ) / (({0} : Finset (ZMod (2 ^ m))).card : ℝ))
      = ((m : ℝ) + 1) * Real.log 2 := by
    rw [Finset.card_singleton, Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_succ', Real.log_pow]
    push_cast
    ring
  rw [hlogeq] at h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hℓge : (m : ℝ) / 2 ≤ ((m : ℝ) + 1) * Real.log 2 := by
    have h1' : ((m : ℝ) + 1) * (1 / 2) ≤ ((m : ℝ) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    linarith
  have hℓ12 : ((m : ℝ) / 2) ^ 12 ≤ (((m : ℝ) + 1) * Real.log 2) ^ 12 :=
    pow_le_pow_left₀ (by linarith) hℓge 12
  have hx1 : (1 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  have hpowx : (m : ℝ) / 2 ≤ ((m : ℝ) / 2) ^ 12 := by
    calc (m : ℝ) / 2 = ((m : ℝ) / 2) ^ 1 := (pow_one _).symm
      _ ≤ ((m : ℝ) / 2) ^ 12 := pow_le_pow_right₀ hx1 (by norm_num)
  have hAeq : CKM * ((363 * (kf : ℝ) + Real.log 8) / CKM)
      = 363 * (kf : ℝ) + Real.log 8 :=
    mul_div_cancel₀ _ hC.ne'
  have hCKMgt : 363 * (kf : ℝ) + Real.log 8
      < CKM * (((m : ℝ) + 1) * Real.log 2) ^ 12 := by
    have hlt1 : (363 * (kf : ℝ) + Real.log 8) / CKM < (m : ℝ) / 2 := by
      linarith [hmA]
    have hlt2 : CKM * ((363 * (kf : ℝ) + Real.log 8) / CKM) < CKM * ((m : ℝ) / 2) :=
      mul_lt_mul_of_pos_left hlt1 hC
    rw [hAeq] at hlt2
    calc 363 * (kf : ℝ) + Real.log 8 < CKM * ((m : ℝ) / 2) := hlt2
      _ ≤ CKM * ((m : ℝ) / 2) ^ 12 := mul_le_mul_of_nonneg_left hpowx hC.le
      _ ≤ CKM * (((m : ℝ) + 1) * Real.log 2) ^ 12 :=
          mul_le_mul_of_nonneg_left hℓ12 hC.le
  have hexpgt : K482 kf < Real.exp (CKM * (((m : ℝ) + 1) * Real.log 2) ^ 12) := by
    rw [K482_eq_exp]
    exact Real.exp_lt_exp.mpr hCKMgt
  linarith [h1, hexpgt]

/-! ## §3. Produced tuples: the `E = S` budget fits eventually -/

/-- Produced ℓ_S bound (Sub230 `density34_min230` + `log_two_mul_div_le230`):
`0 ≤ ℓ_S ≤ 1000·log kf + 3000` at any produced tuple with `2 ≤ kf`.
So at produced scale `ℓ_S = O(log kf)` — the prompt's
"`ℓ ≥ log(34Dd⁴) ≈ 724·log kf`" is this same `O(log kf)` window read from
the density floor `α_S ≥ 1/(34·Mdbl⁴)`; crucially `ℓ_S¹² = o(kf)`. -/
theorem ell_S_bound482 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkf2 : 2 ≤ kf)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    0 ≤ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
      ∧ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
        ≤ 1000 * Real.log (kf : ℝ) + 3000 := by
  obtain ⟨_, _, _, _, _, _, _, hXpne, _, _, hhalf, hf, _, _, hNbound, _⟩ := hprod
  have hdens := Sub230KMHp1.density34_min230 hkf2 hXpne hhalf hf hNbound
  exact Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens

/-- **Produced `E = S` FibreLoss budget, eventually:** for any `CKM > 0`
and all large `kf`, at every produced tuple
`exp(CKM·ℓ_S¹²) ≤ K482 kf`. This is the `r = 0` case; §4 shows the
`tau44` guarantee does not extend it to `r ≥ 1`. -/
theorem budget_at_S482 {CKM : ℝ} (hC : 0 < CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        Real.exp (CKM * (Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))) ^ 12)
          ≤ K482 kf := by
  obtain ⟨k0, hk0⟩ := Sub230KMHp1.exists_kf0_km230 hC
  refine ⟨max k0 2, fun kf hkf {_N _inst _X _Y _Y0 _Xp _X'' _d _f} hprod => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right k0 2) hkf
  have hk0kf : k0 ≤ kf := le_trans (le_max_left k0 2) hkf
  obtain ⟨hℓ0, hℓ1⟩ := ell_S_bound482 hkf2 hprod
  have hbud := hk0 kf hk0kf
  have hpow : (Real.log (2 * ((_N : ℕ) : ℝ) / ((_X''.image _f).card : ℝ))) ^ 12
      ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
    pow_le_pow_left₀ hℓ0 hℓ1 12
  have hle : CKM * (Real.log (2 * ((_N : ℕ) : ℝ) / ((_X''.image _f).card : ℝ))) ^ 12
      ≤ 363 * (kf : ℝ) + Real.log 8 := by
    have h1 : CKM * (Real.log (2 * ((_N : ℕ) : ℝ) / ((_X''.image _f).card : ℝ))) ^ 12
        ≤ CKM * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
      mul_le_mul_of_nonneg_left hpow hC.le
    have hlog8 : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    linarith [h1, hbud, hlog8]
  exact exp_le_K482_iff482.mpr hle

/-- **KM + budget at `S` ⇒ `τ₁ ≥ |S|/(2K)`** (the τ₁ input for §4):
`τ₁ = midRepSum44 S/(2|S|) ≥ |S|²·exp(-CKM·ℓ_S¹²)/(2|S|) ≥ |S|/(2K)`. -/
theorem tau1Canon_ge_of_km_budget482 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card)
    (hbudget : Real.exp (CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)
      ≤ K482 kf) :
    (S.card : ℝ) / (2 * K482 kf) ≤ Sub57FinalAssembly.tau1Canon S := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hKpos : 0 < K482 kf := K482_pos kf
  have hkm := Sub479KM.km_midRep476 hKM S hS
  have hexpn : (K482 kf)⁻¹
      ≤ Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos _) hbudget
    simpa [one_div, Real.exp_neg] using h
  have hmid : (S.card : ℝ) ^ 2 / K482 kf ≤ Sub44Propagation.midRepSum44 S := by
    have h1 : (S.card : ℝ) ^ 2 * (K482 kf)⁻¹
        ≤ (S.card : ℝ) ^ 2
          * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) :=
      mul_le_mul_of_nonneg_left hexpn (pow_nonneg hSpos.le 2)
    rw [div_eq_mul_inv]
    exact le_trans h1 hkm
  rw [tau1Canon_spec482]
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hKpos) (mul_pos (by norm_num) hSpos)]
  have h2 : (S.card : ℝ) ^ 2 ≤ Sub44Propagation.midRepSum44 S * K482 kf := by
    have h := (div_le_iff₀ hKpos).mp hmid
    linarith [h]
  nlinarith [h2]

/-! ## §4. Good fibres `r ≥ 1`: the `tau44` ℓ-bound overshoots the budget -/

/-- Identity: `log(2N/τ_r) = log(2N/τ₁) + (r-1)·log(2K)` (`r ≥ 1`). -/
theorem log_twoN_div_tau44_eq482 {τ₁ K : ℝ} (hτ₁ : 0 < τ₁) (hK : 0 < K)
    {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 ≤ r) :
    Real.log (2 * (N : ℝ) / tau44 τ₁ K r)
      = Real.log (2 * (N : ℝ) / τ₁) + ((r - 1 : ℕ) : ℝ) * Real.log (2 * K) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2K : (0 : ℝ) < 2 * K := mul_pos (by norm_num) hK
  have e1 : 2 * (N : ℝ) / tau44 τ₁ K r
      = (2 * (N : ℝ) / τ₁) * (2 * K) ^ (r - 1) := by
    rw [tau44_spec482, div_div_eq_mul_div]
    ring
  rw [e1, Real.log_mul (div_pos (mul_pos (by norm_num) hNpos) hτ₁).ne'
    (pow_ne_zero _ h2K.ne'), Real.log_pow]

/-- Identity: `log(2N/τ₁) = ℓ_S + log(|S|/τ₁)`. -/
theorem log_twoN_div_tau1_eq482 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (hS : 0 < S.card) :
    Real.log (2 * (N : ℝ) / τ₁)
      = Real.log (2 * (N : ℝ) / (S.card : ℝ)) + Real.log ((S.card : ℝ) / τ₁) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have e1 : 2 * (N : ℝ) / τ₁
      = (2 * (N : ℝ) / (S.card : ℝ)) * ((S.card : ℝ) / τ₁) := by
    field_simp [hSpos.ne', hτ₁.ne']
  rw [e1, Real.log_mul (div_pos (mul_pos (by norm_num) hNpos) hSpos).ne'
    (div_pos hSpos hτ₁).ne']

/-- **τ-implied ℓ-bound for good fibres:** under KM + budget at `S`
(so `τ₁ ≥ |S|/(2K)`, §3), every good fibre at level `r ≥ 1` satisfies
`ℓ_{E_y} ≤ ℓ_S + r·log(2K)`. This is the *only* ℓ-bound `goodPrefixes`
(`|E_y| ≥ τ_r`) + KM@`S` provides. -/
theorem ell_good_le482 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card)
    (hbudget : Real.exp (CKM * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)
      ≤ K482 kf)
    {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ZMod N}
    (hy : y ∈ goodPrefixes S (tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf)) r) :
    Real.log (2 * (N : ℝ) / ((extSet38 S r y).card : ℝ))
      ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ))
        + (r : ℝ) * Real.log (2 * K482 kf) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hKpos : 0 < K482 kf := K482_pos kf
  have hτ₁pos : 0 < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hS
  have hτle : tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) r
      ≤ ((extSet38 S r y).card : ℝ) :=
    Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
  have hτpos : 0 < tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hEpos : (0 : ℝ) < ((extSet38 S r y).card : ℝ) := lt_of_lt_of_le hτpos hτle
  -- Step 1: ℓ_E ≤ log(2N/τ_r).
  have step1 : Real.log (2 * (N : ℝ) / ((extSet38 S r y).card : ℝ))
      ≤ Real.log (2 * (N : ℝ)
          / tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) r) := by
    apply Real.log_le_log (div_pos (mul_pos (by norm_num) hNpos) hEpos)
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hNpos.le) hτpos hτle
  -- Step 2: identities.
  have step2 := log_twoN_div_tau44_eq482 hτ₁pos hKpos (NeZero.pos N) hr
  have step3 := log_twoN_div_tau1_eq482 hτ₁pos hS
  -- Step 3': log(|S|/τ₁) ≤ log(2K) from τ₁ ≥ |S|/(2K).
  have hτ1ge := tau1Canon_ge_of_km_budget482 hKM hS hbudget
  have hSτ1 : (S.card : ℝ) / Sub57FinalAssembly.tau1Canon S ≤ 2 * K482 kf := by
    rw [div_le_iff₀ hτ₁pos]
    have h := (div_le_iff₀ (mul_pos (by norm_num) hKpos)).mp hτ1ge
    linarith [h]
  have hlogSτ1 : Real.log ((S.card : ℝ) / Sub57FinalAssembly.tau1Canon S)
      ≤ Real.log (2 * K482 kf) :=
    Real.log_le_log (div_pos hSpos hτ₁pos) hSτ1
  have hlog2Knn : (0 : ℝ) ≤ Real.log (2 * K482 kf) := by
    rw [log_two_mul_K482]
    have h16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    have hkf : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
    linarith
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr]
    push_cast
    ring
  refine le_trans step1 ?_
  rw [step2, step3]
  have heq : (r : ℝ) * Real.log (2 * K482 kf)
      = ((r - 1 : ℕ) : ℝ) * Real.log (2 * K482 kf) + Real.log (2 * K482 kf) := by
    rw [hcast]; ring
  linarith [hlogSτ1, heq]

/-- **Level-2 threshold itself violates budget scale:** unconditionally
(`τ₁ ≤ |S|`), `log(2N/τ_2) ≥ (r-1)·log(2K) = 363kf + log 16` at `r = 2`.
Hence `exp(CKM·(log(2N/τ_2))¹²) > K482 kf` eventually (§1 lemma): even the
τ₂-implied ℓ-bound, before any `ℓ_S` term, is already over budget. -/
theorem log_twoN_div_tau44_two_ge482 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hS : 0 < S.card) :
    363 * (kf : ℝ) + Real.log 16
      ≤ Real.log (2 * (N : ℝ)
          / tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hτ₁pos : 0 < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hS
  have hKpos : 0 < K482 kf := K482_pos kf
  have hτ1le : Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) :=
    Sub57FinalAssembly.tau1Canon_le_card
  have hScardleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hlognn : (0 : ℝ)
      ≤ Real.log (2 * (N : ℝ) / Sub57FinalAssembly.tau1Canon S) := by
    apply Real.log_nonneg
    rw [one_le_div hτ₁pos]
    linarith [hτ1le, hScardleN, hNpos.le]
  have step2 := log_twoN_div_tau44_eq482 hτ₁pos hKpos (NeZero.pos N) (r := 2)
    (by norm_num)
  rw [step2]
  have hcast : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcast, one_mul, log_two_mul_K482]
  linarith [hlognn]

/-- **Packaged obstruction at produced tuples (any `CKM > 0`, eventually):**
for every good fibre at level `r ≥ 1`,
`ℓ_{E_y} ≤ ℓ_S + r·log(2K)` (the τ-bound) **and**
`exp(CKM·(ℓ_S + r·log(2K))¹²) > K482 kf` (the bound is over budget).
So KM + `tau44` + produced `ℓ_S` cannot yield FibreLoss at `r ≥ 1`:
each level costs `log(2K) ≈ 363kf` of ℓ, and the budget allows only
`ℓ¹² ≤ (363kf + log 8)/CKM`, i.e. `ℓ ≲ kf^{1/12}`. -/
theorem ell_good_obstruction482 {CKM : ℝ} (hC : 0 < CKM)
    (hKM : KMInput230le265 CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        ∀ {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ZMod N},
          y ∈ goodPrefixes (X''.image f)
              (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) (K482 kf)) r →
          Real.log (2 * (N : ℝ) / ((extSet38 (X''.image f) r y).card : ℝ))
            ≤ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
              + (r : ℝ) * Real.log (2 * K482 kf)
          ∧ K482 kf < Real.exp
              (CKM * (Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
                + (r : ℝ) * Real.log (2 * K482 kf)) ^ 12) := by
  obtain ⟨k0, hk0⟩ := budget_at_S482 hC
  obtain ⟨k1, hk1⟩ := exp_gt_K482482 hC
  refine ⟨max (max k0 k1) 2, fun kf hkf {_N _inst _X _Y _Y0 _Xp _X'' _d _f}
    hprod {r} hr {y} hy => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right _ _) hkf
  have hk0kf : k0 ≤ kf :=
    le_trans (le_trans (le_max_left k0 k1) (le_max_left _ _)) hkf
  have hk1kf : k1 ≤ kf :=
    le_trans (le_trans (le_max_right k0 k1) (le_max_left _ _)) hkf
  have hprod0 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  -- S nonempty (Sub479 pattern).
  have hX''pos : 0 < _X''.card := by
    have hXppos : (0 : ℝ) < (_Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (_X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (_X''.image _f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) _f)
  have hbudgetS := hk0 kf hk0kf hprod0
  obtain ⟨hℓ0, _hℓ1⟩ := ell_S_bound482 hkf2 hprod0
  constructor
  · exact ell_good_le482 hKM hSpos hbudgetS hr hy
  · -- B := ℓ_S + r·log(2K) ≥ log(2K) = 363kf + log16 ≥ 363kf.
    have hlog2K : Real.log (2 * K482 kf) = 363 * (kf : ℝ) + Real.log 16 :=
      log_two_mul_K482 kf
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlog16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    have hB : 363 * (kf : ℝ)
        ≤ Real.log (2 * ((_N : ℕ) : ℝ) / ((_X''.image _f).card : ℝ))
          + (r : ℝ) * Real.log (2 * K482 kf) := by
      rw [hlog2K]
      have hprodnn : (0 : ℝ) ≤ (r : ℝ) * (363 * (kf : ℝ) + Real.log 16) := by
        apply mul_nonneg (Nat.cast_nonneg _)
        have hkf : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
        linarith
      have hterm : (363 * (kf : ℝ) + Real.log 16)
          ≤ (r : ℝ) * (363 * (kf : ℝ) + Real.log 16) := by
        calc 363 * (kf : ℝ) + Real.log 16
            = 1 * (363 * (kf : ℝ) + Real.log 16) := by ring
          _ ≤ (r : ℝ) * (363 * (kf : ℝ) + Real.log 16) :=
              mul_le_mul_of_nonneg_right hr1 (by linarith [Nat.cast_nonneg (α := ℝ) kf, hlog16])
      linarith [hℓ0, hterm]
    exact hk1 kf hk1kf _ hB

/-! ## §5. discNorm442 ↔ pairSet: kept (lower) vs carrier (upper), KM form

`pairCount482 W T X' = #{(x,y) ∈ T×X' : x+y ∈ W}`. For `B = univ`,
`W = twoS38 S`, `T = X' = U` this is `pairSet241c S U` with
`γ = |2S|/N`. -/

/-- Pair count `#{x ∈ T, y ∈ X' : x+y ∈ W}` (real cast). -/
noncomputable def pairCount482 {N : ℕ} [NeZero N]
    (W T X' : Finset (ZMod N)) : ℝ :=
  ((((T ×ˢ X').filter (fun p => p.1 + p.2 ∈ W)).card : ℝ))

theorem sum_indicator482 {N : ℕ} [NeZero N] {W T X' : Finset (ZMod N)} :
    (∑ x ∈ T, ∑ y ∈ X', if x + y ∈ W then (1 : ℝ) else 0)
      = pairCount482 W T X' := by
  unfold pairCount482
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.sum_product']

/-- `discNorm442` in pair-count form. -/
theorem discNorm442_eq482 {N : ℕ} [NeZero N] {B W X' T : Finset (ZMod N)} :
    Sub446Cor.discNorm442 B W X' T
      = (((W.card : ℝ) / (B.card : ℝ))⁻¹) * pairCount482 W T X'
        / (((T.card : ℝ)) * ((X'.card : ℝ))) := by
  have hsum : (∑ x ∈ T, ∑ y ∈ X',
        if x + y ∈ W then (((W.card : ℝ) / (B.card : ℝ))⁻¹) else 0)
      = (((W.card : ℝ) / (B.card : ℝ))⁻¹) * pairCount482 W T X' := by
    rw [← sum_indicator482, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : x + y ∈ W <;> simp [h]
  rw [discNorm442_spec482, hsum]

/-- `pairCount482 (2S) U U = pairSet241c S U` (definitionally). -/
theorem pairCount_twoS482 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)} :
    pairCount482 (twoS38 S) U U = pairSet241c S U :=
  rfl

/-- discNorm at `(univ, 2S, U, U)` in pairSet form, `γ = |2S|/N`. -/
theorem discNorm_univ_twoS482 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)} :
    Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U
      = ((((twoS38 S).card : ℝ) / (N : ℝ))⁻¹) * pairSet241c S U
        / (((U.card : ℝ)) * ((U.card : ℝ))) := by
  rw [discNorm442_eq482, pairCount_twoS482, Finset.card_univ, ZMod.card N]

theorem gammaTwoS_pos482 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : S.Nonempty) :
    0 < ((twoS38 S).card : ℝ) / (N : ℝ) := by
  obtain ⟨s, hs⟩ := hS
  have hne : (twoS38 S).Nonempty :=
    ⟨s + s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hne)
    (by exact_mod_cast NeZero.pos N)

theorem gammaTwoS_ne482 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : S.Nonempty) :
    ((twoS38 S).card : ℝ) ≠ 0 ∧ ((N : ℝ)) ≠ 0 := by
  obtain ⟨s, hs⟩ := hS
  have hne : (twoS38 S).Nonempty :=
    ⟨s + s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  exact ⟨by exact_mod_cast (Finset.card_pos.mpr hne).ne',
    by exact_mod_cast (NeZero.pos N).ne'⟩

/-- **Carrier direction (upper bound):** `discNorm442 ≤ 1-ε` gives
`pairSet S U ≤ (1-ε)·γ·|U|²`. This is the trim438 carrier branch; it is the
*wrong* direction for FibreUniform (`|U|² ≤ K·pairSet`). -/
theorem pairSet_le_of_disc_le482 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    {ε : ℝ} (hS : S.Nonempty) (hU : U.Nonempty)
    (h : Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U ≤ 1 - ε) :
    pairSet241c S U
      ≤ (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ)) ^ 2 := by
  have hγ : 0 < ((twoS38 S).card : ℝ) / (N : ℝ) := gammaTwoS_pos482 hS
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hU
  have heq : (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ))
        * Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U
      = pairSet241c S U := by
    rw [discNorm_univ_twoS482]
    field_simp [hγ.ne', hUpos.ne', (gammaTwoS_ne482 hS).1, (gammaTwoS_ne482 hS).2]
  have hmul := mul_le_mul_of_nonneg_left h
    (mul_nonneg hγ.le (mul_nonneg hUpos.le hUpos.le) :
      (0 : ℝ) ≤ (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ)))
  rw [heq] at hmul
  calc pairSet241c S U
      ≤ ((((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ)))
          * (1 - ε) := hmul
    _ = (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ)) ^ 2 := by
        ring

/-- **Kept direction (lower bound):** `1-ε ≤ discNorm442` gives
`(1-ε)·γ·|U|² ≤ pairSet S U`. -/
theorem pairSet_ge_of_disc_ge482 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    {ε : ℝ} (hS : S.Nonempty) (hU : U.Nonempty)
    (h : 1 - ε ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U) :
    (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ)) ^ 2
      ≤ pairSet241c S U := by
  have hγ : 0 < ((twoS38 S).card : ℝ) / (N : ℝ) := gammaTwoS_pos482 hS
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hU
  have heq : (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ))
        * Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U
      = pairSet241c S U := by
    rw [discNorm_univ_twoS482]
    field_simp [hγ.ne', hUpos.ne', (gammaTwoS_ne482 hS).1, (gammaTwoS_ne482 hS).2]
  have hmul := mul_le_mul_of_nonneg_left h
    (mul_nonneg hγ.le (mul_nonneg hUpos.le hUpos.le) :
      (0 : ℝ) ≤ (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ)))
  rw [heq] at hmul
  calc (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ)) ^ 2
      = ((((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ) * (U.card : ℝ)))
          * (1 - ε) := by ring
    _ ≤ pairSet241c S U := hmul

/-- **Kept disc ⇒ fibre-uniform factor at `U`:** if `disc ≥ 1-ε` and
`1 ≤ K(1-ε)γ`, then `|U|² ≤ K·pairSet S U` (modular FibreUniform clause). -/
theorem fibre_sq_le_of_disc_ge482 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    {ε K : ℝ} (hS : S.Nonempty) (hU : U.Nonempty)
    (hdisc : 1 - ε ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U)
    (hK : 0 ≤ K)
    (hKγ : 1 ≤ K * (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ))) :
    ((U.card : ℝ)) ^ 2 ≤ K * pairSet241c S U := by
  have hge := pairSet_ge_of_disc_ge482 hS hU hdisc
  have hmul := mul_le_mul_of_nonneg_left hge hK
  have hsq : ((U.card : ℝ)) ^ 2
      ≤ (K * (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ))) * ((U.card : ℝ)) ^ 2 := by
    calc ((U.card : ℝ)) ^ 2 = 1 * ((U.card : ℝ)) ^ 2 := by ring
      _ ≤ (K * (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ))) * ((U.card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hKγ (sq_nonneg _)
  calc ((U.card : ℝ)) ^ 2
      ≤ (K * (1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ))) * ((U.card : ℝ)) ^ 2 := hsq
    _ = K * ((1 - ε) * (((twoS38 S).card : ℝ) / (N : ℝ)) * ((U.card : ℝ)) ^ 2) := by
        ring
    _ ≤ K * pairSet241c S U := hmul

/-- **KM in disc form:** `disc(univ, 2S, U, U) ≥ exp(-CKM·ℓ_U¹²)/γ`
(Sub479 `km_pairSet_subset482` divided by `γ|U|²`). This is `≥ 1/(Kγ)`
iff the FibreLoss budget at `U` — the Sub479 circle, now explicit. -/
theorem disc_ge_of_km482 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S U : Finset (ZMod N)}
    (hS : S.Nonempty) (hUS : U ⊆ S) (hU : 0 < U.card) :
    Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))
        / (((twoS38 S).card : ℝ) / (N : ℝ))
      ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U := by
  have hγ : 0 < ((twoS38 S).card : ℝ) / (N : ℝ) := gammaTwoS_pos482 hS
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
  have hkm := Sub479KM.km_pairSet_subset476 hKM hNodd hUS hU
  rw [div_le_iff₀ hγ]
  have hdigeq : Sub446Cor.discNorm442 Finset.univ (twoS38 S) U U
        * (((twoS38 S).card : ℝ) / (N : ℝ))
      = pairSet241c S U / (((U.card : ℝ)) * ((U.card : ℝ))) := by
    rw [discNorm_univ_twoS482]
    field_simp [hγ.ne', (gammaTwoS_ne482 hS).1, (gammaTwoS_ne482 hS).2]
  rw [hdigeq, le_div_iff₀ (mul_pos hUpos hUpos)]
  calc Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))
        * ((U.card : ℝ) * (U.card : ℝ))
      = ((U.card : ℝ)) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12)) := by
        ring
    _ ≤ pairSet241c S U := hkm

/-- **Kept-disc route to `WeightedAt` (KM unused):** if at every produced
tuple the disc lower bound `1-ε ≤ disc(univ, 2S, V, V)` holds for
`V = S` and all good fibres `V = E_y`, and `1 ≤ K(1-ε)γ_S`, then
`WeightedAt kf` (Sub479 modular→integer bridge + Sub255 + Sub402).
The carrier branch of trim438 gives the reverse disc inequality, so this
hypothesis is exactly the unproved kept branch for fibres. -/
theorem weightedAt_of_disc482 {kf : ℕ} {ε : ℝ}
    (hdisc : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∀ {V : Finset (ZMod N)}, V ⊆ X''.image f →
        (V = X''.image f ∨ ∃ r y, y ∈ goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) (K482 kf)) r
            ∧ V = extSet38 (X''.image f) r y) →
        1 - ε ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 (X''.image f)) V V
        ∧ 1 ≤ K482 kf * (1 - ε)
            * (((twoS38 (X''.image f)).card : ℝ) / (N : ℝ))) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  refine Erdos787Analytic.Sub402WeightedAt.weightedAt287_of_counting287
    (Sub255FibreUniform.countingInput_of_produced_fibreUniform kf ?_)
  intro _N _inst _X _Y _Y0 _Xp X'' _d f hprod
  have hprod0 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (_Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSne : (X''.image f).Nonempty :=
    Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f
  have hSpos : 0 < (X''.image f).card := Finset.card_pos.mpr hSne
  have hKpos : 0 < K482 kf := K482_pos kf
  refine Sub479KM.fibreUniformInt_of_modularFibres476 hf (K := K482 kf) ?_
  intro V hVsub hVcase
  obtain ⟨hdiscV, hKγ⟩ := hdisc hprod0 hVsub hVcase
  have hVne : V.Nonempty := by
    rcases hVcase with rfl | ⟨r, y, hy, rfl⟩
    · exact hSne
    · cases r with
      | zero =>
          rw [extSet38_zero]
          exact hSne
      | succ s =>
          have ht := Sub44Propagation.tau44_succ_le_card_extSet38_of_mem_goodPrefixes hy
          have hτpos : (0 : ℝ) < tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f)) (K482 kf) (s + 1) :=
            Sub44Propagation.tau44_pos
              (Sub57FinalAssembly.tau1Canon_pos hSpos) hKpos _
          have hcardpos : (0 : ℝ) <
              ((extSet38 (X''.image f) (s + 1) y).card : ℝ) :=
            lt_of_lt_of_le hτpos ht
          exact Finset.card_pos.mp (by exact_mod_cast hcardpos)
  exact fibre_sq_le_of_disc_ge482 hSne hVne hdiscV hKpos.le hKγ

/-! ## §6. Produced `Kγ` factor: the kept branch would close eventually -/

theorem twoS_card_eq482 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hNodd : Odd N) : (twoS38 S).card = S.card := by
  unfold twoS38
  exact Finset.card_image_of_injective S (injective_add_self_of_odd hNodd)

/-- **Eventually `1 ≤ K(1-1/(9216kf²))γ_S` at produced tuples**, where
`γ_S = |2S|/N = |S|/N` (odd `N`): density `γ_S ≥ 1/(34·Mdbl⁴)`,
`log γ_S⁻¹ ≤ 1000·log kf + 2805 ≤ 363kf` eventually (Sub230 budget at
`C = 1`), and `8·exp(363kf)·(1/2)·exp(-B) ≥ 4`. So the kept-disc route of
§5 is scale-viable at produced tuples; only its disc hypothesis (the
non-carrier branch for fibres) is missing. -/
theorem exists_kf0_Kgamma482 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        1 ≤ K482 kf * (1 - 1 / (9216 * (kf : ℝ) ^ 2))
          * (((twoS38 (X''.image f)).card : ℝ) / (N : ℝ)) := by
  obtain ⟨k0, hk0⟩ := Sub230KMHp1.exists_kf0_km230 (C230 := 1) one_pos
  refine ⟨max k0 2, fun kf hkf {_N _inst _X _Y _Y0 _Xp _X'' _d _f} hprod => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right k0 2) hkf
  have hkf1 : 1 ≤ kf := by omega
  have hk0kf : k0 ≤ kf := le_trans (le_max_left k0 2) hkf
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hNpos : (0 : ℝ) < ((_N : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _N
  have hkfpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hkf1
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf1
  -- Density: γ_S = |S|/N ≥ 1/(34·Mdbl⁴).
  have hdens := Sub230KMHp1.density34_min230 hkf2 hXpne hhalf hf hNbound
  have hγdens : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ ((_X''.image _f).card : ℝ) / ((_N : ℕ) : ℝ) := by
    rw [le_div_iff₀ hNpos]
    exact hdens
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hkf1
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by linarith
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub166AssemblyScale.log_Mdbl_le_166 kf hkf2
  have hlog34 : Real.log (34 : ℝ) ≤ 5 := by
    have h := Real.log_le_log (show (0 : ℝ) < 34 by norm_num)
      (show (34 : ℝ) ≤ (2 : ℝ) ^ 6 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hB : Real.log (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ 1000 * Real.log (kf : ℝ) + 2805 := by
    have heq : Real.log (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
        = Real.log 34 + 4 * Real.log (Sub69MdblBound.Mdbl kf) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hMdblpos.ne'), Real.log_pow]
      push_cast
      ring
    rw [heq]
    linarith [hlog34, hlogMdbl]
  -- γ_S ≥ exp(-B), B := 1000·log kf + 2805.
  have hγge : Real.exp (-(1000 * Real.log (kf : ℝ) + 2805))
      ≤ (((twoS38 (_X''.image _f)).card : ℝ)) / ((_N : ℕ) : ℝ) := by
    rw [twoS_card_eq482 hNodd]
    have h1d : (1 : ℝ) / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
        = Real.exp (-(Real.log (34 * (Sub69MdblBound.Mdbl kf) ^ 4))) := by
      rw [Real.exp_neg, Real.exp_log
        (mul_pos (by norm_num) (pow_pos hMdblpos 4)), one_div]
    have h2 : Real.exp (-(1000 * Real.log (kf : ℝ) + 2805))
        ≤ 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) := by
      rw [h1d]
      exact Real.exp_le_exp.mpr (by linarith [hB])
    exact le_trans h2 hγdens
  -- (1 - 1/(9216kf²)) ≥ 1/2.
  have hδ : (1 : ℝ) / 2 ≤ 1 - 1 / (9216 * (kf : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) / (9216 * (kf : ℝ) ^ 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have hsq : (1 : ℝ) ≤ (kf : ℝ) ^ 2 := one_le_pow₀ hkf1R
      nlinarith [hsq]
    linarith
  -- B ≤ 363kf from Sub230 eventual budget at C = 1.
  have hbud := hk0 kf hk0kf
  have hlogkf0 : (0 : ℝ) ≤ Real.log (kf : ℝ) := Real.log_nonneg hkf1R
  have hB363 : 1000 * Real.log (kf : ℝ) + 2805 ≤ 363 * (kf : ℝ) := by
    have hB0 : (3000 : ℝ) ≤ 1000 * Real.log (kf : ℝ) + 3000 := by linarith
    have hB01 : (1 : ℝ) ≤ 1000 * Real.log (kf : ℝ) + 3000 := by linarith
    have hpow : 1000 * Real.log (kf : ℝ) + 3000
        ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 := by
      calc 1000 * Real.log (kf : ℝ) + 3000
          = (1000 * Real.log (kf : ℝ) + 3000) ^ 1 := (pow_one _).symm
        _ ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
            pow_le_pow_right₀ hB01 (by norm_num)
    simp only [one_mul] at hbud
    linarith [hpow, hbud, hB0]
  -- Product ≥ 4·exp(363kf - B) ≥ 4 ≥ 1.
  have hKpos : 0 < K482 kf := K482_pos kf
  have hexpB : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)
      - (1000 * Real.log (kf : ℝ) + 2805)) :=
    Real.one_le_exp_iff.mpr (sub_nonneg.mpr hB363)
  have hprod4 : (1 : ℝ) ≤ K482 kf * (1 / 2)
      * Real.exp (-(1000 * Real.log (kf : ℝ) + 2805)) := by
    have heq : K482 kf * (1 / 2)
          * Real.exp (-(1000 * Real.log (kf : ℝ) + 2805))
        = 4 * Real.exp (363 * (kf : ℝ)
          - (1000 * Real.log (kf : ℝ) + 2805)) := by
      unfold K482
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
      ring
    rw [heq]
    linarith [hexpB]
  have hfinal : K482 kf * (1 / 2)
        * Real.exp (-(1000 * Real.log (kf : ℝ) + 2805))
      ≤ K482 kf * (1 - 1 / (9216 * (kf : ℝ) ^ 2))
        * (((twoS38 (_X''.image _f)).card : ℝ) / ((_N : ℕ) : ℝ)) := by
    apply mul_le_mul _ hγge (Real.exp_pos _).le _
    · exact mul_le_mul_of_nonneg_left hδ hKpos.le
    · exact mul_nonneg hKpos.le
        (show (0 : ℝ) ≤ 1 - 1 / (9216 * (kf : ℝ) ^ 2) by linarith [hδ])
  exact le_trans hprod4 hfinal

/-- **Combined kept-disc route, eventually:** disc lower bounds
`1 - 1/(9216kf²) ≤ disc(univ, 2S, V, V)` for `V = S` and good fibres at
produced tuples imply `WeightedAt kf` for all large `kf`. -/
theorem weightedAt_eventually_of_disc482 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        ∀ {V : Finset (ZMod N)}, V ⊆ X''.image f →
          (V = X''.image f ∨ ∃ r y, y ∈ goodPrefixes (X''.image f)
              (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) (K482 kf)) r
              ∧ V = extSet38 (X''.image f) r y) →
          1 - 1 / (9216 * (kf : ℝ) ^ 2)
            ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 (X''.image f)) V V) →
      Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨k0, hk0⟩ := exists_kf0_Kgamma482
  refine ⟨k0, fun kf hkf hdisc => ?_⟩
  refine weightedAt_of_disc482 (ε := 1 / (9216 * (kf : ℝ) ^ 2)) ?_
  intro _N _inst _X _Y _Y0 _Xp _X'' _d _f hprod V hVsub hVcase
  exact ⟨hdisc hprod hVsub hVcase, hk0 kf hkf hprod⟩

end Erdos787Analytic.Sub486Fibre

#print axioms Erdos787Analytic.Sub486Fibre.fibreLoss476_spec482
#print axioms Erdos787Analytic.Sub486Fibre.exp_le_K482_iff482
#print axioms Erdos787Analytic.Sub486Fibre.budget_fail_gt482
#print axioms Erdos787Analytic.Sub486Fibre.not_fibreLoss476_482
#print axioms Erdos787Analytic.Sub486Fibre.ell_S_bound482
#print axioms Erdos787Analytic.Sub486Fibre.budget_at_S482
#print axioms Erdos787Analytic.Sub486Fibre.tau1Canon_ge_of_km_budget482
#print axioms Erdos787Analytic.Sub486Fibre.ell_good_le482
#print axioms Erdos787Analytic.Sub486Fibre.log_twoN_div_tau44_two_ge482
#print axioms Erdos787Analytic.Sub486Fibre.ell_good_obstruction482
#print axioms Erdos787Analytic.Sub486Fibre.discNorm442_eq482
#print axioms Erdos787Analytic.Sub486Fibre.pairSet_le_of_disc_le482
#print axioms Erdos787Analytic.Sub486Fibre.pairSet_ge_of_disc_ge482
#print axioms Erdos787Analytic.Sub486Fibre.fibre_sq_le_of_disc_ge482
#print axioms Erdos787Analytic.Sub486Fibre.disc_ge_of_km482
#print axioms Erdos787Analytic.Sub486Fibre.weightedAt_of_disc482
#print axioms Erdos787Analytic.Sub486Fibre.exists_kf0_Kgamma482
#print axioms Erdos787Analytic.Sub486Fibre.weightedAt_eventually_of_disc482
