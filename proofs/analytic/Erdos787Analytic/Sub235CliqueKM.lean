import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub230KMHp1

/-!
# Sub235: direct clique-count route to `AvgPairWeak231` — per-pair KM,
audit of the posed steps, conditional sufficiency, exact remaining inequalities

Scratch only: `C:\Temp\opencode\sub235_cliquekm.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub235_cliquekm.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub231WeakFibre/Sub230KMHp1 (oleans present). Numerics:
`C:\Temp\opencode\sub235_numeric.py` (brute force `r≤3`, plus scaled
log-space table below).

## Verdict

**`AvgPairWeak231` is NOT proved unconditionally here.** Modulo
`KMInput230 C230` (verbatim from Sub230KMHp1; still a hypothesis,
Sub229 scope) it **is** proved modulo the exact remaining pair
`HF235 ∧ HNum235` (§4): the GT/F-mass Jensen bound over pairs and
the numeric domination by the per-pair KM main term. `HF235` is
proved at `r=1`; at `r≥2` it is the genuine clique-density input
(Sub231's `(★)` in Jensen form). Several steps as posed are
false and are corrected below (all with python counterexamples):

* **Sub225 identity (verified, exact form).**
  `sum_pair_good_eq225`: `Σ_{y∈good_r}pair(E_y)
   = Σ_{(a,b):a+b∈2S} #{y∈good_r : a,b∈E_y}` (ordered pairs), and
  `Tfin225 S a b = E_a ∩ E_b` (level-1 `S`-fibres, `⊆ S` — the
  `S`-restriction of `(2S−a)∩(2S−b)`), with
  `#{y∈good_r:a,b∈E_y} = N_r(Tfin225 S a b)` (Sub226
  `sum_pair_good_eq_N225`).
* **Markov over all of `T^r` (as posed) is unjustified** — same
  pairwise-filtering gap as Sub234: `Σ_{y∈T^r}|E_y| ≤ Σ_{good∩T^r}
  |E_y| + τ(r)|T|^r` fails because non-pairwise `y∈T^r` can have
  `|E_y| ≥ τ(r)`. The correct Markov bound is over
  `GT_r ∩ T^r`, i.e. Sub231's `Fmass231`
  (`Nr_ge_Fmass231`, reproved there; `Nr_ge225` is its
  constant-tuple weakening). Small tests (`r≤2`) show no per-pair
  violation — const tuples give slack `N_r(T) ≥ |T|` vs
  `Σ_{T^r}|E| ≤ |S|·|T|^r` — but random-like scaling at produced
  parameters predicts failure for `r≥4` (§5).
* **The `Σ_{T^r}|E_y|` identity and Jensen bound are true but
  bound the all-tuples sum, not `F_r(T)`.** Proved here:
  `Σ_{y∈T^r}|E_y| = Σ_{c∈S}|T∩(2S−c)|^r` (`sum_card_pi_T235`),
  `Σ_{c∈S}|T∩(2S−c)| ≥ midRep(T∩S)` (`sum_filter_ge_midRep235`),
  hence `midRep(T∩S)^r ≤ |S|^{r−1}·Σ_{y∈T^r}|E_y|`
  (`sum_T_pow_ge235`). Replacing `Σ_{T^r}` by `F_r(T)`
  (`GT∩T^r`) is exactly `HF235`.
* **`Σ_{pairs}|T∩S|² = Σ_x|E_x|·pair(E_x)` is false**
  (random50: `904 ≠ 1240`; two-interval: `679290 ≠ 695970`).
  Correct replacement: diagonal pairs give
  `Σ_{pairs}|Tfin|² ≥ Σ_a|E_a|² ≥ midRep(S)²/|S|`
  (`sum_pairs_T_sq_ge235`, Sub224 `R2_ge223`).
* **Jensen over pairs with exponent `2r` is false** (all small
  tests: LHS `<` claimed RHS by orders of magnitude); correct
  form: `Σ_{pairs}|T|^{2r} ≥ #P^{1−r}(Σ_{pairs}|T|²)^r`.
  The posed assembled main term overestimates by `(avg|T|²)^r`.

## What is proved

* §1 (`midRep_ge_KM235`): per-set KM bound for **every**
  `U ⊆ ZMod N` (no density hypothesis):
  `|U|²·exp(−(C·(log(2N/|U|))¹²)) ≤ midRepSum44 U`, from
  `KMInput230 C` at the integer representatives (`M=N`) via
  Sub230 `midRepInt_reps_le_midRepSum44`.
* §2: the all-tuples identities/bounds above
  (`sum_card_pi_T235`, `sum_filter_ge_midRep235`,
  `sum_T_pow_ge235`, `sum_Ev_ge_midRep235`), and
  `Σ_{pairs}|Tfin|² ≥ R₂` (`sum_pairs_T_sq_ge235`).
* §3: `F_1(U) ≥ midRep(U)` for `U ⊆ S` (`Fmass_one_ge235`;
  `GT₁` = const tuples), the uniform-loss per-pair main term
  (`sum_midRep_pow_ge235`: pairs with `log(2N/|T|) ≤ Λ`
  contribute `exp(−rCΛ¹²)·(Σ|T|²)^r ≤ #P'^{r−1}·ΣmidRep^r`),
  and conditional level-1 weak bound from `HNum235` at `r=1`
  alone (`avgPairWeak_level1_of_num235`).
* §4: **conditional sufficiency at all levels**:
  `HF235 ∧ HNum235 ⇒ AvgPairWeak231`
  (`avgPairWeak235_of_HF_HNum`), produced form
  `avgPairWeak235_produced_of_HF_HNum` (+ `OffDiagPair214`
  corollary), with `KMInput230 C230` consumed only via §1.

## §5. Scaled numerics (python, log-space, `C230=1`)

Correct-exponent main vs target (`#good ≤ |S|^r`), `log|S|` cancels:
interval-like `log(main/target) = r(363kf+log16 − B¹²) − (4r+1)ln2`,
random-like `= r(363kf − (3B)¹²) − (4r+1)B`, `B=1000·log kf+3000`:
negative at `kf=10²⁶`, positive `≫1` at `kf=10⁶⁰` (interval) /
`10¹⁰⁰` (random) — the `kf` vs `(log kf)¹²` race closes both after
enlarging `kf0(C230)` (which `exists_kf0_km230` supplies; no
`kf¹³` gain is needed because `log|S|` cancels). The obstruction
is `HF235` itself: naive random-model defect
`log(F_r(T)/main235) ~ −(r(r−5)/2)·B` — `>0` for `r<5`, `≈0` at
`r=5`, increasingly negative for `r≥6` (small tests `r≤2`:
`HF235` holds aggregated with margin `~100×`; interval: holds
since `GT∩T^r = T^r`). Enlarging `kf0` does not rescue the
`r≥6` defect. So `CliqueKM235 := HF235 ∧ HNum235` is the exact
remaining input; `HF235` is the sharp clique-density statement
(equivalent in strength to Sub231's `(★)`), not a Jensen corollary.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub235CliqueKM

set_option maxRecDepth 8192

/-! ## §1. Per-set KM bound (no density hypothesis) -/

/-- `midRepSum44 U ≥ 0` (cast of a nat sum). -/
theorem midRepSum44_nonneg235 {N : ℕ} [NeZero N] (U : Finset (ZMod N)) :
    0 ≤ Sub44Propagation.midRepSum44 U := by
  unfold Sub44Propagation.midRepSum44
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- **Per-set KM bound**: for every `U ⊆ ZMod N`,
`|U|²·exp(−(C·(log(2N/|U|))¹²)) ≤ midRepSum44 U`, given
`KMInput230 C` (Sub230 verbatim; hypothesis, Sub229 scope).
Applied at `U = Tfin225 S a b` (reps in `[0,N]`, `M=N`). -/
theorem midRep_ge_KM235 {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (U : Finset (ZMod N)) :
    (U.card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 U := by
  classical
  by_cases hU : U.card = 0
  · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUempty
    simp [Sub44Propagation.midRepSum44]
  · have hUpos : 0 < U.card := Nat.pos_of_ne_zero hU
    set R : Finset ℤ := U.image (fun z => ((z.val : ℤ))) with hRdef
    have hRcard : R.card = U.card := Erdos787Analytic.Sub230KMHp1.card_reps230 U
    have hRpos : 0 < R.card := by rw [hRcard]; exact hUpos
    have hKMapp := hKM N R (Erdos787Analytic.Sub230KMHp1.reps_subset_Icc230 U) hRpos
    rw [hRcard] at hKMapp
    exact le_trans hKMapp
      (Erdos787Analytic.Sub230KMHp1.midRepInt_reps_le_midRepSum44 U)

/-! ## §2. All-tuples sums over `T^r`: identity, filter bound, Jensen -/

/-- `Σ_{y∈T^r}|E_y| = Σ_{c∈S}|{x∈T : x+c∈2S}|^r` (ambient `S`). -/
theorem sum_card_pi_T235 {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin r => T),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) ^ r := by
  classical
  have hcard1 : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ∑ c ∈ S, (if c ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : S.filter (fun c => c ∈ Sub38ExtensionEnergy.extSet38 S r y)
        = Sub38ExtensionEnergy.extSet38 S r y := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h =>
        ⟨Sub38ExtensionEnergy.extSet38_subset S r y h, h⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = (((S.filter (fun c => c ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ c ∈ S, (if c ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => T),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ y ∈ Fintype.piFinset (fun _ : Fin r => T), ∑ c ∈ S,
          (if c ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hcard1 y)
    _ = ∑ c ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin r => T),
          (if c ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) ^ r := by
        apply Finset.sum_congr rfl
        intro c hcS
        have hfiltereq : (Fintype.piFinset (fun _ : Fin r => T)).filter
              (fun y => c ∈ Sub38ExtensionEnergy.extSet38 S r y)
            = Fintype.piFinset
              (fun _ : Fin r => T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)) := by
          ext y
          simp only [Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hyT, hcE⟩
            rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at hcE
            intro j
            exact ⟨hyT j, hcE.2 j⟩
          · intro hy
            have hyT : ∀ j, y j ∈ T := fun j => (hy j).1
            refine ⟨hyT, ?_⟩
            rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
            exact ⟨hcS, fun j => (hy j).2⟩
        calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => T),
              (if c ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0))
            = (((Fintype.piFinset (fun _ : Fin r => T)).filter
                (fun y => c ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
              rw [Finset.card_filter]
              push_cast
              rfl
          _ = (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) ^ r := by
              rw [hfiltereq, Fintype.card_piFinset]
              push_cast
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `Σ_{x∈U}|E_x| ≥ midRep(U)` for `U ⊆ S` (odd `N`): restrict the
second fibre coordinate to `U`, count pairs with sum in `2S ⊇ 2U`,
and use `midRep(U) ≤ pair(U,0)`. -/
theorem sum_Ev_ge_midRep235 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S U : Finset (ZMod N)} (hUS : U ⊆ S) :
    Sub44Propagation.midRepSum44 U
      ≤ ∑ x ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) := by
  classical
  have hterm : ∀ x ∈ U,
      (((U.filter (fun c => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))
        ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) := by
    intro x _
    rw [Erdos787Analytic.Sub224CloseAvg.Efib223_eq_filter]
    have hsub : U.filter (fun c => x + c ∈ Sub38ExtensionEnergy.twoS38 S)
        ⊆ S.filter (fun c => x + c ∈ Sub38ExtensionEnergy.twoS38 S) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hUS hc.1, hc.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hsumge := Finset.sum_le_sum hterm
  have hcount : (∑ x ∈ U, (((U.filter (fun c => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
      = (((U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
    push_cast
    rfl
  have htwo : Sub38ExtensionEnergy.twoS38 U ⊆ Sub38ExtensionEnergy.twoS38 S := by
    unfold Sub38ExtensionEnergy.twoS38
    exact Finset.image_subset_image hUS
  have hfilterle : (((U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 U)).card : ℝ)
      ≤ (((U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    have hsub : (U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 U)
        ⊆ (U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, htwo hp.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpairU : (((U ×ˢ U).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 U)).card : ℝ)
      = ((Sub38ExtensionEnergy.pairEnergy38 U 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [Erdos787Analytic.Sub224CloseAvg.pairEnergy_zero_eq_card_pairs223]
  have hmidle := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := U) hNodd 0
    (0 : Fin 0 → ZMod N)
  rw [Sub38ExtensionEnergy.extSet38_zero] at hmidle
  linarith [hsumge, hcount, hfilterle, hpairU, hmidle]

/-- `Σ_{c∈S}|{x∈T : x+c∈2S}| ≥ midRep(T∩S)` (odd `N`): double-count
to `Σ_{x∈T}|E_x| ≥ Σ_{x∈T∩S}|E_x| ≥ midRep(T∩S)`. -/
theorem sum_filter_ge_midRep235 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) :
    Sub44Propagation.midRepSum44 (T ∩ S)
      ≤ ∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) := by
  classical
  have heq : (∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
      = ∑ x ∈ T, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) := by
    have hcard : ∀ c : ZMod N,
        (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))
          = ∑ x ∈ T, (if x + c ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) := by
      intro c
      rw [Finset.card_filter]
      push_cast
      rfl
    calc (∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
        = ∑ c ∈ S, ∑ x ∈ T, (if x + c ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun c _ => hcard c)
      _ = ∑ x ∈ T, ∑ c ∈ S, (if x + c ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ T, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Erdos787Analytic.Sub224CloseAvg.Efib223_eq_filter, Finset.card_filter]
          push_cast
          rfl
  have hsub : (∑ x ∈ T ∩ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ))
      ≤ ∑ x ∈ T, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => x)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun _ _ _ => Nat.cast_nonneg _)
  have hmid := sum_Ev_ge_midRep235 hNodd (U := T ∩ S) (S := S) Finset.inter_subset_right
  rw [heq]
  linarith [hsub, hmid]

/-- **All-tuples Jensen bound**: `midRep(T∩S)^r ≤
|S|^{r−1}·Σ_{y∈T^r}|E_y|` (`r≥1`, odd `N`). Bounds the all-tuples
sum; the GT analogue is `HF235` (§4). -/
theorem sum_T_pow_ge235 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S T : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r) :
    Sub44Propagation.midRepSum44 (T ∩ S) ^ r
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ y ∈ Fintype.piFinset (fun _ : Fin r => T),
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  rw [sum_card_pi_T235 S T r]
  have hJ := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 S
    (fun c => (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
    (fun _ _ => Nat.cast_nonneg _) (r - 1)
  rw [Nat.sub_add_cancel hr] at hJ
  have hmidnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 (T ∩ S) :=
    midRepSum44_nonneg235 _
  have hpow : Sub44Propagation.midRepSum44 (T ∩ S) ^ r
      ≤ (∑ c ∈ S, (((T.filter (fun x => x + c ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))) ^ r :=
    pow_le_pow_left₀ hmidnn (sum_filter_ge_midRep235 hNodd S T) r
  linarith [hJ, hpow]

/-- `Σ_{(a,b):a+b∈2S}|Tfin225 S a b|² ≥ Σ_{a∈S}|E_a|² =: R₂`
(diagonal pairs; replaces the false identity in the header). -/
theorem sum_pairs_T_sq_ge235 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
  classical
  have hdiag : S.image (fun a => (a, a))
      ⊆ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S) := by
    intro p hp
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨haS, haS⟩, ?_⟩
    unfold Sub38ExtensionEnergy.twoS38
    exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
  calc (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2)
      = ∑ p ∈ S.image (fun a => (a, a)),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro a _
          unfold Erdos787Analytic.Sub225Q1Clique.Tfin225
          rw [Finset.inter_self]
        · intro x _ y _ hxy
          exact congrArg Prod.fst hxy
    _ ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hdiag (fun _ _ _ => by positivity)

/-! ## §3. Level 1 F-mass and the uniform-loss pair main term -/

/-- `GT₁` is the const-tuple image of `S`. -/
theorem goodTuples_one_eq_image235 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    goodTuples (Sub31ZModConfig.midpointGoodPred S) 1
      = S.image (fun t => (fun _ : Fin 1 => t)) := by
  ext y
  constructor
  · intro hy
    have hyS := (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
    refine Finset.mem_image.mpr ⟨y 0, hyS 0, ?_⟩
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
  · intro hy
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
    exact Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩)

/-- **Level-1 F-mass bound**: `F_1(U) ≥ midRep(U)` for `U ⊆ S`
(odd `N`) — `HF235` at `r=1`, proved. -/
theorem Fmass_one_ge235 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S U : Finset (ZMod N)} (hUS : U ⊆ S) :
    Sub44Propagation.midRepSum44 U
      ≤ Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1 U := by
  classical
  have hF : Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1 U
      = ∑ t ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    unfold Erdos787Analytic.Sub231WeakFibre.Fmass231
    have hfilter : (goodTuples (Sub31ZModConfig.midpointGoodPred S) 1).filter
          (fun y => ∀ j, y j ∈ U)
        = U.image (fun t => (fun _ : Fin 1 => t)) := by
      rw [goodTuples_one_eq_image235 S]
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, htS, rfl⟩, htU⟩
        exact ⟨t, htU 0, rfl⟩
      · rintro ⟨t, htU, rfl⟩
        exact ⟨⟨t, hUS htU, rfl⟩, fun _ => htU⟩
    rw [hfilter, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  rw [hF]
  exact sum_Ev_ge_midRep235 hNodd hUS

/-- **Uniform-loss pair main term**: on any subfamily `P'` of pairs
with `log(2N/|Tfin p|) ≤ Λ` (all `p∈P'`),
`exp(−rCΛ¹²)·(Σ_{P'}|Tfin|²)^r ≤ #P'^{r−1}·Σ_{P'}midRep(Tfin)^r`
(`C ≥ 0`, `Λ ≥ 0`; correct Jensen exponent `r`). -/
theorem sum_midRep_pow_ge235 {C Λ : ℝ} (hCnn : 0 ≤ C) (_hΛnn : 0 ≤ Λ)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r)
    (P' : Finset (ZMod N × ZMod N))
    (hΛ : ∀ p ∈ P', Real.log (2 * (N : ℝ)
        / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ))) ≤ Λ) :
    Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
        * (∑ p ∈ P', (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
      ≤ ((P'.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ P', Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hper : ∀ p ∈ P',
      (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2
          * Real.exp (-(C * Λ ^ 12))
        ≤ Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) := by
    intro p hp
    set U := Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2 with hUdef
    have hKMU := midRep_ge_KM235 hKM U
    by_cases hU0 : U.card = 0
    · have h0 : ((U.card : ℝ)) ^ 2 * Real.exp (-(C * Λ ^ 12)) = 0 := by
        rw [hU0]
        simp
      rw [h0]
      exact midRepSum44_nonneg235 U
    · have hUposR : (0 : ℝ) < (U.card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hU0
      have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (U.card : ℝ)) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hUposR]
        have hle : (U.card : ℝ) ≤ (N : ℝ) := by
          have h := Finset.card_le_univ U
          rw [ZMod.card N] at h
          exact_mod_cast h
        linarith [hNposR, hle]
      have hpowle : (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12 ≤ Λ ^ 12 :=
        pow_le_pow_left₀ hlognn (hΛ p hp) 12
      have hexp : Real.exp (-(C * Λ ^ 12))
          ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12)) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
        linarith [hmul]
      exact le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hKMU
  have hperpow : ∀ p ∈ P',
      ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
          * Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
        ≤ Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r := by
    intro p hp
    have h1 := pow_le_pow_left₀
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hper p hp) r
    have heq : ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2
          * Real.exp (-(C * Λ ^ 12))) ^ r
        = ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
          * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : ((r : ℝ) * (-(C * Λ ^ 12))) = -((r : ℝ) * (C * Λ ^ 12)) := by ring
      rw [harg]
    rwa [heq] at h1
  have hJ := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 P'
    (fun p => (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
    (fun _ _ => sq_nonneg _) (r - 1)
  rw [Nat.sub_add_cancel hr] at hJ
  have hsumge : (∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))))
      ≤ ∑ p ∈ P', Sub44Propagation.midRepSum44
          (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r :=
    Finset.sum_le_sum hperpow
  have hfactor : (∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))))
      = (∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := by
    rw [Finset.sum_mul]
  have hmul : ((∑ p ∈ P', (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
      ≤ (((P'.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) :=
    mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
  rw [hfactor] at hsumge
  have hnn : (0 : ℝ) ≤ ((P'.card : ℝ)) ^ (r - 1) := by positivity
  calc Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
        * (∑ p ∈ P', (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r
      = ((∑ p ∈ P', (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := by ring
    _ ≤ (((P'.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
        * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := hmul
    _ = ((P'.card : ℝ)) ^ (r - 1)
        * ((∑ p ∈ P', ((((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 2) ^ r)
          * Real.exp (-((r : ℝ) * (C * Λ ^ 12)))) := by ring
    _ ≤ ((P'.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ P', Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r :=
        mul_le_mul_of_nonneg_left hsumge hnn

/-! ## §4. Exact remaining pair and conditional sufficiency -/

/-- **Exact remaining mass inequality (`HF235`)**: GT/F-mass over
pairs dominates `Σ midRep(Tfin)^r / |S|^{r−1}` (aggregated form).
Proved at `r=1` (`Fmass_one_ge235`); the all-tuples Jensen bound
`sum_T_pow_ge235` does **not** imply it (header). -/
def HF235 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44
          (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
              (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2)

/-- **Exact remaining numeric inequality (`HNum235`)**: Markov bad
term + weak target dominated by the per-pair KM main term
(`C` from `KMInput230 C`). -/
def HNum235 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K C : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)

/-- **Conditional level bound** from `HF235` + `HNum235` at level
`r` (per-pair KM §1 converts `HNum235`'s main term to
`Σ midRep(Tfin)^r`; Sub231 `avgPairWeak_level_of_Fmass231`
assembles). Sufficiency proved. -/
theorem avgPairWeak_level_of_HF_HNum235 {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44
          (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
              (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2))
    (hNum : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hperKM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r
        ≤ Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r := by
    intro p _
    refine pow_le_pow_left₀ ?_
      (midRep_ge_KM235 hKM (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2)) r
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsumKM := Finset.sum_le_sum hperKM
  have hdivle : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) := by
    rw [div_le_iff₀ (pow_pos hsposR _)]
    have h := le_trans hsumKM hF
    have heq : (S.card : ℝ) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
                (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2)
        = (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
                (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2))
          * (S.card : ℝ) ^ (r - 1) := by ring
    rw [heq] at h
    exact h
  have hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) :=
    le_trans hNum hdivle
  exact Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231 hSpos
    hτ₁pos hKpos r hr hMass

/-- `HF235 ∧ HNum235 ⇒ AvgPairWeak231` (sufficiency, modulo
`KMInput230 C`). -/
theorem avgPairWeak235_of_HF_HNum {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hF : HF235 (kf := kf) S) (hNum : HNum235 (kf := kf) S τ₁ K C) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ K := by
  intro r hr1 hrkf
  exact avgPairWeak_level_of_HF_HNum235 hKM hSpos hτ₁pos hKpos r hr1
    (hF r hr1 hrkf) (hNum r hr1 hrkf)

/-- **Conditional level-1 weak bound** from `HNum235` at `r=1`
alone (`HF235` at `r=1` is proved: `Fmass_one_ge235` per pair). -/
theorem avgPairWeak_level1_of_num235 {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {K : ℝ} (hKpos : 0 < K)
    (hNum : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K 1
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ 1)
        + 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1)
            * ((goodPrefixes S
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ 1)
        / (S.card : ℝ) ^ (1 - 1)) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1))
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hF1 : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44
          (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ 1)
      ≤ (S.card : ℝ) ^ (1 - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1
              (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) := by
    rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [pow_one]
    exact Fmass_one_ge235 hNodd
      (fun x hx => ((Erdos787Analytic.Sub225Q1Clique.mem_Tfin225 S p.1 p.2 x).mp hx).1)
  exact avgPairWeak_level_of_HF_HNum235 hKM hSpos hτpos hKpos 1 (le_refl 1) hF1 hNum

/-- **Produced conditional assembly**: `HF235 ∧ HNum235` at
produced tuples (modulo `KMInput230 C`) implies
`AvgPairWeak231`. `KMInput230` remains a hypothesis (Sub229
scope); `HF235`/`HNum235` are the exact remaining inequalities
(header §5). -/
theorem avgPairWeak235_produced_of_HF_HNum {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hF : HF235 (kf := kf) (X''.image f))
    (hNum : HNum235 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hdens := Erdos787Analytic.Sub215FourierPair.density_of_produced215 hprod
  have hkpos : 0 < kf := hprod.1.1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  exact avgPairWeak235_of_HF_HNum hKM hSpos hτpos hKpos hF hNum

/-- **Produced corollary**: `HF235 ∧ HNum235` at produced tuples
implies `OffDiagPair214` at levels `r < kf` (Sub231 weak
assembly). Conditional as above. -/
theorem offDiagPair_levels_of_HF_HNum235 {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hF : HF235 (kf := kf) (X''.image f))
    (hNum : HNum235 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C) :
    ∀ r : ℕ, r < kf →
      (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (r + 1) - 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r,
            (((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) :=
  Erdos787Analytic.Sub231WeakFibre.offDiagPair_levels_of_avgPairWeak231 hprod
    (avgPairWeak235_produced_of_HF_HNum hKM hprod hF hNum)

end Erdos787Analytic.Sub235CliqueKM

#print axioms Erdos787Analytic.Sub235CliqueKM.midRep_ge_KM235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_card_pi_T235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_Ev_ge_midRep235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_filter_ge_midRep235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_T_pow_ge235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_pairs_T_sq_ge235
#print axioms Erdos787Analytic.Sub235CliqueKM.Fmass_one_ge235
#print axioms Erdos787Analytic.Sub235CliqueKM.sum_midRep_pow_ge235
#print axioms Erdos787Analytic.Sub235CliqueKM.avgPairWeak_level_of_HF_HNum235
#print axioms Erdos787Analytic.Sub235CliqueKM.avgPairWeak235_of_HF_HNum
#print axioms Erdos787Analytic.Sub235CliqueKM.avgPairWeak_level1_of_num235
#print axioms Erdos787Analytic.Sub235CliqueKM.avgPairWeak235_produced_of_HF_HNum
#print axioms Erdos787Analytic.Sub235CliqueKM.offDiagPair_levels_of_HF_HNum235
