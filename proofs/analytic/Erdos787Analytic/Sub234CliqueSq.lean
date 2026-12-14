import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub234: the `Σ|E_y|²` route to `AvgPairWeak231` — conditional sufficiency,
exact remaining inequalities, and scaling disproof of the numeric condition

Scratch only: `C:\Temp\opencode\sub234_cliquesq.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub234_cliquesq.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub231WeakFibre/Sub230KMHp1/Sub227ProducedScale (oleans present).

## Verdict

**`AvgPairWeak231` is NOT proved here.** The `Σ|E_y|²` route as posed
has two independent errors, both documented below and in the numerics
(`C:\Temp\opencode\sub234_numeric.py`, brute force over `S^r`, `r ≤ 3`):

1. **The `S^r`-subtraction step is false.** The claim
   `Σ_{good_r}|E|² ≥ Σ_{y∈S^r}|E_y|² − τ(r)·Σ_{y∈S^r}|E_y|`
   would require every non-good tuple in `S^r` to have `|E_y| < τ(r)`,
   but `good_r` is the *pairwise* (goodTuples) subset filtered by the
   threshold: non-pairwise tuples in `S^r` can have large `|E_y|`.
   Numerics: random `S` (`N=1009, |S|=50`), `r=2`:
   `Σ_{good}|E|² = 1344 < 1625 = Σ_{S^2}|E|² − τ(2)Σ_{S^2}|E|`;
   two-interval `S`, `r=2,3`: also false (`679290 < 684886`,
   `15517626 < 16463412`). The correct split is over
   `GT_r = goodTuples` (Sub227 `sum_good_sq_ge_GT227`, reused here):
   `Σ_{good}|E|² ≥ Σ_{GT}|E|² − τ(r)Σ_{GT}|E|`. Consequently the
   Jensen bound over `S^r` (or over `univ^r`, Sub214's identity
   `Σ_{univ}|E|² = Σ_{a,b∈S}|(2S−a)∩(2S−b)|^r`, §2) does **not**
   lower-bound `Σ_{GT}|E|²`: that GT-mass bound is an exact remaining
   inequality (`hGT234`), not a consequence of Jensen.

2. **The `|E|²/|S|²` lower bound loses `|S|/|E_y|` per fibre and the
   resulting numeric condition is false at produced scale.**
   `pair(E_y)/|E_y| ≥ |E_y|/|S|` (from `pair ≥ |E|`) replaces the
   typical `pair/|E| ≈ α|E_y|` (random) or `≈|E_y|/2` (interval) by
   `|E_y|/|S| ≤ 1`. Numerics (`r=1`, interval `|S|=50, K=20`):
   `Σ_{good_1}|E|²/|S|² = 12.5` against target
   `2τ(2)·#good_1 = 31.25` (ratio `0.40`), while the true LHS is
   `1250` (ratio `40`). At produced exponents the sufficient numeric
   condition `hNum234` (with `#good_r ≤ |S|^r`) has log-ratio
   `log(main/target) = 2r·log L + r·log(2K) − log|S|`
   (`τ₁ ≤ |S|/2`; best case `τ₁ = |S|L/2` replaces `2r` by `2r−1`),
   i.e. `≈ −kf^13/2048 + 363·r·kf − 2r·C230·(1000·log kf+3000)^12`,
   astronomically negative for every `1 ≤ r < kf` (python table:
   `kf=10^26…10^200`, `r=1,2,10,kf/2`: `≈ −4.9·10^(13·log10(kf)−3)`).
   The main/bad ratio can be made `≫ 1` by enlarging `kf0(C230)`
   (`exists_kf0_km230`: `C230·B^12+3 ≤ 363·kf`), but main/target
   still fails by the `log|S| ≥ kf^13/2048` term. For `r=1` this is
   formalised in Lean: `hNum1` at produced tuples implies
   `|S| ≤ 2K`, contradicting `log|S| ≥ kf^13/2048`
   (`not_num1_produced234`, via `#good_1 ≥ τ₁`,
   `tau1Canon_le_card_good1_234`).

So the `Σ|E|²` route proves `AvgPairWeak231` only modulo the exact
remaining pair (`hGT234` ∧ `hNum234`, packaged as
`CliqueSqWeak234` in §4) — and `hNum234` is false at produced
tuples at `r=1` (proved) and at the produced scaling for all `r`
(numerics). The sharp remaining inequality for the weak bound
remains Sub231's clique-mass `(★)` (`CliqueMassWeak231`), which
uses `pair(E_y)` mass over pairwise tuples, not `|E_y|²/|S|²`.

## What is proved

* §1 (`midRep_ge_KM234`, `pair0_ge_KM234`): KM lower bound at `S`
  itself from `KMInput230 C230` (Sub230, hypothesis — not proved
  here, Sub229 scope) via `midRepInt_reps_le_midRepSum44` at the
  integer representatives and
  `log(2N/|S|) ≤ B234 kf := 1000·log kf + 3000` from the canonical
  density floor `α ≥ 1/(34·(Mdbl kf)^4)`
  (`log_two_mul_div_le230`): `|S|²·L234 ≤ midRepSum44 S ≤ pair(S,0)`
  (odd `N`), `L234 C kf = exp(−(C·B234^12))`. Produced corollary
  `midRep_ge_produced_KM234` (density34 from `ProducedTuple209`
  via Sub230 `density34_min230`). No `InitFirstOrWeak196` anywhere.
* §2: exact `S^r` identities and bounds. `sum_card_pi234`:
  `Σ_{y∈S^r}|E_y| = Σ_{a∈S}|E_a|^r` (so
  `≤ |S|^{r−1}·midRep(S) ≤ |S|^{r+1}`, `sum_card_pi_le234`);
  `sum_sq_pi_ge_KM234`: Jensen/CS main term over `S^r`,
  `|S|^{r+2}·L^{2r} ≤ Σ_{y∈S^r}|E_y|²`, from Sub227
  `sum_sq_pi_ge227` (`midRep^{2r}/|S|^{3r−2}`) + §1. NB Sub214's
  univ identity has `I_{a,b} = (2S−a)∩(2S−b)` (univ fibres);
  the `S^r` identity (Sub227 `sum_sq_pi227`) has
  `I_{a,b} = E_a ∩ E_b` (level-1 `S`-fibres) — both verified, and
  neither bounds the GT sum (point 1 above).
* §3: the `|E|²` transfer `Σ_{good}pair/|E| ≥ Σ_{good}|E|²/|S|²`
  (`sum_pair_div_ge_sq234`, Sub227 `sum_pair_ge_sq227` +
  Sub223 `sum_pair_div_ge223`) and the `r=1` unconditional bound
  `Σ_{good_1}|E|² ≥ midRep(S)²/(2|S|)`
  (`sum_good1_sq_ge234`: `R₂ ≥ midRep²/|S|`, `τ₁ = midRep/(2|S|)`,
  GT₁ = const tuples over `S`), with conditional level-1 weak
  bound (`avgPairWeak_level1_of_num234`) and its produced-scale
  disproof (`not_num1_produced234`).
* §4: conditional sufficiency at every level
  (`avgPairWeak_level_of_sq234`, `avgPairWeak234_of_cliqueSq234`):
  `CliqueSqWeak234` (`hGT234 ∧ hNum234` at levels `1 ≤ r < kf`)
  implies `AvgPairWeak231`, hence `OffDiagPair214` at produced
  tuples (`avgPairWeak234_produced_of_cliqueSq`, with
  `KMInput230 C230`, `0 < C230`, budget
  `C230·B234^12+3 ≤ 363·kf` i.e. `kf ≥ kf0(C230)` from
  `exists_kf0_km230`, and `log|S| ≥ kf^13/2048` from
  `log_card_ge_produced227` available). Flagged: `hNum234` is
  false at produced scale (point 2), so this is a reduction,
  not a closure. `KMInput230` remains a hypothesis throughout.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub234CliqueSq

set_option maxRecDepth 8192

/-! ## §1. KM lower bound for `midRep(S)` and `pair(S)` at `S` itself -/

/-- Log budget `B = 1000·log kf + 3000` bounding `log(2N/|S|)` at
produced density (Sub230 `log_two_mul_div_le230`). -/
noncomputable def B234 (kf : ℕ) : ℝ := 1000 * Real.log (kf : ℝ) + 3000

/-- KM loss factor `L = exp(−(C·B¹²))`. -/
noncomputable def L234 (C : ℝ) (kf : ℕ) : ℝ :=
  Real.exp (-(C * (B234 kf) ^ 12))

theorem B234_nonneg234 {kf : ℕ} (hkf : 2 ≤ kf) : 0 ≤ B234 kf := by
  have hk1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (by omega : 1 ≤ kf)
  have hlog : (0 : ℝ) ≤ Real.log (kf : ℝ) := Real.log_nonneg hk1
  unfold B234
  linarith [hlog]

/-- **KM bound at `S`** (oddness not needed): from `KMInput230 C230`
at the integer representatives of `S` (`M = N`, Sub230 transfer
`midRepInt_reps_le_midRepSum44`) and the density log budget,
`|S|²·L234 C230 kf ≤ midRepSum44 S`. `KMInput230` is a hypothesis
(Sub229 scope), not proved here. -/
theorem midRep_ge_KM234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    (S.card : ℝ) ^ 2 * L234 C230 kf ≤ Sub44Propagation.midRepSum44 S := by
  classical
  set R : Finset ℤ := S.image (fun z => ((z.val : ℤ))) with hRdef
  have hRcard : R.card = S.card := Erdos787Analytic.Sub230KMHp1.card_reps230 S
  have hRpos : 0 < R.card := by rw [hRcard]; exact hSpos
  have hKMapp := hKM N R (Erdos787Analytic.Sub230KMHp1.reps_subset_Icc230 S) hRpos
  rw [hRcard] at hKMapp
  have hKMle : (S.card : ℝ) ^ 2
        * Real.exp (-(C230
            * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans hKMapp (Erdos787Analytic.Sub230KMHp1.midRepInt_reps_le_midRepSum44 S)
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hBnn : (0 : ℝ) ≤ B234 kf := B234_nonneg234 hkf2
  have hℓB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B234 kf := hℓle
  have hℓpow : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 ≤ (B234 kf) ^ 12 :=
    pow_le_pow_left₀ hℓnn hℓB 12
  have hCℓ : C230 * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12
      ≤ C230 * (B234 kf) ^ 12 := mul_le_mul_of_nonneg_left hℓpow hC.le
  have hexp : L234 C230 kf
      ≤ Real.exp (-(C230
          * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    unfold L234
    exact Real.exp_le_exp.mpr (by linarith [hCℓ])
  exact le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hKMle

/-- **KM bound for `pair(S)`** (odd `N`): `|S|²·L234 ≤ pairEnergy38 S 0`
via `midRepSum44 S ≤ pairEnergy38 S 0` (`midRepSum44_le_pairEnergy38`
at `r=0`, `extSet38_zero`). -/
theorem pair0_ge_KM234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) :
    (S.card : ℝ) ^ 2 * L234 C230 kf
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
  classical
  have hmid := midRep_ge_KM234 hC hKM hkf2 hSpos hdens
  have hle := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd 0
    (0 : Fin 0 → ZMod N)
  rw [Sub38ExtensionEnergy.extSet38_zero] at hle
  exact le_trans hmid hle

/-! ## §2. `S^r` first/second moments: identities, bounds, Jensen+KM main term -/

/-- `Σ_{y∈S^r}|E_y| = Σ_{a∈S}|E_a|^r` (level-1 fibres `E_a`). -/
theorem sum_card_pi234 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ r := by
  classical
  have hcard1 : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ∑ a ∈ S, (if a ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : S.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S r y)
        = Sub38ExtensionEnergy.extSet38 S r y := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h =>
        ⟨Sub38ExtensionEnergy.extSet38_subset S r y h, h⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = (((S.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ a ∈ S, (if a ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S), ∑ a ∈ S,
          (if a ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hcard1 y)
    _ = ∑ a ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          (if a ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ r := by
        apply Finset.sum_congr rfl
        intro a haS
        have hfiltereq : (Fintype.piFinset (fun _ : Fin r => S)).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y)
            = Fintype.piFinset
              (fun _ : Fin r => Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)) := by
          ext y
          simp only [Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hyS, haE⟩
            rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at haE
            intro j
            exact (Erdos787Analytic.Sub224CloseAvg.mem_Efib223 S a (y j)).mpr
              ⟨hyS j, by rw [add_comm]; exact haE.2 j⟩
          · intro hy
            have hyS : ∀ j, y j ∈ S := fun j =>
              ((Erdos787Analytic.Sub224CloseAvg.mem_Efib223 S a (y j)).mp (hy j)).1
            refine ⟨hyS, ?_⟩
            rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
            exact ⟨haS, fun j => by
              rw [add_comm]
              exact ((Erdos787Analytic.Sub224CloseAvg.mem_Efib223 S a (y j)).mp (hy j)).2⟩
        calc (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
              (if a ∈ Sub38ExtensionEnergy.extSet38 S r y then (1 : ℝ) else 0))
            = (((Fintype.piFinset (fun _ : Fin r => S)).filter
                (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ) := by
              rw [Finset.card_filter]
              push_cast
              rfl
          _ = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ r := by
              rw [hfiltereq, Fintype.card_piFinset]
              push_cast
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `Σ_{y∈S^r}|E_y| ≤ |S|^{r−1}·midRep(S)` (odd `N`, `r ≥ 1`):
`|E_a|^r ≤ |S|^{r−1}|E_a|` summed, `Σ_a|E_a| = midRep(S)`. -/
theorem sum_card_pi_le234 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (_hSpos : 0 < S.card) (r : ℕ) (hr : 1 ≤ r) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ (S.card : ℝ) ^ (r - 1) * Sub44Propagation.midRepSum44 S := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [show s + 1 - 1 = s from rfl]
  rw [sum_card_pi234 S (s + 1)]
  have hterm : ∀ a ∈ S,
      ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ (s + 1)
        ≤ (S.card : ℝ) ^ s
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) := by
    intro a _
    have hle : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)
        ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hle s) (Nat.cast_nonneg _)
  calc (∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ (s + 1))
      ≤ ∑ a ∈ S, (S.card : ℝ) ^ s
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) ^ s
          * ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) :=
        by rw [Finset.mul_sum]
    _ = (S.card : ℝ) ^ s * Sub44Propagation.midRepSum44 S := by
        rw [Erdos787Analytic.Sub224CloseAvg.sum_card_Efib_eq_midRep223 hNodd S]

/-- **Jensen+KM main term over `S^r`**: `|S|^{r+2}·L^{2r} ≤ Σ_{y∈S^r}|E_y|²`
(Sub227 `sum_sq_pi_ge227` + §1 KM bound). This bounds the `S^r` sum,
**not** the GT sum (header point 1). -/
theorem sum_sq_pi_ge_KM234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    (S.card : ℝ) ^ (r + 2) * (L234 C230 kf) ^ (2 * r)
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hLnn : (0 : ℝ) ≤ L234 C230 kf := (Real.exp_pos _).le
  have hmid := midRep_ge_KM234 hC hKM hkf2 hSpos hdens
  have hJ := Erdos787Analytic.Sub227ProducedScale.sum_sq_pi_ge227 hNodd hSpos r hr
  have hpow : ((S.card : ℝ) ^ 2 * L234 C230 kf) ^ (2 * r)
      ≤ Sub44Propagation.midRepSum44 S ^ (2 * r) :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hLnn) hmid _
  have hdiv : ((S.card : ℝ) ^ 2 * L234 C230 kf) ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)
      ≤ Sub44Propagation.midRepSum44 S ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2) :=
    (div_le_div_iff_of_pos_right (pow_pos hsposR _)).mpr hpow
  have heq : ((S.card : ℝ) ^ 2 * L234 C230 kf) ^ (2 * r) / (S.card : ℝ) ^ (3 * r - 2)
      = (S.card : ℝ) ^ (r + 2) * (L234 C230 kf) ^ (2 * r) := by
    have hsexp : 2 * (2 * r) = (3 * r - 2) + (r + 2) := by omega
    rw [mul_pow, ← pow_mul, hsexp, pow_add,
      div_eq_iff (pow_ne_zero _ hsposR.ne')]
    ring
  rw [heq] at hdiv
  exact le_trans hdiv hJ

/-! ## §3. The `|E|²` transfer and level `r=1` -/

/-- `Σ_{GT_r}|E| ≤ Σ_{S^r}|E|` (`GT ⊆ S^r`). -/
theorem sum_GT_le_pi234 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin r => S),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    rw [Fintype.mem_piFinset]
    exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
  · intro y _ _
    exact Nat.cast_nonneg _

/-- `Σ_{good}pair/|E| ≥ Σ_{good}|E|²/|S|²` (the lossy step: header point 2). -/
theorem sum_pair_div_ge_sq234 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (r : ℕ) :
    (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hpair := Erdos787Analytic.Sub227ProducedScale.sum_pair_ge_sq227 hSpos
    (τ₁ := τ₁) (K := K) r
  have hM : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ (S.card : ℝ) := by
    intro y _
    exact_mod_cast Finset.card_le_card
      (Sub38ExtensionEnergy.extSet38_subset S r y)
  have hW := Erdos787Analytic.Sub223AvgPairEighth.sum_pair_div_ge223 (S := S)
    (τ₁ := τ₁) (K := K) (r := r) (M := (S.card : ℝ)) hsposR hM
  have hdiv2 : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ) ^ 2
      = ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2) / (S.card : ℝ))
        / (S.card : ℝ) := by
    rw [div_div, ← pow_two]
  rw [hdiv2]
  exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hpair) hW

/-- `GT₁` is the const-tuple image of `S`. -/
theorem goodTuples_one_eq_image234 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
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

/-- **Level-1 unconditional second moment**: `Σ_{good_1}|E|² ≥ midRep(S)²/(2|S|)`
(odd `N`): `Σ_{GT₁}|E|² = R₂ ≥ midRep²/|S|`, bad term
`τ₁·Σ_{GT₁}|E| = τ₁·midRep = midRep²/(2|S|)`. -/
theorem sum_good1_sq_ge234 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K) :
    Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hsplit := Erdos787Analytic.Sub227ProducedScale.sum_good_sq_ge_GT227 hSpos
    hτpos hKpos 1 (le_refl 1)
  have hGTsq : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2)
      = ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2 := by
    rw [goodTuples_one_eq_image234 S, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have hGTcard := Erdos787Analytic.Sub224CloseAvg.sum_goodTuples1_card_eq223 hNodd S
  have hR2 := Erdos787Analytic.Sub224CloseAvg.R2_ge223 hNodd hSpos
  have hmid := Erdos787Analytic.Sub224CloseAvg.midRep_eq223 hNodd hSpos
  have hτ1eq : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K 1
      = Sub57FinalAssembly.tau1Canon S := Sub44Propagation.tau44_one _ _
  have hR2ge : Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)
      ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2 := by
    rw [div_le_iff₀ hsposR]
    have hR2' := hR2
    unfold Erdos787Analytic.Sub224CloseAvg.R2224 at hR2'
    linarith [hR2']
  have hbadterm : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K 1
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1,
            ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ)) := by
    rw [hτ1eq, hGTcard, hmid]
    field_simp
  have hdouble : Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)
      = 2 * (Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ))) := by
    field_simp
  rw [hGTsq, hbadterm] at hsplit
  linarith [hsplit, hR2ge, hdouble]

/-- **Conditional level-1 weak bound** from the numeric hypothesis
`hNum1` (false at produced tuples: `not_num1_produced234`). -/
theorem avgPairWeak_level1_of_num234 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} (hKpos : 0 < K)
    (hNum : 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1)
          * ((goodPrefixes S
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
          * (S.card : ℝ) ^ 2
        ≤ Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ))) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1))
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hgood := sum_good1_sq_ge234 hNodd hSpos hKpos
  have hstep := sum_pair_div_ge_sq234 hSpos
    (τ₁ := Sub57FinalAssembly.tau1Canon S) (K := K) 1
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hNum, hgood]

/-! ## §4. Conditional sufficiency at all levels; produced form; `r=1` disproof -/

/-- **Conditional level bound** from the exact remaining pair
(`hGT234`: GT second moment at the Jensen+KM main scale;
`hNum234`: numeric domination). Sufficiency proved; both are
flagged remaining/false-at-scale (header). -/
theorem avgPairWeak_level_of_sq234 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K L : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hGT : (S.card : ℝ) ^ (r + 2) * L ^ (2 * r)
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
    (hNum : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          * (S.card : ℝ) ^ 2
        + Sub44Propagation.tau44 τ₁ K r
          * ((S.card : ℝ) ^ (r - 1) * Sub44Propagation.midRepSum44 S)
        ≤ (S.card : ℝ) ^ (r + 2) * L ^ (2 * r)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hsplit := Erdos787Analytic.Sub227ProducedScale.sum_good_sq_ge_GT227 hSpos
    hτ₁pos hKpos r hr
  have hGTle : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ (S.card : ℝ) ^ (r - 1) * Sub44Propagation.midRepSum44 S :=
    le_trans (sum_GT_le_pi234 S r) (sum_card_pi_le234 hNodd hSpos r hr)
  have hbadle : Sub44Propagation.tau44 τ₁ K r
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K r
          * ((S.card : ℝ) ^ (r - 1) * Sub44Propagation.midRepSum44 S) :=
    mul_le_mul_of_nonneg_left hGTle hτnn
  have hgoodge : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
    linarith [hsplit, hbadle, hGT, hNum]
  have hstep := sum_pair_div_ge_sq234 hSpos (τ₁ := τ₁) (K := K) r
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hgoodge]

/-- **Exact remaining inequality (`CliqueSqWeak234`)**: GT second
moment at Jensen+KM scale (`hGT234`) and numeric domination
(`hNum234`) at levels `1 ≤ r < kf`. Sufficient for
`AvgPairWeak231` (proved below); `hNum234` is false at produced
scale (header; `r=1` formal disproof below). -/
def CliqueSqWeak234 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K L : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    ((S.card : ℝ) ^ (r + 2) * L ^ (2 * r)
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
    ∧ (2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          * (S.card : ℝ) ^ 2
        + Sub44Propagation.tau44 τ₁ K r
          * ((S.card : ℝ) ^ (r - 1) * Sub44Propagation.midRepSum44 S)
        ≤ (S.card : ℝ) ^ (r + 2) * L ^ (2 * r))

/-- `CliqueSqWeak234 ⇒ AvgPairWeak231` (sufficiency). -/
theorem avgPairWeak234_of_cliqueSq234 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K L : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hSq : CliqueSqWeak234 (kf := kf) S τ₁ K L) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ K := by
  intro r hr1 hrkf
  obtain ⟨hGT, hNum⟩ := hSq r hr1 hrkf
  exact avgPairWeak_level_of_sq234 hNodd hSpos hτ₁pos hKpos r hr1 hGT hNum

/-- `#good_1 ≥ τ₁` for `τ₁ = tau1Canon S` (odd `N`): threshold split
over `t ∈ S` at level 1 (`Σ_t|E_t| = midRep = 2τ₁|S|`). -/
theorem tau1Canon_le_card_good1_234 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} :
    Sub57FinalAssembly.tau1Canon S
      ≤ ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have himage : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    ext y
    constructor
    · intro hy
      have hyGT : y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1 :=
        goodPrefixes_subset_goodTuples S (Sub44Propagation.tau44 τ₁ K) 1 hy
      rw [goodTuples_one_eq_image234 S] at hyGT
      obtain ⟨t, htS, hty⟩ := Finset.mem_image.mp hyGT
      have hτle : Sub44Propagation.tau44 τ₁ K 1
          ≤ ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
        Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes (le_refl 1) hy
      rw [Sub44Propagation.tau44_one, ← hty,
        Erdos787Analytic.Sub223AvgPairEighth.extSet38_const223 S 0 t] at hτle
      refine Finset.mem_image.mpr ⟨t, ?_, hty⟩
      rw [hAdef, Finset.mem_filter]
      exact ⟨htS, by simpa using hτle⟩
    · intro hy
      obtain ⟨t, htA, rfl⟩ := Finset.mem_image.mp hy
      rw [hAdef, Finset.mem_filter] at htA
      rw [goodPrefixes_succ, Finset.mem_filter]
      refine ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
        (fun _ => htA.1) (fun i j _ => ⟨t, htA.1, rfl⟩), ?_⟩
      rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38,
        Erdos787Analytic.Sub223AvgPairEighth.extSet38_const223 S 0 t]
      rw [Sub44Propagation.tau44_one]
      exact htA.2
  have hcardA : (A.card : ℝ)
      = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) := by
    rw [himage, Finset.card_image_of_injective]
    intro x y hxy
    have h0 := congrFun hxy (0 : Fin 1)
    simpa using h0
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
    (fun t => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
  have hgoodle : (∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ (A.card : ℝ) * (S.card : ℝ) := by
    calc (∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        ≤ ∑ _t ∈ A, (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro t _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S 1 _)
      _ = (A.card : ℝ) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hbadle : (∑ t ∈ S.filter
        (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ τ₁ * (S.card : ℝ) := by
    calc (∑ t ∈ S.filter
          (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        ≤ ∑ _t ∈ S.filter
            (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
            τ₁ := by
          apply Finset.sum_le_sum
          intro t ht
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2)
      _ = (((S.filter
            (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))).card : ℝ)
            * τ₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * τ₁ :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_filter_le S _) hτpos.le
      _ = τ₁ * (S.card : ℝ) := by ring
  have htotal := Erdos787Analytic.Sub224CloseAvg.sum_card_Efib_eq_midRep223 hNodd S
  have hmid := Erdos787Analytic.Sub224CloseAvg.midRep_eq223 hNodd hSpos
  rw [← hτdef] at hmid
  have hAeq : ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
      = ∑ t ∈ S.filter
          (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := rfl
  rw [hcardA] at hgoodle
  have hkey : τ₁ * (S.card : ℝ)
      ≤ ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) * (S.card : ℝ) := by
    linarith [hsplit, hgoodle, hbadle, htotal, hmid, hAeq]
  exact le_of_mul_le_mul_right hkey hsposR

/-- **Produced-scale disproof of the level-1 numeric condition**:
`hNum1` at produced tuples (`S = X''.image f`, `τ₁ = tau1Canon S`,
`K = 8·exp(363·kf)`) is false: it would imply `|S| ≤ 2K`,
contradicting `log|S| ≥ kf^13/2048` (Sub227) with `2^88 ≤ kf`. -/
theorem not_num1_produced234 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ¬ (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (1 + 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
          * ((X''.image f).card : ℝ) ^ 2
        ≤ Sub44Propagation.midRepSum44 (X''.image f) ^ 2
          / (2 * ((X''.image f).card : ℝ))) := by
  classical
  intro hNum
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  obtain ⟨hk88, hk2⟩ := Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata
  have hkposR : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 88 := by positivity
    linarith [hk88, h2]
  have hk1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (show 1 ≤ kf by omega)
  have hdens := Erdos787Analytic.Sub215FourierPair.density_of_produced215 hprod2
  have hkpos : 0 < kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  set S : Finset (ZMod N) := X''.image f with hSdef
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set Kprod : ℝ := 8 * Real.exp (363 * (kf : ℝ)) with hKdef
  have hKpos : (0 : ℝ) < Kprod := by rw [hKdef]; positivity
  have hτpos : (0 : ℝ) < τ₁ := Sub57FinalAssembly.tau1Canon_pos hSpos
  have hG := tau1Canon_le_card_good1_234 hNodd hSpos (S := S) (K := Kprod)
  have hmid := Erdos787Analytic.Sub224CloseAvg.midRep_eq223 hNodd hSpos
  have hτ2 : Sub44Propagation.tau44 τ₁ Kprod (1 + 1) = τ₁ / (2 * Kprod) := by
    simp [Sub44Propagation.tau44]
  have hRHS : Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ))
      = 2 * τ₁ ^ 2 * (S.card : ℝ) := by
    rw [hmid]
    field_simp
    ring
  have hLHSge : τ₁ ^ 2 * (S.card : ℝ) ^ 2 / Kprod
      ≤ 2 * Sub44Propagation.tau44 τ₁ Kprod (1 + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) 1).card : ℝ)
          * (S.card : ℝ) ^ 2 := by
    rw [hτ2]
    have hfac : (0 : ℝ) ≤ 2 * (τ₁ / (2 * Kprod)) * (S.card : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hG hfac
    have heq1 : τ₁ ^ 2 * (S.card : ℝ) ^ 2 / Kprod
        = τ₁ * (2 * (τ₁ / (2 * Kprod)) * (S.card : ℝ) ^ 2) := by
      field_simp
    have heq2 : 2 * (τ₁ / (2 * Kprod))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) 1).card : ℝ)
          * (S.card : ℝ) ^ 2
        = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) 1).card : ℝ)
          * (2 * (τ₁ / (2 * Kprod)) * (S.card : ℝ) ^ 2) := by ring
    rw [heq1, heq2]
    exact hmul
  -- hNum (after `set`) gives |S| ≤ 2Kprod
  have hNum' : 2 * Sub44Propagation.tau44 τ₁ Kprod (1 + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) 1).card : ℝ)
        * (S.card : ℝ) ^ 2
      ≤ Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ)) := hNum
  have hle1 : τ₁ ^ 2 * (S.card : ℝ) ^ 2 / Kprod
      ≤ 2 * τ₁ ^ 2 * (S.card : ℝ) := by
    rw [← hRHS]
    exact le_trans hLHSge hNum'
  have hsle : (S.card : ℝ) ≤ 2 * Kprod := by
    have hmul : τ₁ ^ 2 * (S.card : ℝ) ^ 2
        ≤ (2 * τ₁ ^ 2 * (S.card : ℝ)) * Kprod :=
      (div_le_iff₀ hKpos).mp hle1
    have hpos2 : (0 : ℝ) < τ₁ ^ 2 * (S.card : ℝ) := by positivity
    have heqL : τ₁ ^ 2 * (S.card : ℝ) ^ 2
        = (τ₁ ^ 2 * (S.card : ℝ)) * (S.card : ℝ) := by ring
    have heqR : (2 * τ₁ ^ 2 * (S.card : ℝ)) * Kprod
        = (τ₁ ^ 2 * (S.card : ℝ)) * (2 * Kprod) := by ring
    rw [heqL, heqR] at hmul
    exact le_of_mul_le_mul_left hmul hpos2
  -- log contradiction
  have hlogS := Erdos787Analytic.Sub227ProducedScale.log_card_ge_produced227 hprod2
  have hlog2K : Real.log (2 * Kprod) = Real.log 16 + 363 * (kf : ℝ) := by
    rw [hKdef]
    have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
        = 16 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith [h]
    have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      ring
    rw [heq]
    linarith [hlog2]
  have hkf12 : (2 : ℝ) ^ 1056 ≤ (kf : ℝ) ^ 12 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ 88 by positivity) hk88 12
    rwa [← pow_mul] at h
  have h367 : (367 : ℝ) < (kf : ℝ) ^ 12 / 2048 := by
    have h1 : (367 : ℝ) < (2 : ℝ) ^ 9 := by norm_num
    have h2 : (2 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 1045 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 : ℕ) ≤ 1045)
    have h3 : (2 : ℝ) ^ 1045 ≤ (kf : ℝ) ^ 12 / 2048 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)]
      calc (2 : ℝ) ^ 1045 * 2048 = (2 : ℝ) ^ 1056 := by
            rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, ← pow_add]
        _ ≤ (kf : ℝ) ^ 12 := hkf12
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  have hstrict : Real.log (2 * Kprod) < (kf : ℝ) ^ 13 / 2048 := by
    have h1 : 363 * (kf : ℝ) + 4 ≤ 367 * (kf : ℝ) := by linarith [hk1R]
    have h2 : (kf : ℝ) * 367 < (kf : ℝ) * ((kf : ℝ) ^ 12 / 2048) :=
      mul_lt_mul_of_pos_left h367 hkposR
    have h3 : (kf : ℝ) * ((kf : ℝ) ^ 12 / 2048) = (kf : ℝ) ^ 13 / 2048 := by
      rw [pow_succ']
      field_simp
    linarith [hlog2K, hlog16, h1, h2, h3.le]
  have hlt : 2 * Kprod < (S.card : ℝ) := by
    have hloglt : Real.log (2 * Kprod) < Real.log (S.card : ℝ) :=
      lt_of_lt_of_le hstrict hlogS
    exact (Real.log_lt_log_iff (mul_pos (by norm_num) hKpos) hsposR).mp hloglt
  linarith [hsle, hlt]

/-! ## §5. Produced KM corollaries and produced conditional assembly -/

/-- **Produced KM bound**: `|S|²·L234 C230 kf ≤ midRepSum44 S` at
`S = X''.image f` from `ProducedTuple209` (density34 via Sub230
`density34_min230`) + `KMInput230 C230`. -/
theorem midRep_ge_produced_KM234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 * L234 C230 kf
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk2 : 2 ≤ kf := (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hk1 : 1 ≤ kf := by omega
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hk1)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  exact midRep_ge_KM234 hC hKM hk2 hSpos hdens34

/-- **Produced-scale disproof of `CliqueSqWeak234`'s numeric half
at `r=1`**: `hNum234` at `r=1` would give (with `τ₁·midRep =
midRep²/(2|S|)` and KM `|S|³L² ≤ midRep²/|S|`)
`2τ(2)·#good_1·|S|² ≤ midRep²/(2|S|)`, contradicting
`not_num1_produced234`. -/
theorem not_cliqueSq_hNum1_produced234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ¬ (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (1 + 1)
          * ((goodPrefixes (X''.image f)
              (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
          * ((X''.image f).card : ℝ) ^ 2
        + Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) 1
          * (((X''.image f).card : ℝ) ^ (1 - 1)
            * Sub44Propagation.midRepSum44 (X''.image f))
        ≤ ((X''.image f).card : ℝ) ^ (1 + 2) * (L234 C230 kf) ^ (2 * 1)) := by
  classical
  intro hNum
  apply not_num1_produced234 hprod
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  set S : Finset (ZMod N) := X''.image f with hSdef
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  have hmid_eq := Erdos787Analytic.Sub224CloseAvg.midRep_eq223 hNodd hSpos
  have hτM : τ₁ * Sub44Propagation.midRepSum44 S
      = Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ)) := by
    rw [hmid_eq]
    field_simp
    ring
  have hKMmid := midRep_ge_produced_KM234 hC hKM hprod
  have hLnn : (0 : ℝ) ≤ L234 C230 kf := (Real.exp_pos _).le
  have hpow2 : ((S.card : ℝ) ^ 2 * L234 C230 kf) ^ 2
      ≤ Sub44Propagation.midRepSum44 S ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hLnn) hKMmid 2
  have hKM2 : (S.card : ℝ) ^ (1 + 2) * (L234 C230 kf) ^ (2 * 1)
      ≤ Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ) := by
    rw [le_div_iff₀ hsposR]
    calc (S.card : ℝ) ^ (1 + 2) * (L234 C230 kf) ^ (2 * 1) * (S.card : ℝ)
        = ((S.card : ℝ) ^ 2 * L234 C230 kf) ^ 2 := by ring
      _ ≤ Sub44Propagation.midRepSum44 S ^ 2 := hpow2
  have hdouble : Sub44Propagation.midRepSum44 S ^ 2 / (S.card : ℝ)
      = 2 * (Sub44Propagation.midRepSum44 S ^ 2 / (2 * (S.card : ℝ))) := by
    field_simp
  rw [Sub44Propagation.tau44_one, show (1 : ℕ) - 1 = 0 from rfl, pow_zero,
    one_mul, hτM] at hNum
  linarith [hNum, hKM2, hdouble]

/-- **Eventual threshold** `kf0(C230)` for the KM budget
`C230·B234^12 + 3 ≤ 363·kf` (Sub230 `exists_kf0_km230` restated;
enlarging to this `kf0` does **not** rescue `hNum234` — header). -/
theorem exists_kf0_sq234 {C230 : ℝ} (hC : 0 < C230) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C230 * (B234 kf) ^ 12 + 3 ≤ 363 * (kf : ℝ) :=
  Erdos787Analytic.Sub230KMHp1.exists_kf0_km230 hC

/-- **Produced conditional assembly**: `CliqueSqWeak234` at produced
tuples (with `L = L234 C230 kf`) implies `AvgPairWeak231`, hence
`OffDiagPair214` at levels `r < kf`. Hypotheses include
`KMInput230 C230` (still a hypothesis, Sub229 scope) and the KM
budget `hkfBig` (`kf ≥ kf0(C230)`); the KM bound
`midRep_ge_produced_KM234` is derived but the implication itself
consumes `CliqueSqWeak234`, whose numeric half is false at
produced scale (`not_num1_produced234` at `r=1`). Flagged, not
an unconditional closure. -/
theorem avgPairWeak234_produced_of_cliqueSq {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C230 * (B234 kf) ^ 12 + 3 ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hSq : CliqueSqWeak234 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) (L234 C230 kf)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have _hkfBig := hkfBig
  have _hKMmid := midRep_ge_produced_KM234 hC hKM hprod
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
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  exact avgPairWeak234_of_cliqueSq234 hNodd hSpos hτpos hKpos hSq

/-- **Produced corollary**: `CliqueSqWeak234` at produced tuples
implies `OffDiagPair214` (diagonal-split form) at levels `r < kf`
(Sub231 weak assembly). Conditional on the flagged
`CliqueSqWeak234` and `KMInput230`; see header. -/
theorem offDiagPair_levels_of_cliqueSq234 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C230)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C230 * (B234 kf) ^ 12 + 3 ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hSq : CliqueSqWeak234 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) (L234 C230 kf)) :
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
    (avgPairWeak234_produced_of_cliqueSq hC hKM hkfBig hprod hSq)

end Erdos787Analytic.Sub234CliqueSq

#print axioms Erdos787Analytic.Sub234CliqueSq.midRep_ge_KM234
#print axioms Erdos787Analytic.Sub234CliqueSq.pair0_ge_KM234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_card_pi234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_card_pi_le234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_sq_pi_ge_KM234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_GT_le_pi234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_pair_div_ge_sq234
#print axioms Erdos787Analytic.Sub234CliqueSq.sum_good1_sq_ge234
#print axioms Erdos787Analytic.Sub234CliqueSq.avgPairWeak_level1_of_num234
#print axioms Erdos787Analytic.Sub234CliqueSq.avgPairWeak_level_of_sq234
#print axioms Erdos787Analytic.Sub234CliqueSq.avgPairWeak234_of_cliqueSq234
#print axioms Erdos787Analytic.Sub234CliqueSq.tau1Canon_le_card_good1_234
#print axioms Erdos787Analytic.Sub234CliqueSq.not_num1_produced234
#print axioms Erdos787Analytic.Sub234CliqueSq.midRep_ge_produced_KM234
#print axioms Erdos787Analytic.Sub234CliqueSq.not_cliqueSq_hNum1_produced234
#print axioms Erdos787Analytic.Sub234CliqueSq.exists_kf0_sq234
#print axioms Erdos787Analytic.Sub234CliqueSq.avgPairWeak234_produced_of_cliqueSq
#print axioms Erdos787Analytic.Sub234CliqueSq.offDiagPair_levels_of_cliqueSq234
