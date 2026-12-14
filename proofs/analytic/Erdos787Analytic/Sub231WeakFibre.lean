import Erdos787Analytic.Sub226CosetClique
import Erdos787Analytic.Sub225Q1Clique
import Erdos787Analytic.Sub224CloseAvg
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub220TripleTau
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub231: the weak fibre bound `AvgPair214` — verbatim weak assembly, reductions, KM and clique-mass forms

Scratch only: `C:\Temp\opencode\sub231_weakfibre.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub231_weakfibre.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub226CosetClique/Sub225Q1Clique/Sub224CloseAvg/
Sub223AvgPairEighth/Sub220TripleTau/Sub214OffDiag (built oleans present).

## Verdict

**Weak assembly (proved, verbatim adaptation of Sub220 §5).**
Sub220's `offDiagPair_levels_of_avgPairEighth220` proof works with the
weaker right-hand side `2τ(r+1)·#good_r` in place of
`(1/8)α·τ(r)·#good_r`: the only use of the eighth form was, after
`tail216 univ = 0` and `part216 univ = Σ pair/|E|`, the comparison
`two_tau_succ_le_eighth220 : 2τ(r+1) ≤ (1/8)ατ(r)` (which consumed
`αK ≥ 8`). With `AvgPairWeak231` (§1) as hypothesis that comparison is
simply deleted: `rem216_level_univ_of_avgPairWeak231` needs neither
`αK ≥ 8` nor `0 < τ₁`, `0 < K`, and
`offDiagPair_levels_of_avgPairWeak231` gives `OffDiagPair214`
(diagonal-split form) at produced tuples, levels `r < kf`, exactly as
in Sub220. We also record `AvgPairEighth220 ⇒ AvgPairWeak231` under
`αK ≥ 8` (§1), i.e. the weak target is weaker by the factor `αK/8 ≥ 1`.

**Diagonal route (proved, top levels only).** §2: if `2τ(r+1) ≤ 1` the
weak level bound is free (Sub214 per-fibre `pair/|E| ≥ 1`). At produced
scale `τ(r+1) = τ₁/(2K)^r` with `τ₁ ≤ |S|/2` and `|S|` enormous, this
fails at small `r` (Route A of the task analysis).

**`Q₁`/`Q₂` reductions (proved, but the hypotheses do not improve).**
§3 adapts Sub224/Sub225 to the weak target:
`Σ_{good_r}pair/|E| ≥ 2τ(r+1)#good_r` follows from
`τ(r)|S|^{r+1} + 2τ(r+1)#good_r|S| ≤ Q₁` resp.
`τ(r)|S|^r·midRep + 2τ(r+1)#good_r|S|² ≤ Q₂`.
The bad terms `τ(r)|S|^{r+1}` / `τ(r)·midRep·|S|^r` are *unchanged* by
the weakening, and at produced scale (interval scaling, Sub224/225
headers: `r=2` needs `Q₂ ≳ τ(2)·midRep·|S|² ≈ |S|⁴/K`-scale against
`Q₂ ≈ |S|³`-scale) these sufficient conditions are still false at
`r ≥ 2`. So the weak target does **not** rescue the constant-tuple /
`Q₂` route.

**KM input (assumed, flagged).** There is no `Sub230`/`KMInput230` in
the tree at the time of writing, so a verbatim copy is impossible;
§4 defines `KMInput231` in the shape described in the task
(`midRep(T) ≥ |T|²·exp(-C·(log(N/|T|))^{12})`, some `C ≥ 0` — the
constant/exponent must be harmonised with Sub230 when it lands) and
proves: (i) `τ₁ ≥ |S|·exp(-C(log(N/|S|))^{12})/2` from KM on `S`
alone (no `InitFirstOrWeak196`); (ii) the per-fibre KM bound
`pair(E_y)/|E_y| ≥ |E_y|·exp(-C(log(N/|E_y|))^{12})` for
`y ∈ good_r` (via `midRep(E_y) ≤ pair(E_y)`); (iii) conditionally, the
weak level bound from the loss hypothesis
`K⁻¹ ≤ exp(-C(log(N/τ(r)))^{12})`. Scaling analysis (not a Lean
theorem): `log(N/τ(r)) ≥ (r-1)·log(2K)` (from `τ₁ ≤ |S|/2 ≤ N/2`),
so for unit-or-larger `C` the loss hypothesis needs
`C·((r-1)·363kf)^{12} ≲ 363kf`, which fails already at `r ≥ 2` at
produced scale (`kf ≥ 2^88`): per-fibre KM loses `(r·kf)^{12}`, not
`r·(log kf)^{12}`. The τ₁ lower bound (i) is the part of KM that is
actually usable; the per-fibre form (iii) is recorded as an exact
remaining inequality and flagged as expected-false at scale.

**Clique-mass route (proved reduction; exact remaining inequality).**
§5 defines the pairwise-tuple mass
`F_{r}(U) = Σ_{y∈GT_r, y∈U^r}|E_y|` and proves the Markov bound
`N_r(U) ≥ (F_r(U) − τ(r)|U|^r)/|S|` (Sub226's proof with the
constant-tuple sum replaced by `F_r(U)` itself; `F_r(U) ≥ Σ_{t∈U∩S}|E_t|`
is proved, so this strictly improves Sub225's `Nr_ge225`), hence
`Σ_{good_r}pair ≥ (Σ_{(a,b)}F_r(T_{a,b}) − τ(r)Σ_{(a,b)}|T_{a,b}|^r)/|S|`
(Sub226 `sum_pair_good_eq_N225`). The weak bound therefore follows
from the single exact remaining inequality (★) of §5,
`CliqueMassWeak231`:
```
τ(r)·Σ_{(a,b):a+b∈2S}|T_{a,b}|^r + 2τ(r+1)·#good_r·|S|²
  ≤ Σ_{(a,b):a+b∈2S} F_r(T_{a,b})        (1 ≤ r < kf)
```
(`Σ_{(a,b)}F_r(T_{a,b}) = Σ_{y∈GT_r}|E_y|·pair(E_y)` by the same
swap as Sub225 `sum_T_eq_Q2225`; not reproved here — (★) is stated
in `F_r` form). Interval scaling: the bad term is
`≈ τ(r)·|S|^{r+2} ≈ |S|^{2r+1}/K^{r-1}`-scale and the target term
`≈ |S|^{2r+1}/K^r`-scale against `Σ_{GT}|E|·pair ≈ |S|^{2r+1}`-scale,
so (★) is plausibly true with margin `≈ K^{r-1}`, unlike the
constant-tuple `Q₂` condition (whose mass is only `|S|^{r+2}`-scale). The Jensen-over-pairs
computation in the task analysis lower-bounds the *all-tuples* mass
`Σ_{y∈T^r}|E_y| = Σ_{c∈S}|T∩(2S−c)|^r ≥ |S|^{1−r}(Σ_{t∈T}|E_t|)^r`,
which does **not** lower-bound `F_r(T)`: passing from all tuples to
pairwise tuples loses exactly the clique-density factor, and that
loss is precisely (★). Likewise the bad term in (★) is genuine
(Markov threshold split); no Paley–Zygmund variant proved here
removes it. So: assembly + all reductions are proved; the estimate
at produced tuples is proved modulo `KMInput231` only for the τ₁
lower bound (which is not consumed by the assembly), and in full
modulo the exact remaining inequality (★).

No `InitFirstOrWeak196` is used anywhere.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub226CosetClique
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub220TripleTau
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub231WeakFibre

set_option maxRecDepth 8192

/-! ## §1. The weak bound and the verbatim weak assembly -/

/-- **Weak averaged pair bound (`AvgPairWeak231`)**: the level form of
`AvgPair214` (Sub214) restricted to `1 ≤ r < kf`:
`2τ(r+1)·#good_r ≤ Σ_{y∈good_r} pair_y/|E_y|`. -/
def AvgPairWeak231 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- **Weak assembly, level form**: `AvgPairWeak231` at level `r`
implies `Rem216` at level `r` for `D = univ`. This is Sub220
`rem216_level_univ_of_avgPairEighth220` with
`two_tau_succ_le_eighth220` deleted: no `αK ≥ 8`, no positivity of
`τ₁, K` is used (tail vanishes and `part216` is the pair sum). -/
theorem rem216_level_univ_of_avgPairWeak231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {r : ℕ}
    (hAvg : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        + tail216 S τ₁ K r (Finset.univ : Finset (AddChar (ZMod N) ℂ))
      ≤ part216 S τ₁ K r (Finset.univ : Finset (AddChar (ZMod N) ℂ)) := by
  classical
  rw [tail216_univ220, part216_univ220_eq_sum_pair hNodd S τ₁ K r]
  linarith [hAvg]

/-- **Weak assembly at produced tuples**: `AvgPairWeak231` at
`S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)` implies
`OffDiagPair214` (diagonal-split form) at levels `r < kf`, via
`Rem216` for `D = univ` (Sub216 assembly). Verbatim Sub220 §5 with
the eighth hypothesis replaced by the weak one. -/
theorem offDiagPair_levels_of_avgPairWeak231 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hAvg : AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))) :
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
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  apply offDiagPair_levels_of_rem216 hprod
    (Finset.univ : Finset (AddChar (ZMod N) ℂ)) (hDtail_univ220 _)
  intro r hr1 hrkf
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact rem216_level_univ_of_avgPairWeak231 hNodd (hAvg r hr1 hrkf)

/-- `AvgPairEighth220 ⇒ AvgPairWeak231` under `αK ≥ 8` (the weak
target is weaker by the factor `αK/8 ≥ 1`; Sub220
`two_tau_succ_le_eighth220`). -/
theorem avgPairWeak_of_avgPairEighth231 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hαK8 : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hEighth : AvgPairEighth220 (kf := kf) S τ₁ K) :
    AvgPairWeak231 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  have htarget := two_tau_succ_le_eighth220 (S := S) (τ₁ := τ₁) (K := K)
    hτ₁pos hKpos hr1 hαK8
  have h8 := hEighth r hr1 hrkf
  linarith [htarget, h8]

/-! ## §2. Diagonal case (top levels) -/

/-- **Diagonal case**: if `2τ(r+1) ≤ 1` then the weak level bound
holds unconditionally (per-fibre `pair/|E| ≥ 1`, diagonal pairs). -/
theorem avgPairWeak_level_of_two_tau_le_one231 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (hτ : 2 * Sub44Propagation.tau44 τ₁ K (r + 1) ≤ 1) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
  Sub214OffDiag.avgPair_level_of_two_tau_le_one214 hSpos hτ₁pos hK r hτ

/-! ## §3. `Q₁`/`Q₂` reductions for the weak target -/

/-- **Weak level bound from `Q₂`** (Sub225 reduction with the weak
right-hand side): if
`τ(r)|S|^r·midRep + 2τ(r+1)#good_r|S|² ≤ Q₂` then
`2τ(r+1)#good_r ≤ Σ_{good_r}pair/|E|`. The bad term is unchanged
from Sub225, so this hypothesis is still false at produced scale
for `r ≥ 2` (header). -/
theorem avgPairWeak_level_of_Q2_ge231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hQ2 : Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ r
          * Sub44Propagation.midRepSum44 S
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
        ≤ Q2225 S) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hred := sum_pair_good_ge_Q2225 hNodd hSpos hτ₁pos hKpos r hr
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hstep : (Q2225 S - Sub44Propagation.tau44 τ₁ K r
        * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
        / (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hdiv : (Q2225 S - Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
          / (S.card : ℝ) ^ 2
        = ((Q2225 S - Sub44Propagation.tau44 τ₁ K r
          * Sub44Propagation.midRepSum44 S * (S.card : ℝ) ^ r)
          / (S.card : ℝ)) / (S.card : ℝ) := by
      rw [div_div, ← pow_two]
    rw [hdiv]
    exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hred) hW
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hQ2]

/-- **Weak level bound from `Q₁`** (Sub224 reduction with the weak
right-hand side): if
`τ(r)|S|^{r+1} + 2τ(r+1)#good_r|S| ≤ Q₁` then
`2τ(r+1)#good_r ≤ Σ_{good_r}pair/|E|`. Same caveat: the bad term is
unchanged and the hypothesis is false at produced scale for `r ≥ 2`. -/
theorem avgPairWeak_level_of_Q1_ge231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hQ1 : Sub44Propagation.tau44 τ₁ K r * (S.card : ℝ) ^ (r + 1)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ)
        ≤ ∑ t ∈ S, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hred := sum_pair_good_ge_Q1224 (S := S) hNodd hτ₁pos hKpos r hr
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hpairge : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
    linarith [hred, hQ1]
  have hstep : (2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ)) / (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hpairge) hW
  have heq : (2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ)) / (S.card : ℝ)
      = 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [mul_div_cancel_right₀ _ hsposR.ne']
  rwa [heq] at hstep

/-! ## §4. KM input (assumed; flagged shape) and its consequences -/

/-- **KM input at constant `C`** (assumed shape of Sub230's
`KMInput230`; no such file exists in the tree yet — harmonise the
constant/exponent when it lands): every nonempty `T ⊆ ZMod N` has
`midRep(T) ≥ |T|²·exp(-C·(log(N/|T|))^{12})`. -/
def KMInputAt231 {N : ℕ} [NeZero N] (C : ℝ) : Prop :=
  ∀ T : Finset (ZMod N), 0 < T.card →
    (T.card : ℝ) ^ 2 * Real.exp (-C * (Real.log ((N : ℝ) / (T.card : ℝ))) ^ 12)
      ≤ Sub44Propagation.midRepSum44 T

/-- `KMInput231`: the KM lower bound at some constant `C ≥ 0`. -/
def KMInput231 {N : ℕ} [NeZero N] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ KMInputAt231 (N := N) C

/-- **τ₁ lower bound from KM on `S`** (odd `N`, `S` nonempty):
`τ₁ = tau1Canon S ≥ |S|·exp(-C(log(N/|S|))^{12})/2`. This replaces
any use of `InitFirstOrWeak196` for the scale reading of `τ₁`; the
weak assembly itself does not consume it. -/
theorem tau1Canon_ge_of_KM231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {C : ℝ}
    (hKM : KMInputAt231 (N := N) C) :
    (S.card : ℝ) * Real.exp (-C * (Real.log ((N : ℝ) / (S.card : ℝ))) ^ 12) / 2
      ≤ Sub57FinalAssembly.tau1Canon S := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hmid := midRep_eq223 hNodd hSpos
  have hKMS := hKM S hSpos
  have heq : (S.card : ℝ)
        * Real.exp (-C * (Real.log ((N : ℝ) / (S.card : ℝ))) ^ 12) / 2
      = ((S.card : ℝ) ^ 2
          * Real.exp (-C * (Real.log ((N : ℝ) / (S.card : ℝ))) ^ 12))
        / (2 * (S.card : ℝ)) := by
    field_simp
  rw [heq, div_le_iff₀ (mul_pos (by norm_num) hsposR)]
  linarith [hKMS, hmid]

/-- **Produced τ₁ lower bound from KM**: same bound at
`S = X''.image f` (KM on `S` alone; no `InitFirstOrWeak196`). -/
theorem tau1Canon_ge_produced_of_KM231 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {C : ℝ} (hKM : KMInputAt231 (N := N) C) :
    ((X''.image f).card : ℝ)
        * Real.exp (-C * (Real.log ((N : ℝ) / ((X''.image f).card : ℝ))) ^ 12) / 2
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) := by
  classical
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact tau1Canon_ge_of_KM231 hNodd hSpos hKM

/-- **Per-fibre KM bound**: for `y ∈ good_r`,
`|E_y|·exp(-C(log(N/|E_y|))^{12}) ≤ pair(E_y)/|E_y|`
(via `midRep(E_y) ≤ pair(E_y)`). -/
theorem pair_div_ge_of_KM231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K C : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hKM : KMInputAt231 (N := N) C) {r : ℕ} {y : Fin r → ZMod N}
    (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r) :
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        * Real.exp (-C * (Real.log
            ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hEposNat :=
    Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
      hSpos hτ₁pos hKpos hy
  have hEposR : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    exact_mod_cast hEposNat
  have hKM_T := hKM (Sub38ExtensionEnergy.extSet38 S r y) hEposNat
  have hmidLe := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd r y
  have h1 : (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) ^ 2
        * Real.exp (-C * (Real.log
            ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
    le_trans hKM_T hmidLe
  have heq : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        * Real.exp (-C * (Real.log
            ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12)
      = ((((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) ^ 2
          * Real.exp (-C * (Real.log
              ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12))
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    field_simp
  rw [heq]
  exact (div_le_div_iff_of_pos_right hEposR).mpr h1

/-- **Weak level bound from KM under the loss hypothesis**
`K⁻¹ ≤ exp(-C(log(N/τ(r)))^{12})`: per-fibre KM (§4) plus
monotonicity of `t ↦ t·exp(-C(log(N/t))^{12})` on `τ(r) ≤ t ≤ N`
gives `pair/|E| ≥ τ(r)/K = 2τ(r+1)` on `good_r`. The loss
hypothesis is the exact remaining per-fibre inequality; scaling
analysis in the header indicates it fails at produced scale for
`r ≥ 2` (unit `C`), so this is a conditional form, not a closure. -/
theorem avgPairWeak_level_of_KM231 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K C : ℝ} (hCnn : 0 ≤ C) (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hKM : KMInputAt231 (N := N) C)
    (r : ℕ) (hr : 1 ≤ r)
    (hLoss : (K : ℝ)⁻¹
      ≤ Real.exp (-C * (Real.log
          ((N : ℝ) / Sub44Propagation.tau44 τ₁ K r)) ^ 12)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτrpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_univ S
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : Sub44Propagation.tau44 τ₁ K r
        ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have hEleS : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Sub38ExtensionEnergy.extSet38_subset S r y)
    have hEleN : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ (N : ℝ) :=
      le_trans hEleS hSleN
    have hEposR : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτrpos hτle
    have hlogle : Real.log ((N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        ≤ Real.log ((N : ℝ) / Sub44Propagation.tau44 τ₁ K r) := by
      apply Real.log_le_log (div_pos hNposR hEposR)
      exact div_le_div_of_nonneg_left hNposR.le hτrpos hτle
    have hlognn : (0 : ℝ) ≤ Real.log ((N : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hEposR]
      simpa using hEleN
    have hpowle : (Real.log ((N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12
        ≤ (Real.log ((N : ℝ) / Sub44Propagation.tau44 τ₁ K r)) ^ 12 :=
      pow_le_pow_left₀ hlognn hlogle 12
    have hexple : Real.exp (-C * (Real.log
          ((N : ℝ) / Sub44Propagation.tau44 τ₁ K r)) ^ 12)
        ≤ Real.exp (-C * (Real.log
            ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [hmul]
    have hper := pair_div_ge_of_KM231 hNodd hSpos hτ₁pos hKpos hKM hy
    have hmain : Sub44Propagation.tau44 τ₁ K r * (K : ℝ)⁻¹
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      calc Sub44Propagation.tau44 τ₁ K r * (K : ℝ)⁻¹
          ≤ Sub44Propagation.tau44 τ₁ K r
              * Real.exp (-C * (Real.log
                  ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12) := by
            apply mul_le_mul_of_nonneg_left _ hτrpos.le
            exact le_trans hLoss hexple
        _ ≤ ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * Real.exp (-C * (Real.log
                  ((N : ℝ) / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))) ^ 12) :=
            mul_le_mul_of_nonneg_right hτle (Real.exp_pos _).le
        _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := hper
    have hsucc : 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        = Sub44Propagation.tau44 τ₁ K r * (K : ℝ)⁻¹ := by
      rw [two_mul_tau44_succ215 hKpos hr, div_eq_inv_mul, mul_comm]
    rwa [hsucc]
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ))
      = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hconst]
  exact Finset.sum_le_sum hterm

/-! ## §5. Clique mass: the sharp remaining inequality -/

/-- Pairwise-tuple mass `F_r(U) = Σ_{y∈GT_r, y∈U^r}|E_y|`. -/
noncomputable def Fmass231 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (U : Finset (ZMod N)) : ℝ :=
  ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) r).filter
      (fun y => ∀ j, y j ∈ U),
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- `F_r(U) ≥ Σ_{t∈U∩S}|E_t|` (constant tuples are pairwise):
the mass bound strictly improves Sub226's `Nr_ge_general225`
constant-tuple input. -/
theorem sum_E_le_Fmass231 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (hr : 1 ≤ r) (U : Finset (ZMod N)) :
    (∑ t ∈ U ∩ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ Fmass231 S r U := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have himage : (∑ t ∈ U ∩ S,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ z ∈ (U ∩ S).image (fun t => (fun _ : Fin (s + 1) => t)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) z).card : ℝ) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t _
      rw [extSet38_const223 S s t]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin (s + 1))
      simpa using h0
  rw [himage]
  unfold Fmass231
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter]
    have htS : t ∈ S := (Finset.mem_inter.mp ht).2
    have htU : t ∈ U := (Finset.mem_inter.mp ht).1
    exact ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩), fun _ => htU⟩
  · intro y _ _
    exact Nat.cast_nonneg _

/-- **Markov bound with clique mass** (`r ≥ 1`):
`N_r(U) ≥ (F_r(U) − τ(r)|U|^r)/|S|`. Proof is Sub226
`Nr_ge_general225` with `hSumP1ge` replaced by the definition of
`F_r(U)` (threshold split over pairwise tuples in `U^r`). -/
theorem Nr_ge_Fmass231 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) (U : Finset (ZMod N)) :
    (Fmass231 S r U
      - Sub44Propagation.tau44 τ₁ K r * (U.card : ℝ) ^ r) / (S.card : ℝ)
      ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r U := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K (s + 1) :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos (s + 1)).le
  set GT := goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1) with hGTdef
  set P1 := GT.filter (fun y => ∀ j, y j ∈ U) with hP1def
  have hgood : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)
      = GT.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) := by
    rw [goodPrefixes_succ]
    congr 1
  have hN223eq : N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U
      = ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ) := by
    unfold N223225
    congr 2
    ext y
    simp only [hgood, hP1def, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyGT, hτle⟩, hyU⟩
      exact ⟨⟨hyGT, hyU⟩, hτle⟩
    · rintro ⟨⟨hyGT, hyU⟩, hτle⟩
      exact ⟨⟨hyGT, hτle⟩, hyU⟩
  have hP1card : (P1.card : ℝ) ≤ (U.card : ℝ) ^ (s + 1) := by
    have hsub : P1 ⊆ Fintype.piFinset (fun _ => U) := by
      intro y hy
      rw [hP1def, Finset.mem_filter] at hy
      rw [Fintype.mem_piFinset]
      exact hy.2
    have hle := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hle
    have hprod : ∏ _i : Fin (s + 1), U.card = U.card ^ (s + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hle
    exact_mod_cast hle
  have hsplit := Finset.sum_filter_add_sum_filter_not P1
    (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
      ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
  have hgoodle : (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
        ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U := by
    rw [hN223eq]
    calc (∑ y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
            ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card
            (Sub38ExtensionEnergy.extSet38_subset S (s + 1) y)
      _ = (S.card : ℝ)
            * ((P1.filter (fun y => Sub44Propagation.tau44 τ₁ K (s + 1)
                ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbadle : (∑ y ∈ P1.filter
        (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
          ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by
    calc (∑ y ∈ P1.filter
          (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
            ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
        ≤ ∑ _y ∈ P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)),
            Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply Finset.sum_le_sum
          intro y hy
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
      _ = (((P1.filter
            (fun y => ¬ Sub44Propagation.tau44 τ₁ K (s + 1)
              ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))).card : ℝ)
            * Sub44Propagation.tau44 τ₁ K (s + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) ^ (s + 1) * Sub44Propagation.tau44 τ₁ K (s + 1) := by
          apply mul_le_mul_of_nonneg_right _ hτnn
          refine le_trans (by exact_mod_cast Finset.card_filter_le P1 _) hP1card
      _ = Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by ring
  rw [div_le_iff₀ hsposR]
  have hSumle : (∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ))
      ≤ (S.card : ℝ) * N223225 S (Sub44Propagation.tau44 τ₁ K) (s + 1) U
        + Sub44Propagation.tau44 τ₁ K (s + 1) * (U.card : ℝ) ^ (s + 1) := by
    linarith [hsplit, hgoodle, hbadle]
  have hFmass : Fmass231 S (s + 1) U
      = ∑ y ∈ P1, ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := rfl
  rw [hFmass]
  linarith [hSumle]

/-- `Σ_{good_r}pair ≥ (Σ_{(a,b)}F_r(T_{a,b}) − τ(r)Σ_{(a,b)}|T_{a,b}|^r)/|S|`
(Sub226 `sum_pair_good_eq_N225` + clique-mass Markov bound). -/
theorem sum_pair_good_ge_Fmass231 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r) :
    ((∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Fmass231 S r (Tfin225 S p.1 p.2))
      - Sub44Propagation.tau44 τ₁ K r
        * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  rw [sum_pair_good_eq_N225 S (Sub44Propagation.tau44 τ₁ K) r]
  have hper : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      (Fmass231 S r (Tfin225 S p.1 p.2)
        - Sub44Propagation.tau44 τ₁ K r
          * ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ)
        ≤ N223225 S (Sub44Propagation.tau44 τ₁ K) r (Tfin225 S p.1 p.2) :=
    fun p _ => Nr_ge_Fmass231 hSpos hτ₁pos hKpos r hr _
  have hsumge := Finset.sum_le_sum hper
  rw [← Finset.sum_div] at hsumge
  have hnum : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (Fmass231 S r (Tfin225 S p.1 p.2)
          - Sub44Propagation.tau44 τ₁ K r
            * ((Tfin225 S p.1 p.2).card : ℝ) ^ r))
      = (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2))
        - Sub44Propagation.tau44 τ₁ K r
          * ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rwa [hnum] at hsumge

/-- **Weak level bound from clique mass**: if
`τ(r)·Σ_{(a,b)}|T_{a,b}|^r + 2τ(r+1)#good_r|S|² ≤ Σ_{(a,b)}F_r(T_{a,b})`
(the exact remaining inequality (★)) then
`2τ(r+1)#good_r ≤ Σ_{good_r}pair/|E|`. -/
theorem avgPairWeak_level_of_Fmass231 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hred := sum_pair_good_ge_Fmass231 hSpos hτ₁pos hKpos r hr
  have hW := sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K) (r := r)
    (M := (S.card : ℝ)) hsposR (fun y _ =>
      by exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y))
  have hstep : ((∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Fmass231 S r (Tfin225 S p.1 p.2))
      - Sub44Propagation.tau44 τ₁ K r
        * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ) ^ 2
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hdiv : ((∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2))
        - Sub44Propagation.tau44 τ₁ K r
          * ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ) ^ 2
        = (((∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S r (Tfin225 S p.1 p.2))
          - Sub44Propagation.tau44 τ₁ K r
            * ∑ p ∈ (S ×ˢ S).filter
                (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                ((Tfin225 S p.1 p.2).card : ℝ) ^ r) / (S.card : ℝ))
          / (S.card : ℝ) := by
      rw [div_div, ← pow_two]
    rw [hdiv]
    exact le_trans ((div_le_div_iff_of_pos_right hsposR).mpr hred) hW
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (pow_pos hsposR 2)]
  linarith [hMass]

/-- **Exact remaining inequality (`CliqueMassWeak231`, (★))**:
clique mass dominates the Markov bad term plus the weak target. -/
def CliqueMassWeak231 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              ((Tfin225 S p.1 p.2).card : ℝ) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2)

/-- `CliqueMassWeak231 ⇒ AvgPairWeak231` (odd `N` not needed: the
mass Markov bound and Sub226's pair identity are parity-free). -/
theorem avgPairWeak_of_cliqueMass231 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hMass : CliqueMassWeak231 (kf := kf) S τ₁ K) :
    AvgPairWeak231 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  exact avgPairWeak_level_of_Fmass231 hSpos hτ₁pos hKpos r hr1
    (hMass r hr1 hrkf)

/-- **Produced corollary**: `CliqueMassWeak231` at produced tuples
implies `OffDiagPair214` at levels `r < kf` (via
`avgPairWeak_of_cliqueMass231` and the weak assembly §1). -/
theorem offDiagPair_levels_of_cliqueMass231 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hMass : CliqueMassWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))) :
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
              / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) := by
  classical
  have hkpos : 0 < kf := by
    have hk2 := (hk88_of_threshold215 hprod.1).2
    omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  exact offDiagPair_levels_of_avgPairWeak231 hprod
    (avgPairWeak_of_cliqueMass231 hSpos hτpos hKpos hMass)

end Erdos787Analytic.Sub231WeakFibre

#print axioms Erdos787Analytic.Sub231WeakFibre.rem216_level_univ_of_avgPairWeak231
#print axioms Erdos787Analytic.Sub231WeakFibre.offDiagPair_levels_of_avgPairWeak231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_of_avgPairEighth231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_two_tau_le_one231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Q2_ge231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Q1_ge231
#print axioms Erdos787Analytic.Sub231WeakFibre.tau1Canon_ge_of_KM231
#print axioms Erdos787Analytic.Sub231WeakFibre.tau1Canon_ge_produced_of_KM231
#print axioms Erdos787Analytic.Sub231WeakFibre.pair_div_ge_of_KM231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_KM231
#print axioms Erdos787Analytic.Sub231WeakFibre.sum_E_le_Fmass231
#print axioms Erdos787Analytic.Sub231WeakFibre.Nr_ge_Fmass231
#print axioms Erdos787Analytic.Sub231WeakFibre.sum_pair_good_ge_Fmass231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231
#print axioms Erdos787Analytic.Sub231WeakFibre.avgPairWeak_of_cliqueMass231
#print axioms Erdos787Analytic.Sub231WeakFibre.offDiagPair_levels_of_cliqueMass231
