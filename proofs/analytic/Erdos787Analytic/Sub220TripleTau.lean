import Erdos787Analytic.Sub218SignedMain

/-!
# Sub220: TripleTau218 — the `D = univ` specialization, weakened constant

Scratch only: `C:\Temp\opencode\sub220_tripletau.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub220_tripletau.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports `Erdos787Analytic.Sub218SignedMain` (built olean; Sub215/216/218
oleans present), which re-exports Sub215/Sub216 verbatim.

## Verdict

`TripleTau218` for the η = 1/2 Chang set `D` of Sub215 is **not** proved
here. What is proved is the following exact weakening, with sufficiency
for the downstream `OffDiagPair214` at produced tuples:

* Choose the character finset `D = univ` (all characters). Then
  `closure(univ) = ⊤`, `mainSet215 univ = univ`, the outside set is
  empty, `tail216 … univ = 0` (§1), Chang's tail hypothesis `hDtail`
  holds vacuously, and
  `part216 … univ = Σ_{good_r} pair_y / |E_y|` (§2, via Sub215's
  `sum_pair_div_eq_main_add_err215`).

* **Exact remaining inequality** (`AvgPairEighth220`, §3): at produced
  `S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`, levels
  `1 ≤ r < kf`,
  ```
  (1/8)·α·τ(r)·#good_r ≤ Σ_{y∈good_r} pair_y / |E_y|,   α = |S|/N.
  ```
  This is **weaker than `TripleTau218 S τ₁ K univ`** (which has constant
  `3/4` in place of `1/8`, same `D = univ`, same levels): proved in §4
  (`avgPairEighth220_of_tripleTau218_univ`), using
  `part216_eq_weightedTriple218` (Sub218 §1) and `|mainSet215 univ| = N`.

* **Sufficiency** (§5): `AvgPairEighth220` ⇒ `Rem216` at level `r` for
  `D = univ` (tail `= 0`; `2τ(r+1) = τ(r)/K ≤ α·τ(r)/8` from the
  produced margin `αK ≥ 8`, Sub216 `eight_le_alpha_mul_K216`) ⇒
  `OffDiagPair214` at produced tuples, levels `r < kf`
  (`offDiagPairEighth220_levels`, §5, via Sub216
  `offDiagPair_levels_of_rem216`). No `InitFirstOrWeak196` is used
  anywhere in the sufficiency chain (it is only needed for the scale
  reading `τ₁ ≥ |S|/(2K)`, not here: the target `2τ(r+1)` is controlled
  by `αK ≥ 8` and `τ(r) ≥ 0` alone).

## Why the other routes do not close (summary of the analysis)

* **Route A (summed quotient equidistribution over all tuples).**
  Diagonal pairs (`a = b`) summed over *all* `y` factorise:
  `Σ_all Triple_y ≥ |S|^r Σ_c s_c² ≥ |S|^{r+2}/|M_D|`, and over
  constant tuples `Σ_{GT_r} Triple_y ≥ Σ_{a,b} w_{a+b} t_{a,b}
  ≥ Σ_a s_{[a]} t_a ≥ 4τ₁²|S|/|M_D|` (coset Cauchy–Schwarz
  `Σ_c s_c T_c ≥ (ΣT_c)²/Σ(T_c/s_c)`, `T_c/s_c ≤ |S|`). But passing
  from all tuples (or all pairwise tuples `GT_r`) to `good_r` by
  subtracting the bad part loses `≳ τ(r)·N^r·max_c|2S∩c|`, which
  dwarfs the main term by `≈ τ(r)/α^{r+1}`; and `good_r` is a tiny
  fraction (`≈ α^{r(r−1)/2}` for random `S`) of `S^r`, so absolute
  bad-subtraction cannot yield a bound proportional to `#good_r`.

* **Route B (per-fibre Fourier over `M_D`).**
  `|M_D|·Triple_y/(|S||E_y|²) = 1 + (error)/(α|E_y|²)` with error
  bounded absolutely by `N²Σ_{ψ∈M∖0}|Ŝ(2ψ)|·|Ê_y(ψ)|²`. The
  Cauchy–Schwarz form needs `Σ_{M∖0} B_{r,ψ}² ≤ ατ(r)²#good²/(16N⁴)`;
  for interval-like `S` (`M_D` = everything, `B` concentrated on
  `≈1/α` low frequencies) the left side is `≈ α(#good/N)²`, exceeding
  the target by `≈16N²/τ(r)²` at every scale — the signed terms align
  positively (`Part/main0 ≈ 20`), so any absolute-value route loses
  exactly this factor (cf. Sub215 numerics: CS bound `≈22×` main term).

* **Route C (induction on `r`).** The identity
  `Σ_{y∈GT_r} pair(E_y) = Σ_{z∈GT_{r+1}} |E_z|` (snoc bijection) and
  its weighted form `Σ_{good_r} pair/|E_y| = Σ_{pref∈good_r} |E_z|/|E_pref|`
  reduce level `r` to level `r+1` averages, but closing the induction
  needs exactly the averaged correlation
  `Σ_{GT_2}|E_z| ≥ α Σ_{t∈S}|E_t|²` at level 1, i.e.
  `pair(E_{(t)}) ≥ α|E_{(t)}|²` on average — the same fibre-pair
  correlation as Route B. Numerically the per-fibre ratio
  `pair(E_y)/(α|E_y|²)` over pairwise fibres (`r ≤ 2`) has minimum
  `0.963` in exhaustive search over all `S ⊆ Z_9, Z_11, Z_13`
  (`sub220_search13.py`) and `≥ 0.97` over random `S`, `N ≤ 301`
  (`sub220_search14.py`); in particular the per-fibre bound with
  constant `1/2` holds in all computed cases, which would imply
  `AvgPairEighth220` with margin `≥ 4×`, but no elementary proof of
  that correlation was found (the obvious Cauchy–Schwarz
  `Σ_{a∈T}f(a) ≥ (Σ_all f)²/Σ_all(f/1_T)` is vacuous, and the
  energy-equidistribution bound `Σ_{t∈2S} r_T(t)² ≥ cα|T|³` loses
  `N²/|T|²` by absolute Fourier estimates).

## Numerics (`sub220_numeric.py`, FFT brute force, `K = 20`)

Ratios `Σ_{good_r} pair/|E| / (α·τ(r)·#good_r)` (the left side of
`AvgPairEighth220` divided by its right side, i.e. the ratio that
must exceed `1/8`; `TripleTau218(univ)` needs `≥ 3/4`):

| case | r | ratio | min per-fibre `pair/(α|E|²)` |
|---|---|---|---|
| interval50, N=1009 | 1 | 40.36 | 20.18 |
| interval50, N=1009 | 2 | 1614.4 | 20.18 |
| random500, N=10007 | 1 | 6.27 | 2.18 |
| subgroup945 (x≡0 mod 9) | 1 | 18.00 | 9.00 |
| subgroup945 | 2 | 720.0 | 9.00 |
| periodic9999 (x mod 9 ∈ {0,1,2}) | 1 | 6.00 | 3.00 |
| random64, N=201 | 1 | 2.50 | 1.04 |
| random64, N=201 | 2 | 64.34 | 1.04 |
| interval85, N=301 | 1 | 7.08 | 3.54 |
| interval85, N=301 | 2 | 283.3 | 3.54 |

Minimum summed ratio over all computed cases: `2.50` (margin `20×`
over the needed `1/8`, `3.3×` over `3/4`). Minimum per-fibre ratio:
`1.04` in these cases, `0.963` exhaustive small (`N ≤ 13`, all `S`,
all pairwise fibres `r ≤ 2`). For comparison, Sub218's
`TripleTau218` ratios for the η=1/2 Chang set are `40.0` (interval),
`2.00` (random, `M_D = {0}` — the easy case, where
`Triple_y = |S||E_y|²` and `Part = Σα|E_y|`), `18.0` (subgroup),
`6.00` (periodic); the `D = univ` specialization above replaces the
Chang-set triple count by the plain pair count at the cost of the
constant (`3/4 → 1/8`, recovered from `αK ≥ 8` and vanishing tail).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub218SignedMain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub220TripleTau

set_option maxRecDepth 8192

/-! ## §1. The `D = univ` specialization: trivialities -/

/-- `mainSet215 univ = univ`: every doubled character lies in
`closure(↑univ)`, since `↑univ` is contained in its closure. -/
theorem mainSet215_univ220 {N : ℕ} [NeZero N] :
    mainSet215 (Finset.univ : Finset (AddChar (ZMod N) ℂ)) = Finset.univ := by
  classical
  ext ψ
  simp only [mainSet215, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_of_true (AddSubgroup.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_univ (ψ + ψ)))) trivial

/-- Chang tail hypothesis for `D = univ` holds vacuously: no character
 lies outside `closure(↑univ)`. -/
theorem hDtail_univ220 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    ∀ ψ ∉ AddSubgroup.closure
        (↑(Finset.univ : Finset (AddChar (ZMod N) ℂ)) : Set (AddChar (ZMod N) ℂ)),
      ‖fourierCoeff (ind215 S) ψ‖ ≤ ((S.card : ℝ) / (N : ℝ)) / 2 := by
  classical
  intro ψ hψ
  exfalso
  exact hψ (AddSubgroup.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_univ ψ)))

/-- Outside set for `D = univ` is empty. -/
theorem outSet216_univ220 {N : ℕ} [NeZero N] :
    outSet216 (Finset.univ : Finset (AddChar (ZMod N) ℂ)) = ∅ := by
  classical
  ext ψ
  simp [outSet216_eq, mainSet215_univ220]

/-- Both tail quantities vanish for `D = univ`, hence `tail216 = 0`. -/
theorem tail216_univ220 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) :
    tail216 S τ₁ K r (Finset.univ : Finset (AddChar (ZMod N) ℂ)) = 0 := by
  classical
  simp [tail216, tailCS216, tailTri216, outSet216_univ220]

/-- Cardinality of the full main set: `|mainSet215 univ| = N`. -/
theorem card_mainSet215_univ220 {N : ℕ} [NeZero N] :
    (mainSet215 (Finset.univ : Finset (AddChar (ZMod N) ℂ))).card = N := by
  rw [mainSet215_univ220, Finset.card_univ, AddChar.card_eq, ZMod.card N]

/-! ## §2. `Part216` for `D = univ` is the plain pair sum -/

/-- **Exact pair-sum form for `D = univ`** (odd `N`):
`part216 S τ₁ K r univ = Σ_{y∈good_r} pair_y / |E_y|`.
Proof: `mainSet215 univ = univ`, so the `M∖{0}` part in `part216` is
Sub215's full `errSum215`; apply `sum_pair_div_eq_main_add_err215`. -/
theorem part216_univ220_eq_sum_pair {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ) :
    part216 S τ₁ K r (Finset.univ : Finset (AddChar (ZMod N) ℂ))
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hfilter : (mainSet215 (Finset.univ : Finset (AddChar (ZMod N) ℂ))).filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0)
      = Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0) := by
    rw [mainSet215_univ220]
  have herrEq : errSumPart215 S τ₁ K r
        (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))
      = errSum215 S τ₁ K r := by
    unfold errSumPart215 errSum215
    apply Finset.sum_congr rfl
    intro y _
    rw [err215_eq_errPart215]
  unfold part216
  rw [hfilter, herrEq]
  exact (sum_pair_div_eq_main_add_err215 hNodd S τ₁ K r).symm

/-! ## §3. The exact remaining inequality `AvgPairEighth220` -/

/-- **Exact remaining inequality** (weaker than
`TripleTau218 … univ`, §4): `(1/8)·α·τ(r)·#good_r ≤ Σ_{good_r} pair_y/|E_y|`
at levels `1 ≤ r < kf`. At produced tuples read
`S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`. -/
def AvgPairEighth220 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- Target bound at level `r` under `αK ≥ 8`:
`2τ(r+1)·#good_r ≤ (1/8)·α·τ(r)·#good_r` (the `1/8` version of
Sub218 `target_le_half218`, using `αK ≥ 8` instead of `αK ≥ 2`). -/
theorem two_tau_succ_le_eighth220 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) (hαK : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K) :
    2 * Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hτrpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hK r
  have hfactor : Sub44Propagation.tau44 τ₁ K r / K
      ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 8 := by
    rw [div_le_iff₀ hK]
    have h1 : Sub44Propagation.tau44 τ₁ K r * 1
        ≤ Sub44Propagation.tau44 τ₁ K r
            * ((((S.card : ℝ) / (N : ℝ)) * K) / 8) :=
      mul_le_mul_of_nonneg_left (by linarith [hαK]) hτrpos.le
    calc Sub44Propagation.tau44 τ₁ K r
        = Sub44Propagation.tau44 τ₁ K r * 1 := by ring
      _ ≤ Sub44Propagation.tau44 τ₁ K r
            * ((((S.card : ℝ) / (N : ℝ)) * K) / 8) := h1
      _ = ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 8 * K := by ring
  rw [two_mul_tau44_succ215 hK hr]
  calc Sub44Propagation.tau44 τ₁ K r / K
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r / 8)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ = (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring

/-! ## §4. `TripleTau218 (univ)` implies `AvgPairEighth220` (weakening) -/

/-- **`TripleTau218 … univ ⇒ AvgPairEighth220`**: the remaining
inequality is weaker than the `D = univ` specialization of
`TripleTau218` by the constant factor `6` (`3/4` vs `1/8`).
Proof: for `D = univ`, `|M|/N = 1`, so Sub218's
`part216_eq_weightedTriple218` gives `part216 = Σ Triple/|E|`, and
§2 gives `part216 = Σ pair/|E|`; `TripleTau218` then reads
`(3/4)·ατ#good ≤ Σ pair/|E|`, which implies the `1/8` form since
`α·τ(r)·#good ≥ 0` for `τ₁, K > 0`. -/
theorem avgPairEighth220_of_tripleTau218_univ {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hTriple : TripleTau218 S τ₁ K (Finset.univ : Finset (AddChar (ZMod N) ℂ))) :
    AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcard : ((mainSet215 (Finset.univ : Finset (AddChar (ZMod N) ℂ))).card : ℝ)
      = (N : ℝ) := by exact_mod_cast card_mainSet215_univ220
  have hτnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r :=
    (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hXnn : (0 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn hτnn) (Nat.cast_nonneg _)
  have hT := hTriple r hr1
  rw [hcard, div_self hNpos.ne', one_mul] at hT
  have hpart := part216_eq_weightedTriple218 hNodd S τ₁ K r
    (Finset.univ : Finset (AddChar (ZMod N) ℂ))
  rw [hcard, div_self hNpos.ne', one_mul] at hpart
  rw [part216_univ220_eq_sum_pair hNodd S τ₁ K r] at hpart
  have h34 : (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have heq : (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (3 / 4) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    rw [heq] at hT
    rw [← hpart] at hT
    exact hT
  have heq8 : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = (1 / 8) * (((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
  rw [heq8]
  refine le_trans ?_ h34
  exact mul_le_mul_of_nonneg_right (by norm_num) hXnn

/-! ## §5. Sufficiency: `AvgPairEighth220 ⇒ Rem216 (univ) ⇒ OffDiag` -/

/-- **`AvgPairEighth220` at level `r` ⇒ `Rem216` at level `r` for
`D = univ`**, under `αK ≥ 8`: tail vanishes (§1), `part216` is the
pair sum (§2), and `2τ(r+1)·#good ≤ (1/8)ατ(r)#good` (§3). -/
theorem rem216_level_univ_of_avgPairEighth220 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hαK8 : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hAvg : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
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
  have htarget := two_tau_succ_le_eighth220 hτ₁pos hKpos hr1 hαK8
  linarith [htarget, hAvg]

/-- **Sufficiency at produced tuples**: `AvgPairEighth220` at
`S = X''.image f`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)` implies
`OffDiagPair214` at levels `r < kf`, via `Rem216` for `D = univ`
(Sub216 assembly; `αK ≥ 8` from `eight_le_alpha_mul_K216` +
`density_of_produced215`). No `InitFirstOrWeak196` is used. -/
theorem offDiagPair_levels_of_avgPairEighth220 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hAvg : AvgPairEighth220 (kf := kf) (X''.image f)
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
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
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
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact rem216_level_univ_of_avgPairEighth220 hNodd hτpos hKpos hr1 hαK8
    (hAvg r hr1 hrkf)

/-- **Corollary**: `TripleTau218` for `D = univ` at produced tuples
implies `OffDiagPair214` at levels `r < kf` (via §4 weakening and
§5 sufficiency). This is the `D = univ` route to (B); the Chang-set
route of Sub218 (η = 1/2 `D`, constant `3/4`, plus `TailGain216`)
is not reproved here. -/
theorem offDiagPair_levels_of_tripleTau218_univ {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hTriple : TripleTau218 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))
      (Finset.univ : Finset (AddChar (ZMod N) ℂ))) :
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
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact offDiagPair_levels_of_avgPairEighth220 hprod
    (avgPairEighth220_of_tripleTau218_univ (kf := kf) hNodd hτpos hKpos hTriple)

end Erdos787Analytic.Sub220TripleTau

#print axioms Erdos787Analytic.Sub220TripleTau.mainSet215_univ220
#print axioms Erdos787Analytic.Sub220TripleTau.hDtail_univ220
#print axioms Erdos787Analytic.Sub220TripleTau.tail216_univ220
#print axioms Erdos787Analytic.Sub220TripleTau.card_mainSet215_univ220
#print axioms Erdos787Analytic.Sub220TripleTau.part216_univ220_eq_sum_pair
#print axioms Erdos787Analytic.Sub220TripleTau.two_tau_succ_le_eighth220
#print axioms Erdos787Analytic.Sub220TripleTau.avgPairEighth220_of_tripleTau218_univ
#print axioms Erdos787Analytic.Sub220TripleTau.rem216_level_univ_of_avgPairEighth220
#print axioms Erdos787Analytic.Sub220TripleTau.offDiagPair_levels_of_avgPairEighth220
#print axioms Erdos787Analytic.Sub220TripleTau.offDiagPair_levels_of_tripleTau218_univ
