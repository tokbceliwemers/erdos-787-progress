import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub171Hp1Int
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.MidpointCount

/-!
# Sub187: extraction of `hBnd169` / `hdensity169` for produced tuples

Scratch only: `C:\Temp\opencode\sub187_extract.lean`. No `sorry`/`native_decide`.
No edits to `proofs/`, `verify_all.py`, `README`.

## What is produced, exactly (trace)

The tuple at which `hP1`/`hRep` are invoked in
`Sub166AssemblyScale.final_interval_bound166` (proof at
`Sub166AssemblyScale.lean:834-961`; TuranConflict twin
`Sub87IntervalFinal.final_interval_bound`, `:27231-27391`) is produced in
five steps, all inside that proof:

1. **Sub80 stage family.** `sub80_hhost_discharge_interval` (the same
   component packaged, with `ht`, by Sub181's `sub80_with_ht181`,
   `sub181_ht_hrep.lean:341-460`) gives `t, Z` with
   `hZpref : PrefixFamily (Icc 1 ⌊exp x⌋₊) Z`
   (`∀ i, Z i ⊆ A`, monotone, upward-closed in `A`),
   `hApos`, `hA1`, `hA2pair`, `hkbig60`, `hDthr`, `hk2`, card formulas.
2. **Threshold data.** `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
   (`TuranConflict.lean:26904-26952`) gives `X, Y, d` with
   `hdata : ThresholdData kf X Y d` and `thr ≤ |X|`.  *Its statement
   exports no link of `X, Y` to `Z` or `A`.*  Inside its proof the
   witnesses are `X = stageCandidate Z i S`, `Y = Z i` at a stage-failure
   stage `i` (`exists_stageFailureNearAmbientData_of_M_lt_threshold`,
   then `sub47_exists_thresholdData_of_stageData` at that fixed `X`).
   Lemma `exists_thresholdData187` above reproves it with those two
   equalities exported.
3. **SSV set.** `ssv87_of_thresholdData` (`:26977-27198`) gives
   `Y0, Xp` with `Y0 ⊆ Y`, diagonal avoidance, `Xp ⊆ Y0 ∩ X`,
   doubling at `Dd kf`, `Xp.Nonempty`, and the threshold export
   `thr ≤ 691200·C1²·kf²⁹·|Xp|`.  No ambient bound on `Xp` is exported
   beyond `Xp ⊆ X` (via `Y0 ∩ X`).
4. **Embedding.** `exists_odd_N_and_embedding hXpne`
   (`TuranConflict.lean:9802-9812`): `N` is chosen by
   `Sub29Pullback.exists_odd_N_twice (2•Xp − 2•Xp).card`, giving only
   `Odd N ∧ 4·|2•Xp−2•Xp| < N ∧ N ≤ 8·|2•Xp−2•Xp|+1`; then
   `X'', f` come from
   `Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod` (`:8095-8254`:
   prime `q > 2·diam Xp`, good dilation `λ` mod `q`, half-interval
   selection by the values `v a = (λ·a mod q).val`,
   `f a = ((v a : ℤ) : ZMod N)`), exporting only
   `X'' ⊆ Xp`, `|Xp|/2 ≤ |X''|`, Freiman iso.  In both final proofs the
   lower bound is discarded (`_hNgt`, `Sub166:863`, `Turan:27297`);
   `hNle` is retained and converted, via Plünnecke
   `card_two_nsmul_sub_two_nsmul_le_real`, to
   `hNbound : (N:ℝ) ≤ 8·(Dd kf)⁴·|Xp|+1` at `Dr := Dd kf`.
5. **Density package at the same tuple.** Both proofs then obtain
   `hdensityDd` from
   `Sub51EmbeddingPackage.embedding_package_of_Nle_real`
   (`TuranConflict.lean:27323-27328`, twin at `:23511-23514` inside
   `embedding_hExtPkg_of_doubling`), i.e.
   `(1/(17·(Dd kf)⁴))·N ≤ |X''.image f|`, using
   `|X''.image f| = |X''|`
   (`Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)`).

## Findings

* **`hdensity169` for produced tuples: PROVED**
  (`hdensity_produced187`, `hdensity_of_produced187` below): exactly
  step 5 applied to the produced tuple's retained components
  (`hNle` → `hNbound_produced187` → Sub51 package).  No ∀-tuple
  assumption remains for density.
* **`hBnd169` for produced tuples: only `|x| ≤ ⌊exp x⌋₊` is proved**
  (`abs_le_floor_of_stage187`, `abs_le_floor_produced187`): elements of
  `X'' ⊆ Xp ⊆ X = stageCandidate Z i S ⊆ Z i ⊆ Icc 1 ⌊exp x⌋₊`.
  The remaining component needed for `|x| ≤ (N:ℤ)` is, verbatim, the
  single missing component

      `((Nat.floor (Real.exp x) : ℕ) : ℤ) ≤ (N : ℤ)`     (`FloorLeN187`)

  No exported component gives it: the only lower bound on the produced
  `N` is `4·|2•Xp−2•Xp| < N` (discarded at both invocation sites), and
  `|2•Xp−2•Xp|` does not bound ambient elements/max of `Xp`.  A formal
  counterexample at the level of the retained tuple components
  (ambient `Icc`, doubling, half-size, Freiman, `4|D|<N≤8|D|+1`,
  odd `N`, real `N`-bound) is `not_hBnd_of_tuple_components187` below.
  (`FloorLeN187` is *assumed* in the produced final variant; it is not
  claimed to hold for actual produced tuples — magnitudes suggest the
  opposite: `N ≲ (Dd kf)⁴·|Xp|` while elements can be `≈ ⌊exp x⌋₊`.)
* **`final_conditional169`-variant with produced-tuple hypotheses:**
  `final_conditional_produced187` below.  It reproves the
  Sub166/Sub87 chain in scratch (necessarily: the ∀-tuple
  `final_conditional169` applies `hp1_169` inside
  `final_interval_bound166`'s ∀-argument, where produced-only facts
  are unavailable), with `hp1_169` fed by the proved produced
  `hdensityDd` and by `hBnd` from `abs ≤ ⌊exp x⌋₊` + `FloorLeN187`
  assumed only for produced tuples; `hRep166` is likewise restricted
  to produced tuples.  Remaining hypotheses: `hMid167`, `hk88_169`
  (scale), `FloorLeN187` (the pinpointed missing component), and the
  produced-restricted `hRep`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub187Extract

/-! ## Part 1: produced-tuple package (exact retained witnesses) -/

/-- **Produced tuple (`ProducedTuple187`).** The exact data retained at
the `hP1`/`hRep` invocation point of `final_interval_bound166`
(Sub166 proof `:853-885`), plus the stage link
`X = stageCandidate Z i Sfail`, `Y = Z i` exported by
`exists_thresholdData187` (inside the proof of
`exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled` the
witnesses are these, but its statement does not export them).
`kf` is the scale (`Nat.floor (oneThirteenthScale x)` at the
application), `x` only fixes the ambient interval
`Icc 1 ⌊exp x⌋₊` of the Sub80 `PrefixFamily`. -/
def ProducedTuple187 {x : ℝ} {kf N : ℕ} [NeZero N]
    (Z : ℕ → Finset ℤ) (i : ℕ) (Sfail X Y Y0 Xp X'' : Finset ℤ) (d : ℕ)
    (f : ℤ → ZMod N) : Prop :=
  Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z ∧
    X = Sub42PrefixBridge.stageCandidate Z i Sfail ∧
    Y = Z i ∧
    Sub39FinalAssembly.ThresholdData kf X Y d ∧
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) ∧
    Y0 ⊆ Y ∧
    (∀ y ∈ Y0, y + y ∉ Y) ∧
    Xp ⊆ Y0 ∩ X ∧
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) ∧
    (∀ a ∈ Xp, a + a ∉ Y) ∧
    Xp.Nonempty ∧
    oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 * (kf : ℝ) ^ 29
        * (Xp.card : ℝ) ∧
    Odd N ∧
    4 * (2 • Xp - 2 • Xp).card < N ∧
    N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
    X'' ⊆ Xp ∧
    ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f

/-- **The single missing component for `hBnd` (verbatim).**
For a produced tuple, `abs_le_floor_produced187` gives
`|a| ≤ ((⌊exp x⌋₊ : ℕ) : ℤ)` for `a ∈ X''`; `hBnd169` at that tuple
(`∀ a ∈ X'', |a| ≤ (N : ℤ)`) then follows from exactly this bound
and nothing else.  No lemma in the production chain exports it. -/
def FloorLeN187 {x : ℝ} {N : ℕ} : Prop :=
  ((Nat.floor (Real.exp x) : ℕ) : ℤ) ≤ (N : ℤ)

/-! ## Part 2: `hdensity` for produced tuples (proved) -/

/-- Real `N`-bound at a produced tuple, verbatim the derivation in
`final_interval_bound166` (`Sub166:870-881`; Turan `:27305-27316`):
`hNle` (from `exists_odd_N_and_embedding`) + Plünnecke. -/
theorem hNbound_produced187 {kf : ℕ} {Xp : Finset ℤ} {N : ℕ}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1) :
    (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hdouble
  have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
    exact_mod_cast hNle
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
  have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
      = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
  rw [heq] at h2
  linarith

/-- Freiman injectivity on the produced set:
`|X''.image f| = |X''|` (component 4 of the Sub51 package;
`Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)`). -/
theorem card_image_produced187 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (X''.image f).card = X''.card :=
  Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)

/-- **`hdensityDd` for a produced tuple (proved).** Exactly the Sub51
package invocation of `TuranConflict:27323-27328` (twin `:23511`),
fed with the produced `hNbound` above. -/
theorem hdensity_produced187 {kf : ℕ} (hk1 : 1 ≤ kf)
    {Xp X'' : Finset ℤ} {N : ℕ} [NeZero N] {f : ℤ → ZMod N}
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hNodd : Odd N)
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1)
    (hsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  have hNbound := hNbound_produced187 hXpne hdouble hNle
  obtain ⟨_, _, _, _, _, _, hdensityDd, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hdouble hNodd hNbound
      hsub hhalf hf
  exact hdensityDd

/-- `hdensityDd` packaged form, from `ProducedTuple187`. -/
theorem hdensity_of_produced187 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N} (hk1 : 1 ≤ kf)
    (hprod : ProducedTuple187 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, _, hdouble, _, hXpne, _, hNodd, _, hNle,
    hsub, hhalf, hf⟩ := hprod
  exact hdensity_produced187 hk1 hXpne hdouble hNodd hNle hsub hhalf hf

/-! ## Part 3: `hBnd` for produced tuples — the proved half and the gap -/

/-- **Stage-level ambient bound.** From the Sub80/Sub181 components
`PrefixFamily (Icc 1 ⌊exp x⌋₊) Z` and `X = stageCandidate Z i Sfail`
(plus `Xp ⊆ X`, `X'' ⊆ Xp`): every element of `X''` lies in
`Icc 1 ⌊exp x⌋₊`, hence `|a| ≤ ((⌊exp x⌋₊ : ℕ) : ℤ)`. -/
theorem abs_le_floor_of_stage187 {x : ℝ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {Sfail X Xp X'' : Finset ℤ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hXeq : X = Sub42PrefixBridge.stageCandidate Z i Sfail)
    (hXpsub : Xp ⊆ X) (hsub : X'' ⊆ Xp) :
    ∀ a ∈ X'', |a| ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) := by
  intro a ha
  have haX : a ∈ X := hXpsub (hsub ha)
  have hcandsub : Sub42PrefixBridge.stageCandidate Z i Sfail ⊆ Z i :=
    Finset.sdiff_subset
  have haZi : a ∈ Z i := hcandsub (hXeq ▸ haX)
  have haA := hPref.1 i haZi
  rw [Finset.mem_Icc] at haA
  have hnn : (0 : ℤ) ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  exact abs_le.mpr ⟨by linarith, haA.2⟩

/-- Ambient bound for a `ProducedTuple187` tuple. -/
theorem abs_le_floor_produced187 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple187 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f) :
    ∀ a ∈ X'', |a| ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) := by
  obtain ⟨hPref, hXeq, _, _, _, _, _, hXpsub, _, _, _, _, _, _, _, hsub,
    _, _⟩ := hprod
  exact abs_le_floor_of_stage187 hPref hXeq
    (hXpsub.trans Finset.inter_subset_right) hsub

/-- `hBnd` at a produced tuple, conditional on the single missing
component `FloorLeN187` (verbatim above). -/
theorem hBnd_produced187 {x : ℝ} {kf N : ℕ} [NeZero N]
    {Z : ℕ → Finset ℤ} {i : ℕ} {Sfail X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
    {f : ℤ → ZMod N}
    (hprod : ProducedTuple187 (x := x) (kf := kf) (N := N)
      Z i Sfail X Y Y0 Xp X'' d f)
    (hFloor : FloorLeN187 (x := x) (N := N)) :
    ∀ a ∈ X'', |a| ≤ (N : ℤ) :=
  fun a ha => le_trans (abs_le_floor_produced187 hprod a ha) hFloor

/-! ## Part 4: strengthened threshold export (stage link retained)

`exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
(`TuranConflict.lean:26904`) exports only `ThresholdData ∧ thr ≤ |X|`.
Inside its proof the witnesses are `X = stageCandidate Z i S`,
`Y = Z i` at the stage-failure stage.  This reproof (same proof)
additionally exports those two equalities — the link needed for
`abs_le_floor_of_stage187`. -/

theorem exists_thresholdData187
    {A : Finset ℤ} {Z : ℕ → Finset ℤ} {kf t Dst : ℕ} {c x Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (A1 : c * ((kf : ℝ) * (x / Real.log x)) < ((kf * t : ℕ) : ℝ))
    (A2 : (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        ((Z i).card : ℝ) ≤
          (1 + 1 / (kf : ℝ) ^ 29) *
            ((Sub42PrefixBridge.stageCandidate Z i S).card : ℝ)) ∧
      (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        Dst ≤ (Sub42PrefixBridge.stageCandidate Z i S).card))
    (hkbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (kf : ℝ))
    (hDthr : oneThirteenthThreshold (1 / 1024) kf ≤ (Dst : ℝ))
    (hlt : Mr < c * ((kf : ℝ) * (x / Real.log x))) :
    ∃ X Y : Finset ℤ, ∃ d : ℕ, ∃ i : ℕ, ∃ S : Finset ℤ,
      X = Sub42PrefixBridge.stageCandidate Z i S ∧ Y = Z i ∧
      Sub39FinalAssembly.ThresholdData kf X Y d ∧
      oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) := by
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ) A := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset A) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnat
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → S.card ≤ Mnat := by
    intro S hS hfree
    rw [hMnat]
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hMnat_le_Mr : (Mnat : ℝ) ≤ Mr := by
    rw [hMnat]
    exact Nat.floor_le hMr_nonneg
  have hlt_nat : (Mnat : ℝ) < c * ((kf : ℝ) * (x / Real.log x)) :=
    lt_of_le_of_lt hMnat_le_Mr hlt
  have hstage : Sub42PrefixBridge.StageFailureNearAmbientData A Z kf Dst :=
    Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold
      (M := Mnat) hApos hZ hMbound A1 A2 hlt_nat
  obtain ⟨i, S, X, Y, _hi0, _hSsub, _hSfree, hXeq, hYeq, hDX, hnearX, hnoX,
    _hfail⟩ := hstage
  obtain ⟨d, hd⟩ :=
    Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
      hApos (hZ.1 i) hkbig hDthr hXeq hYeq hDX hnearX hnoX
  exact ⟨X, Y, d, i, S, hXeq, hYeq, hd,
    le_trans hDthr (by exact_mod_cast hDX)⟩

/-! ## Part 5: retained tuple components do not imply `hBnd`

`Xp = {1, 100}`, `X'' = {100}`, `N = 21`, `f ≡ 0` satisfies every
component retained at the tuple level in the production chain —
ambient `Xp ⊆ Icc 1 100`, doubling at any `Dd kf ≥ 3/2`,
`4·|2•Xp−2•Xp| < N ≤ 8·|2•Xp−2•Xp|+1` (here `2•Xp = Xp+Xp`, so
`|2•Xp−2•Xp| = 5`), `X'' ⊆ Xp`, half-size, Freiman iso, odd `N`,
and the real bound `(N:ℝ) ≤ 8·(Dd kf)⁴·|Xp|+1` —
but `|100| ≤ (21:ℤ)` fails.  Hence
`hBnd` cannot be extracted from those components; the missing
component is exactly `FloorLeN187` above.  (This example does not
carry the `ThresholdData`/threshold-export size components; those
lower-bound `|Xp|` — hence `N` only through `|2•Xp−2•Xp|` — and at
no stage export a bound of an element of `Xp`/`X''` by `N`.) -/

theorem freiman_singleton187 {N : ℕ} [NeZero N] (a : ℤ) :
    IsAddFreimanIso 2 (↑({a} : Finset ℤ) : Set ℤ)
      (↑(({a} : Finset ℤ).image (fun _ => (0 : ZMod N))) : Set (ZMod N))
      (fun _ => (0 : ZMod N)) := by
  apply Sub26FreimanEmb.isAddFreimanIso_of_pairwise_zmod
  intro x hx y hy u hu v hv
  have hx0 : x = a := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
  have hy0 : y = a := Finset.mem_singleton.mp (Finset.mem_coe.mp hy)
  have hu0 : u = a := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
  have hv0 : v = a := Finset.mem_singleton.mp (Finset.mem_coe.mp hv)
  subst hx0; subst hy0; subst hu0; subst hv0
  simp

theorem not_hBnd_of_tuple_components187 {kf : ℕ}
    (hDd : (3 : ℝ) / 2 ≤ Sub69MdblBound.Dd kf) :
    ∃ (Xp X'' : Finset ℤ) (N : ℕ) (f : ℤ → ZMod N),
      N ≠ 0 ∧ Odd N ∧
      Xp ⊆ Finset.Icc (1 : ℤ) 100 ∧
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) ∧
      (2 • Xp - 2 • Xp).card = 5 ∧
      4 * (2 • Xp - 2 • Xp).card < N ∧
      N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
      X'' ⊆ Xp ∧ ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
      (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 ∧
      ∃ a ∈ X'', ¬ (|a| ≤ (N : ℤ)) := by
  have hsum : (({1, 100} : Finset ℤ) + {1, 100}).card = 3 := by decide
  have hDcard : (2 • ({1, 100} : Finset ℤ) - 2 • {1, 100}).card = 5 := by
    decide
  have hcardXp : ({1, 100} : Finset ℤ).card = 2 := by decide
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := by linarith
  have hDd4 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := one_le_pow₀ hDd1
  have hDd4' : (81 / 16 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := by
    calc (81 / 16 : ℝ) = (3 / 2) ^ 4 := by norm_num
      _ ≤ (Sub69MdblBound.Dd kf) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hDd 4
  refine ⟨{1, 100}, {100}, 21, fun _ => 0, by norm_num, ⟨10, rfl⟩, ?_, ?_,
    hDcard, by omega, by omega, ?_, ?_,
    freiman_singleton187 100, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_Icc]
    rcases ha with rfl | rfl <;> norm_num
  · rw [hsum, hcardXp]
    push_cast
    linarith
  · intro a ha
    simp only [Finset.mem_singleton] at ha
    rw [ha]
    simp
  · rw [hcardXp]
    simp
  · rw [hcardXp]
    push_cast
    linarith
  · exact ⟨100, by simp, by norm_num⟩

/-! ## Part 6: `final_conditional169`-variant at produced tuples

`Sub169Hp1Midpoint.final_conditional169` cannot consume
produced-only facts: it proves `hP1exp166` by applying `hp1_169`
inside `final_interval_bound166`'s ∀-tuple argument.  This variant
therefore reproves that chain (adapted from
`Sub166AssemblyScale.final_interval_bound166`, proof `:834-961`),
invoking `hp1_169` at the *produced* tuple with:

* `hdensityDd` — proved at that tuple (`hdensity_produced187`),
  replacing the ∀-tuple `hdensity169`;
* `hBnd` — from `abs_le_floor_produced187` plus the single missing
  component `FloorLeN187`, assumed only for produced tuples,
  replacing the ∀-tuple `hBnd169`;
* `hRep166` — likewise restricted to produced tuples.

Remaining hypotheses: `hMid167`, the scale input `hk88_169`,
`hFloorLeN187` (pinpointed gap), `hRepProd187`. -/

theorem final_conditional_produced187 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hFloorLeN187 : ∀ (kf : ℕ) {Z : ℕ → Finset ℤ} {i : ℕ}
        {Sfail X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
        {f : ℤ → ZMod N},
      ProducedTuple187 (x := x) (kf := kf) (N := N)
        Z i Sfail X Y Y0 Xp X'' d f →
      FloorLeN187 (x := x) (N := N))
    (hRepProd187 : ∀ (kf : ℕ) {Z : ℕ → Finset ℤ} {i : ℕ}
        {Sfail X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
        {f : ℤ → ZMod N},
      ProducedTuple187 (x := x) (kf := kf) (N := N)
        Z i Sfail X Y Y0 Xp X'' d f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, hMbound, hA1, hA2, hkbig60, hDthr, hk2,
    _htle, _htgt, _hZcard, _hZstep⟩ :=
    Sub87IntervalFinal.sub80_hhost_discharge_interval hx hx61 hc0 hc
      hMboundReal
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) :=
    hkbig60
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one hMdbl1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hxbig : 2 ≤ oneThirteenthScale x := hx61.2.1
  have hfloor : c * ((kf : ℝ) * (x / Real.log x)) ≤ Mr := by
    by_contra hlt
    simp only [not_le] at hlt
    obtain ⟨X, Y, d, i, Sfail, hXeq, hYeq, hdata, hthrX⟩ :=
      exists_thresholdData187 hApos hZpref hMbound hA1 hA2 hkbig60 hDthr
        hlt
    have hdata2 := hdata
    obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
      _hrawX, _hkbigX⟩ := hdata2
    obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
      hthrXp⟩ := Sub87IntervalFinal.ssv87_of_thresholdData hdata hthrX
    have havoid : ∀ y ∈ Y0 ∩ X, y + y ∉ Y :=
      fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
    obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
      exists_odd_N_and_embedding hXpne
    have hNposNat : 0 < N := by
      obtain ⟨m, hm⟩ := hNodd
      omega
    haveI : NeZero N := ⟨hNposNat.ne'⟩
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
    have hNbound : (N : ℝ)
        ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 :=
      hNbound_produced187 hXpne hXpdouble hNle
    -- The produced tuple, packaged.
    have hprod187 : ProducedTuple187 (x := x) (kf := kf) (N := N)
        Z i Sfail X Y Y0 Xp X'' d f :=
      ⟨hZpref, hXeq, hYeq, hdata, hthrX, hY0Y, hY0diag, hXpsub,
        hXpdouble, hXpdiag, hXpne, hthrXp, hNodd, hNgt, hNle, hX''sub,
        hX''card, hf⟩
    have hBnd187 : ∀ a ∈ X'', |a| ≤ (N : ℤ) :=
      hBnd_produced187 hprod187 (hFloorLeN187 kf hprod187)
    have hdensityDd187 := hdensity_produced187 hk1 hXpne hXpdouble
      hNodd hNle hX''sub hX''card hf
    have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := hk88_169
    have hP1S := Sub169Hp1Midpoint.hp1_169 hMid167 hk88 hk2 hXpne
      hXpdouble hX''sub hX''card hf hNbound hNodd hBnd187
      hdensityDd187
    have hRepS := hRepProd187 kf hprod187
    obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
      hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
      _hAlePkg, _hAeqsumPkg⟩ :=
      Sub51EmbeddingPackage.embedding_package_of_Nle_real
        hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
        hX''sub hX''card hf
    have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
      have h1 := Sub69MdblBound.one_le_Dd hk1
      have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
      rw [heq]
      linarith
    have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ) :=
      sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
        hDdLeMdbl hdensityDd
    have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by
      positivity
    have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.one_le_exp (by positivity)
      linarith
    have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
          / (2 * (8 * Real.exp (363 * (kf : ℝ))))
        ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
      le_trans ((div_le_div_iff_of_pos_right
          (mul_pos (by norm_num) hKpos166)).mpr hdensity)
        (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166
          hP1S)
    have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
      sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
        hX''card hf hthrXp
    have hthresh_raw := Sub166AssemblyScale.sigma44_collision166
      (k := kf) (Nnat := N) (M := Sub69MdblBound.Mdbl kf)
      (K := 8 * Real.exp (363 * (kf : ℝ)))
      (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
      (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
      hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
      (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
    have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
        < (∏ r ∈ Finset.range kf,
            Sub44Propagation.sigma44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) N r)
          * (N : ℝ) ^ kf := by
      simpa [pow_two] using hthresh_raw
    have hKpos : (0 : ℝ) < (8 * Real.exp (363 * (kf : ℝ))) * 1 ^ 0 := by
      simp only [pow_zero, mul_one]
      positivity
    obtain ⟨τ, σ, _hτeq, _hσeq, hσnn, hpos, htauavg, hsigmaavg, hthresh2,
      _hτ1, _hclosed⟩ :=
      Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44
        (S := X''.image f) (k := kf)
        hNodd hSpos hKpos (Sub57FinalAssembly.tau1Canon_pos hSpos)
        (Sub57FinalAssembly.midRepSum44_eq_sum_midpointExt1 hNodd _).le
        rfl hRepS (by simpa only [pow_zero, mul_one] using hthresh)
    classical
    have hStep : ∀ r, r < kf → ∀ y ∈ goodPrefixes (X''.image f) τ r,
        σ r * (N : ℝ) ≤
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f) τ (r + 1))).card
            : ℝ)) :=
      fun r hr y hy =>
        Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
          (fun y' hy' => hpos r hr y' hy')
          (fun y' hy' => htauavg r hr y' hy')
          (fun y' hy' => hsigmaavg r hr y' hy') y hy
    obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
      exists_injective_midpoint_config_of_good_prefixes
        (S := X''.image f) (τ := τ) (σ := σ) (k := kf)
        hσnn hStep hthresh2
    refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
      ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
      (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
    obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
    exact ⟨c0, hc0mem, hcEq⟩
  exact sub3_scaled_lower_bound_of_at_floor (c := c) (x := x) (M := Mr)
    (C := 1 / 1024) hc0 hxpos hy hxbig (by norm_num) le_rfl hfloor

end Erdos787Analytic.Sub187Extract

#print axioms Erdos787Analytic.Sub187Extract.hdensity_produced187
#print axioms Erdos787Analytic.Sub187Extract.abs_le_floor_produced187
#print axioms Erdos787Analytic.Sub187Extract.hBnd_produced187
#print axioms Erdos787Analytic.Sub187Extract.not_hBnd_of_tuple_components187
#print axioms Erdos787Analytic.Sub187Extract.exists_thresholdData187
#print axioms Erdos787Analytic.Sub187Extract.final_conditional_produced187
