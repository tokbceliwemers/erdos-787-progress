import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub486Fibre
import Erdos787Analytic.Sub209Hp1Prod
import Erdos787Analytic.Sub215FourierPair
import Erdos787Analytic.Sub230KMHp1

/-!
# Sub486 transfer audit: ZMod-`N` uniform pair bounds ⇔ integer `UniformInt252`

Scratch only: `C:\Temp\opencode\sub486_transfer.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub486_transfer.lean` (retry once on olean
errors). No `sorry` / `native_decide`.
Namespace `Erdos787Analytic.Sub503Transfer`.

## Question audited

The chain needs, at produced tuples (`S = X''.image f ⊆ ZMod N`,
`X'' ⊆ ℤ` from SSV + the Freiman embedding),
`UniformInt252 X'' Lam := ∀ A ⊆ X'', |A|² ≤ Lam * intPairCount X'' A`
(Sub252MainTerm:228-229).  Can it be obtained from the ZMod-`N` bound
`∀ V ⊆ S, |V|² ≤ Lam * pairSet241c S V`, and do the two pair counts
actually agree under `f`?

## Verdict: yes, exactly, with no loss in `Lam` and no definition mismatch

* `pairSet241c S U = #{(a,b) ∈ U × U : a+b ∈ twoS38 S}`
  (Sub241cPairstep:127-129), where `twoS38 S = S.image (fun z => z+z)`
  (TuranConflict:12127-12128, namespace `Sub38ExtensionEnergy`).
  So the counted pairs are in `U × U` (NOT `S × U`), and the sum
  constraint is membership in the *doubles* `2S`, not in `S` and not in
  `S + S`.
* `intPairCount X A = #{(a,b) ∈ A × A : a+b ∈ X.image (fun z => z+z)}`
  (Sub252MainTerm:78-79): pairs in `A × A`, sum in the integer doubles
  of `X`.  Same shape, with `X := X''`.
* Freiman order 2 (any `a,b,c,d ∈ X''`):
  `f a + f b = f c + f d ↔ a + b = c + d` is
  `hf.map_sum_eq_map_sum` on `{a,b}`, `{c,d}` (`freiman_pair_iff486`
  below; the diagonal specialization `d = c` is the midpoint iff,
  already packaged in-tree as
  `Sub252MainTerm.map_add_eq_of_add_eq252` (forward),
  `eq_add_of_freimanIso_map_add_eq` (TuranConflict:2091, pullback),
  `Sub13Freiman.freimanIso_map_add_iff` (TuranConflict:2635)).
  There is no claim `f (a+b) = f a + f b`: `f` is not a homomorphism,
  and neither count needs one — both compare `a+b` only against
  doubles `z+z` / `f z + f z`.
* `f` injective on `X''`: `Sub252MainTerm.injOn_of_freiman252`
  (from `{a,a}`/`{b,b}`); hence `|(A.image f)| = |A|` for `A ⊆ X''`
  (`Sub13Freiman.card_image_eq_card_of_freimanIso`, TuranConflict:2648).
* Transfer (Sub252MainTerm:142-145, requoted in Sub486Fibre:162-169 as
  `pairSet_transfer_spec482`):
  `pairSet241c (X''.image f) (A.image f) = intPairCount X'' A`.
  Therefore (main theorem below, the reverse of in-tree
  `Sub252MainTerm.uniformZMod252` at :244-251)
  `(∀ V ⊆ S, |V|² ≤ Lam * pairSet241c S V) ⇒ UniformInt252 X'' Lam`,
  and in fact the two uniform statements are *equivalent*
  (`uniformInt_iff_uniformZMod486`).  `Odd N` is not needed for the
  transfer (only `[NeZero N]`); it is consumed elsewhere
  (e.g. `|2S| = |S|`, midpointExt1 equality in the Sub51 package).

## Caveat (load-bearing for the chain)

The hypothesis is over **all** `V ⊆ S`.  Every `V ⊆ S` is
`A.image f` for `A = X''.filter (f · ∈ V)`
(`Sub252MainTerm.pairSet_eq_intPairCount_preimage252`, :198-222), so
"all `V`" and "all `A`" are the same quantifier range — nothing is
lost, but fibre-only bounds (`V = S`, `V = E_y` good fibres, as in
Sub486Fibre `weightedAt_of_disc482`) do **not** suffice for
`UniformInt252`: an arbitrary `A ⊆ X''` maps to an arbitrary
`V = A.image f ⊆ S`, generally not a fibre.

## Density audit (the `17` vs `544` constants)

At a produced tuple (`ProducedTuple209`, Sub209Hp1Prod:598-617:
`X'' ⊆ Xp`, halving, Freiman iso `hf`, nat bounds, real bound
`hNbound : (N:ℝ) ≤ 8 * (Dd kf)^4 * |Xp| + 1`, `Odd N`, doubling
`hdouble` with constant `Dd kf`), the density field is

  `hdensityDd : (1 / (17 * (Dd kf)^4)) * (N:ℝ) ≤ |(X''.image f)|`,

i.e. `alpha250 S = |S|/N ≥ 1 / (17 * (Dd kf)^4)`.  Sources, all the
same statement:
* Sub51 package component 7 of
  `Sub51EmbeddingPackage.embedding_package_of_Nle_real`
  (TuranConflict:16046-16069), named `hdensityDd` when destructured in
  Sub437Scaled435 `no_large` (:310-314, after
  `exists_odd_N_and_embedding` at TuranConflict:9802-9807 and the
  Plünnecke-derived `hNbound` at Sub437:296-307);
* `Sub51EmbeddingPackage.density_image_of_Nle_real`
  (TuranConflict:15931-15960) — this component alone needs neither
  `Odd N` nor `hdouble`;
* `Sub215FourierPair.density_of_produced215` (Sub215FourierPair:987-1028)
  and `Sub230KMHp1.density_min230` (Sub230KMHp1:236-277).

The weaker floor `alpha250 S ≥ 1 / (544 * (Dd kf)^4)` used in
Sub252MainTerm `alpha_ge252` (:343-368) is the same bound routed
through `density34_min230` (Sub230KMHp1:284-310) at constant
`Mdbl kf`: `34 * (Mdbl kf)^4 = 34 * (2 * Dd kf)^4 = 544 * (Dd kf)^4`.
It is weaker by a factor `544/17 = 32` (the `(17 * Dd^4)` floor
implies it); downstream budgets proved from the `544` floor remain
valid, they just do not use the sharp constant.  `density544_*`
below quotes `alpha_ge252` verbatim.

Embedding fields actually used, by result:
* transfer: only `hf : IsAddFreimanIso 2 ↑X'' ↑(X''.image f) f`
  (plus `[NeZero N]` to form `ZMod N` counts);
* density `17`: `hXpne`, `1 ≤ kf` (for `1 ≤ Dd kf`), halving
  `hhalf`, `hf`, `hNbound`; at a produced tuple `hdata.1 : 1 ≤ kf`
  (Sub215:995).  `Odd N`, `hdouble`, `X'' ⊆ Xp` are needed only for
  the *bundled* package route (`embedding_package_of_Nle_real`),
  quoted in `density17_package_spec486`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub250GapFibre
open scoped Pointwise

namespace Erdos787Analytic.Sub503Transfer

set_option maxRecDepth 8192

/-! ## §0. Exact definitions quoted (no mismatch) -/

/-- `pairSet241c S U = #{(a,b) ∈ U × U : a+b ∈ twoS38 S}`
(Sub241cPairstep:127-129; requoted Sub486Fibre:143-147). -/
theorem pairSet241c_spec486 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) :
    pairSet241c S U =
      ((((U ×ˢ U).filter (fun q => q.1 + q.2 ∈ twoS38 S)).card : ℝ)) :=
  rfl

/-- `twoS38 S = S.image (fun z => z + z)`, the doubles of `S`
(TuranConflict:12127-12128, `Sub38ExtensionEnergy`). -/
theorem twoS38_spec486 {N : ℕ} (S : Finset (ZMod N)) :
    twoS38 S = S.image (fun z => z + z) :=
  rfl

/-- `intPairCount X A = #{(a,b) ∈ A × A : a+b ∈ X.image (fun z => z+z)}`
(Sub252MainTerm:78-79).  Note: pairs in `A × A`, sums in the doubles
of `X` — exactly the `pairSet241c` shape with `U := A`, `S := X`. -/
theorem intPairCount_spec486 (X A : Finset ℤ) :
    Sub252MainTerm.intPairCount X A =
      ((((A ×ˢ A).filter
        (fun p => p.1 + p.2 ∈ X.image (fun z => z + z))).card : ℝ)) :=
  rfl

/-- `UniformInt252 X'' lam := ∀ A ⊆ X'', |A|² ≤ lam * intPairCount X'' A`
(Sub252MainTerm:228-229). -/
theorem uniformInt252_spec486 (X'' : Finset ℤ) (lam : ℝ) :
    Sub252MainTerm.UniformInt252 X'' lam ↔
      ∀ A ⊆ X'', (A.card : ℝ) ^ 2 ≤ lam * Sub252MainTerm.intPairCount X'' A :=
  Iff.rfl

/-- `alpha250 S = |S| / N` (Sub250GapFibre:257-258). -/
theorem alpha250_spec486 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    alpha250 S = (S.card : ℝ) / (N : ℝ) :=
  rfl

/-- Sub486's quoted transfer (Sub486Fibre:162-169
`pairSet_transfer_spec482`, itself Sub252MainTerm:198-204): for
`V ⊆ S`, `pairSet241c S V = intPairCount X'' (preimage V)` and
`|V| = |preimage V|`. -/
theorem pairSet_transfer_spec486 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hVS : V ⊆ X''.image f) :
    pairSet241c (X''.image f) V
        = Sub252MainTerm.intPairCount X'' (X''.filter (fun a => f a ∈ V))
      ∧ (V.card : ℝ) = (((X''.filter (fun a => f a ∈ V)).card : ℝ)) :=
  Sub486Fibre.pairSet_transfer_spec482 hf hVS

/-! ## §1. Freiman-2 fields used: injectivity, card preservation, pair iff -/

/-- `f` injective on `X''` (`Sub252MainTerm.injOn_of_freiman252`). -/
theorem injOn486 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    Set.InjOn f ↑X'' :=
  Sub252MainTerm.injOn_of_freiman252 hf

/-- `|(A.image f)| = |A|` for `A ⊆ X''`
(`Sub13Freiman.card_image_eq_card_of_freimanIso`, TuranConflict:2648-2654;
uses only `hf.bijOn.injOn`). -/
theorem card_image486 {N : ℕ} [NeZero N] {X'' A : Finset ℤ} {f : ℤ → ZMod N}
    (hA : A ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (A.image f).card = A.card := by
  have hs : (↑A : Set ℤ) ⊆ (↑X'' : Set ℤ) := by
    intro x hx
    exact Finset.mem_coe.mpr (hA (Finset.mem_coe.mp hx))
  exact Sub13Freiman.card_image_eq_card_of_freimanIso hf hs

/-- **Order-2 pair iff for arbitrary `a,b,c,d ∈ X''`**:
`f a + f b = f c + f d ↔ a + b = c + d`.  This is
`hf.map_sum_eq_map_sum` on the multisets `{a,b}`, `{c,d}` (card 2);
the in-tree packaged specializations are
`Sub252MainTerm.map_add_eq_of_add_eq252` / `eq_add_of_freimanIso_map_add_eq` /
`Sub13Freiman.freimanIso_map_add_iff`.  No homomorphism property of
`f` is asserted or needed. -/
theorem freiman_pair_iff486 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {a b c d : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hc : c ∈ X'') (hd : d ∈ X'') :
    f a + f b = f c + f d ↔ a + b = c + d := by
  have hsA : ∀ ⦃x : ℤ⦄, x ∈ ({a, b} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have htA : ∀ ⦃x : ℤ⦄, x ∈ ({c, d} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hd
  have hcard1 : Multiset.card ({a, b} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
  have hcard2 : Multiset.card ({c, d} : Multiset ℤ) = 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
  have hiff := hf.map_sum_eq_map_sum (s := ({a, b} : Multiset ℤ))
    (t := ({c, d} : Multiset ℤ)) hsA htA hcard1 hcard2
  constructor
  · intro h
    have hmap : (({a, b} : Multiset ℤ).map f).sum
        = (({c, d} : Multiset ℤ).map f).sum := by
      simpa using h
    have hsum := hiff.mp hmap
    simpa using hsum
  · intro h
    have hsum : ({a, b} : Multiset ℤ).sum = ({c, d} : Multiset ℤ).sum := by
      simpa using h
    have hmap := hiff.mpr hsum
    simpa using hmap

/-- Midpoint iff actually consumed by the pair counts (`d = c := z`):
`f a + f b = f z + f z ↔ a + b = z + z` for `a,b,z ∈ X''`. -/
theorem midpoint_iff486 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {a b z : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hz : z ∈ X'') :
    f a + f b = f z + f z ↔ a + b = z + z :=
  freiman_pair_iff486 hf ha hb hz hz

/-! ## §2. The transfer: ZMod uniform ⇒ integer uniform (and equivalence) -/

/-- Cardinalities and pair counts agree under `f` for every `A ⊆ X''`:
`pairSet241c (X''.image f) (A.image f) = intPairCount X'' A`
(Sub252MainTerm `pairSet_image_eq_intPairCount252`, :142-193) and
`|A.image f| = |A|`.  This is the exact-match check: both counts are
over the square of the *subset* (`A × A` resp. `(A.image f)²`), with
sums in the doubles of the ambient set. -/
theorem pair_and_card_transfer486 {N : ℕ} [NeZero N] {X'' A : Finset ℤ}
    {f : ℤ → ZMod N} (hA : A ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    pairSet241c (X''.image f) (A.image f) = Sub252MainTerm.intPairCount X'' A
      ∧ ((A.image f).card : ℝ) = (A.card : ℝ) :=
  ⟨Sub252MainTerm.pairSet_image_eq_intPairCount252 hA hf,
    by rw [card_image486 hA hf]⟩

/-- **Main transfer (reverse of `Sub252MainTerm.uniformZMod252`)**:
if `∀ V ⊆ X''.image f, |V|² ≤ Lam * pairSet241c (X''.image f) V` in
`ZMod N`, then `UniformInt252 X'' Lam` in `ℤ`, at the *same* `Lam`.
Proof: apply the ZMod bound to `V = A.image f ⊆ S` (valid for every
`A ⊆ X''`, by injectivity of `f` on `X''` every such `V` has
`|V| = |A|`) and rewrite by `pair_and_card_transfer486`.
No `Odd N`, no density, no doubling hypothesis is used. -/
theorem uniformIntZ_of_uniformZMod486 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {Lam : ℝ}
    (hU : ∀ V ⊆ X''.image f,
      (V.card : ℝ) ^ 2 ≤ Lam * pairSet241c (X''.image f) V) :
    Sub252MainTerm.UniformInt252 X'' Lam := by
  unfold Sub252MainTerm.UniformInt252
  intro A hA
  obtain ⟨hpair, hcard⟩ := pair_and_card_transfer486 hA hf
  have hVsub : A.image f ⊆ X''.image f := by
    intro x hx
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, hA haA, rfl⟩
  have hV := hU (A.image f) hVsub
  rw [hpair, hcard] at hV
  exact hV

/-- **Equivalence**: integer uniform ⇔ ZMod uniform over all
`V ⊆ S`, same `Lam`.  Forward is in-tree
`Sub252MainTerm.uniformZMod252` (:244-251); backward is
`uniformIntZ_of_uniformZMod486`.  Hence the ZMod hypothesis in the
main theorem ranges over exactly the same subsets (via
`A ↦ A.image f`, inverse `V ↦ X''.filter (f · ∈ V)`) — no
quantifier-range loss either way. -/
theorem uniformInt_iff_uniformZMod486 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {Lam : ℝ} :
    Sub252MainTerm.UniformInt252 X'' Lam ↔
      ∀ V ⊆ X''.image f,
        (V.card : ℝ) ^ 2 ≤ Lam * pairSet241c (X''.image f) V :=
  ⟨fun hU => Sub252MainTerm.uniformZMod252 hf hU,
    fun hU => uniformIntZ_of_uniformZMod486 hf hU⟩

/-- Produced-tuple form: at a `ProducedTuple209` (the tuple type of
the Sub488/Sub255 chain; `hf` is its 12th field,
Sub209Hp1Prod:613), the all-`V` ZMod bound gives `UniformInt252`. -/
theorem uniformIntZ_of_uniformZMod486_produced {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {Lam : ℝ}
    (hU : ∀ V ⊆ X''.image f,
      (V.card : ℝ) ^ 2 ≤ Lam * pairSet241c (X''.image f) V) :
    Sub252MainTerm.UniformInt252 X'' Lam := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod
  exact uniformIntZ_of_uniformZMod486 hf hU

/-! ## §3. Density at produced tuples: `α_S ≥ 1 / (17 * (Dd kf)^4)` -/

/-- `α`-form from the multiplied density form. -/
theorem alpha_ge_of_density17 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {kf : ℕ}
    (h : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha250 S := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  show (1 : ℝ) / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ (S.card : ℝ) / (N : ℝ)
  rw [le_div_iff₀ hNpos]
  exact h

/-- **Density `17`, generic real-bound form** (via
`Sub51EmbeddingPackage.density_image_of_Nle_real`,
TuranConflict:15931-15960 — the component that becomes `hdensityDd`
inside the bundled package): from `hNbound`, halving and `hf` alone
(no `Odd N`, no doubling, no `X'' ⊆ Xp` needed for this component). -/
theorem density17_of_Nle_real486 {kf N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hk1 : 1 ≤ kf) (hXpne : Xp.Nonempty)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ)
      ∧ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha250 (X''.image f) := by
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hk1
  have hd := Sub51EmbeddingPackage.density_image_of_Nle_real
    hXpne hDd1 hhalf hf hNbound
  exact ⟨hd, alpha_ge_of_density17 hd⟩

/-- **Density `17` as the bundled Sub51 package field `hdensityDd`**
(component 7 of `embedding_package_of_Nle_real`,
TuranConflict:16046-16069, destructured exactly as in Sub437
`no_large`, Sub437Scaled435:310-314).  This route consumes
`Odd N`, doubling and `X'' ⊆ Xp`; the value is the same as
`density17_of_Nle_real486`. -/
theorem density17_package_spec486 {kf N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hk1 : 1 ≤ kf) (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hNodd : Odd N)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1)
    (hsub : X'' ⊆ Xp)
    (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) := by
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub69MdblBound.one_le_Dd hk1
  obtain ⟨_, _, _, _, _, _, hdensityDd, _⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne hDd1 hdouble hNodd hNbound hsub hhalf hf
  exact hdensityDd

/-- **Density `17` at a produced tuple** (`alpha250` form and
multiplied form), from the `ProducedTuple209` fields
(`hk1 := hdata.1`, Sub215:995; `hNbound` :616; `hhalf` :612;
`hf` :613; `hXpne` :607).  Same statement as
`Sub215FourierPair.density_of_produced215` (next theorem). -/
theorem density17_of_produced486 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ)
      ∧ 1 / (17 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha250 (X''.image f) := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ :=
    hprod
  have hk1 : 1 ≤ kf := hdata.1
  exact density17_of_Nle_real486 hk1 hXpne hhalf hf hNbound

/-- Agreement quote: the multiplied form is verbatim
`Sub215FourierPair.density_of_produced215` (Sub215FourierPair:987-991). -/
theorem density17_produced215_spec486 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) :=
  Sub215FourierPair.density_of_produced215 hprod

/-- **Weaker `544` floor quoted** (`Sub252MainTerm.alpha_ge252`,
Sub252MainTerm:343-347): `1 / (544 * (Dd kf)^4) ≤ alpha250 S` at a
produced tuple.  This is `density17` weakened through
`Mdbl = 2 * Dd` (`34 * (2 * Dd)^4 = 544 * Dd^4`, Sub230
`density34_min230`); the `17` form above implies it and is sharper
by a factor of `32`. -/
theorem density544_of_produced486 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ alpha250 (X''.image f) :=
  (Sub252MainTerm.alpha_ge252 hprod).1

/-- **Existential density route** (the Sub437 `no_large` pattern):
`exists_odd_N_and_embedding` (TuranConflict:9802-9807) chooses
`(N, X'', f)`; Plünnecke (`card_two_nsmul_sub_two_nsmul_le_real`,
TuranConflict:8507-8510) turns its nat bound `hNle` into the real
bound `hNbound` (Sub437Scaled435:296-307); then density `17`
follows.  Stated in multiplied form (no `[NeZero N]` instance is
available inside the `∃`); the `alpha250` form follows from
`alpha_ge_of_density17` once the instance is supplied. -/
theorem exists_density17_of_existsOdd486 {kf : ℕ} {Xp : Finset ℤ}
    (hk1 : 1 ≤ kf) (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ)) :
    ∃ (N : ℕ) (X'' : Finset ℤ) (f : ℤ → ZMod N),
      Odd N ∧ X'' ⊆ Xp ∧ (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)
        ∧ IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f
        ∧ (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
            ≤ ((X''.image f).card : ℝ) := by
  obtain ⟨N, X'', f, hNodd, _hNgt, hNle, hXsub, hhalf, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNposNat.ne'⟩
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hdouble
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  refine ⟨N, X'', f, hNodd, hXsub, hhalf, hf, ?_⟩
  exact (density17_of_Nle_real486 hk1 hXpne hhalf hf hNbound).1

end Erdos787Analytic.Sub503Transfer

#print axioms Erdos787Analytic.Sub503Transfer.pairSet241c_spec486
#print axioms Erdos787Analytic.Sub503Transfer.intPairCount_spec486
#print axioms Erdos787Analytic.Sub503Transfer.freiman_pair_iff486
#print axioms Erdos787Analytic.Sub503Transfer.midpoint_iff486
#print axioms Erdos787Analytic.Sub503Transfer.pair_and_card_transfer486
#print axioms Erdos787Analytic.Sub503Transfer.uniformIntZ_of_uniformZMod486
#print axioms Erdos787Analytic.Sub503Transfer.uniformInt_iff_uniformZMod486
#print axioms Erdos787Analytic.Sub503Transfer.uniformIntZ_of_uniformZMod486_produced
#print axioms Erdos787Analytic.Sub503Transfer.density17_of_Nle_real486
#print axioms Erdos787Analytic.Sub503Transfer.density17_package_spec486
#print axioms Erdos787Analytic.Sub503Transfer.density17_of_produced486
#print axioms Erdos787Analytic.Sub503Transfer.density17_produced215_spec486
#print axioms Erdos787Analytic.Sub503Transfer.density544_of_produced486
#print axioms Erdos787Analytic.Sub503Transfer.exists_density17_of_existsOdd486
