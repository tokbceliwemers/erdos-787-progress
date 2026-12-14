import Erdos787Analytic.Sub523Cover
import Erdos787Analytic.Sub535Dens490km
import Erdos787Analytic.Sub518Evens
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub410Iteration
import Erdos787Analytic.Sub411ArbitraryBox
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub399Capstone13
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub405Local403

/-!
# Sub493 scratch: `EquidZMod490` at produced tuples — KM reduction, numerics, pullback gap

Scratch only: `C:\Temp\opencode\sub493_equid.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub493_equid.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub539Equid`.

## Verdict (details in the `.md`)

* **Reduction (proved).** At a produced tuple with the unconditional
  Sub523 cover datum, a violator piece `Ṽ = V_{t,p}` has ℤ preimage
  `Ã ⊆ X''`.  Its Fin-1 triple count satisfies
  `midCount261 (Ã.image intEmb493) ≤ pairSet241c S Ṽ` (triples
  `a+b=2c` ↦ pair `(a,b)`, injective; Sub503 transfer).  The Sub535 KM
  dichotomy `km_dichotomy492` (rank-1 applicable to the Fin-1 image)
  then splits: (i) many-triples `midCount ≥ c0|Ã|²`,
  `c0 = 2^{-(J(d0+2)^12)}`, closes the piece inequality iff
  `2^{J(d0+2)^12} ≤ R`; (ii) the dense branch is killed by evens
  *provided* the terminal dense box `T` pulls back to `Ã`
  (`Pullback493`, §4 below).  Modulo `Pullback493` + the many-triples
  budget `J(d0+2)^12·log2 ≤ ER` (uniform `d0`), `EquidZMod490` holds
  with `R = exp ER` (`equidZMod490_of_pullback493`).
* **Numerics (proved, negative in range).** In-tree constants give
  `J407 B407 ≥ 10^83` (§5: `Cstep265 ≥ 700`, `K63_278 ≥ 10^26`,
  `Acoef272 ≥ 10^28`, `Lb272 ≥ 10^28`, `B407 ≥ 10^80`), hence
  `J(d0+2)^12·log 2 ≥ 10^86` for every `d0 ≥ 0`, while the Sub523
  budget allows `ER ≤ 363·kf + log 8`.  For `10^12 ≤ kf ≤ 10^80` the
  many-triples branch alone is therefore **insufficient by a factor
  `≥ 10^86/(363·10^80) ≈ 2.7·10^3` at the top of that range, and
  `≈ 2.7·10^71` at the `kf = 10^12` floor** — uniformly in the density
  (the bound is `d0`-free below).  With a density exponent
  `d0 = O(log kf)` the branch would only close for astronomically
  large `kf` (crossover `363·kf ≳ J·(log kf)^12`); with the worst-case
  piece density (`|Ã| = 1` in a signed box of size `≤ 2^d·N`) `d0` is
  uncontrolled in-tree — but that case is killed separately by the
  diagonal bound (`pairCount ≤ |V|² ≤ R·pairSet` once `|V| ≤ R`,
  §2; a violator forces `R < |Ṽ|` and `R < |t+Q|`).
* **Pullback (named gap, not discharged).** `Pullback493` (§4) is the
  precise missing statement: for the terminal dense `T` of
  `km_dichotomy492`, a midpoint-preserving injection
  `ψ : T → B1` (`StepPullback493`) **and** a length-`2kf` AP in `T`.
  `StepPullback493` is reflexive/transitive and APs pull back along it
  (proved, §3); one packaging step (`nextPack267`, Sub312) does induce
  such a `ψ` internally, but `nice_to_box`/`arbitrary_box_step407`
  (Sub406/Sub411) forget it, and the single-step Sub405
  `density_increment` route needs a prime-modulus embedding of `Ã`
  into `∏ ZMod pᵢ` that the Sub51 package (single odd `N`) does not
  supply.  The direct dyadic/midpoint route gives only
  `R < |midpoints| ≤ |t+Q|` (§2) — necessary, not sufficient.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub523Cover
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub518Evens
open Erdos787Analytic.Sub503Transfer
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub405Local403.Local
open scoped Pointwise

namespace Erdos787Analytic.Sub539Equid

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

/-! ## §0. Exact statements quoted -/

/-- **`EquidZMod490` quoted** (`Sub523Cover.lean:486-493`): for every
`V ⊆ S`, `t ∈ T`, parity vector `p`,
`pairCountZ490 (t + gapBoxZ490 c L) V_{t,p} ≤ R · pairSet241c S V_{t,p}`. -/
theorem equidZMod490_spec493 {N : ℕ} [NeZero N] {S Tc : Finset (ZMod N)} {d : ℕ}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin d → ℤ} {R : ℝ} :
    EquidZMod490 (S := S) (T := Tc) (c := c) (L := L) (pieceOf := pieceOf)
        (coordOf := coordOf) (R := R) ↔
      ∀ (V : Finset (ZMod N)), V ⊆ S → ∀ t ∈ Tc, ∀ p : Fin d → ℤ,
        pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L))
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))
          ≤ R * pairSet241c S
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p)) :=
  Iff.rfl

/-- **Cover at produced tuples quoted** (`Sub523Cover.cover490_produced`,
`:879-887`): unconditional cover datum at `S = X''.image f` for
`kf ≥ 10^12`. -/
theorem cover490_produced493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d f) (hkf12 : 10 ^ 12 ≤ kf) :
    ∃ (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) (P : Finset (ZMod N))
      (c : Fin (Γ.card + 1) → ZMod N) (L : Fin (Γ.card + 1) → ℕ)
      (T : Finset (ZMod N)) (pieceOf : ZMod N → ZMod N)
      (coordOf : ZMod N → Fin (Γ.card + 1) → ℤ),
      CoverDatum490 (kf := kf) (S := Xpp.image f) Γ ρ P c L T pieceOf coordOf :=
  Sub523Cover.cover490_produced hprod hkf12

/-- **KM dichotomy quoted** (`Sub535Dens490km.km_dichotomy492`,
`:586-614`): for `A0 ⊆ box261 Ns0` of density `≥ 2^{-d0}` with
`max 2 r0 ≤ 2`, either the terminal many-triples bound or a dense
terminal piece with the Sub410 size/rank/midCount accounting. -/
theorem km_dichotomy492_spec493 {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    {d0 ε : ℝ} (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
          T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 :=
  Sub535Dens490km.km_dichotomy492 hd0 hsub0 hdens0 hr0 hε0 hε1

/-- **Evens obstruction quoted** (`Sub518Evens.no_fullAP_produced489`,
`:356-365`): no full `ℤ` AP of length `≥ 2kf-1` points (step `≠ 0`)
lies in `X''` at a produced tuple. -/
theorem no_fullAP_produced493 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    {x0 step : ℤ} {N : ℕ} (hd : step ≠ 0) (hN : 2 * kf ≤ N + 2)
    (hfull : ∀ j : ℕ, j ≤ N → x0 + (j : ℤ) * step ∈ X'') : False :=
  Sub518Evens.no_fullAP_produced489 hprod hd hN hfull

/-! ## §1. The ℤ preimage of a piece and its triple count -/

/-- **The ℤ preimage** `Ã` of a `ZMod N` piece `V`: the elements of
`X''` mapping into `V` under the produced Freiman map `f`. -/
def preimage493 {N : ℕ} (X'' : Finset ℤ) (f : ℤ → ZMod N) (V : Finset (ZMod N)) :
    Finset ℤ :=
  X''.filter (fun a => f a ∈ V)

theorem preimage493_subset {N : ℕ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    {V : Finset (ZMod N)} : preimage493 X'' f V ⊆ X'' :=
  Finset.filter_subset _ _

theorem mem_preimage493 {N : ℕ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    {V : Finset (ZMod N)} {a : ℤ} :
    a ∈ preimage493 X'' f V ↔ a ∈ X'' ∧ f a ∈ V := by
  simp [preimage493]

/-- `Ã.image f = V` for `V ⊆ X''.image f` (no injectivity needed). -/
theorem image_preimage493 {N : ℕ} {X'' : Finset ℤ} {f : ℤ → ZMod N}
    {V : Finset (ZMod N)} (hV : V ⊆ X''.image f) :
    (preimage493 X'' f V).image f = V := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_preimage493.mp ha).2
  · intro hy
    obtain ⟨a, haX, hfa⟩ := Finset.mem_image.mp (hV hy)
    exact Finset.mem_image.mpr ⟨a, mem_preimage493.mpr ⟨haX, by rw [hfa]; exact hy⟩, hfa⟩

theorem card_preimage493 {N : ℕ} [NeZero N] {X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hV : V ⊆ X''.image f) :
    (preimage493 X'' f V).card = V.card := by
  have h1 := Sub503Transfer.card_image486 (hA := preimage493_subset (X'' := X'') (f := f) (V := V)) hf
  rw [image_preimage493 hV] at h1
  exact h1.symm

/-- Fin-1 embedding `x ↦ (fun _ => x)`, so that `midCount261` on the
image is the integer midpoint-triple count of `Ã` and `km_dichotomy492`
(rank-1 hypothesis `max 2 1 ≤ 2`) applies. -/
def intEmb493 (x : ℤ) : Fin 1 → ℤ := fun _ => x

theorem intEmb493_injective : Function.Injective intEmb493 := by
  intro a b hab
  have h := congrFun hab 0
  exact h

theorem card_image_intEmb493 (A : Finset ℤ) :
    (A.image intEmb493).card = A.card :=
  Finset.card_image_of_injective A intEmb493_injective

/-- **Triples ≤ pairs**: for `Ã ⊆ X''`, the integer midpoint-triple
count of `Ã` (Fin-1 `midCount261`) is at most `intPairCount X'' Ã`:
a triple `(a,b,c)` with `a+b = c+c` maps to the pair `(a,b)`, and
`(a,b)` determines `c` in `ℤ`.  Hence `midCount(Ã) ≤ pairSet241c S Ṽ`
via Sub503 (`pair_and_card_transfer486`). -/
theorem midCountInt_le_intPair493 {A X'' : Finset ℤ} (hA : A ⊆ X'') :
    ((midCount261 (A.image intEmb493) : ℕ) : ℝ) ≤
      Sub252MainTerm.intPairCount X'' A := by
  rw [Sub503Transfer.intPairCount_spec486]
  have hnat : (midTripleSet261 (A.image intEmb493)).card ≤
      (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))).card) := by
    apply Finset.card_le_card_of_injOn (f := fun t => (t.1 0, t.2.1 0))
    · intro t ht
      have ht' : t ∈ midTripleSet261 (A.image intEmb493) := ht
      rw [midTripleSet261, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product] at ht'
      obtain ⟨⟨hx, hy, hz⟩, hsum⟩ := ht'
      obtain ⟨a, haA, hxa⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hbA, hyb⟩ := Finset.mem_image.mp hy
      obtain ⟨c, hcA, hzc⟩ := Finset.mem_image.mp hz
      have hsum0 : a + b = c + c := by
        have h0 := congrFun hsum 0
        simp only [Pi.add_apply] at h0
        rw [← hxa, ← hyb, ← hzc] at h0
        exact h0
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, Finset.mem_image.mpr ⟨c, hA hcA, ?_⟩⟩
      · show t.1 0 ∈ A
        rw [← hxa]; exact haA
      · show t.2.1 0 ∈ A
        rw [← hyb]; exact hbA
      · show c + c = t.1 0 + t.2.1 0
        rw [← hxa, ← hyb]; exact hsum0.symm
    · intro t ht s hs hts
      have ht' : t ∈ midTripleSet261 (A.image intEmb493) := ht
      have hs' : s ∈ midTripleSet261 (A.image intEmb493) := hs
      rw [midTripleSet261, Finset.mem_filter, Finset.mem_product,
        Finset.mem_product] at ht' hs'
      obtain ⟨⟨_, _, _⟩, htsum⟩ := ht'
      obtain ⟨⟨_, _, _⟩, hssum⟩ := hs'
      dsimp only at hts
      rw [Prod.mk.injEq] at hts
      obtain ⟨e1, e2⟩ := hts
      have h1 : t.1 = s.1 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; exact e1
      have h2 : t.2.1 = s.2.1 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; exact e2
      have hcval : t.2.2 0 = s.2.2 0 := by
        have hs1 := congrFun htsum 0
        have hs2 := congrFun hssum 0
        simp only [Pi.add_apply] at hs1 hs2
        omega
      have h3 : t.2.2 = s.2.2 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; exact hcval
      exact Prod.ext h1 (Prod.ext h2 h3)
  unfold midCount261
  exact_mod_cast hnat

/-- ZMod form: `midCount261 (Ã.image intEmb493) ≤ pairSet241c S Ṽ`
for `Ã` the preimage of `Ṽ ⊆ S = X''.image f`. -/
theorem midCountInt_le_pairSet493 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    {V : Finset (ZMod N)} (hV : V ⊆ X''.image f) :
    ((midCount261 ((preimage493 X'' f V).image intEmb493) : ℕ) : ℝ) ≤
      pairSet241c (X''.image f) V := by
  have htr := Sub503Transfer.pair_and_card_transfer486
    (hA := preimage493_subset (X'' := X'') (f := f) (V := V)) hf
  rw [image_preimage493 hV] at htr
  exact le_trans (midCountInt_le_intPair493 preimage493_subset) htr.1.ge

/-! ## §2. Elementary bounds: diagonal, singleton/small pieces, violator midpoints -/

/-- `pairCountZ490 W V ≤ |V|²` (ordered pairs are a sub-finset of `V ×ˢ V`). -/
theorem pairCountZ490_le_card_sq493 {N : ℕ} [NeZero N] {W V : Finset (ZMod N)} :
    pairCountZ490 W V ≤ (V.card : ℝ) ^ 2 := by
  have hnat : (pairSetMidZ490 W V).card ≤ V.card * V.card := by
    calc (pairSetMidZ490 W V).card ≤ (V ×ˢ V).card := by
          unfold pairSetMidZ490
          exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = V.card * V.card := Finset.card_product V V
  unfold pairCountZ490
  have hcast : ((pairSetMidZ490 W V).card : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [pow_two]
  exact hcast

/-- **Small pieces are free**: if `|V| ≤ R` and `V ⊆ S` then
`pairCountZ490 W V ≤ R · pairSet241c S V`, by `pairCount ≤ |V|²`,
`|V| ≤ R`, and the diagonal `|V| ≤ pairSet` (Sub241c
`card_le_pairSet241c`).  In particular a singleton piece
(`pairSet ≥ 1`, `pairCount ≤ 1`) is no violator at any `R ≥ 1` —
its coordinate density is the worst case for KM (§6), handled here. -/
theorem pairCount_le_of_card_le493 {N : ℕ} [NeZero N] {S W V : Finset (ZMod N)}
    (hVS : V ⊆ S) {R : ℝ} (hR : 0 ≤ R) (hcard : (V.card : ℝ) ≤ R) :
    pairCountZ490 W V ≤ R * pairSet241c S V := by
  have hdiag : (V.card : ℝ) ≤ pairSet241c S V :=
    Sub241cPairstep.card_le_pairSet241c hVS
  calc pairCountZ490 W V ≤ (V.card : ℝ) ^ 2 := pairCountZ490_le_card_sq493
    _ = (V.card : ℝ) * (V.card : ℝ) := by ring
    _ ≤ R * pairSet241c S V :=
        mul_le_mul hcard hdiag (Nat.cast_nonneg _) hR

/-- A violator must be large: `R · pairSet < pairCount` forces `R < |V|`. -/
theorem lt_card_of_violator493 {N : ℕ} [NeZero N] {S W V : Finset (ZMod N)}
    (hVS : V ⊆ S) {R : ℝ} (hR : 0 ≤ R)
    (hviol : R * pairSet241c S V < pairCountZ490 W V) :
    R < (V.card : ℝ) := by
  by_contra hcon
  push Not at hcon
  exact absurd hviol (not_lt.mpr (pairCount_le_of_card_le493 hVS hR hcon))

/-- **Direct midpoint counting (the dyadic-route input)**: distinct
box midpoints of a violator.  `midSet493 W V` is the set of witnesses
`z ∈ W` with `a+b = z+z` for some `a,b ∈ V`. -/
def midSet493 {N : ℕ} (W V : Finset (ZMod N)) : Finset (ZMod N) :=
  W.filter (fun z => ∃ a ∈ V, ∃ b ∈ V, a + b = z + z)

theorem midSet493_subset {N : ℕ} {W V : Finset (ZMod N)} :
    midSet493 W V ⊆ W :=
  Finset.filter_subset _ _

/-- Each midpoint has at most `|V|` pairs over it (the first coordinate
determines the pair), so `pairCountZ490 W V ≤ |V| · |midSet493 W V|`. -/
theorem pairCountZ490_le_card_mul_midSet493 {N : ℕ} [NeZero N]
    {W V : Finset (ZMod N)} :
    pairCountZ490 W V ≤ (V.card : ℝ) * ((midSet493 W V).card : ℝ) := by
  classical
  have hex : ∀ p : ZMod N × ZMod N, ∃ z : ZMod N,
      p ∈ pairSetMidZ490 W V → z ∈ W ∧ p.1 + p.2 = z + z := by
    intro p
    by_cases hp : p ∈ pairSetMidZ490 W V
    · rw [pairSetMidZ490, Finset.mem_filter] at hp
      obtain ⟨z, hzW, hz⟩ := Finset.mem_image.mp hp.2
      exact ⟨z, fun _ => ⟨hzW, hz.symm⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose mid hmid using hex
  have hnat : (pairSetMidZ490 W V).card ≤ (V ×ˢ midSet493 W V).card := by
    apply Finset.card_le_card_of_injOn (f := fun p => (p.1, mid p))
    · intro p hp
      have hp1 : p.1 ∈ V := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hpmid := hmid p hp
      have hpmem : mid p ∈ midSet493 W V := by
        rw [midSet493, Finset.mem_filter]
        exact ⟨hpmid.1, p.1, hp1,
          p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, hpmid.2⟩
      exact Finset.mem_product.mpr ⟨hp1, hpmem⟩
    · intro p hp q hq hpq
      dsimp only at hpq
      rw [Prod.mk.injEq] at hpq
      obtain ⟨hp1, hmidpq⟩ := hpq
      have hpsum := (hmid p hp).2
      have hqsum := (hmid q hq).2
      have hp2 : p.2 = q.2 := by
        have h : p.1 + p.2 = q.1 + q.2 := by rw [hpsum, hqsum, hmidpq]
        rw [hp1] at h
        exact add_left_cancel_iff.mp h
      exact Prod.ext hp1 hp2
  unfold pairCountZ490
  have hcast : ((pairSetMidZ490 W V).card : ℝ) ≤ ((V ×ˢ midSet493 W V).card : ℝ) := by
    exact_mod_cast hnat
  rw [Finset.card_product] at hcast
  push_cast at hcast
  exact hcast

/-- **A violator forces `R < |W|`**: `R·|V| ≤ R·pairSet < pairCount
≤ |V|·|midSet| ≤ |V|·|W|`, and `|V| > 0`.  For `W = t + Q` this is
the necessary condition `R < |t+Q|` quantified in §6 — the distinct
violator midpoints already exceed `R`, but there are at most `|Q|` of
them, so this alone never discharges `EquidZMod490`. -/
theorem lt_card_of_violator_mid493 {N : ℕ} [NeZero N] {S W V : Finset (ZMod N)}
    (hVS : V ⊆ S) (hVne : V.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hviol : R * pairSet241c S V < pairCountZ490 W V) :
    R < (W.card : ℝ) := by
  have hdiag : (V.card : ℝ) ≤ pairSet241c S V :=
    Sub241cPairstep.card_le_pairSet241c hVS
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hVne
  have hmidle : ((midSet493 W V).card : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast Finset.card_le_card midSet493_subset
  have hlt : R * (V.card : ℝ) < (V.card : ℝ) * (W.card : ℝ) := by
    calc R * (V.card : ℝ) ≤ R * pairSet241c S V :=
          mul_le_mul_of_nonneg_left hdiag hR
      _ < pairCountZ490 W V := hviol
      _ ≤ (V.card : ℝ) * ((midSet493 W V).card : ℝ) :=
          pairCountZ490_le_card_mul_midSet493
      _ ≤ (V.card : ℝ) * (W.card : ℝ) :=
          mul_le_mul_of_nonneg_left hmidle hVpos.le
  have h' : (V.card : ℝ) * R < (V.card : ℝ) * (W.card : ℝ) := by
    rwa [mul_comm R] at hlt
  exact lt_of_mul_lt_mul_left h' hVpos.le

/-! ## §3. `StepPullback493`: midpoint-preserving maps and AP transfer -/

/-- **A pullback step** from a terminal configuration `T` to `B`:
a map `ψ : T → B` (as a function on the ambient groups) that is
injective on `T` and preserves midpoint relations
(`x+y = z+z ↦ ψx+ψy = ψz+ψz`).  This is the data `nextPack267`
(Sub312) constructs internally (its `invPt`) but its statement
forgets; `Pullback493` (§4) asks KM to return it. -/
def StepPullback493 {s r : ℕ} (B : Finset (Fin r → ℤ)) (T : Finset (Fin s → ℤ))
    (ψ : (Fin s → ℤ) → (Fin r → ℤ)) : Prop :=
  (∀ x ∈ T, ψ x ∈ B) ∧ Set.InjOn ψ ↑T ∧
    ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + y = z + z → ψ x + ψ y = ψ z + ψ z

theorem stepPullback493_refl {s : ℕ} (B : Finset (Fin s → ℤ)) :
    StepPullback493 B B id := by
  refine ⟨fun x hx => hx, Set.injOn_id _, fun x _ y _ z _ h => h⟩

theorem stepPullback493_trans {s r q : ℕ} {B : Finset (Fin r → ℤ)}
    {T : Finset (Fin s → ℤ)} {U : Finset (Fin q → ℤ)}
    {ψ : (Fin s → ℤ) → (Fin r → ℤ)} {θ : (Fin q → ℤ) → (Fin s → ℤ)}
    (h1 : StepPullback493 B T ψ) (h2 : StepPullback493 T U θ) :
    StepPullback493 B U (ψ ∘ θ) := by
  obtain ⟨hmem1, hinj1, hmid1⟩ := h1
  obtain ⟨hmem2, hinj2, hmid2⟩ := h2
  refine ⟨fun x hx => hmem1 (θ x) (hmem2 x hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hinj2 hx hy (hinj1 (Finset.mem_coe.mpr (hmem2 x (Finset.mem_coe.mp hx)))
      (Finset.mem_coe.mpr (hmem2 y (Finset.mem_coe.mp hy))) hxy)
  · intro x hx y hy z hz hsum
    exact hmid1 (θ x) (hmem2 x hx) (θ y) (hmem2 y hy) (θ z) (hmem2 z hz)
      (hmid2 x hx y hy z hz hsum)

/-- **APs pull back along a pullback step**: a length-`L` AP
(`L ≥ 2`, nonzero step) in `T` maps to a length-`L` AP in `B` with
nonzero step.  Proof as Sub535 `exists_intAP_of_zmodAP492`: midpoint
relations `yᵢ + yⱼ = 2yₖ` (`i+j = 2k`) force `yⱼ = y₀ + j•(y₁-y₀)`. -/
theorem exists_AP_of_stepPullback493 {s r : ℕ} {B : Finset (Fin r → ℤ)}
    {T : Finset (Fin s → ℤ)} {ψ : (Fin s → ℤ) → (Fin r → ℤ)}
    (hψ : StepPullback493 B T ψ) {x0 step : Fin s → ℤ} (hstep : step ≠ 0)
    {L : ℕ} (hL2 : 2 ≤ L) (hAP : ∀ j < L, x0 + j • step ∈ T) :
    ∃ y0 sstep : Fin r → ℤ, sstep ≠ 0 ∧ ∀ j < L, y0 + j • sstep ∈ B := by
  obtain ⟨hmem, hinj, hmid⟩ := hψ
  set y : ℕ → (Fin r → ℤ) := fun j => ψ (x0 + j • step) with hydef
  have hrel : ∀ {i j k : ℕ}, i < L → j < L → k < L → i + j = 2 * k →
      y i + y j = y k + y k := by
    intro i j k hi hj hk hijk
    have hsum : (x0 + i • step) + (x0 + j • step)
        = (x0 + k • step) + (x0 + k • step) := by
      have e1 : (x0 + i • step) + (x0 + j • step)
          = (x0 + x0) + (i + j) • step := by
        rw [add_nsmul]; abel
      have e2 : (x0 + k • step) + (x0 + k • step)
          = (x0 + x0) + (2 * k) • step := by
        have h2k : (2 * k) • step = k • step + k • step := by
          rw [← add_nsmul]; congr 1; ring
        rw [h2k]; abel
      rw [e1, e2, hijk]
    exact hmid _ (hAP i hi) _ (hAP j hj) _ (hAP k hk) hsum
  set dstep : Fin r → ℤ := y 1 - y 0 with hddef
  have hdne : dstep ≠ 0 := by
    intro hd
    have hy10 : y 1 = y 0 := by
      have h := hd
      rw [hddef, sub_eq_zero] at h
      exact h
    have hEq : ψ (x0 + 1 • step) = ψ (x0 + 0 • step) := by
      have h1 : y 1 = ψ (x0 + 1 • step) := rfl
      have h0 : y 0 = ψ (x0 + 0 • step) := rfl
      rw [← h1, ← h0]; exact hy10
    have hpts : x0 + 1 • step = x0 + 0 • step :=
      hinj (Finset.mem_coe.mpr (hAP 1 hL2))
        (Finset.mem_coe.mpr (by simpa using hAP 0 (by omega))) hEq
    simp only [one_nsmul, zero_nsmul, add_zero] at hpts
    have hstep0 : step = 0 := by
      calc step = (x0 + step) - x0 := by simp
        _ = 0 := by rw [hpts]; simp
    exact hstep hstep0
  have hAPy : ∀ j < L, y j = y 0 + j • dstep := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      by_cases hj1 : j = 1
      · subst hj1
        rw [hddef, one_nsmul]
        abel
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hj' : j' < L := by omega
        have hj'1 : j' + 1 < L := by omega
        have h1 := ih j' (by omega) hj'
        have h2 := ih (j' + 1) (by omega) hj'1
        have hr := hrel hj' hj (by omega) (by ring)
        rw [h1, h2] at hr
        have hgoal : y (j' + 2) = y 0 + (j' + 2) • dstep := by
          calc y (j' + 2)
              = (y 0 + (j' + 1) • dstep + (y 0 + (j' + 1) • dstep)) - (y 0 + j' • dstep) := by
                rw [← hr]; abel
            _ = y 0 + (j' + 2) • dstep := by
                simp only [show (j' + 2 : ℕ) = (j' + 1) + 1 from rfl, add_nsmul, one_nsmul]
                abel
        exact hgoal
  refine ⟨y 0, dstep, hdne, fun j hj => ?_⟩
  have hmemj : y j ∈ B := hmem _ (hAP j hj)
  rwa [hAPy j hj] at hmemj

/-! ## §4. `Pullback493` interface and the reduction theorem -/

/-- The Meshalkin density `ε493 kf = 1/(16·kf·log(2kf))` of Sub535
(`holes_count_lt492`): holes of density `≤ ε` satisfy the Meshalkin
hypothesis `holes·(2kf) < |P|` for `kf ≥ 2`. -/
noncomputable def epsilon493 (kf : ℕ) : ℝ :=
  1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))

theorem epsilon493_pos493 {kf : ℕ} (hk : 2 ≤ kf) : 0 < epsilon493 kf := by
  have hkR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hlog : (0 : ℝ) < Real.log (2 * (kf : ℝ)) :=
    lt_trans (by norm_num) (Sub535Dens490km.one_lt_log492 hk)
  unfold epsilon493
  positivity

theorem epsilon493_lt_one493 {kf : ℕ} (hk : 2 ≤ kf) : epsilon493 kf < 1 := by
  have hkR : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk
  have hlog := Sub535Dens490km.one_lt_log492 hk
  have hden : (32 : ℝ) ≤ 16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)) := by
    calc (32 : ℝ) = (16 * 2) * 1 := by norm_num
      _ ≤ (16 * (kf : ℝ)) * Real.log (2 * (kf : ℝ)) :=
          mul_le_mul (by linarith) hlog.le (by norm_num) (by linarith)
      _ = 16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)) := by ring
  unfold epsilon493
  rw [div_lt_one (by linarith : (0 : ℝ) < 16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))]
  linarith

/-- **`Pullback493` (the named missing interface).** For a configuration
`B ⊆ (Fin r0 → ℤ)` (in the application, the Fin-1 image of a violator
preimage `Ã`) and the `km_dichotomy492` dense-branch numerics
(density `≥ 1-ε`, size loss `2^{-(j·B407·(d0+2)^11)}`, step bound
`j ≤ Cstep265·d0`, `midCount T ≤ midCount B`), there is a pullback
step `ψ : T → B` (`StepPullback493`) **and** a length-`2kf` AP with
nonzero step in `T`.

This is the statement that the KM iteration, reproved through
`nice_to_box` (Sub406) / `arbitrary_box_step407` (Sub411) retaining
the `nextPack267` labelling map at every packaging step **and**
supplying the Meshalkin AP family in the terminal box, would give.
As quantified over the numeric conclusions alone it is *stronger*
than the provenance form (it must also cover the side-length case
of the terminal box); `km_dichotomy492` as stated returns only the
numerics, so this is not discharged here — see the `.md`. -/
def Pullback493 {kf r0 : ℕ} (B : Finset (Fin r0 → ℤ)) (ε d0 : ℝ) : Prop :=
  ∀ {s : ℕ} (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ)) (j : ℕ),
    T ⊆ box261 Ms →
    1 - ε ≤ density261 T (box261 Ms) →
    (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (B.card : ℝ) ≤ (T.card : ℝ) →
    midCount261 T ≤ midCount261 B →
    (j : ℝ) ≤ Cstep265 * d0 →
    (∃ ψ : (Fin s → ℤ) → (Fin r0 → ℤ), StepPullback493 B T ψ) ∧
      ∃ x0 step : Fin s → ℤ, step ≠ 0 ∧ ∀ jj < 2 * kf, x0 + jj • step ∈ T

/-- **The many-triples budget in exponential form**: if
`J(d0+2)^12 · log 2 ≤ ER` then `2^{J(d0+2)^12} ≤ exp ER`. -/
theorem two_pow_le_exp_of_manyBudget493 {E ER : ℝ}
    (h : E * Real.log 2 ≤ ER) : (2 : ℝ) ^ E ≤ Real.exp ER := by
  have e : (2 : ℝ) ^ E = Real.exp (E * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [e]
  exact Real.exp_le_exp.mpr h

/-- **Reduction theorem (main).** At a produced tuple with a Sub523
cover datum, assume:
(i) a uniform many-triples budget: for the uniform density exponent
`d0u`, `J407 B407 · (d0u+2)^12 · log 2 ≤ ER`;
(ii) for every piece `V_{t,p}`, a Fin-1 box/density datum for its
preimage `Ã` at some `d0 ≤ d0u` together with `Pullback493`.
Then `EquidZMod490` holds at `R = exp ER`.
Dense branch of `km_dichotomy492` ⇒ AP in `T` ⇒ (`StepPullback493`)
AP in the Fin-1 image of `Ã` ⇒ ℤ AP in `Ã ⊆ X''` ⇒ evens
(`no_fullAP_produced489`).  Many branch ⇒
`pairSet ≥ c0|Ã|²` and `2^{J(d0+2)^12} ≤ exp ER`, so
`pairCount ≤ |Ã|² ≤ R·pairSet`. -/
theorem equidZMod490_of_pullback493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {dtup : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp dtup f)
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {Tc : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (_hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L Tc pieceOf coordOf)
    {d0u ER : ℝ} (_hd0u : 0 ≤ d0u)
    (hERmany : (J407 B407) * (d0u + 2) ^ 12 * Real.log 2 ≤ ER)
    (hboxdens : ∀ (V : Finset (ZMod N)), V ⊆ Xpp.image f → ∀ t ∈ Tc,
      ∀ p : Fin (Γ.card + 1) → ℤ,
      ∃ (Ns0 : Fin 1 → ℕ) (d0 : ℝ), 0 ≤ d0 ∧ d0 ≤ d0u ∧
        ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
          intEmb493) ⊆ box261 Ns0 ∧
        (2 : ℝ) ^ (-d0) ≤ density261
          ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (box261 Ns0) ∧
        Pullback493 (B := (preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (kf := kf) (epsilon493 kf) d0) :
    EquidZMod490 (S := Xpp.image f) (T := Tc) (c := c) (L := L)
      (pieceOf := pieceOf) (coordOf := coordOf) (R := Real.exp ER) := by
  classical
  intro V hV t ht p
  set Vtp : Finset (ZMod N) :=
    V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p) with hVtpdef
  set Atil : Finset ℤ := preimage493 Xpp f Vtp with hAtildef
  set B1 : Finset (Fin 1 → ℤ) := Atil.image intEmb493 with hB1def
  have hVtpS : Vtp ⊆ Xpp.image f :=
    (Finset.filter_subset _ _).trans hV
  have hcardB1 : B1.card = Vtp.card := by
    rw [hB1def, card_image_intEmb493]
    exact card_preimage493 hf hVtpS
  have hmidle : ((midCount261 B1 : ℕ) : ℝ) ≤ pairSet241c (Xpp.image f) Vtp :=
    midCountInt_le_pairSet493 hf hVtpS
  obtain ⟨Ns0, d0, hd0, hd0le, hBsub, hdensB, hPull⟩ := hboxdens V hV t ht p
  have hkf2 : 2 ≤ kf := by omega
  have hc0pos : (0 : ℝ) < (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rcases km_dichotomy492_spec493 (A0 := B1) (Ns0 := Ns0) (ε := epsilon493 kf)
      hd0 hBsub hdensB (by norm_num) (epsilon493_pos493 hkf2)
      (epsilon493_lt_one493 hkf2) with hmany | hdense
  · -- Many-triples branch.
    have hJnn : (0 : ℝ) ≤ J407 B407 :=
      (Sub410Iteration.J407_pos Sub412KMFinal.B407_nonneg412).le
    have hexple : (J407 B407) * (d0 + 2) ^ 12 ≤ (J407 B407) * (d0u + 2) ^ 12 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 12) hJnn
    have hexpER : (J407 B407) * (d0 + 2) ^ 12 * Real.log 2 ≤ ER :=
      le_trans (mul_le_mul_of_nonneg_right hexple
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) hERmany
    have hRge : (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) ≤ Real.exp ER :=
      two_pow_le_exp_of_manyBudget493 hexpER
    have hc0inv : (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) *
        (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    have hmanype : (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2 ≤
        pairSet241c (Xpp.image f) Vtp := by
      calc (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2
          = (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (B1.card : ℝ) ^ 2 := by
            rw [hcardB1]
        _ ≤ ((midCount261 B1 : ℕ) : ℝ) := hmany
        _ ≤ pairSet241c (Xpp.image f) Vtp := hmidle
    calc pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) Vtp
        ≤ (Vtp.card : ℝ) ^ 2 := pairCountZ490_le_card_sq493
      _ = ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2) *
            (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12) := by
          rw [show ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (Vtp.card : ℝ) ^ 2) *
                (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12)
              = (Vtp.card : ℝ) ^ 2 *
                ((2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) *
                  (2 : ℝ) ^ ((J407 B407) * (d0 + 2) ^ 12)) from by ring,
            hc0inv, mul_one]
      _ ≤ pairSet241c (Xpp.image f) Vtp * Real.exp ER :=
          mul_le_mul hmanype hRge (Real.rpow_nonneg (by norm_num) _)
            (Sub523Cover.pairSet241c_nonneg490 _ _)
      _ = Real.exp ER * pairSet241c (Xpp.image f) Vtp := by ring
  · -- Dense branch: pullback + AP transfer + evens.
    obtain ⟨j, s, Ms, Tt, hTsub, hdensT, hsizeT, _hrankT, hmidT, hjT⟩ := hdense
    obtain ⟨⟨ψ, hψ⟩, x0, step, hstep, hAPt⟩ :=
      hPull Ms Tt j hTsub hdensT hsizeT (by exact_mod_cast hmidT) hjT
    obtain ⟨y0, sstep, hsstep, hAPB⟩ :=
      exists_AP_of_stepPullback493 hψ hstep (by omega) hAPt
    -- Convert the Fin-1 AP in B1 to a ℤ AP in Atil ⊆ Xpp.
    have hy0mem : y0 ∈ B1 := by
      have h := hAPB 0 (by omega)
      simp only [zero_nsmul, add_zero] at h
      exact h
    obtain ⟨a0, ha0A, hy0eq⟩ := Finset.mem_image.mp hy0mem
    have hy00 : y0 0 = a0 := (congrFun hy0eq 0).symm
    have hsstep0 : sstep 0 ≠ 0 := by
      intro hd0v
      apply hsstep
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [Pi.zero_apply]
      exact hd0v
    have hfullXpp : ∀ j : ℕ, j ≤ 2 * kf - 1 →
        a0 + (j : ℤ) * sstep 0 ∈ Xpp := by
      intro j hj
      have hjL : j < 2 * kf := by omega
      have hmem := hAPB j hjL
      obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp hmem
      have haX : a ∈ Xpp := preimage493_subset haA
      have hval : a = a0 + (j : ℤ) * sstep 0 := by
        have h0 := congrFun haeq 0
        simp only [Pi.add_apply, nsmul_eq_mul] at h0
        rw [hy00] at h0
        exact h0
      rw [← hval]
      exact haX
    exact False.elim (no_fullAP_produced493 hprod hsstep0
      (show 2 * kf ≤ (2 * kf - 1) + 2 by omega) hfullXpp)

/-! ## §5. Numerics: `J407 B407` is huge, the many-triples branch is insufficient in range -/

/-- The KM exponent coefficient `J493 = J407 B407` (Sub410/Sub411). -/
noncomputable def J493 : ℝ := J407 B407

theorem log_two_ge493 : (0.69 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

theorem Cstep_ge493 : (700 : ℝ) ≤ Cstep265 := by
  have hlogupper : Real.log (1 + 1 / 1024) ≤ (1 : ℝ) / 1024 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 1024 by norm_num)
    have e : (1 + 1 / 1024 : ℝ) - 1 = 1 / 1024 := by norm_num
    rw [e] at h
    exact h
  have hpos : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
    Real.log_pos (by norm_num)
  unfold Cstep265
  rw [le_div_iff₀ hpos]
  calc (700 : ℝ) * Real.log (1 + 1 / 1024) ≤ 700 * (1 / 1024) :=
        mul_le_mul_of_nonneg_left hlogupper (by norm_num)
    _ ≤ Real.log 2 := by linarith [log_two_ge493]

theorem K63_ge493 : (10 ^ 26 : ℝ) ≤ (K63_278 : ℝ) := by
  exact_mod_cast (show 10 ^ 26 ≤ K63_278 by decide)

theorem Acoef_ge493 : (10 ^ 28 : ℝ) ≤ Acoef272 K63_278 := by
  have hmul : (700 : ℝ) * (10 ^ 26 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_le_mul Cstep_ge493 K63_ge493 (by positivity) (by linarith [Cstep_ge493])
  have e : (700 : ℝ) * (10 ^ 26 : ℝ) = 7 * (10 : ℝ) ^ 28 := by norm_num
  unfold Acoef272
  linarith [hmul]

theorem Lb_ge493 : (10 ^ 28 : ℝ) ≤ Lb272 K63_278 := by
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Lb272
  rw [le_div_iff₀ hlogpos]
  calc (10 ^ 28 : ℝ) * Real.log 2 ≤ (10 ^ 28 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left Sub523Cover.log_two_le_one490 (by norm_num)
    _ ≤ Acoef272 K63_278 + 9 := by linarith [Acoef_ge493]

theorem localCoeff_ge493 : 5 * (10 ^ 28 : ℝ) ≤ localCoeff := by
  rw [localCoeff_eq]
  linarith [Lb_ge493]

theorem B407_ge493 : (10 ^ 80 : ℝ) ≤ B407 := by
  have hA := Acoef_ge493
  have hL := Lb_ge493
  have hA0 : (0 : ℝ) ≤ Acoef272 K63_278 := by linarith
  have hL0 : (0 : ℝ) ≤ Lb272 K63_278 := by linarith
  have hLc0 : (0 : ℝ) ≤ localCoeff := by linarith [localCoeff_ge493]
  have ht2 : (10 ^ 80 : ℝ) ≤
      Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278 := by
    have step1 : (2 * (10 ^ 28 : ℝ)) * (10 ^ 28 : ℝ) ≤
        (38 + 2 * Lb272 K63_278) * Lb272 K63_278 :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    calc (10 ^ 80 : ℝ) ≤ (10 ^ 28 : ℝ) * ((2 * (10 ^ 28 : ℝ)) * (10 ^ 28 : ℝ)) := by
          norm_num
      _ ≤ Acoef272 K63_278 * ((38 + 2 * Lb272 K63_278) * Lb272 K63_278) :=
          mul_le_mul hA step1 (by positivity) hA0
      _ = Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278 := by ring
  have ht1nn : (0 : ℝ) ≤
      2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) :=
    mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith)
  have ht3nn : (0 : ℝ) ≤
      localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) :=
    mul_nonneg hLc0 (by linarith [Nat.cast_nonneg (α := ℝ) K63_278])
  unfold B407
  linarith [ht2, ht1nn, ht3nn]

theorem J493_ge493 : (10 ^ 83 : ℝ) ≤ J493 := by
  have hmul : (1401 : ℝ) * (10 ^ 80 : ℝ) ≤ (2 * Cstep265 + 1) * B407 :=
    mul_le_mul (by linarith [Cstep_ge493]) B407_ge493 (by norm_num)
      (by linarith [Cstep_ge493])
  have e : (10 ^ 83 : ℝ) ≤ 1401 * (10 : ℝ) ^ 80 := by norm_num
  unfold J493 J407
  linarith [hmul]

theorem J493_pos493 : (0 : ℝ) < J493 := by linarith [J493_ge493]

/-- **Exponent lower bound (density-free)**: for every `d0 ≥ 0`,
`J493·(d0+2)^12·log 2 ≥ 10^86`. -/
theorem manyExponent_ge493 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (10 ^ 86 : ℝ) ≤ J493 * (d0 + 2) ^ 12 * Real.log 2 := by
  have hpow : (4096 : ℝ) ≤ (d0 + 2) ^ 12 := by
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (d0 + 2) ^ 12 := pow_le_pow_left₀ (by norm_num) (by linarith) 12
  have hprod : (10 ^ 83 : ℝ) * 4096 ≤ J493 * (d0 + 2) ^ 12 :=
    mul_le_mul J493_ge493 hpow (by norm_num) (by linarith [J493_ge493])
  calc (10 ^ 86 : ℝ) ≤ ((10 ^ 83 : ℝ) * 4096) * (0.69 : ℝ) := by norm_num
    _ ≤ (J493 * (d0 + 2) ^ 12) * Real.log 2 :=
        mul_le_mul hprod log_two_ge493 (by norm_num)
          (mul_nonneg (by linarith [J493_ge493]) (pow_nonneg (by linarith) 12))
    _ = J493 * (d0 + 2) ^ 12 * Real.log 2 := rfl

/-- **Budget deficit**: for `kf ≤ 10^80` (in particular the whole
`10^12 ≤ kf ≤ 10^80` produced range), the many-triples exponent
exceeds the total Sub523 budget `363·kf + log 8` for every `d0 ≥ 0`.
So branch (i) of `km_dichotomy492` cannot, by itself, supply a
budget-feasible `R` in this range; the dense branch/pullback is
load-bearing. -/
theorem manyExponent_gt_budget493 {kf : ℕ} {d0 : ℝ}
    (hkf : kf ≤ 10 ^ 80) (hd0 : 0 ≤ d0) :
    363 * (kf : ℝ) + Real.log 8 < J493 * (d0 + 2) ^ 12 * Real.log 2 := by
  have hkfR : (kf : ℝ) ≤ (10 : ℝ) ^ 80 := by exact_mod_cast hkf
  have hlog8 : Real.log 8 ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hnum : (363 : ℝ) * (10 : ℝ) ^ 80 + 7 < (10 : ℝ) ^ 86 := by norm_num
  have hexp := manyExponent_ge493 hd0
  linarith

/-! ## §6. Coordinate density of a piece in its signed GAP box -/

theorem signedBox_card493 {d : ℕ} {L : Fin d → ℕ} (hL : ∀ i, 0 < L i) :
    (signedBox490 L).card = ∏ i, (2 * L i - 1) := by
  unfold signedBox490
  rw [Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  have hi := hL i
  rw [Int.card_Icc]
  omega

theorem prod_signed_le493 {d : ℕ} {L : Fin d → ℕ} :
    (∏ i, (2 * L i - 1)) ≤ 2 ^ d * ∏ i, L i := by
  calc (∏ i, (2 * L i - 1)) ≤ ∏ i, (2 * L i) := by
          apply Finset.prod_le_prod
          intro i _
          omega
    _ = 2 ^ d * ∏ i, L i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]

theorem coordSet_card493 {N d : ℕ} [NeZero N] {c : Fin d → ZMod N}
    {L : Fin d → ℕ} {coordOf : ZMod N → Fin d → ℤ} {t : ZMod N}
    {V : Finset (ZMod N)}
    (hrep : ∀ a ∈ V, coordOf a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coordOf a)) :
    (V.image coordOf).card = V.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha2 := (hrep a ha).2
  have hb2 := (hrep b hb).2
  rw [hab] at ha2
  exact ha2.trans hb2.symm

/-- **Coordinate density**: the coord image of a piece has density
`|V| / ∏ᵢ(2Lᵢ-1)` in the signed box, hence
`≥ |V| / (2^d · |P|)` where `P = gapSet262 0 c L` is proper
(`|P| = ∏Lᵢ`, Sub285 `card_gapSet262`).  The ℤ-coord denominator is
the *signed* box `∏(2Lᵢ-1)`; the ZMod image `gapBoxZ490` can only be
smaller, so `|Ã|/|gapBoxZ490|` would overstate the density. -/
theorem coord_density493 {N d : ℕ} [NeZero N] {c : Fin d → ZMod N}
    {L : Fin d → ℕ} (hL : ∀ i, 0 < L i) {coordOf : ZMod N → Fin d → ℤ}
    {t : ZMod N} {V : Finset (ZMod N)}
    (hrep : ∀ a ∈ V, coordOf a ∈ signedBox490 L
      ∧ a = t + gapEvalZ490 c (coordOf a))
    {P : Finset (ZMod N)} (hP : P = gapSet262 0 c L)
    (hproper : IsProperGap262 0 c L) :
    (V.card : ℝ) / (((2 ^ d : ℕ) : ℝ) * (P.card : ℝ)) ≤
      ((V.image coordOf).card : ℝ) / ((signedBox490 L).card : ℝ) := by
  rw [coordSet_card493 hrep, signedBox_card493 hL]
  have hPcard : P.card = ∏ i, L i := by
    rw [hP]; exact Sub285Km7.card_gapSet262 hproper
  rw [hPcard]
  have hle : (∏ i, (2 * L i - 1)) ≤ 2 ^ d * ∏ i, L i := prod_signed_le493
  have hpos : (0 : ℝ) < ((∏ i, (2 * L i - 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => by have := hL i; omega)
  have hbigpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) * ((∏ i, L i : ℕ) : ℝ) := by
    have h1 : 0 < ∏ i, L i := Finset.prod_pos (fun i _ => hL i)
    have h2 : 0 < 2 ^ d * ∏ i, L i := Nat.mul_pos (pow_pos (by norm_num) _) h1
    exact_mod_cast h2
  rw [div_le_div_iff₀ hbigpos hpos]
  have hleR : (((∏ i, (2 * L i - 1)) : ℕ) : ℝ) ≤
      (((2 ^ d * ∏ i, L i : ℕ)) : ℝ) := by exact_mod_cast hle
  push_cast at hleR ⊢
  exact mul_le_mul_of_nonneg_left hleR (Nat.cast_nonneg _)

/-- The signed box has at most `2^d · N` coordinate points: this is
the worst-case denominator for the piece density (`|Ã| = 1` gives
`d0 = log₂|signedBox|`), so `d0 ≤ d + log₂ N` from this bound alone,
with no in-tree upper bound on `log N` in terms of `kf` for pieces. -/
theorem signedBox_card_le493 {N d : ℕ} [NeZero N] {c : Fin d → ZMod N}
    {L : Fin d → ℕ} (hL : ∀ i, 0 < L i)
    {P : Finset (ZMod N)} (hP : P = gapSet262 0 c L)
    (hproper : IsProperGap262 0 c L) :
    (signedBox490 L).card ≤ 2 ^ d * N := by
  rw [signedBox_card493 hL]
  have hPcard : P.card = ∏ i, L i := by
    rw [hP]; exact Sub285Km7.card_gapSet262 hproper
  have hPN : P.card ≤ N := by
    have h := Finset.card_le_univ P
    rwa [ZMod.card N] at h
  calc (∏ i, (2 * L i - 1)) ≤ 2 ^ d * ∏ i, L i := prod_signed_le493
    _ = 2 ^ d * P.card := by rw [hPcard]
    _ ≤ 2 ^ d * N := Nat.mul_le_mul (le_refl _) hPN

theorem card_translate_gapBoxZ_le493 {N d : ℕ} [NeZero N]
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {t : ZMod N} :
    (translateBoxZ490 t (gapBoxZ490 c L)).card ≤ (signedBox490 L).card := by
  unfold translateBoxZ490 gapBoxZ490
  exact (Finset.card_image_of_injective _
    (fun a b hab => by simpa using hab)).le.trans Finset.card_image_le

/-- Violator form with the signed box: `R < |signedBox|` (from
`lt_card_of_violator_mid493` and `|t + Q| ≤ |signedBox|`). -/
theorem lt_signedBox_of_violator493 {N d : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {c : Fin d → ZMod N} {L : Fin d → ℕ} {t : ZMod N} {V : Finset (ZMod N)}
    (hVS : V ⊆ S) (hVne : V.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hviol : R * pairSet241c S V <
      pairCountZ490 (translateBoxZ490 t (gapBoxZ490 c L)) V) :
    R < ((signedBox490 L).card : ℝ) :=
  lt_of_lt_of_le (lt_card_of_violator_mid493 hVS hVne hR hviol)
    (by exact_mod_cast card_translate_gapBoxZ_le493)

/-! ## §7. Fibre uniformity modulo `Pullback493` (Sub523 assembly) -/

/-- **Fibre uniformity at a produced tuple modulo `Pullback493`**:
with the Sub523 cover datum, the many-triples budget (as in
`equidZMod490_of_pullback493`), the uniform box/density/pullback
hypotheses, and the log-budget
`dim·log2 + ET490 + ER ≤ 363·kf + log 8`, we get
`FibreUniformInt255 Xpp f (8·exp(363·kf))` via Sub523
`fibreUniformInt_of_cover490` at `R = exp ER`. -/
theorem fibreUniformInt_of_pullback493 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {dtup : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp dtup f)
    (hf : IsAddFreimanIso 2 (↑Xpp : Set ℤ) (↑(Xpp.image f) : Set (ZMod N)) f)
    (hkf12 : 10 ^ 12 ≤ kf)
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {P : Finset (ZMod N)}
    {c : Fin (Γ.card + 1) → ZMod N} {L : Fin (Γ.card + 1) → ℕ}
    {Tc : Finset (ZMod N)} {pieceOf : ZMod N → ZMod N}
    {coordOf : ZMod N → Fin (Γ.card + 1) → ℤ}
    (hcover : CoverDatum490 (kf := kf) (S := Xpp.image f)
      Γ ρ P c L Tc pieceOf coordOf)
    {d0u ER : ℝ} (_hd0u : 0 ≤ d0u)
    (hERmany : (J407 B407) * (d0u + 2) ^ 12 * Real.log 2 ≤ ER)
    (hbudget : (((Γ.card + 1 : ℕ)) : ℝ) * Real.log 2 + ET490 Γ.card + ER
      ≤ 363 * (kf : ℝ) + Real.log 8)
    (hboxdens : ∀ (V : Finset (ZMod N)), V ⊆ Xpp.image f → ∀ t ∈ Tc,
      ∀ p : Fin (Γ.card + 1) → ℤ,
      ∃ (Ns0 : Fin 1 → ℕ) (d0 : ℝ), 0 ≤ d0 ∧ d0 ≤ d0u ∧
        ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
          intEmb493) ⊆ box261 Ns0 ∧
        (2 : ℝ) ^ (-d0) ≤ density261
          ((preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (box261 Ns0) ∧
        Pullback493 (B := (preimage493 Xpp f
            (V.filter (fun a => pieceOf a = t ∧ parityVecZ490 coordOf a = p))).image
            intEmb493) (kf := kf) (epsilon493 kf) d0) :
    Sub255FibreUniform.FibreUniformInt255 Xpp f
      (8 * Real.exp (363 * (kf : ℝ))) :=
  Sub523Cover.fibreUniformInt_of_cover490 hprod hcover
    (Real.exp_pos ER).le le_rfl hbudget
    (equidZMod490_of_pullback493 hprod hf hkf12 hcover _hd0u hERmany hboxdens)

end Erdos787Analytic.Sub539Equid

#print axioms Erdos787Analytic.Sub539Equid.midCountInt_le_pairSet493
#print axioms Erdos787Analytic.Sub539Equid.pairCount_le_of_card_le493
#print axioms Erdos787Analytic.Sub539Equid.lt_signedBox_of_violator493
#print axioms Erdos787Analytic.Sub539Equid.exists_AP_of_stepPullback493
#print axioms Erdos787Analytic.Sub539Equid.equidZMod490_of_pullback493
#print axioms Erdos787Analytic.Sub539Equid.manyExponent_ge493
#print axioms Erdos787Analytic.Sub539Equid.manyExponent_gt_budget493
#print axioms Erdos787Analytic.Sub539Equid.coord_density493
#print axioms Erdos787Analytic.Sub539Equid.signedBox_card_le493
#print axioms Erdos787Analytic.Sub539Equid.fibreUniformInt_of_pullback493
