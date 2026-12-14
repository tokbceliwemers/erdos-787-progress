import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub410Iteration
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.Sub535Dens490km

/-!
# Sub493 — Freiman pullback retained through the KM density increment

Scratch only: `C:\Temp\opencode\sub493_pull.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub541Pull`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub493_pull.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## What is proved

* `PullData T A φ`: `φ` maps `T` into `A`, is injective on `T`, and
  **forwards** midpoint relations (`u+v=w+w → φu+φv=φw+φw`). APs pull
  back along such a `φ` (`PullData.exists_AP`); `PullData`s compose.
* `nextPack_pull267`: strengthened form of Sub312 `nextPack267`
  (the packaging inside Sub406 `nice_to_box`, line 121) retaining the
  labelling-preimage inverse `invPt` and its two key properties:
  `modMap (φx) = ψx` on `T`, and Freiman reflection of `ψ`-sums to
  `φ`-sums. The original `nextPack267` proof (Sub312Bridges:216-329)
  already constructs `invPt` internally and then forgets it.
* `nice_to_box_pull`: Sub406 `nice_to_box` (line 61) with **identical**
  constants — gain `(1+1/32)`, rank `(s:ℝ) ≤ r + K63_278*(d0+2)^8`,
  size `2^(-loss d0 r)*|A| ≤ |T|`, `midCount261 T ≤ midCount261 A` —
  plus `PullData T A φ`.
* **Iff is false in general** (see `.md`): the reverse implication
  `φu+φv=φw+φw → u+v=w+w` would require the labelling map `ψ` to be
  injective on pair-sums over the box; properness (`IsProperProg262`)
  only gives injectivity of `ψ` itself. Explicit `Fin 1` counterexample
  (§4): data satisfying every hypothesis of `nextPack_pull267` for
  which the canonical `T = {p1,p2,p5}`, `A = {p(-1),p0,p1}` admits
  **no** midpoint-reflecting `φ` at all (`no_iff493`), and the sum
  injectivity fails at `(p5,p2,p1)` (`sumInj_fails493`).
  `iff_of_sumInj`: under the extra datum (ψ injective on pair-sums
  over the box) the iff **does** hold.
* Meshalkin AP in a dense ℤ^s box (`exists_AP_in_dense_box`, via the
  generic `Sub535Dens490km.exists_AP_avoid492`) at the
  `ε = 1/(16k·log(2k))` scale, assuming one side `≥ 4k-2` (starts
  sub-box is then `≥` half the box); combined with the pullback:
  `exists_AP_in_A_of_dense_pull` — a length-`2k` AP in `A`.
* §5 Pure Sub406 steps with pullback: `reduced_step_pull`,
  `rank_one_step_pull` (identical constants). §6 Iteration modulo
  the interface `UniformStepPull407 B`: `iter407_pull`,
  `km_dichotomy_pull492`, `km_AP_dichotomy_pull492`
  (many-triples ∨ AP_{2k} in `A0` ∨ thin dense piece).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub281Km6 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73 Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub324PrimeSmall Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub349Ex73Adj Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub404Adjusted403 Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub369Rank2Red

namespace Erdos787Analytic.Sub541Pull

/-! ## §0. Pullback datum: forward midpoint preservation -/

/-- **Pullback datum**: `φ` sends `T` into `A`, is injective on `T`,
and forwards midpoint relations. This is exactly what an AP in `T`
needs to become an AP in `A` (`PullData.exists_AP` below). The
reverse reflection is *not* part of the datum: it is false for the
canonical KM pullback in general (§4 counterexample). -/
def PullData {s r : ℕ} (T : Finset (Fin s → ℤ)) (A : Finset (Fin r → ℤ))
    (φ : (Fin s → ℤ) → (Fin r → ℤ)) : Prop :=
  (∀ x ∈ T, φ x ∈ A) ∧
  (∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y) ∧
  (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u + v = w + w → φ u + φ v = φ w + φ w)

theorem PullData.id {s : ℕ} (A : Finset (Fin s → ℤ)) : PullData A A id :=
  ⟨fun _ hx => hx, fun _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

/-- Enlarging the target set (same ambient rank) preserves a pullback. -/
theorem PullData.mono_target {s r : ℕ} {T : Finset (Fin s → ℤ)}
    {B A : Finset (Fin r → ℤ)} {φ : (Fin s → ℤ) → (Fin r → ℤ)}
    (h : PullData T B φ) (hBA : B ⊆ A) : PullData T A φ :=
  ⟨fun x hx => hBA (h.1 x hx), h.2.1, h.2.2⟩

/-- **Pullbacks compose**: `T → B → A` gives `T → A` along `φ ∘ ψ`.
This is the retention mechanism for the `j₀`-step iteration. -/
theorem PullData.comp {s r t : ℕ} {T : Finset (Fin s → ℤ)}
    {B : Finset (Fin r → ℤ)} {A : Finset (Fin t → ℤ)}
    {ψ : (Fin s → ℤ) → (Fin r → ℤ)} {φ : (Fin r → ℤ) → (Fin t → ℤ)}
    (hψ : PullData T B ψ) (hφ : PullData B A φ) :
    PullData T A (φ ∘ ψ) := by
  refine ⟨fun x hx => hφ.1 (ψ x) (hψ.1 x hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hψ.2.1 x hx y hy (hφ.2.1 (ψ x) (hψ.1 x hx) (ψ y) (hψ.1 y hy) hxy)
  · intro u hu v hv w hw huw
    exact hφ.2.2 (ψ u) (hψ.1 u hu) (ψ v) (hψ.1 v hv) (ψ w) (hψ.1 w hw)
      (hψ.2.2 u hu v hv w hw huw)

/-- **Inverse of a Freiman image is a pullback**: if `f` is a Freiman
2-homomorphism on `B`, any choice of preimages `φ` on `B.image f`
(landing in `B`) forwards midpoints — Freiman reflection of `f`
turns a midpoint relation in the image into one in `B`. Used for the
`B.image f` steps of `reduced_step` / `rank_one_step`. -/
theorem exists_pull_of_freiman_image {r r' : ℕ} {B : Finset (Fin r → ℤ)}
    {f : (Fin r → ℤ) → (Fin r' → ℤ)} (hf : Freiman2Hom261 B f) :
    ∃ φ : (Fin r' → ℤ) → (Fin r → ℤ), PullData (B.image f) B φ ∧
      ∀ x ∈ B.image f, f (φ x) = x := by
  classical
  have hex : ∀ x ∈ B.image f, ∃ a ∈ B, f a = x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a, ha, rfl⟩
  set φ : (Fin r' → ℤ) → (Fin r → ℤ) := fun x =>
    if h : ∃ a ∈ B, f a = x then Classical.choose h else 0 with hφdef
  have hspec : ∀ x ∈ B.image f, φ x ∈ B ∧ f (φ x) = x := by
    intro x hx
    have hxx := hex x hx
    have heq : φ x = Classical.choose hxx := by
      rw [hφdef]; exact dif_pos hxx
    rw [heq]
    exact Classical.choose_spec hxx
  refine ⟨φ, ⟨fun x hx => (hspec x hx).1, ?_, ?_⟩, fun x hx => (hspec x hx).2⟩
  · intro x hx y hy hxy
    calc x = f (φ x) := (hspec x hx).2.symm
      _ = f (φ y) := by rw [hxy]
      _ = y := (hspec y hy).2
  · intro u hu v hv w hw huw
    exact hf (φ u) (hspec u hu).1 (φ v) (hspec v hv).1
      (φ w) (hspec w hw).1 (φ w) (hspec w hw).1
      (by rw [(hspec u hu).2, (hspec v hv).2, (hspec w hw).2]; exact huw)

/-! ## §1. `nextPack267` with the inverse retained -/

/-- **Packaging with pullback** (specialized `φ810 = id`, `A' = A` to
the `nice_to_box` call site): same conclusions as Sub312
`nextPack267`, plus the labelling-preimage inverse `φ = invPt` with
`PullData`-forward preservation, `ψ`-compatibility
(`modMap (φx) = ψx`), and Freiman reflection of `ψ`-sums. The proof
is `nextPack267`'s proof (Sub312Bridges:232-329) with `φ810`
specialized to `id`, keeping the `invPt` that the original forgets.
Note `hinjMod` is not needed (the original proof never uses it). -/
theorem nextPack_pull267 {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {P : Finset (∀ i, ZMod (Ns i))} {aP : ∀ i, ZMod (Ns i)}
    {cP : Fin R → (∀ i, ZMod (Ns i))} {Nlab : Fin R → ℕ}
    (hPeq : P = (box261 Nlab).image (fun x => aP + ∑ i, (x i) • cP i))
    (hinjψ : Set.InjOn (fun x : Fin R → ℤ => aP + ∑ i, (x i) • cP i)
      ↑(box261 Nlab))
    (hfreeG : Freiman2HomG262 (A.filter (fun x => modMap262 Ns x ∈ P))
      (modMap262 Ns)) :
    ∃ (T : Finset (Fin R → ℤ)) (φ : (Fin R → ℤ) → (Fin r → ℤ)),
      T ⊆ box261 Nlab ∧
      (T.card : ℝ) / ((box261 Nlab).card : ℝ)
        = (((A.image (modMap262 Ns)) ∩ P).card : ℝ) / (P.card : ℝ) ∧
      midCount261 T ≤ midCount261 A ∧
      (T.card : ℝ) = (((A.image (modMap262 Ns)) ∩ P).card : ℝ) ∧
      (∀ x ∈ T, φ x ∈ A) ∧
      (∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y) ∧
      (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u + v = w + w → φ u + φ v = φ w + φ w) ∧
      (∀ x ∈ T, modMap262 Ns (φ x) = aP + ∑ i, (x i) • cP i) ∧
      (∀ u ∈ T, ∀ v ∈ T, ∀ u' ∈ T, ∀ v' ∈ T,
        modMap262 Ns (φ u) + modMap262 Ns (φ v)
          = modMap262 Ns (φ u') + modMap262 Ns (φ v') →
        φ u + φ v = φ u' + φ v') := by
  classical
  set T : Finset (Fin R → ℤ) := (box261 Nlab).filter
    (fun x => (aP + ∑ i, (x i) • cP i) ∈ (A.image (modMap262 Ns)) ∩ P) with hTdef
  have hPcard : P.card = (box261 Nlab).card := by
    rw [hPeq, Finset.card_image_of_injOn hinjψ]
  have hcard : T.card = ((A.image (modMap262 Ns)) ∩ P).card := by
    apply Finset.card_bij (fun x _ => aP + ∑ i, (x i) • cP i)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      exact hinjψ (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy
    · intro w hw
      have hwP : w ∈ P := (Finset.mem_inter.mp hw).2
      rw [hPeq] at hwP
      obtain ⟨x, hxbox, hxw⟩ := Finset.mem_image.mp hwP
      exact ⟨x, Finset.mem_filter.mpr ⟨hxbox, by rw [hxw]; exact hw⟩, hxw⟩
  have hex : ∀ x ∈ T, ∃ a ∈ A,
      modMap262 Ns a = aP + ∑ i, (x i) • cP i := by
    intro x hx
    have hxA2 : (aP + ∑ i, (x i) • cP i) ∈ A.image (modMap262 Ns) :=
      (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).1
    obtain ⟨a, haA, hay⟩ := Finset.mem_image.mp hxA2
    exact ⟨a, haA, hay⟩
  set invPt : (Fin R → ℤ) → (Fin r → ℤ) := fun x =>
    if h : ∃ a ∈ A, modMap262 Ns a = aP + ∑ i, (x i) • cP i
    then Classical.choose h else 0 with hinvdef
  have hinv_spec : ∀ x ∈ T, invPt x ∈ A ∧
      modMap262 Ns (invPt x) = aP + ∑ i, (x i) • cP i := by
    intro x hx
    have hxx := hex x hx
    have heq : invPt x = Classical.choose hxx := by
      rw [hinvdef]; exact dif_pos hxx
    rw [heq]
    exact Classical.choose_spec hxx
  have hS_mem : ∀ x ∈ T, invPt x ∈
      A.filter (fun u => modMap262 Ns u ∈ P) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨(hinv_spec x hx).1, ?_⟩
    rw [(hinv_spec x hx).2]
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).2
  have key : ∀ {x y : Fin R → ℤ}, x ∈ T → y ∈ T → invPt x = invPt y → x = y := by
    intro x y hx hy hxy
    have hψxy : (aP + ∑ i, (x i) • cP i) = aP + ∑ i, (y i) • cP i := by
      rw [← (hinv_spec x hx).2, ← (hinv_spec y hy).2, hxy]
    exact hinjψ (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hψxy
  refine ⟨T, invPt, Finset.filter_subset _ _, ?_, ?_, by exact_mod_cast hcard,
    fun x hx => (hinv_spec x hx).1, fun x hx y hy hxy => key hx hy hxy, ?_,
    fun x hx => (hinv_spec x hx).2, ?_⟩
  · rw [hcard, hPcard]
  · -- Midpoint count by triple injection (as in `nextPack267`).
    have hFmaps : ∀ t ∈ midTripleSet261 T,
        (invPt t.1, invPt t.2.1, invPt t.2.2) ∈ midTripleSet261 A := by
      intro t ht
      unfold midTripleSet261 at ht ⊢
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
      obtain ⟨⟨h1, h2, h3⟩, hsum⟩ := ht
      have hψ := labelling_add267 aP cP hsum
      have hmodeq : modMap262 Ns (invPt t.1) + modMap262 Ns (invPt t.2.1)
          = modMap262 Ns (invPt t.2.2) + modMap262 Ns (invPt t.2.2) := by
        rw [(hinv_spec t.1 h1).2, (hinv_spec t.2.1 h2).2, (hinv_spec t.2.2 h3).2]
        exact hψ
      have hyEq := hfreeG _ (hS_mem t.1 h1) _ (hS_mem t.2.1 h2)
        _ (hS_mem t.2.2 h3) _ (hS_mem t.2.2 h3) hmodeq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨(hinv_spec t.1 h1).1, (hinv_spec t.2.1 h2).1,
        (hinv_spec t.2.2 h3).1⟩, hyEq⟩
    have hFinj : Set.InjOn
        (fun t : (Fin R → ℤ) × (Fin R → ℤ) × (Fin R → ℤ) =>
          (invPt t.1, invPt t.2.1, invPt t.2.2))
        ↑(midTripleSet261 T) := by
      intro t ht s hs hts
      have ht' : t ∈ midTripleSet261 T := ht
      have hs' : s ∈ midTripleSet261 T := hs
      unfold midTripleSet261 at ht' hs'
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht' hs'
      obtain ⟨⟨ht1, ht2, ht3⟩, -⟩ := ht'
      obtain ⟨⟨hs1, hs2, hs3⟩, -⟩ := hs'
      have e1 : invPt t.1 = invPt s.1 := congrArg Prod.fst hts
      have e2 : invPt t.2.1 = invPt s.2.1 :=
        congrArg Prod.fst (congrArg Prod.snd hts)
      have e3 : invPt t.2.2 = invPt s.2.2 :=
        congrArg Prod.snd (congrArg Prod.snd hts)
      exact Prod.ext (key ht1 hs1 e1) (Prod.ext (key ht2 hs2 e2) (key ht3 hs3 e3))
    exact Finset.card_le_card_of_injOn _ hFmaps hFinj
  · -- Forward midpoint preservation.
    intro u hu v hv w hw hsum
    have hψ := labelling_add267 aP cP hsum
    have hmodeq : modMap262 Ns (invPt u) + modMap262 Ns (invPt v)
        = modMap262 Ns (invPt w) + modMap262 Ns (invPt w) := by
      rw [(hinv_spec u hu).2, (hinv_spec v hv).2, (hinv_spec w hw).2]
      exact hψ
    exact hfreeG _ (hS_mem u hu) _ (hS_mem v hv) _ (hS_mem w hw)
      _ (hS_mem w hw) hmodeq
  · -- Freiman reflection of ψ-sums (through modMap).
    intro u hu v hv u' hu' v' hv' h
    exact hfreeG _ (hS_mem u hu) _ (hS_mem v hv) _ (hS_mem u' hu')
      _ (hS_mem v' hv') h

/-- `modMap262` is additive (pointwise integer cast). -/
theorem modMap_add493 {r : ℕ} {Ns : Fin r → ℕ} (x y : Fin r → ℤ) :
    modMap262 Ns (x + y) = modMap262 Ns x + modMap262 Ns y := by
  funext i
  simp [modMap262]

/-- **Iff under the extra datum**: if the labelling map `ψ` is
injective on pair-sums over its box (`hsumInj`: `ψu+ψv=ψw+ψw →
u+v=w+w`), then the pullback reflects midpoints and the full
`↔` holds. Properness alone does not give `hsumInj` (§4). -/
theorem iff_of_sumInj {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {aP : ∀ i, ZMod (Ns i)} {cP : Fin R → (∀ i, ZMod (Ns i))} {Nlab : Fin R → ℕ}
    {T : Finset (Fin R → ℤ)} {φ : (Fin R → ℤ) → (Fin r → ℤ)}
    (hTbox : T ⊆ box261 Nlab)
    (hψeq : ∀ x ∈ T, modMap262 Ns (φ x) = aP + ∑ i, (x i) • cP i)
    (hfwd : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u + v = w + w → φ u + φ v = φ w + φ w)
    (hsumInj : ∀ u ∈ box261 Nlab, ∀ v ∈ box261 Nlab, ∀ w ∈ box261 Nlab,
      (aP + ∑ i, (u i) • cP i) + (aP + ∑ i, (v i) • cP i)
        = (aP + ∑ i, (w i) • cP i) + (aP + ∑ i, (w i) • cP i) →
      u + v = w + w) :
    ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
      u + v = w + w ↔ φ u + φ v = φ w + φ w := by
  intro u hu v hv w hw
  refine ⟨hfwd u hu v hv w hw, fun hφ => ?_⟩
  have hψ : (aP + ∑ i, (u i) • cP i) + (aP + ∑ i, (v i) • cP i)
      = (aP + ∑ i, (w i) • cP i) + (aP + ∑ i, (w i) • cP i) := by
    rw [← hψeq u hu, ← hψeq v hv, ← hψeq w hw, ← modMap_add493, ← modMap_add493]
    exact congrArg (modMap262 Ns) hφ
  exact hsumInj u (hTbox hu) v (hTbox hv) w (hTbox hw) hψ

/-! ## §2. `nice_to_box_pull`: Sub406 `nice_to_box` retaining `φ` -/

set_option maxHeartbeats 1400000 in
/-- **Strengthened `nice_to_box`** (Sub406Step403:61): identical
conclusions and constants — `(1+1/32)` density gain, rank
`(s:ℝ) ≤ (r:ℝ) + (K63_278:ℝ)*(d0+2)^8`, size
`(2:ℝ)^(-loss d0 r) * (A.card:ℝ) ≤ (T.card:ℝ)`,
`midCount261 T ≤ midCount261 A` — **plus** a pullback map
`φ : (Fin s → ℤ) → (Fin r → ℤ)` with `PullData T A φ` (forward
midpoint preservation; the reverse iff needs the extra datum of
`iff_of_sumInj`, cf. §4). Proof: `nice_to_box`'s proof verbatim
through `density_increment` (Sub405Local403.Local:837, iso retained
there in the form `P` proper GAP `⊆` Bohr translate with density
gain for `A2 ∩ P`), replacing the final `nextPack269_of_267` call
(Sub406:121) by `nextPack_pull267` above. -/
theorem nice_to_box_pull {r R : ℕ} {N : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {d0 : ℝ}
    (hrR : r ≤ R) (hmax : (R:ℝ) ≤ Rmax272 K63_278 (d0+2))
    (hd0 : 0 ≤ d0) (hdens : (2:ℝ)^(-(d0+1)) ≤ density261 A (box261 N))
    (hnice : AdjustedNice (delta269 R) N A) :
    ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
      T ⊆ box261 M ∧ (1+1/32) * density261 A (box261 N) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ (r:ℝ) + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-loss d0 r) * (A.card:ℝ) ≤ (T.card:ℝ) ∧
      midCount261 T ≤ midCount261 A ∧ PullData T A φ := by
  classical
  have hpos := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hdens
  have hA : A.Nonempty := by
    by_contra h
    simp [density261,Finset.not_nonempty_iff_eq_empty.mp h] at hpos
  have hr := rank_pos hA hnice
  have hR : (1:ℝ) ≤ (R:ℝ) := by exact_mod_cast hr.trans hrR
  have hδ : 0 < delta269 R := by unfold delta269; positivity
  have hδle : delta269 R ≤ 1/2 := by
    unfold delta269
    rw [div_le_iff₀ (by linarith : (0:ℝ)<2 * (R:ℝ))]
    linarith
  have hcNice := hnice
  obtain ⟨_, hn, _⟩ := hcNice
  obtain ⟨hprime,hinjNs,_,_,_,h4⟩ := hn
  have hN : ∀ i, 0 < N i := fun i => (hprime i).1.pos
  have instN : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  obtain ⟨m,ρ,hm,hlarge,hB,hreg,hΓcard,hρ,hρ1,hfloor,
    v,M,δ',hp,hle,hmargin,hU,hinj,hinjMod,hvmid,hRmid,hcardIm,h3⟩ :=
    repair hδ hδle hnice
  have hbox : 0 < ((box261 N).card:ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hN i)
  let d : ℕ := Nat.ceil (d0+1)
  have hμd : ((2:ℝ)^d)⁻¹ ≤ density261 A (box261 N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_le_neg (Nat.le_ceil (d0+1)))).trans hdens
  have hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ (4*(d + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨k, hk, hkt, hnorm⟩ := prop89_of_hRepairAdjusted275 hA hbox
    hinj hvmid hRmid hcardIm cardK265 h4
    (show Even (4*(d+1)) from ⟨2*(d+1), by ring⟩) (by omega) hchoice h3 hμd hρ.le hB hreg
  have hd2 : (2:ℝ)^(-(d0+1)) ≤ ((A.image (modMap262 N)).card:ℝ) /
      (Fintype.card (∀ i, ZMod (N i)):ℝ) := by
    rw [hcardIm, cardK265]
    exact hdens
  obtain ⟨P, s, θ, hprog, hPsub, hrank, hPge, hdP⟩ :=
    density_increment hprime hinjNs (hA.image _) hk hkt hreg hfloor hρ1
      (by rw [hΓcard]; exact hr) hΓcard (by exact_mod_cast hrR : (r:ℝ) ≤ (R:ℝ))
      hmax rfl hlarge hm hB hd0 hd2 hnorm
  have hsafe := bohr_isSafe_of_doubledCube_eq264 hN hp hle hmargin hU hB
  have hfree : Freiman2HomG262 (A.filter (fun x => modMap262 N x ∈ P)) (modMap262 N) := by
    intro x hx y hy u hu w hw hsum
    have hs := hsafe θ
    rw [Finset.mem_filter] at hx hy hu hw
    exact hs x (Finset.mem_filter.mpr ⟨hx.1, hPsub hx.2⟩)
      y (Finset.mem_filter.mpr ⟨hy.1, hPsub hy.2⟩)
      u (Finset.mem_filter.mpr ⟨hu.1, hPsub hu.2⟩)
      w (Finset.mem_filter.mpr ⟨hw.1, hPsub hw.2⟩) hsum
  obtain ⟨aP, cP, Nlab, _hNlab, hPeq, hinjψ⟩ := hprog
  obtain ⟨T, φ, hT, hde, hmids, hc, hφA, hφinj, hφfwd, _hφψ, _hφrefl⟩ :=
    nextPack_pull267 (Ns := N) (A := A) (P := P) (aP := aP) (cP := cP)
      (Nlab := Nlab) hPeq hinjψ hfree
  refine ⟨s, Nlab, T, φ, hT, ?_, by rwa [hΓcard] at hrank, ?_, hmids,
    ⟨hφA, hφinj, hφfwd⟩⟩
  · rw [hcardIm, cardK265, show ((1:ℝ)+1/4/8) = 1+1/32 by norm_num] at hdP
    unfold density261
    rw [hde]
    exact hdP
  · rw [hc, ← hcardIm]
    have hg : (0:ℝ) < (Fintype.card (∀ i, ZMod (N i)):ℝ) := by positivity
    have hPpos := (mul_pos hg (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)).trans_le hPge
    exact retained hg hPpos (by positivity) (by positivity) hPge hdP

/-! ## §3. APs pull back; Meshalkin AP in a dense ℤ^s box -/

/-- **AP pullback**: a nontrivial AP of length `L ≥ 2` in `T` maps
under a `PullData φ` to a nontrivial AP of length `L` in `A`
(difference `φ(a+d) - φ(a) ≠ 0` by injectivity). -/
theorem PullData.exists_AP {s r : ℕ} {T : Finset (Fin s → ℤ)}
    {A : Finset (Fin r → ℤ)} {φ : (Fin s → ℤ) → (Fin r → ℤ)}
    (hφ : PullData T A φ) {a d : Fin s → ℤ} (hd : d ≠ 0) {L : ℕ}
    (hL2 : 2 ≤ L) (hAP : ∀ j < L, a + j • d ∈ T) :
    ∃ a0 d0 : Fin r → ℤ, d0 ≠ 0 ∧ ∀ j < L, a0 + j • d0 ∈ A := by
  classical
  set y : ℕ → (Fin r → ℤ) := fun j => φ (a + j • d) with hydef
  have hmem : ∀ j < L, y j ∈ A := fun j hj => hφ.1 _ (hAP j hj)
  have hrel : ∀ {i j k : ℕ}, i < L → j < L → k < L → i + j = 2 * k →
      y i + y j = y k + y k := by
    intro i j k hi hj hk hijk
    have hsum : (a + i • d) + (a + j • d) = (a + k • d) + (a + k • d) := by
      have e1 : (a + i • d) + (a + j • d) = (a + a) + (i + j) • d := by
        rw [add_nsmul]; abel
      have e2 : (a + k • d) + (a + k • d) = (a + a) + (2 * k) • d := by
        rw [show (2 * k) = k + k by ring, add_nsmul]; abel
      rw [e1, e2, hijk]
    exact hφ.2.2 _ (hAP i hi) _ (hAP j hj) _ (hAP k hk) hsum
  set step : Fin r → ℤ := y 1 - y 0 with hstepdef
  have hstepne : step ≠ 0 := by
    intro hstep
    have hy10 : y 1 = y 0 := sub_eq_zero.mp hstep
    have h00 : (0 : ℕ) < L := by omega
    have h11 : (1 : ℕ) < L := hL2
    have hpoint : a + (1 : ℕ) • d = a + (0 : ℕ) • d := by
      apply hφ.2.1 _ (hAP 1 h11) _ (hAP 0 h00)
      rw [hydef] at hy10
      exact hy10
    simp only [one_nsmul, zero_nsmul, add_zero] at hpoint
    have h' : a + d = a + 0 := by simpa using hpoint
    exact hd (add_left_cancel h')
  have hAPy : ∀ j < L, ∀ i, y j i = y 0 i + (j : ℤ) * (step i) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj i
      by_cases hj0 : j = 0
      · subst hj0; simp
      by_cases hj1 : j = 1
      · subst hj1
        rw [hstepdef]
        simp only [Pi.sub_apply]
        push_cast
        ring
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hj' : j' < L := by omega
        have hj'1 : j' + 1 < L := by omega
        have h1 := ih j' (by omega) hj' i
        have h2 := ih (j' + 1) (by omega) hj'1 i
        have hr := hrel hj' hj (k := j' + 1) (by omega) (by ring)
        have hri := congrFun hr i
        simp only [Pi.add_apply] at hri
        rw [h1, h2] at hri
        have hgoal : y (j' + 2) i = y 0 i + ((j' + 2 : ℕ) : ℤ) * (step i) := by
          rw [hstepdef] at hri ⊢
          simp only [Pi.sub_apply] at hri ⊢
          push_cast at hri ⊢
          linarith
        exact hgoal
  refine ⟨y 0, step, hstepne, fun j hj => ?_⟩
  have hmemj := hmem j hj
  have heq : y 0 + j • step = y j := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, hAPy j hj i]
  rwa [heq]

/-- **Meshalkin AP in a dense ℤ^s box**: if `T ⊆ box261 Ms` has
density `≥ 1 - ε` with `ε = 1/(16k·log(2k))`, `k ≥ 2`, and some side
`Ms i0 ≥ 4k-2`, then `T` contains a nontrivial AP of length `2k`.
Proof: generic counting (`exists_AP_avoid492`) with starts the
sub-box whose `i0`-coordinate is `≤ Ms i0-(2k-1)` (cardinality
`≥` half the box, since `Ms i0 ≥ 4k-2`), differences `{e_i0}`,
landing box `box261 Ms`; holes `≤ ε·|box|` give
`holes·2k ≤ |box|/(8·log(2k)) < |box|/2 ≤ |starts|` using
`1 < log(2k)`. -/
theorem exists_AP_in_dense_box {s : ℕ} {Ms : Fin s → ℕ}
    {T : Finset (Fin s → ℤ)} {k : ℕ} (hk : 2 ≤ k)
    (hMs : ∀ i, 0 < Ms i) (hT : T ⊆ box261 Ms)
    (hdens : 1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
      ≤ density261 T (box261 Ms))
    (i0 : Fin s) (hside : 4 * k - 2 ≤ Ms i0) :
    ∃ a d : Fin s → ℤ, d ≠ 0 ∧ ∀ j < 2 * k, a + j • d ∈ T := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hlogpos : (0 : ℝ) < Real.log (2 * (k : ℝ)) := by linarith
  set ε : ℝ := 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) with hεdef
  have hboxpos : 0 < (box261 Ms).card := by
    rw [card_box261]
    exact Finset.prod_pos (fun i _ => hMs i)
  have hboxR : (0 : ℝ) < ((box261 Ms).card : ℝ) := by exact_mod_cast hboxpos
  -- Starts sub-box and the unit difference in coordinate `i0`.
  set len0 : ℕ := Ms i0 - (2 * k - 1) with hlen0def
  have hlen0ge : 2 * k - 1 ≤ Ms i0 := by omega
  have hMi : ((len0 : ℕ) : ℤ) = (Ms i0 : ℤ) - (2 * (k : ℤ) - 1) := by
    have e1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      ring
    rw [hlen0def, Int.ofNat_sub hlen0ge, e1]
  set P0 : Finset (Fin s → ℤ) := Fintype.piFinset
    (Function.update (fun i => Finset.Icc (1 : ℤ) (Ms i : ℤ)) i0
      (Finset.Icc (1 : ℤ) (len0 : ℤ))) with hP0def
  set d0 : Fin s → ℤ := Pi.single i0 1 with hd0def
  have hd0ne : d0 ≠ 0 := by
    intro h
    have hi := congrFun h i0
    simp [hd0def] at hi
  have hP0mem : ∀ a ∈ P0, ∀ i, a i ∈ Function.update
      (fun i => Finset.Icc (1 : ℤ) (Ms i : ℤ)) i0
      (Finset.Icc (1 : ℤ) (len0 : ℤ)) i := by
    intro a ha i
    rw [hP0def, Fintype.mem_piFinset] at ha
    exact ha i
  have hAP : ∀ a ∈ P0, ∀ d ∈ ({d0} : Finset (Fin s → ℤ)), ∀ j < 2 * k,
      a + j • d ∈ box261 Ms := by
    intro a ha d hd j hj
    rw [Finset.mem_singleton] at hd
    subst hd
    rw [mem_box261]
    intro i
    have hai := hP0mem a ha i
    have hjk : (j : ℤ) ≤ 2 * (k : ℤ) - 1 := by
      have h : j ≤ 2 * k - 1 := by omega
      have h' : ((j : ℕ) : ℤ) ≤ ((2 * k - 1 : ℕ) : ℤ) := by exact_mod_cast h
      have h2k1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring
      rwa [h2k1] at h'
    by_cases hi : i = i0
    · rw [hi] at hai ⊢
      rw [Function.update_self] at hai
      rw [Finset.mem_Icc] at hai
      have hsingle : (j • d0) i0 = (j : ℤ) := by
        simp [hd0def, Pi.single_apply]
      constructor
      · have h1 : (a + j • d0) i0 = a i0 + (j • d0) i0 := rfl
        rw [h1, hsingle]
        have hjnn : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
        omega
      · have h1 : (a + j • d0) i0 = a i0 + (j • d0) i0 := rfl
        rw [h1, hsingle]
        omega
    · rw [Function.update_apply, if_neg hi] at hai
      rw [Finset.mem_Icc] at hai
      have hsingle : (j • d0) i = 0 := by
        simp [hd0def, Pi.single_apply, hi]
      have h1 : (a + j • d0) i = a i + (j • d0) i := rfl
      rw [h1, hsingle, add_zero]
      exact hai
  have hDne : (({d0} : Finset (Fin s → ℤ)) \ {0}).Nonempty :=
    ⟨d0, Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self d0, by
      simp [hd0ne]⟩⟩
  -- Cardinalities: |P0| ≥ |box|/2.
  have hP0card : P0.card = len0 * ∏ i ∈ Finset.univ.erase i0, Ms i := by
    rw [hP0def, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    congr 1
    · rw [Function.update_self]
      simp [Int.card_Icc]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_erase] at hi
      rw [Function.update_apply, if_neg hi.1]
      simp [Int.card_Icc]
  have hboxcard : (box261 Ms).card = Ms i0 * ∏ i ∈ Finset.univ.erase i0, Ms i := by
    rw [card_box261, Finset.mul_prod_erase Finset.univ Ms (Finset.mem_univ i0)]
  have hEpos : 0 < ∏ i ∈ Finset.univ.erase i0, Ms i :=
    Finset.prod_pos (fun i _ => hMs i)
  have hlen2 : Ms i0 ≤ 2 * len0 := by
    rw [hlen0def]
    omega
  have hhalf : ((box261 Ms).card : ℝ) ≤ 2 * (P0.card : ℝ) := by
    rw [hboxcard, hP0card]
    push_cast
    have h : Ms i0 * (∏ i ∈ Finset.univ.erase i0, Ms i)
        ≤ (2 * len0) * ∏ i ∈ Finset.univ.erase i0, Ms i :=
      Nat.mul_le_mul_right _ hlen2
    have hR : ((Ms i0 * ∏ i ∈ Finset.univ.erase i0, Ms i : ℕ) : ℝ)
        ≤ (((2 * len0) * ∏ i ∈ Finset.univ.erase i0, Ms i : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith
  -- Holes bound from density.
  have hholes : (((box261 Ms) \ T).card : ℝ)
      ≤ ε * ((box261 Ms).card : ℝ) := by
    have hcardEq : ((box261 Ms) \ T).card + T.card = (box261 Ms).card :=
      Finset.card_sdiff_add_card_eq_card hT
    have hcardEqR : (((box261 Ms) \ T).card : ℝ) + (T.card : ℝ)
        = ((box261 Ms).card : ℝ) := by exact_mod_cast hcardEq
    have hdens' : (1 - ε) * ((box261 Ms).card : ℝ) ≤ (T.card : ℝ) := by
      have h := hdens
      unfold density261 at h
      rw [hεdef] at h ⊢
      exact (le_div_iff₀ hboxR).mp h
    linarith
  have hε2k : ε * (2 * (k : ℝ)) = 1 / (8 * Real.log (2 * (k : ℝ))) := by
    rw [hεdef]
    field_simp
    ring
  have hdense_nat : ((box261 Ms) \ T).card * (2 * k) < P0.card := by
    have hltR : ((((box261 Ms) \ T).card * (2 * k) : ℕ) : ℝ) < (P0.card : ℝ) := by
      push_cast
      have hstep1 : (((box261 Ms) \ T).card : ℝ) * (2 * (k : ℝ))
          ≤ ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ)) := by
        have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        calc (((box261 Ms) \ T).card : ℝ) * (2 * (k : ℝ))
            ≤ (ε * ((box261 Ms).card : ℝ)) * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hholes hnn
          _ = ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ)) := by ring
      have hstep2 : ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ))
          = ((box261 Ms).card : ℝ) / (8 * Real.log (2 * (k : ℝ))) := by
        have e : ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ))
            = (ε * (2 * (k : ℝ))) * ((box261 Ms).card : ℝ) := by ring
        rw [e, hε2k, one_div, div_eq_mul_inv, mul_comm]
      have hstep3 : ((box261 Ms).card : ℝ) / (8 * Real.log (2 * (k : ℝ)))
          < ((box261 Ms).card : ℝ) / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log (2 * (k : ℝ)))]
        nlinarith [hboxR, hlog1, mul_lt_mul_of_pos_left hlog1 hboxR]
      have hP0half : ((box261 Ms).card : ℝ) / 2 ≤ (P0.card : ℝ) := by linarith
      linarith
    exact_mod_cast hltR
  obtain ⟨a, _haP0, d, _hdD, hd0', hpts⟩ :=
    exists_AP_avoid492 (P0 := P0) (P := box261 Ms) (A := T)
      (D := ({d0} : Finset (Fin s → ℤ))) (L := 2 * k)
      (by omega) hAP hT hDne hdense_nat
  exact ⟨a, d, hd0', hpts⟩

/-- **AP in A from a dense pullback piece**: density
`≥ 1 - 1/(16k·log(2k))` in `T ⊆ box261 Ms` with a side `≥ 4k-2`
gives, via Meshalkin, a length-`2k` AP in `T`, hence (pullback)
a length-`2k` AP in `A`. -/
theorem exists_AP_in_A_of_dense_pull {s r : ℕ} {Ms : Fin s → ℕ}
    {T : Finset (Fin s → ℤ)} {A : Finset (Fin r → ℤ)}
    {φ : (Fin s → ℤ) → (Fin r → ℤ)} (hφ : PullData T A φ)
    {k : ℕ} (hk : 2 ≤ k)
    (hMs : ∀ i, 0 < Ms i) (hT : T ⊆ box261 Ms)
    (hdens : 1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
      ≤ density261 T (box261 Ms))
    (i0 : Fin s) (hside : 4 * k - 2 ≤ Ms i0) :
    ∃ a0 d0 : Fin r → ℤ, d0 ≠ 0 ∧ ∀ j < 2 * k, a0 + j • d0 ∈ A := by
  obtain ⟨a, d, hd, hpts⟩ := exists_AP_in_dense_box hk hMs hT hdens i0 hside
  exact hφ.exists_AP hd (by omega) hpts

/-! ## §4. Obstruction: the iff form is false without sum-injectivity

Concrete rank-1 data satisfying **every** hypothesis of
`nextPack_pull267` (proper progression `P = univ` in `ZMod 5` with
labelling `ψ(p v) = v+4`, Freiman-2 `modMap` on `A = {p(-1),p0,p1}` —
the only modular pair-sum collision `(−1)+1 ≡ 0+0` is a genuine
integer equality), for which the pushed-forward set is
`T = {p1,p2,p5}` and **no** map `φ : T → A` whatsoever reflects
midpoints: injectivity (forced by the triples `(u,u,w)`) makes `φ` a
permutation of `{-1,0,1}`-values, one value is `0`, and the other
two then sum (as images) to `2·0` while their preimages are not in
midpoint relation. The missing datum is exactly `hsumInj` of
`iff_of_sumInj`, which fails here at `(p5,p2,p1)`:
`ψ(p5)+ψ(p2) = 2ψ(p1)` in `ZMod 5` but `5+2 ≠ 2·1` in `ℤ`. -/

def p493 (v : ℤ) : Fin 1 → ℤ := fun _ => v

def A493 : Finset (Fin 1 → ℤ) := {p493 (-1), p493 0, p493 1}

def T493 : Finset (Fin 1 → ℤ) := {p493 1, p493 2, p493 5}

def Ns493 : Fin 1 → ℕ := fun _ => 5

instance : ∀ i, NeZero (Ns493 i) := fun _ => ⟨by simp [Ns493]⟩

def aP493 : ∀ i, ZMod (Ns493 i) := fun _ => 4

def cP493 : Fin 1 → (∀ i, ZMod (Ns493 i)) := fun _ => 1

theorem fin1_eq_zero493 (i : Fin 1) : i = 0 := by
  apply Fin.ext
  simpa using Nat.eq_zero_of_lt_one i.isLt

theorem eq_p493 (x : Fin 1 → ℤ) : x = p493 (x 0) := by
  funext i
  rw [fin1_eq_zero493 i]
  rfl

theorem p493_inj493 : Function.Injective p493 := by
  intro a b h
  have hi := congrFun h 0
  simpa [p493] using hi

theorem p493_add493 (a b : ℤ) : p493 a + p493 b = p493 (a + b) := by
  funext i
  simp [p493]

theorem mem_A493 {x : Fin 1 → ℤ} :
    x ∈ A493 ↔ ∃ v ∈ ({-1, 0, 1} : Finset ℤ), x = p493 v := by
  constructor
  · intro hx
    simp only [A493, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨-1, by simp, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [A493]

theorem mem_T493 {x : Fin 1 → ℤ} :
    x ∈ T493 ↔ ∃ v ∈ ({1, 2, 5} : Finset ℤ), x = p493 v := by
  constructor
  · intro hx
    simp only [T493, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
    · exact ⟨5, by simp, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [T493]

theorem A493_card493 : A493.card = 3 := by decide

theorem T493_card493 : T493.card = 3 := by decide

theorem modMap_p493 (v : ℤ) :
    modMap262 Ns493 (p493 v) = fun _ => (v : ZMod 5) := by
  funext i
  rfl

theorem psi_p493 (v : ℤ) :
    (fun x => aP493 + ∑ i, (x i) • cP493 i) (p493 v)
      = fun _ => (v : ZMod 5) + 4 := by
  have e : (∑ j, ((p493 v) j • cP493 j)) = fun _ => (v : ZMod 5) := by
    funext k
    rw [Finset.sum_apply, Fin.sum_univ_one]
    simp only [p493, cP493, Pi.smul_apply, Pi.mul_apply, Pi.one_apply,
      zsmul_eq_mul, mul_one] <;> rfl
  funext i
  show (aP493 + ∑ j, ((p493 v) j) • cP493 j) i = (v : ZMod (Ns493 i)) + 4
  rw [Pi.add_apply, e]
  exact add_comm _ _

theorem p493_mem_box493 {v : ℤ} (hv : 1 ≤ v ∧ v ≤ 5) :
    p493 v ∈ box261 Ns493 := by
  rw [mem_box261]
  intro i
  simpa [p493, Ns493] using hv

theorem hPeq493 : (Finset.univ : Finset (∀ i, ZMod (Ns493 i)))
    = (box261 Ns493).image (fun x => aP493 + ∑ i, (x i) • cP493 i) := by
  ext w
  simp only [Finset.mem_univ, Finset.mem_image, true_iff]
  refine ⟨p493 (((w 0).val : ℤ) + 1), ?_, ?_⟩
  · apply p493_mem_box493
    have hv : (w 0).val < 5 := ZMod.val_lt _
    have hv2 : ((w 0).val : ℤ) < 5 := by exact_mod_cast hv
    constructor <;> omega
  · have e : (aP493 + ∑ i, ((p493 (((w 0).val : ℤ) + 1)) i) • cP493 i)
        = fun _ => ((((w 0).val : ℤ) + 1 : ℤ) : ZMod 5) + 4 := psi_p493 _
    rw [e]
    funext i
    rw [fin1_eq_zero493 i]
    show ((((w 0).val : ℤ) + 1 : ℤ) : ZMod (Ns493 0)) + 4 = w 0
    have hcast : (((w 0).val : ℤ) : ZMod (Ns493 0)) = w 0 := by
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val _
    have e : ((((w 0).val : ℤ) + 1 : ℤ) : ZMod (Ns493 0)) + 4 = w 0 + 5 := by
      rw [Int.cast_add, Int.cast_one, hcast]
      ring
    rw [e, show (5 : ZMod (Ns493 0)) = 0 by decide, add_zero]

theorem hinjpsi493 : Set.InjOn
    (fun x : Fin 1 → ℤ => aP493 + ∑ i, (x i) • cP493 i) ↑(box261 Ns493) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  have hxb := (mem_box261 Ns493 x).mp hx 0
  have hyb := (mem_box261 Ns493 y).mp hy 0
  have hxeq : x = p493 (x 0) := eq_p493 x
  have hyeq : y = p493 (y 0) := eq_p493 y
  have hcast : ((x 0 : ℤ) : ZMod 5) + 4 = ((y 0 : ℤ) : ZMod 5) + 4 := by
    have h0 := congrFun hxy 0
    rw [hxeq, hyeq, psi_p493, psi_p493] at h0
    exact h0
  have hcast' : ((x 0 : ℤ) : ZMod 5) = ((y 0 : ℤ) : ZMod 5) :=
    add_right_cancel hcast
  generalize ha : x 0 = a
  generalize hb : y 0 = b
  rw [ha] at hxeq hcast' hxb
  rw [hb] at hyeq hcast' hyb
  have hxa5 : a ≤ 5 := hxb.2
  have hyb5 : b ≤ 5 := hyb.2
  have ha01 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have hb01 : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases ha01 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb01 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hcast' (by decide) | rw [hxeq, hyeq]

theorem hfree493 : Freiman2HomG262
    (A493.filter (fun x => modMap262 Ns493 x ∈ Finset.univ))
    (modMap262 Ns493) := by
  have hdec : ∀ a ∈ ({-1, 0, 1} : Finset ℤ), ∀ b ∈ ({-1, 0, 1} : Finset ℤ),
      ∀ c ∈ ({-1, 0, 1} : Finset ℤ), ∀ d ∈ ({-1, 0, 1} : Finset ℤ),
      (a : ZMod 5) + (b : ZMod 5) = (c : ZMod 5) + (d : ZMod 5) →
      a + b = c + d := by decide
  rw [Finset.filter_true_of_mem (fun x _ => Finset.mem_univ _)]
  intro x hx y hy u hu v hv h
  obtain ⟨a, ha, rfl⟩ := mem_A493.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_A493.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_A493.mp hu
  obtain ⟨d, hd, rfl⟩ := mem_A493.mp hv
  have h0 := congrFun h 0
  simp only [Pi.add_apply, modMap_p493] at h0
  have hsum := hdec a ha b hb c hc d hd h0
  rw [p493_add493, p493_add493, hsum]

theorem hinjMod493 : Set.InjOn (modMap262 Ns493) ↑A493 := by
  have hdec : ∀ a ∈ ({-1, 0, 1} : Finset ℤ), ∀ b ∈ ({-1, 0, 1} : Finset ℤ),
      (a : ZMod 5) = (b : ZMod 5) → a = b := by decide
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := mem_A493.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_A493.mp hy
  have h0 := congrFun hxy 0
  simp only [modMap_p493] at h0
  rw [hdec a ha b hb h0]

set_option maxHeartbeats 1200000 in
/-- **No midpoint-reflecting pullback exists** for the pair
`(T493, A493)`: every `φ : T493 → A493` reflecting midpoints
(`↔`) would be injective (triples `(u,u,w)`), hence a permutation
of the values `{-1,0,1}`; whichever preimage maps to `0`, the other
two images sum to `2·0` but the preimages are not in midpoint
relation (`2+5≠2·1`, `1+5≠2·2`, `1+2≠2·5`). -/
theorem no_iff493 : ¬ ∃ φ : (Fin 1 → ℤ) → (Fin 1 → ℤ),
    (∀ x ∈ T493, φ x ∈ A493) ∧
    (∀ u ∈ T493, ∀ v ∈ T493, ∀ w ∈ T493,
      u + v = w + w ↔ φ u + φ v = φ w + φ w) := by
  rintro ⟨φ, himg, hiff⟩
  have hmem1 : p493 1 ∈ T493 := by simp [T493]
  have hmem2 : p493 2 ∈ T493 := by simp [T493]
  have hmem5 : p493 5 ∈ T493 := by simp [T493]
  have hinjT : ∀ u ∈ T493, ∀ w ∈ T493, φ u = φ w → u = w := by
    intro u hu w hw h
    have h2 := (hiff u hu u hu w hw).mpr (by rw [h])
    funext i
    have hi := congrFun h2 i
    simp only [Pi.add_apply] at hi
    linarith
  obtain ⟨a, ha, hφ1⟩ := mem_A493.mp (himg _ hmem1)
  obtain ⟨b, hb, hφ2⟩ := mem_A493.mp (himg _ hmem2)
  obtain ⟨c, hc, hφ5⟩ := mem_A493.mp (himg _ hmem5)
  have hne12 : a ≠ b := by
    intro hab
    have hpp : p493 1 = p493 2 :=
      hinjT _ hmem1 _ hmem2 (by rw [hφ1, hφ2, hab])
    have hi := congrFun hpp 0
    simp [p493] at hi
  have hne15 : a ≠ c := by
    intro hac
    have hpp : p493 1 = p493 5 :=
      hinjT _ hmem1 _ hmem5 (by rw [hφ1, hφ5, hac])
    have hi := congrFun hpp 0
    simp [p493] at hi
  have hne25 : b ≠ c := by
    intro hbc
    have hpp : p493 2 = p493 5 :=
      hinjT _ hmem2 _ hmem5 (by rw [hφ2, hφ5, hbc])
    have hi := congrFun hpp 0
    simp [p493] at hi
  have ha3 : a = -1 ∨ a = 0 ∨ a = 1 := by simpa using ha
  have hb3 : b = -1 ∨ b = 0 ∨ b = 1 := by simpa using hb
  have hc3 : c = -1 ∨ c = 0 ∨ c = 1 := by simpa using hc
  have hz : a = 0 ∨ b = 0 ∨ c = 0 := by omega
  have key : ∀ {u v w : Fin 1 → ℤ} {x y z : ℤ},
      u ∈ T493 → v ∈ T493 → w ∈ T493 → u = p493 x → v = p493 y → w = p493 z →
      φ u + φ v = φ w + φ w → x + y = z + z := by
    intro u v w x y z hu hv hw rfl rfl rfl h
    have hcoord := (hiff _ hu _ hv _ hw).mpr h
    have hi := congrFun hcoord 0
    simpa [p493, Pi.add_apply] using hi
  rcases hz with hz | hz | hz
  · have hb0 : b ≠ 0 := fun hb0 => hne12 (hz.trans hb0.symm)
    have hc0 : c ≠ 0 := fun hc0 => hne15 (hz.trans hc0.symm)
    have hbc0 : b + c = 0 := by omega
    have hφeq : φ (p493 2) + φ (p493 5) = φ (p493 1) + φ (p493 1) := by
      rw [hφ2, hφ5, hφ1, hz, p493_add493, p493_add493, hbc0]
      simp
    have hxy := key hmem2 hmem5 hmem1 rfl rfl rfl hφeq
    norm_num at hxy
  · have ha0 : a ≠ 0 := fun ha0 => hne12 (ha0.trans hz.symm)
    have hc0 : c ≠ 0 := fun hc0 => hne25 (hz.trans hc0.symm)
    have hac0 : a + c = 0 := by omega
    have hφeq : φ (p493 1) + φ (p493 5) = φ (p493 2) + φ (p493 2) := by
      rw [hφ1, hφ5, hφ2, hz, p493_add493, p493_add493, hac0]
      simp
    have hxy := key hmem1 hmem5 hmem2 rfl rfl rfl hφeq
    norm_num at hxy
  · have ha0 : a ≠ 0 := fun ha0 => hne15 (ha0.trans hz.symm)
    have hb0 : b ≠ 0 := fun hb0 => hne25 (hb0.trans hz.symm)
    have hab0 : a + b = 0 := by omega
    have hφeq : φ (p493 1) + φ (p493 2) = φ (p493 5) + φ (p493 5) := by
      rw [hφ1, hφ2, hφ5, hz, p493_add493, p493_add493, hab0]
      simp
    have hxy := key hmem1 hmem2 hmem5 rfl rfl rfl hφeq
    norm_num at hxy

/-- **Sum-injectivity fails** for the labelling of §4, at
`(u,v,w) = (p5,p2,p1)`: `ψu+ψv = ψw+ψw` in `ZMod 5` (values
`4+1 = 0+0`) but `u+v ≠ w+w` in `ℤ` (`5+2 ≠ 2·1`). This is the
exact point where the iff form loses information: properness
(`hinjpsi493`) is injectivity of `ψ` on the box, not on pair-sums. -/
theorem sumInj_fails493 : ¬ ∀ u ∈ box261 Ns493, ∀ v ∈ box261 Ns493,
    ∀ w ∈ box261 Ns493,
    (aP493 + ∑ i, (u i) • cP493 i) + (aP493 + ∑ i, (v i) • cP493 i)
      = (aP493 + ∑ i, (w i) • cP493 i) + (aP493 + ∑ i, (w i) • cP493 i) →
    u + v = w + w := by
  intro h
  have e5 : (aP493 + ∑ i, ((p493 5) i) • cP493 i)
      = fun _ => ((5 : ℤ) : ZMod 5) + 4 := psi_p493 5
  have e2 : (aP493 + ∑ i, ((p493 2) i) • cP493 i)
      = fun _ => ((2 : ℤ) : ZMod 5) + 4 := psi_p493 2
  have e1 : (aP493 + ∑ i, ((p493 1) i) • cP493 i)
      = fun _ => ((1 : ℤ) : ZMod 5) + 4 := psi_p493 1
  have h1 := h (p493 5) (p493_mem_box493 (by norm_num))
    (p493 2) (p493_mem_box493 (by norm_num))
    (p493 1) (p493_mem_box493 (by norm_num)) (by
      rw [e5, e2, e1]
      funext i
      rw [fin1_eq_zero493 i]
      decide)
  have hi := congrFun h1 0
  simp only [Pi.add_apply, p493] at hi
  norm_num at hi

set_option maxHeartbeats 1200000 in
/-- **The canonical KM pullback does not reflect midpoints**:
applying `nextPack_pull267` to the §4 data produces `T = T493`
with a `φ` satisfying image/injectivity/forward/`ψ`-compatibility,
but the iff conclusion is impossible for this `(T, A)` pair
(`no_iff493`). Hence `nice_to_box`'s statement (density/size/rank/
midCount only) cannot be strengthened to the iff form by retaining
the proof's map; the `hsumInj` datum of `iff_of_sumInj` is genuinely
extra. -/
theorem canonical_pull_not_iff493 :
    ∃ φ : (Fin 1 → ℤ) → (Fin 1 → ℤ),
      (∀ x ∈ T493, φ x ∈ A493) ∧
      (∀ x ∈ T493, ∀ y ∈ T493, φ x = φ y → x = y) ∧
      (∀ u ∈ T493, ∀ v ∈ T493, ∀ w ∈ T493,
        u + v = w + w → φ u + φ v = φ w + φ w) ∧
      (∀ x ∈ T493, modMap262 Ns493 (φ x)
        = aP493 + ∑ i, (x i) • cP493 i) ∧
      ¬ ∀ u ∈ T493, ∀ v ∈ T493, ∀ w ∈ T493,
        u + v = w + w ↔ φ u + φ v = φ w + φ w := by
  obtain ⟨T, φ, hTbox, _hde, _hmid, hc, hφA, hφinj, hφfwd, hφψ, _hφrefl⟩ :=
    nextPack_pull267 (Ns := Ns493) (A := A493) (P := Finset.univ)
      (aP := aP493) (cP := cP493) (Nlab := Ns493) hPeq493 hinjpsi493 hfree493
  have hTsub : T ⊆ T493 := by
    intro x hx
    obtain ⟨v, hv, hφx⟩ := mem_A493.mp (hφA x hx)
    have hψx := hφψ x hx
    rw [hφx, modMap_p493] at hψx
    have hxeq : x = p493 (x 0) := eq_p493 x
    have hx0 := (mem_box261 Ns493 x).mp (hTbox hx) 0
    have hcast : (v : ZMod 5) = ((x 0 : ℤ) : ZMod 5) + 4 := by
      have h0 := congrFun hψx 0
      have e : (aP493 + ∑ i, ((p493 (x 0)) i) • cP493 i)
          = fun _ => ((x 0 : ℤ) : ZMod 5) + 4 := psi_p493 _
      rw [hxeq, e] at h0
      exact h0
    have hv3 : v = -1 ∨ v = 0 ∨ v = 1 := by simpa using hv
    have hhi : x 0 ≤ 5 := hx0.2
    have hlo : (1 : ℤ) ≤ x 0 := hx0.1
    have ha01x : x 0 = 1 ∨ x 0 = 2 ∨ x 0 = 3 ∨ x 0 = 4 ∨ x 0 = 5 := by omega
    rw [hxeq]
    generalize ha : x 0 = a
    rw [ha] at ha01x hcast
    rw [mem_T493]
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha01x with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv3 with rfl | rfl | rfl <;>
      first | exact absurd hcast (by decide) | simp
  have hTcard : T.card = 3 := by
    have h1 : (T.card : ℝ) = 3 := by
      rw [hc]
      simp only [Finset.inter_univ]
      rw [Finset.card_image_of_injOn hinjMod493, A493_card493]
      norm_num
    exact_mod_cast h1
  have hTeq : T = T493 :=
    Finset.eq_of_subset_of_card_le hTsub (by rw [hTcard, T493_card493])
  subst hTeq
  exact ⟨φ, hφA, hφinj, hφfwd, hφψ,
    fun hiff => no_iff493 ⟨φ, hφA, hiff⟩⟩

/-! ## §5. `reduced_step_pull` and `rank_one_step_pull` (Sub406 steps)

Both Sub406 steps are strengthened verbatim: the `B.image f`
branches pull back along a choice of `f`-preimages
(`exists_pull_of_freiman_image`, Freiman reflection), the nice
branch composes `nice_to_box_pull` with that inverse, and constants
are unchanged. These are exactly the two steps consumed by Sub411
`arbitrary_box_step407` (Sub411ArbitraryBox:347 `rank_one_step`,
:622 `reduced_step`); see the `.md` for the remaining gap. -/

set_option maxHeartbeats 1400000 in
theorem reduced_step_pull {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {d0 : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R) (hA : A ⊆ box261 Ns)
    (hd0 : 0 ≤ d0) (hmax : (R:ℝ) ≤ Rmax272 K63_278 (d0+2))
    (hd : (2:ℝ)^(-d0) ≤ density261 A (box261 Ns))
    (hlarge : ∀ i, T271Strong273 R ≤ delta269 R * (Ns i:ℝ)) :
    (r:ℝ)^(-(Cp272_512 R r * (r:ℝ))) * density261 A (box261 Ns) * (A.card:ℝ)^2
      ≤ (midCount261 A:ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
      T ⊆ box261 M ∧ (1+1/1024) * density261 A (box261 Ns) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ (r:ℝ) + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-loss d0 r) * ((r:ℝ)^(-(Cs272_512 R r * (r:ℝ))) * (A.card:ℝ)) ≤
        (T.card:ℝ) ∧ midCount261 T ≤ midCount261 A ∧ PullData T A φ := by
  classical
  rcases reduced_at_strong hr hrR hA hlarge with
      hmany | ⟨q, N, B, f, hb, hbox, hfree, hqr, hsize, hbr⟩
  · exact Or.inl hmany
  right
  have hcard : (B.image f).card = B.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => hfree.injOn261 x hx y hy hxy)
  have hcnt := (midCount_image_le261 hfree).trans (midCount261_mono hb)
  have hqr' : (q:ℝ) ≤ (r:ℝ) := by exact_mod_cast hqr
  have hμ : 0 ≤ density261 A (box261 Ns) := density261_nonneg _ _
  have hnn := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-loss d0 r)
  obtain ⟨φinv, hφinvPull, _hφinvSpec⟩ := exists_pull_of_freiman_image hfree
  rcases hbr with ⟨hret,hnice⟩ | hinc
  · have hμ' : (2:ℝ)^(-(d0+1)) ≤ density261 (B.image f) (box261 N) := by
      have he : (2:ℝ)^(-(d0+1)) = (2:ℝ)^(-d0) / 2 := by
        rw [neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 1, Real.rpow_one, div_eq_mul_inv]
      rw [he, density261, hcard]
      linarith
    obtain ⟨s,M,T,φ1,hT,hdT,hrT,hsT,hmT,hpull1⟩ :=
      nice_to_box_pull (hqr.trans hrR) hmax hd0 hμ' hnice
    refine ⟨s,M,T,φinv ∘ φ1,hT,?_,by linarith,?_,hmT.trans hcnt,
      PullData.mono_target (PullData.comp hpull1 hφinvPull) hb⟩
    · rw [density261, hcard] at hdT
      linarith
    · rw [hcard] at hsT
      exact (mul_le_mul_of_nonneg_left hsize hnn).trans
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (neg_le_neg (loss_mono hqr))) (Nat.cast_nonneg _)).trans hsT)
  · refine ⟨q,N,B.image f,φinv,?_,?_,?_,?_,hcnt,
      PullData.mono_target hφinvPull hb⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact hbox a ha
    · change _ ≤ ((B.image f).card:ℝ) / ((box261 N).card:ℝ)
      rw [hcard]
      linarith
    · exact hqr'.trans (le_add_of_nonneg_right (by positivity))
    · rw [hcard]
      have hone : (2:ℝ)^(-loss d0 r) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (loss_nonneg hd0 r))
      exact (mul_le_mul_of_nonneg_left hsize hnn).trans
        (mul_le_of_le_one_left (by positivity) hone)

set_option maxHeartbeats 1400000 in
theorem rank_one_step_pull {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)} {d0 : ℝ}
    (hsub : A ⊆ box261 Ns) (hd0 : 0 ≤ d0)
    (hdens : (2:ℝ)^(-d0) ≤ density261 A (box261 Ns)) :
    (2:ℝ)^(-(62:ℝ)) * density261 A (box261 Ns) * (A.card:ℝ)^2 ≤ (midCount261 A:ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin 1 → ℤ)),
      T ⊆ box261 M ∧ (1+1/1024) * density261 A (box261 Ns) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ 2 + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-(loss d0 2 + 78)) * (A.card:ℝ) ≤ (T.card:ℝ) ∧
      midCount261 T ≤ midCount261 A ∧ PullData T A φ := by
  by_cases hlarge : 4 * B279 * (B279+1) ≤ Ns 0
  swap
  · exact Or.inl (diag_terminal hsub (not_le.mp hlarge))
  classical
  have hBpos := B279_pos279
  have hlift := Erdos787Analytic.Sub368RankSplit.rank_one_split
    hBpos hlarge hsub
  unfold Erdos787Analytic.Sub368RankSplit.Lift at hlift
  obtain ⟨Ns', A', φlift, hside, hA'sub, hφbox, hφfree, hcardIm, hcardle,
    hdenle, hmidle⟩ := hlift
  have hAimgSub : A'.image φlift ⊆ box261 Ns' :=
    Finset.image_subset_iff.mpr hφbox
  have hscale : ∀ i, T271Strong273 2 ≤ delta269 2 * (Ns' i:ℝ) := by
    intro i
    have hi : (B279:ℝ) ≤ (Ns' i:ℝ) := by exact_mod_cast hside i
    rw [delta269_two279]
    linarith [B279_ge279]
  have hmax : ((2:ℕ):ℝ) ≤ Rmax272 K63_278 (d0+2) := by
    have hx : (2:ℝ) ≤ d0+2 := by linarith
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 9
    unfold Rmax272
    push_cast
    exact (show (2:ℝ) ≤ (d0+2)^9 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (Acoef272_ge_one K63_278))
  obtain ⟨φinv, hφinvPull, _hφinvSpec⟩ := exists_pull_of_freiman_image hφfree
  rcases reduced_step_pull (by decide : 2 ≤ 2) (le_refl 2) hAimgSub hd0 hmax
    (hdens.trans hdenle) hscale with hm | ⟨s,M,T,φred,hT,hinc,hRank,hsize,hcnt, hφredPull⟩
  · left
    rw [← many279_coeff_eq279]
    rw [Cp272_512_two_two279] at hm
    push_cast at hm
    rw [show (28 : ℝ) * 2 = 56 by norm_num, hcardIm] at hm
    have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) :=
      density261_nonneg _ _
    have hμ'nn : (0 : ℝ)
        ≤ density261 (A'.image φlift) (box261 Ns') := density261_nonneg _ _
    have hcardSq : (A.card : ℝ) ^ 2 ≤ 16 * (A'.card : ℝ) ^ 2 := by
      have hleR : (A.card : ℝ) ≤ 4 * (A'.card : ℝ) := by
        exact_mod_cast hcardle
      calc (A.card : ℝ) ^ 2 ≤ (4 * (A'.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2
        _ = 16 * (A'.card : ℝ) ^ 2 := by ring
    have hprodge : density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
        ≤ density261 (A'.image φlift) (box261 Ns') * (A'.card : ℝ) ^ 2 := by
      have h1 : density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          ≤ density261 (A'.image φlift) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2) :=
        mul_le_mul hdenle hcardSq (by positivity) hμ'nn
      have hnn : (0 : ℝ) ≤ density261 (A'.image φlift) (box261 Ns')
          * (A'.card : ℝ) ^ 2 :=
        mul_nonneg hμ'nn (sq_nonneg _)
      calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
          ≤ (density261 (A'.image φlift) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2)) / 64 := by linarith [h1]
        _ = (density261 (A'.image φlift) (box261 Ns')
            * (A'.card : ℝ) ^ 2) / 4 := by ring
        _ ≤ density261 (A'.image φlift) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by linarith [hnn]
    have hfactor : (0 : ℝ) ≤ (2 : ℝ) ^ (-(56 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    calc (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
          * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
        = (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64) := by ring
      _ ≤ (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 (A'.image φlift) (box261 Ns')
              * (A'.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprodge hfactor
      _ = (2 : ℝ) ^ (-(56 : ℝ))
            * density261 (A'.image φlift) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by ring
      _ ≤ ((midCount261 (A'.image φlift) : ℕ) : ℝ) := hm
      _ ≤ ((midCount261 A : ℕ) : ℝ) := by exact_mod_cast hmidle
  · right
    push_cast at hRank hsize
    refine ⟨s,M,T,φinv ∘ φred,hT, (mul_le_mul_of_nonneg_left hdenle (by norm_num)).trans hinc,
      hRank, ?_, hcnt.trans hmidle,
      PullData.mono_target (PullData.comp hφredPull hφinvPull) hA'sub⟩
    have hleR : (A.card:ℝ) ≤ 4 * ((A'.image φlift).card:ℝ) := by
      rw [hcardIm]; exact_mod_cast hcardle
    have hf : (2:ℝ)^(-(loss d0 2 + 78)) * 4 ≤
        (2:ℝ)^(-loss d0 2) * (2:ℝ)^(-(Cs272_512 2 2 * 2)) := by
      rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0:ℝ)<2),
          ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      rw [Cs272_512_two_two279]
      linarith [Erdos787Analytic.Sub347Red810.logb2_24_le5]
    refine le_trans (mul_le_mul_of_nonneg_left hleR (by positivity)) ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (by rwa [mul_assoc])

/-! ## §6. Iteration with composed pullback; KM dichotomy; AP corollary

`UniformStepPull407 B` is Sub410 `UniformStep407 B` plus a
`PullData` for the successor. It is **not** discharged here at
`B = B407`: the in-tree discharge is Sub411 `arbitrary_box_step407`
(constant conversion over `reduced_step`/`rank_one_step`, whose
pullback forms are §5 above); re-running that conversion with the
`φ`-plumbing is the remaining gap, pinpointed in the `.md`.
Everything below the interface (iteration, dichotomy, AP) is proved
unconditionally modulo `UniformStepPull407 B407`. -/

/-- **Uniform step with pullback** (Sub410 `UniformStep407` plus
`PullData` on the successor). -/
def UniformStepPull407 (B : ℝ) : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {d0 : ℝ},
    0 ≤ d0 →
    ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) →
    A ⊆ box261 Ns →
    (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
        ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (Ms : Fin s → ℕ) (Ts : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
        Ts ⊆ box261 Ms ∧
        (1 + 1 / 1024) * density261 A (box261 Ns) ≤ density261 Ts (box261 Ms) ∧
        ((max 2 s : ℕ) : ℝ)
          ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
        (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) ≤ (Ts.card : ℝ) ∧
        midCount261 Ts ≤ midCount261 A ∧ PullData Ts A φ

theorem UniformStepPull407.toUniform {B : ℝ} (h : UniformStepPull407 B) :
    UniformStep407 B := by
  intro r Ns A d0 hd0 hmax hsub hdens
  rcases h hd0 hmax hsub hdens with hterm | ⟨s, Ms, Ts, _φ, h1, h2, h3, h4, h5, _⟩
  · exact Or.inl hterm
  · exact Or.inr ⟨s, Ms, Ts, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 1400000 in
/-- **`iter407` with pullback**: `iter407`'s invariants, plus a
`PullData A_j A0 φ_j` retained through the composed steps. The
terminal many-triples branch and all arithmetic are `iter407`'s. -/
theorem iter407_pull {B d0 : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d0)
    (Hstep : UniformStepPull407 B)
    {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) :
    ∀ j : ℕ,
      (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2
          ≤ (midCount261 A0 : ℝ)
      ∨ ∃ (r : ℕ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
        (φ : (Fin r → ℤ) → (Fin r0 → ℤ)),
          A ⊆ box261 Ns ∧
          (1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) * (A0.card : ℝ)
            ≤ (A.card : ℝ) ∧
          ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 A : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData A A0 φ := by
  intro j
  induction j with
  | zero =>
      refine Or.inr ⟨r0, Ns0, A0, _root_.id, hsub0, ?_, ?_, ?_, le_refl _, ?_,
        PullData.id A0⟩
      · simpa using hdens0
      · simp
      · simpa using hr0
      · simpa using mul_nonneg Cstep265_nonneg hd0
  | succ j ih =>
      rcases ih with hbound | ⟨r, Ns, A, φA, hsub, hmu, hsize, hrank, hmid, hj, hφA⟩
      · exact Or.inl hbound
      · have hdensA : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) := by
          have hg1 : (1 : ℝ) ≤ (1 + 1 / 1024) ^ j := one_le_pow₀ (by norm_num)
          have h := mul_le_mul_of_nonneg_right hg1
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-d0))
          simp only [one_mul] at h
          exact h.trans hmu
        have hmaxA : ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2) := by
          have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
          have hjD : (j : ℝ) ≤ Cstep265 * (d0 + 2) :=
            hj.trans (mul_le_mul_of_nonneg_left (by linarith) Cstep265_nonneg)
          have htermle : (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
              ≤ Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
            calc (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8
                = (j : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) := by ring
              _ ≤ (Cstep265 * (d0 + 2)) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) :=
                  mul_le_mul_of_nonneg_right hjD
                    (mul_nonneg hKnn (pow_nonneg (by linarith) 8))
              _ = Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by ring
          have hD9 : (2 : ℝ) ≤ (d0 + 2) ^ 9 := by
            calc (2 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
              _ ≤ (d0 + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
          calc ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
                hrank
            _ ≤ 2 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by linarith [htermle]
            _ ≤ (d0 + 2) ^ 9 + Cstep265 * (K63_278 : ℝ) * (d0 + 2) ^ 9 := by
                linarith [hD9]
            _ = Rmax272 K63_278 (d0 + 2) := by unfold Rmax272 Acoef272; ring
        rcases Hstep hd0 hmaxA hsub hdensA with
          hterm | ⟨s, Ms, Ts, φs, hTsub, hgain, hranks, hsizes, hmids, hpulls⟩
        · refine Or.inl ?_
          have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) :=
            Real.rpow_nonneg (by norm_num) _
          have hnnμ : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg _ _
          have hsq : ((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))
                * (A0.card : ℝ)) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
            pow_le_pow_left₀
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
              hsize 2
          have hprod : (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))) * (A0.card : ℝ)) ^ 2
              ≤ (midCount261 A : ℝ) := by
            calc (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                  (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                    * (A0.card : ℝ)) ^ 2
                ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * density261 A (box261 Ns)
                    * (A.card : ℝ) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdensA hnn1) hsq (by positivity)
                    (mul_nonneg hnn1 hnnμ)
              _ ≤ (midCount261 A : ℝ) := hterm
          have e1 : (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))) ^ 2)
              = (2 : ℝ) ^ (-(2 * (j : ℝ) * (B * (d0 + 2) ^ 11))) := by
            rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have e2 : (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
              = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0)
                * (2 : ℝ) ^ (-(2 * (j : ℝ) * (B * (d0 + 2) ^ 11))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have heq : (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                  * (A0.card : ℝ)) ^ 2
              = (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
                * (A0.card : ℝ) ^ 2 := by
            rw [e2, mul_pow, e1]; ring
          have hexp : (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
              ≤ J407 B * (d0 + 2) ^ 12 := by
            have ha4 : d0 ≤ (d0 + 2) ^ 12 := by
              calc d0 ≤ d0 + 2 := by linarith
                _ = (d0 + 2) * 1 := by ring
                _ ≤ (d0 + 2) * (d0 + 2) ^ 11 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by linarith)
                _ = (d0 + 2) ^ 12 := by ring
            have ha2 : 2 * Cstep265 * d0 + 1 ≤ (2 * Cstep265 + 1) * (d0 + 2) := by
              have h1 : Cstep265 * d0 ≤ Cstep265 * (d0 + 2) :=
                mul_le_mul_of_nonneg_left (by linarith) Cstep265_nonneg
              have h2 : (2 * Cstep265 + 1) * (d0 + 2)
                  = 2 * (Cstep265 * (d0 + 2)) + (d0 + 2) := by ring
              rw [h2]; linarith
            have ha1 : (2 * (j : ℝ) + 1) ≤ 2 * Cstep265 * d0 + 1 := by linarith [hj]
            calc (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
                ≤ ((2 * Cstep265 + 1) * (d0 + 2)) * (B * (d0 + 2) ^ 11)
                    + (d0 + 2) ^ 12 := by
                  apply add_le_add _ ha4
                  exact mul_le_mul_of_nonneg_right (ha1.trans ha2)
                    (mul_nonneg hB (pow_nonneg (by linarith) 11))
              _ = J407 B * (d0 + 2) ^ 12 := by unfold J407; ring
          calc (2 : ℝ) ^ (-(J407 B * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2
              ≤ (2 : ℝ) ^ (-((2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0))
                  * (A0.card : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp))
                  (by positivity)
            _ = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (2 : ℝ) ^ (-d0) *
                  (((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))))
                    * (A0.card : ℝ)) ^ 2 := heq.symm
            _ ≤ (midCount261 A : ℝ) := hprod
            _ ≤ (midCount261 A0 : ℝ) := hmid
        · have hmu'' : (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
              ≤ density261 Ts (box261 Ms) := by
            calc (1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)
                = (1 + 1 / 1024) * ((1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0)) := by
                  rw [pow_succ]; ring
              _ ≤ density261 Ts (box261 Ms) :=
                  (mul_le_mul_of_nonneg_left hmu (by norm_num)).trans hgain
          refine Or.inr ⟨s, Ms, Ts, φA ∘ φs, hTsub, hmu'', ?_, ?_, ?_, ?_,
            PullData.comp hpulls hφA⟩
          · have heqsize : (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                  * (2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11))) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            calc (2 : ℝ) ^ (-((((j + 1 : ℕ)) : ℝ) * (B * (d0 + 2) ^ 11)))
                  * (A0.card : ℝ)
                = (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11))
                    * ((2 : ℝ) ^ (-((j : ℝ) * (B * (d0 + 2) ^ 11)))
                      * (A0.card : ℝ)) := by
                  rw [heqsize]; ring
              _ ≤ (2 : ℝ) ^ (-(B * (d0 + 2) ^ 11)) * (A.card : ℝ) :=
                  mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg (by norm_num) _)
              _ ≤ (Ts.card : ℝ) := hsizes
          · calc ((max 2 s : ℕ) : ℝ)
                ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 := hranks
              _ ≤ (2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8)
                    + (K63_278 : ℝ) * (d0 + 2) ^ 8 := by linarith [hrank]
              _ = 2 + (((j + 1 : ℕ)) : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 := by
                  push_cast; ring
          · have h1 : (midCount261 Ts : ℝ) ≤ (midCount261 A : ℝ) := by
              exact_mod_cast hmids
            exact h1.trans hmid
          · have hμle1 : density261 Ts (box261 Ms) ≤ 1 := density261_le_one hTsub
            have hgle : (1 + 1 / 1024) ^ (j + 1) ≤ (2 : ℝ) ^ d0 := by
              have he : ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                  = (1 + 1 / 1024) ^ (j + 1) := by
                have h2 : (2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0 = 1 := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
                calc ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0
                    = (1 + 1 / 1024) ^ (j + 1) * ((2 : ℝ) ^ (-d0) * (2 : ℝ) ^ d0) := by
                      ring
                  _ = (1 + 1 / 1024) ^ (j + 1) := by rw [h2, mul_one]
              calc (1 + 1 / 1024) ^ (j + 1)
                  = ((1 + 1 / 1024) ^ (j + 1) * (2 : ℝ) ^ (-d0)) * (2 : ℝ) ^ d0 :=
                    he.symm
                _ ≤ 1 * (2 : ℝ) ^ d0 :=
                    mul_le_mul_of_nonneg_right (hmu''.trans hμle1)
                      (Real.rpow_nonneg (by norm_num) _)
                _ = (2 : ℝ) ^ d0 := by ring
            have hlog : (((j + 1 : ℕ)) : ℝ) * Real.log (1 + 1 / 1024)
                ≤ d0 * Real.log 2 := by
              have h := Real.log_le_log
                (pow_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1024) _) hgle
              rwa [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
            exact steps_bound272 hlog

/-- **KM dichotomy with pullback** (Sub535 `km_dichotomy492` over
`iter407_pull`, modulo `UniformStepPull407 B407`): either the
terminal many-triples bound for `A0`, or a dense terminal piece
`T` (density `≥ 1-ε`) with `PullData T A0 φ` and Sub410's
size/rank/step accounting. -/
theorem km_dichotomy_pull492 {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    {d0 ε : ℝ} (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (hstep : UniformStepPull407 B407) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ := by
  obtain ⟨j0, hj0⟩ := pow_unbounded_of_one_lt
    ((1 - ε) * (2 : ℝ) ^ d0) (show (1 : ℝ) < 1 + 1 / 1024 by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have he : (1 - ε) * (2 : ℝ) ^ d0 * (2 : ℝ) ^ (-d0) = 1 - ε := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hρ : (1 - ε) < (1 + 1 / 1024) ^ j0 * (2 : ℝ) ^ (-d0) := by
    have h := mul_lt_mul_of_pos_right hj0 hpos
    rwa [he] at h
  rcases iter407_pull B407_nonneg412 hd0 hstep hsub0 hdens0 hr0 j0 with
    h | h
  · exact Or.inl h
  · obtain ⟨s, Ms, T, φ, hTsub, hdensT, hsize, hrank, hmid, hj, hφ⟩ := h
    exact Or.inr ⟨j0, s, Ms, T, φ, hTsub, hρ.le.trans hdensT, hsize, hrank,
      hmid, hj, hφ⟩

set_option maxHeartbeats 1400000 in
/-- **AP conclusion from the KM dichotomy**: at the Meshalkin scale
`ε = 1/(16k·log(2k))`, `k ≥ 2`, either the many-triples bound holds
for `A0`, or `A0` contains a nontrivial length-`2k` AP, or the
terminal dense piece is thin (every side `< 4k-2` — where a
length-`2k` AP need not exist in the piece; see `.md`). Modulo
`UniformStepPull407 B407`. -/
theorem km_AP_dichotomy_pull492 {r0 : ℕ} {Ns0 : Fin r0 → ℕ}
    {A0 : Finset (Fin r0 → ℤ)} {d0 : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2)
    (hstep : UniformStepPull407 B407) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ (∃ a0 d0 : Fin r0 → ℤ, d0 ≠ 0 ∧ ∀ j < 2 * k, a0 + j • d0 ∈ A0)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧
          1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
            ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ ∧
          ∀ i, Ms i < 4 * k - 2 := by
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ε : ℝ := 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]; positivity
  have hε1 : ε < 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have htmp : (k : ℝ) ≤ (k : ℝ) * Real.log (2 * (k : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hlog1.le hkR.le
      simpa using h
    rw [hεdef, div_lt_one (by positivity : (0 : ℝ) < 16 * (k : ℝ) * Real.log (2 * (k : ℝ)))]
    linarith [htmp, hk2]
  rcases km_dichotomy_pull492 hd0 hsub0 hdens0 hr0 hε0 hε1 hstep with
    h | ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank, hmid, hj, hφ⟩
  · exact Or.inl h
  · by_cases hside : ∃ i0, 4 * k - 2 ≤ Ms i0
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i0, hi0⟩ := hside
      have hMs : ∀ i, 0 < Ms i := by
        intro i
        by_contra hcon
        push_neg at hcon
        have hzi : Ms i = 0 := by omega
        have hcard0 : (box261 Ms).card = 0 := by
          rw [card_box261]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
        have hTcard0 : T.card = 0 := by
          have hle := Finset.card_le_card hTsub
          rw [hcard0] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hTempty : T = ∅ := Finset.card_eq_zero.mp hTcard0
        rw [hTempty] at hdensT
        simp only [density261, Finset.card_empty, Nat.cast_zero, zero_div] at hdensT
        linarith [hdensT, hε1]
      exact exists_AP_in_A_of_dense_pull hφ hk hMs hTsub hdensT i0 hi0
    · refine Or.inr (Or.inr ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank,
        hmid, hj, hφ, ?_⟩)
      intro i
      by_contra hcon
      push_neg at hcon
      exact hside ⟨i, hcon⟩

end Erdos787Analytic.Sub541Pull

#print axioms Erdos787Analytic.Sub541Pull.nextPack_pull267
#print axioms Erdos787Analytic.Sub541Pull.nice_to_box_pull
#print axioms Erdos787Analytic.Sub541Pull.PullData.exists_AP
#print axioms Erdos787Analytic.Sub541Pull.exists_AP_in_dense_box
#print axioms Erdos787Analytic.Sub541Pull.exists_AP_in_A_of_dense_pull
#print axioms Erdos787Analytic.Sub541Pull.no_iff493
#print axioms Erdos787Analytic.Sub541Pull.canonical_pull_not_iff493
#print axioms Erdos787Analytic.Sub541Pull.sumInj_fails493
#print axioms Erdos787Analytic.Sub541Pull.iff_of_sumInj
#print axioms Erdos787Analytic.Sub541Pull.reduced_step_pull
#print axioms Erdos787Analytic.Sub541Pull.rank_one_step_pull
#print axioms Erdos787Analytic.Sub541Pull.iter407_pull
#print axioms Erdos787Analytic.Sub541Pull.km_dichotomy_pull492
#print axioms Erdos787Analytic.Sub541Pull.km_AP_dichotomy_pull492
