import Erdos787Analytic.Sub535Dens490km

/-!
# Sub492 (KM492 discharge attempt) — dyadic descent + KM dichotomy in `ℤ`,
second-moment replacement for the false upper bound, ℤ Meshalkin

Scratch only: `C:\Temp\opencode\sub492_km492.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub537Km492`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub492_km492.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Exact in-tree interfaces read (Sub535Dens490km.lean)

* `DensePiece492 X0 := ∃ P0 P D, (∀ a∈P0, ∀ d∈D, ∀ j<2k, a+j•d∈P) ∧
  (D\{0}).Nonempty ∧ ((P\(X0∩P)).card*(2k) < P0.card)` (:524-528).
* `KM492 X0 γ0 := eta492 k * |X0| ≤ |bad491 X0 (W0of X0) γ0| → DensePiece492 X0`
  (:622-625), `eta492 k = 1/(10000*(9216*k^2))` (:122).
* `false_of_densePiece492` (:544-552): at a produced tuple with
  `X0 = X''.image f`, a dense piece gives a ZMod AP, hence a `ℤ` AP in `X''`,
  contradicting Sub518 `no_fullAP_produced489`.  So over the produced base
  `KM492` is *equivalent* to `|Bad| < η|X0|`; discharging it is kept mass.
* `km_dichotomy492` (:586-598): for `A0 ⊆ box261 Ns0` of density `≥2^{-d0}`,
  rank `max 2 r0 ≤ 2`: either
  `2^{-(J407 B407*(d0+2)^12)} * |A0|^2 ≤ midCount261 A0`, or a dense
  sub-box piece `T ⊆ box261 Ms` with density `≥1-ε`, size loss
  `2^{-(j*B407*(d0+2)^11)}`, rank growth, `midCount T ≤ midCount A0`,
  `j ≤ Cstep265*d0`.  Source: Sub412 `uniformStep412` (`UniformStep407 B407`),
  iterated by Sub410 `iter407`.

## What is proved here (unconditionally, in `ℤ` and by transfer in ZMod)

* §1 `ℤ` row counts: `intRowCount492 A x = #{y∈A : ∃z∈A, x+y=z+z}`,
  monotone in `A`, and `Σ_{x∈A} intRowCount = midRepInt A`
  (`sum_intRowCount492`, via uniqueness of the midpoint `z`); translation
  invariance.  At a produced tuple the ZMod row count of `f x` equals the
  `ℤ` row count (`rowCount_image_f492`, Sub503 `midpoint_iff486`), and the
  `ℤ` bad set `badInt492 X'' γ0` maps under `f` exactly onto
  Sub529 `bad491 (X''.image f)` (`badInt492_image_f`, same card).
* §2 **Correct dyadic descent** (`dyadic_descent492`, `dyadic_density492`):
  halving `[a,a+2^{ℓ+t})` repeatedly, some dyadic subinterval
  `[b,b+2^ℓ)` has `2^t * |A∩J| ≥ |A∩[a,a+2^{ℓ+t})|`, i.e. density
  `dens_A(J) ≥ dens_A(parent)`.  Density does **not** double
  (`dyadic_halves_no_doubling492`: `{0,2}` in `[0,4)`); the prompt's
  "dens ≥ 1/2 interval with `|J| ≥ |Bad̃|/2`" is false in general — the
  correct bound is the one proved.  Corollary for `Bad̃ ⊆ [0,2^m)`
  (`dyadic_bad_interval492`) and the combined dyadic→KM statement
  (`dyadic_bad_then_km492`, §4).
* §4 KM dichotomy specialised to rank-1 `ℤ` boxes (`km_dichotomy_int492`,
  via `initA0265`, `d0 = logb₂((M+1)/|T|)`), applied to `Bad̃` and to
  `Xtil ∩ J` after shifting `J` to `[0,2^ℓ)`; plus the unconditional
  many-triples bound from Sub412 (`exists_KMInput412`).
* §5 **Counting in the many-triples branch, with correct normalisation.**
  `midcount_counting492`: if `c|A|^2 ≤ midRepInt A` and bad rows satisfy
  `rowCount ≤ γ|A|(1-1/dR)`, then
  `c|A|^2 ≤ |Bad|γ|A|(1-1/dR) + (|A|-|Bad|)|A|` (good rows bounded only by
  `|A|`).  Hence `|Bad| ≤ (1-c)/(1-γ(1-1/dR)) * |A|`
  (`badMassBound_of_midcount492`).  The KM coefficient satisfies
  `c = 2^{-J407 B407 (d0+2)^12} ≤ 1/2` (`kmCoeff_le_half492`), while a
  contradiction with `|Bad| ≥ η|A|` would need
  `c > 1 - η(1-γ(1-1/dR)) ≥ 1/2` (`kmCoeff_not_threshold492`).  So the
  many-triples branch **cannot** contradict bad mass by counting alone —
  also because its bound `c|A|^2` is weaker than the random expectation
  `γ|A|^2` by the factor `c/γ ≪ 1` (it is not `discNorm ≥ 1-δ`).
  First-moment insufficiency is also Sub529 `avg_alone_not_kept491`
  (rows `(100,0)`), re-exported as `avg_alone_insufficient492`.
* §6 **Second-moment replacement for the false order-1 upper bound**
  (`bad_card_le_of_variance492`): if `Σ_{x}(rowMean x - 1)^2 ≤ V|X0|` then
  `|Bad| ≤ d^2 V |X0|` (Chebyshev; bad rows contribute `≥1/d^2` each).
  Instantiated at the Sub519 kernel (`kept492_of_variance492`): for
  `V ≤ 1/(20000*(9216k^2)^3)`, bad mass `≤ (η/2)|X0|`, kept mass
  `≥ (1-η)|X0|`.  Hence **`KM492_of_variance492`**: an `L^2` row budget at
  that scale discharges `KM492` at *every* `X0` (in particular at produced
  tuples, where Sub535 `kept_mass492_of_KM492` then gives kept mass).
  This is the correct substitute for Sub529's `rowCount ≤ (1+εup)γ0|X0|`
  (false worst-case, `rowMean` up to `1/γ0`).
* §7 ℤ Meshalkin: a dense interval in `X''` in the scaled sense
  `DenseInterval492` yields a length-`2kf` `ℤ` AP in `X''`
  (`exists_intAP_of_denseInterval492`, from Sub535 `exists_AP_avoid492`),
  hence `False` at produced tuples (`false_of_denseInterval492`, Sub518),
  and `KM492_of_denseIntervalImp492`: *if* bad mass `≥η|X0|` always
  produces such an interval in `X''`, then `KM492` holds at produced tuples.

## Honest flags (what is NOT discharged)

1. The dense branch of `km_dichotomy492`/`km_dichotomy_int492` is a set
   `Tb` in a `ℤ^s` box (rank `s` grows) whose exported statement carries
   **no relation to `A0`** (no `Tb ⊆ A0`, no Freiman map back to `X''`):
   an AP/dense piece there does not give `DensePiece492` in ZMod nor an
   interval in `X''`.  (Sub411's successor is built inside the proof via a
   Freiman homomorphism, but the exported `UniformStep407`/`iter407`
   statements drop that datum.)  A ZMod-native KM increment on the Bohr
   piece `B0 = Bohr(Γ,ρ)`, `Γ` the Sub505 `Spec_{1/2}` basis, is the
   missing theorem; Sub405 is in product `∏ ZMod (Ns' i)`, not single
   `ZMod N` with the Sub505 spectrum.
2. By §5, the many-triples branch plus dyadic descent cannot close the
   argument: correct dyadic bounds (§2) give `dens` preserved, not
   doubled, and the KM coefficient is below the counting threshold.
   The two-cluster obstruction in the prompt is exactly this: good rows
   absorb the deficit in the average.
3. The variance budget of §6 is the remaining analytic input (Fourier:
   `Var(rowMean) = Σ_χ |rel χ|^2|rel 2χ|^2`-type, bounded by the
   equidistribution of `S` on `B0` outside the large spectrum — Sub504/
   Sub511 territory; note Sub527's tuple clause as stated forces
   `γ0≈1`, Sub529 §7, so the budget must be taken in the `L^2` form of §6,
   not as a pointwise Gram bound `≤1+ε` at repeated tuples).
   `KM492_of_variance492` isolates precisely this budget; no stronger
   pointwise hypothesis is used.
4. §7 retained-iso pullback: `exists_intAP_image_of_freimanIso492` (proved:
   a progression in a terminal box pulls back along a retained order-2 iso
   to a progression in the initial set), the exact iter407 dense datum
   (`DenseBoxDatum492`), and the remaining named inputs `NiceToBox492`
   (iso retained by iterated `nice_to_box`), `DenseBoxAP492` (AP in a dense
   terminal box), `ManyTriples492` (many-triples branch, §5 threshold).
   Assembly `KM492_of_pullback492`: dyadic descent + KM dichotomy against
   these interfaces; the resulting `ℤ` AP in `X''` contradicts Sub518
   evens directly (no ZMod Bohr dense piece is needed).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub518Evens
open Erdos787Analytic.Sub503Transfer
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub399Capstone13

namespace Erdos787Analytic.Sub537Km492

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Integer row counts, sum = triple count, translation, ZMod transfer -/

/-- Integer row count: `#{y ∈ A : ∃ z ∈ A, x + y = z + z}`. -/
def intRowCount492 (A : Finset ℤ) (x : ℤ) : ℕ :=
  (A.filter (fun y => ∃ z ∈ A, x + y = z + z)).card

theorem intRowCount492_le (A : Finset ℤ) (x : ℤ) :
    intRowCount492 A x ≤ A.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem intRowCount492_mono {A B : Finset ℤ} (hAB : A ⊆ B) (x : ℤ) :
    intRowCount492 A x ≤ intRowCount492 B x := by
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  obtain ⟨hyA, z, hzA, heq⟩ := hy
  exact ⟨hAB hyA, z, hAB hzA, heq⟩

/-- **Sum of integer row counts = midpoint triple count**: grouping triples
`(x,y,z)` by `x`, each `(x,y)` has at most one midpoint `z`. -/
theorem sum_intRowCount492 (A : Finset ℤ) :
    (∑ x ∈ A, (intRowCount492 A x : ℝ)) = midRepInt A := by
  classical
  have hrow : ∀ x ∈ A, (intRowCount492 A x : ℝ) =
      ∑ y ∈ A, ∑ z ∈ A, (if x + y = z + z then (1 : ℝ) else 0) := by
    intro x hx
    have hterm : ∀ y ∈ A, (if ∃ z ∈ A, x + y = z + z then (1 : ℝ) else 0) =
        ∑ z ∈ A, (if x + y = z + z then (1 : ℝ) else 0) := by
      intro y hy
      rw [Finset.sum_boole]
      by_cases hex : ∃ z ∈ A, x + y = z + z
      · rw [if_pos hex]
        obtain ⟨z0, hz0, heq⟩ := hex
        have hfilter : A.filter (fun z => x + y = z + z) = {z0} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨-, hzz⟩
            linarith [heq, hzz]
          · intro hzz
            subst hzz
            exact ⟨hz0, heq⟩
        rw [hfilter]
        simp
      · rw [if_neg hex]
        have hempty : A.filter (fun z => x + y = z + z) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hzA, hzz⟩
          exact hex ⟨z, hzA, hzz⟩
        rw [hempty]
        simp
    unfold intRowCount492
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl hterm
  rw [Finset.sum_congr rfl hrow]
  unfold midRepInt
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]

/-- Translation invariance of integer row counts. -/
theorem intRowCount492_image_add (A : Finset ℤ) (c x : ℤ) :
    intRowCount492 (A.image (fun y => y + c)) (x + c) = intRowCount492 A x := by
  classical
  unfold intRowCount492
  refine Finset.card_bij (fun y _ => y - c) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy.1
    obtain ⟨z, hz, heq⟩ := hy.2
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    simp only [add_sub_cancel_right]
    refine ⟨hy0, z0, hz0, by linarith [heq]⟩
  · intro a _ b _ h
    omega
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyA, z, hzA, heq⟩ := hy
    refine ⟨y + c, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨y, hyA, rfl⟩,
      z + c, Finset.mem_image.mpr ⟨z, hzA, rfl⟩, by linarith [heq]⟩

/-- Translation invariance of the triple count. -/
theorem midRepInt_image_add492 (A : Finset ℤ) (c : ℤ) :
    midRepInt (A.image (fun y => y + c)) = midRepInt A := by
  have hinj : ∀ x ∈ A, ∀ y ∈ A, (fun z => z + c) x = (fun z => z + c) y → x = y := by
    intro a _ b _ h
    have h' : a + c = b + c := h
    omega
  rw [← sum_intRowCount492, ← sum_intRowCount492, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun n : ℕ => (n : ℝ)) (intRowCount492_image_add A c x)

/-- Integer bad rows at threshold `γ(1-1/(9216k²))|A|` (the `ℤ` form of
Sub529 `bad491`). -/
noncomputable def badInt492 {k : ℕ} (A : Finset ℤ) (γ : ℝ) : Finset ℤ :=
  A.filter (fun x => (intRowCount492 A x : ℝ) <
    γ * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (A.card : ℝ))

theorem mem_badInt492 {k : ℕ} {A : Finset ℤ} {γ : ℝ} {x : ℤ} :
    x ∈ badInt492 (k := k) A γ ↔ x ∈ A ∧
      (intRowCount492 A x : ℝ) <
        γ * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (A.card : ℝ) := by
  simp [badInt492]

theorem badInt492_subset {k : ℕ} {A : Finset ℤ} {γ : ℝ} :
    badInt492 (k := k) A γ ⊆ A :=
  Finset.filter_subset _ _

/-- **Row-count transfer**: at a Freiman order-2 embedding `f`, the ZMod row
count at `f x` (Sub519 kernel, `W0 = 2·X0`) equals the integer row count. -/
theorem rowCount_image_f492 {N₀ : ℕ} [NeZero N₀] {X'' : Finset ℤ} {f : ℤ → ZMod N₀}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {x : ℤ} (hx : x ∈ X'') :
    rowCount489 (X''.image f) (W0of (X''.image f)) (f x) = intRowCount492 X'' x := by
  classical
  have hinj : Set.InjOn f ↑X'' := Sub252MainTerm.injOn_of_freiman252 hf
  unfold rowCount489 intRowCount492 W0of
  symm
  refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨hyX, z, hzX, heq⟩ := hy
    refine ⟨Finset.mem_image.mpr ⟨y, hyX, rfl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨f z, Finset.mem_image.mpr ⟨z, hzX, rfl⟩, ?_⟩
    exact ((midpoint_iff486 hf hx hyX hzX).mpr heq).symm
  · intro a1 ha1 a2 ha2 h
    rw [Finset.mem_filter] at ha1 ha2
    exact hinj (Finset.mem_coe.mpr ha1.1) (Finset.mem_coe.mpr ha2.1) h
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwim, hww⟩ := hw
    obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp hwim
    obtain ⟨w', hw'im, hw'eq⟩ := Finset.mem_image.mp hww
    obtain ⟨z, hzX, rfl⟩ := Finset.mem_image.mp hw'im
    refine ⟨y, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨hyX, z, hzX, ?_⟩
    exact (midpoint_iff486 hf hx hyX hzX).mp hw'eq.symm

/-- **Bad-set transfer**: `f` maps the integer bad set of `X''` onto the
Sub529 bad set of `X''.image f`. -/
theorem badInt492_image_f {k N₀ : ℕ} [NeZero N₀] {X'' : Finset ℤ} {f : ℤ → ZMod N₀}
    {γ0 : ℝ}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hXne : X''.Nonempty) (hγ0 : 0 < γ0) :
    (badInt492 (k := k) X'' γ0).image f =
      bad491 (k := k) (X''.image f) (W0of (X''.image f)) γ0 := by
  classical
  have hcard : (X''.image f).card = X''.card := card_image486 (Finset.Subset.refl _) hf
  have hne : (X''.image f).Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_badInt492] at hx
    rw [mem_bad492 hne hγ0]
    refine ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, ?_⟩
    rw [rowCount_image_f492 hf hx.1, hcard]
    exact hx.2
  · intro hw
    rw [mem_bad492 hne hγ0] at hw
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hw.1
    have h2 := hw.2
    rw [rowCount_image_f492 hf hxX, hcard] at h2
    exact Finset.mem_image.mpr ⟨x, mem_badInt492.mpr ⟨hxX, h2⟩, rfl⟩

theorem badInt492_card_eq {k N₀ : ℕ} [NeZero N₀] {X'' : Finset ℤ} {f : ℤ → ZMod N₀}
    {γ0 : ℝ}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hXne : X''.Nonempty) (hγ0 : 0 < γ0) :
    (badInt492 (k := k) X'' γ0).card =
      (bad491 (k := k) (X''.image f) (W0of (X''.image f)) γ0).card := by
  rw [← badInt492_image_f hf hXne hγ0]
  exact (card_image486 badInt492_subset hf).symm

/-! ## §2. Dyadic descent (correct form: density preserved, not doubled) -/

/-- Points of `A` in the interval `[a, a+L)`. -/
def countIn492 (A : Finset ℤ) (a L : ℤ) : ℕ :=
  (A.filter (fun x => a ≤ x ∧ x < a + L)).card

theorem countIn492_split (A : Finset ℤ) (b L : ℤ) (hL : 0 ≤ L) :
    countIn492 A b (2 * L) = countIn492 A b L + countIn492 A (b + L) L := by
  unfold countIn492
  have hunion : A.filter (fun x => b ≤ x ∧ x < b + 2 * L) =
      (A.filter (fun x => b ≤ x ∧ x < b + L)) ∪
        (A.filter (fun x => b + L ≤ x ∧ x < b + L + L)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxA, h1, h2⟩
      by_cases h3 : x < b + L
      · exact Or.inl ⟨hxA, h1, h3⟩
      · exact Or.inr ⟨hxA, by omega, by omega⟩
    · rintro (⟨hxA, h1, h2⟩ | ⟨hxA, h1, h2⟩)
      · exact ⟨hxA, h1, by omega⟩
      · exact ⟨hxA, by omega, by omega⟩
  have hdisj : Disjoint (A.filter (fun x => b ≤ x ∧ x < b + L))
      (A.filter (fun x => b + L ≤ x ∧ x < b + L + L)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Dyadic descent**: after `t` halvings of `[a, a+2^{ℓ+t})` (always
keeping the denser half), some subinterval `[b, b+2^ℓ)` satisfies
`|A ∩ [a,a+2^{ℓ+t})| ≤ 2^t * |A ∩ [b,b+2^ℓ)|`. -/
theorem dyadic_descent492 (A : Finset ℤ) :
    ∀ (t ℓ : ℕ) (a : ℤ), ∃ b : ℤ, a ≤ b ∧
      b + ((2 ^ ℓ : ℕ) : ℤ) ≤ a + ((2 ^ (ℓ + t) : ℕ) : ℤ) ∧
      ((countIn492 A a ((2 ^ (ℓ + t) : ℕ) : ℤ) : ℝ)) ≤
        (2 : ℝ) ^ t * ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
  intro t
  induction t with
  | zero =>
      intro ℓ a
      refine ⟨a, le_refl _, by simp, ?_⟩
      simp
  | succ t ih =>
      intro ℓ a
      obtain ⟨b, hb1, hb2, hb3⟩ := ih (ℓ + 1) a
      have hlen : ((2 ^ (ℓ + 1) : ℕ) : ℤ) = 2 * ((2 ^ ℓ : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      have hnn : (0 : ℤ) ≤ ((2 ^ ℓ : ℕ) : ℤ) := by positivity
      have hsplit := countIn492_split A b (((2 ^ ℓ : ℕ) : ℤ)) hnn
      rw [← hlen] at hsplit
      have e : ℓ + (t + 1) = (ℓ + 1) + t := by ring
      by_cases hle : countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) ≤
          countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ)
      · refine ⟨b + ((2 ^ ℓ : ℕ) : ℤ), by linarith [hb1, hnn], ?_, ?_⟩
        · rw [e]
          have hbb : b + ((2 ^ ℓ : ℕ) : ℤ) + ((2 ^ ℓ : ℕ) : ℤ) =
              b + ((2 ^ (ℓ + 1) : ℕ) : ℤ) := by rw [hlen]; ring
          rw [hbb]
          exact hb2
        · rw [e]
          have hcast : ((countIn492 A b ((2 ^ (ℓ + 1) : ℕ) : ℤ) : ℝ)) ≤
              2 * ((countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
            rw [hsplit, Nat.cast_add]
            have hcR : ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) ≤
                ((countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
              exact_mod_cast hle
            linarith
          calc ((countIn492 A a ((2 ^ ((ℓ + 1) + t) : ℕ) : ℤ) : ℝ))
              ≤ (2 : ℝ) ^ t * ((countIn492 A b ((2 ^ (ℓ + 1) : ℕ) : ℤ) : ℝ)) := hb3
            _ ≤ (2 : ℝ) ^ t *
                  (2 * ((countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hcast (by positivity)
            _ = (2 : ℝ) ^ (t + 1) *
                  ((countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
                rw [pow_succ]; ring
      · push_neg at hle
        refine ⟨b, hb1, ?_, ?_⟩
        · rw [e]
          linarith [hb2, hlen, hnn]
        · rw [e]
          have hcast : ((countIn492 A b ((2 ^ (ℓ + 1) : ℕ) : ℤ) : ℝ)) ≤
              2 * ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
            rw [hsplit, Nat.cast_add]
            have hcR : ((countIn492 A (b + ((2 ^ ℓ : ℕ) : ℤ)) ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) ≤
                ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
              exact_mod_cast hle.le
            linarith
          calc ((countIn492 A a ((2 ^ ((ℓ + 1) + t) : ℕ) : ℤ) : ℝ))
              ≤ (2 : ℝ) ^ t * ((countIn492 A b ((2 ^ (ℓ + 1) : ℕ) : ℤ) : ℝ)) := hb3
            _ ≤ (2 : ℝ) ^ t *
                  (2 * ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hcast (by positivity)
            _ = (2 : ℝ) ^ (t + 1) * ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) := by
                rw [pow_succ]; ring

/-- Density form of dyadic descent: the subinterval density is at least the
parent density. -/
theorem dyadic_density492 (A : Finset ℤ) (t ℓ : ℕ) (a : ℤ) :
    ∃ b : ℤ, a ≤ b ∧ b + ((2 ^ ℓ : ℕ) : ℤ) ≤ a + ((2 ^ (ℓ + t) : ℕ) : ℤ) ∧
      ((countIn492 A a ((2 ^ (ℓ + t) : ℕ) : ℤ) : ℝ)) / (((2 ^ (ℓ + t) : ℕ) : ℝ)) ≤
        ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) / (((2 ^ ℓ : ℕ) : ℝ)) := by
  obtain ⟨b, hb1, hb2, hb3⟩ := dyadic_descent492 A t ℓ a
  refine ⟨b, hb1, hb2, ?_⟩
  have e : (((2 ^ (ℓ + t) : ℕ) : ℝ)) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ t := by
    simp [pow_add]
  have eℓ : (((2 ^ ℓ : ℕ) : ℝ)) = (2 : ℝ) ^ ℓ := by simp
  rw [div_le_div_iff₀ (by positivity) (by positivity), e, eℓ]
  have hmul := mul_le_mul_of_nonneg_right hb3
    (show (0 : ℝ) ≤ (2 : ℝ) ^ ℓ by positivity)
  calc ((countIn492 A a ((2 ^ (ℓ + t) : ℕ) : ℤ) : ℝ)) * (2 : ℝ) ^ ℓ
      ≤ ((2 : ℝ) ^ t * ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ))) * (2 : ℝ) ^ ℓ := hmul
    _ = ((countIn492 A b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ t) := by ring

/-- Dyadic interval for a set `A ⊆ [0, 2^m)`: count `≥ |A| / 2^t`. -/
theorem dyadic_bad_interval492 {A : Finset ℤ} {m t : ℕ} (ht : t ≤ m)
    (hA : A ⊆ Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)) :
    ∃ b : ℤ, 0 ≤ b ∧ b + ((2 ^ (m - t) : ℕ) : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) ∧
      ((A.card : ℝ)) ≤
        (2 : ℝ) ^ t * ((countIn492 A b ((2 ^ (m - t) : ℕ) : ℤ) : ℝ)) := by
  obtain ⟨b, hb1, hb2, hb3⟩ := dyadic_descent492 A t (m - t) 0
  have e : m - t + t = m := Nat.sub_add_cancel ht
  rw [e] at hb2 hb3
  have hcount : countIn492 A 0 ((2 ^ m : ℕ) : ℤ) = A.card := by
    unfold countIn492
    rw [Finset.filter_true_of_mem]
    intro x hx
    have hxI := hA hx
    rw [Finset.mem_Ico] at hxI
    simp only [zero_add]
    exact hxI
  rw [hcount] at hb3
  refine ⟨b, hb1, ?_, hb3⟩
  simpa using hb2

/-- **Density does not double under halving** (counterexample to the
prompt's `dens ≥ 1/2` descent claim): `{0,2}` in `[0,4)` has density `1/2`,
and both halves have density `1/2`. -/
theorem dyadic_halves_no_doubling492 :
    countIn492 {0, 2} 0 2 = 1 ∧ countIn492 {0, 2} 2 2 = 1 ∧
      countIn492 {0, 2} 0 4 = 2 := by decide

/-! ## §3. KM dichotomy in rank-1 `ℤ`-box form (Sub410/Sub412 via Sub535) -/

/-- **KM dichotomy for `T ⊆ [0,M]` (rank-1 form of Sub535
`km_dichotomy492`)**: with `d0 = logb₂((M+1)/|T|)`, either the many-triples
bound `2^{-(J407 B407 (d0+2)^12)} |T|^2 ≤ midRepInt T`, or a dense piece in
some `ℤ^s` box (no relation to `T` is exported — see the header flags). -/
theorem km_dichotomy_int492 {T : Finset ℤ} {M : ℕ}
    (hT : T ⊆ Finset.Icc (0 : ℤ) (M : ℤ)) (hTpos : 0 < T.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(J407 B407 *
        ((Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) + 2) ^ 12))) *
          (T.card : ℝ) ^ 2 ≤ midRepInt T ∨
      ∃ (j s : ℕ) (Ms : Fin s → ℕ) (Tb : Finset (Fin s → ℤ)),
        Tb ⊆ box261 Ms ∧ 1 - ε ≤ density261 Tb (box261 Ms) ∧
        (2 : ℝ) ^ (-((j : ℝ) * (B407 *
            ((Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) + 2) ^ 11)))) *
              (T.card : ℝ) ≤ (Tb.card : ℝ) ∧
        ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) *
          ((Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) + 2) ^ 8) ∧
        (midCount261 Tb : ℝ) ≤ midRepInt T ∧
        (j : ℝ) ≤ Cstep265 * Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) := by
  classical
  set d0 : ℝ := Real.logb 2 (((M : ℝ) + 1) / (T.card : ℝ)) with hd0def
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
  have hratio : (0 : ℝ) < ((M : ℝ) + 1) / (T.card : ℝ) := by positivity
  have hcardle : (T.card : ℝ) ≤ (M : ℝ) + 1 := by
    have h1 : T.card ≤ (Finset.Icc (0 : ℤ) (M : ℤ)).card := Finset.card_le_card hT
    rw [Int.card_Icc] at h1
    have e : ((M : ℤ) + 1 - 0).toNat = M + 1 := by
      have e2 : (M : ℤ) + 1 - 0 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2, Int.toNat_natCast]
    rw [e] at h1
    have h1R : (T.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    exact h1R
  have hratio1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / (T.card : ℝ) :=
    (one_le_div hTposR).mpr hcardle
  have hd0nn : 0 ≤ d0 := by
    rw [hd0def]
    exact Real.logb_nonneg (by norm_num) hratio1
  have h2d0 : (2 : ℝ) ^ (-d0) = (T.card : ℝ) / ((M : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ d0 = ((M : ℝ) + 1) / (T.card : ℝ) := by
      rw [hd0def]
      exact Real.rpow_logb (by norm_num) (by norm_num) hratio
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hpow, inv_div]
  have hboxcard : ((box261 (fun _ : Fin 1 => M + 1)).card : ℝ) = (M : ℝ) + 1 := by
    simp [card_box261]
  have hdens0 : (2 : ℝ) ^ (-d0) ≤
      density261 (initA0265 T) (box261 (fun _ : Fin 1 => M + 1)) := by
    have heq : density261 (initA0265 T) (box261 (fun _ : Fin 1 => M + 1)) =
        (2 : ℝ) ^ (-d0) := by
      unfold density261
      rw [initA0265_card, hboxcard, h2d0]
    exact heq.ge
  have hsub0 := initA0265_subset hT
  have hr0 : ((max 2 1 : ℕ) : ℝ) ≤ 2 := by norm_num
  rcases km_dichotomy492 (d0 := d0) (ε := ε) hd0nn hsub0 hdens0 hr0 hε0 hε1 with h | h
  · left
    rw [initA0265_card] at h
    rwa [initA0265_midCount] at h
  · right
    obtain ⟨j, s, Ms, Tb, hTb, hden, hsize, hrank, hmid, hj⟩ := h
    rw [initA0265_card] at hsize
    rw [initA0265_midCount] at hmid
    exact ⟨j, s, Ms, Tb, hTb, hden, hsize, hrank, hmid, hj⟩

/-- The unconditional KM many-triples bound (Sub412 `exists_KMInput412`)
in the form used below. -/
theorem midRepInt_lower412492 {C : ℝ} (hC : KMInput230le265 C)
    {M : ℕ} {T : Finset ℤ} (hT : T ⊆ Finset.Icc (0 : ℤ) (M : ℤ))
    (hpos : 0 < T.card) (hle : T.card ≤ M) :
    (T.card : ℝ) ^ 2 *
        Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12)) ≤
      midRepInt T :=
  hC M T hT hpos hle

/-- Dyadic descent on `Bad̃` followed by the KM dichotomy on `Xtil ∩ J`
(shifted to `[0, 2^ℓ]`): the exact two-step route of the prompt, with the
correct dyadic bound of §2. -/
theorem dyadic_bad_then_km492 {k : ℕ} {Xtil : Finset ℤ} {m t : ℕ} (ht : t ≤ m)
    (hXtil : Xtil ⊆ Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)) (γ : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hBadne : (badInt492 (k := k) Xtil γ).Nonempty) :
    ∃ (b : ℤ) (Tb : Finset ℤ), 0 ≤ b ∧
      b + ((2 ^ (m - t) : ℕ) : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) ∧
      Tb = (Xtil.filter (fun x => b ≤ x ∧ x < b + ((2 ^ (m - t) : ℕ) : ℤ))).image
        (fun x => x - b) ∧
      ((badInt492 (k := k) Xtil γ).card : ℝ) ≤ (2 : ℝ) ^ t *
        ((countIn492 (badInt492 (k := k) Xtil γ) b ((2 ^ (m - t) : ℕ) : ℤ) : ℝ)) ∧
      ((2 : ℝ) ^ (-(J407 B407 *
          ((Real.logb 2 ((((2 ^ (m - t) : ℕ) : ℝ) + 1) / (Tb.card : ℝ)) + 2) ^ 12))) *
            (Tb.card : ℝ) ^ 2 ≤ midRepInt Tb ∨
        ∃ (j s : ℕ) (Ms : Fin s → ℕ) (Tbox : Finset (Fin s → ℤ)),
          Tbox ⊆ box261 Ms ∧ 1 - ε ≤ density261 Tbox (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 *
              ((Real.logb 2 ((((2 ^ (m - t) : ℕ) : ℝ) + 1) / (Tb.card : ℝ)) + 2) ^ 11)))) *
                (Tb.card : ℝ) ≤ (Tbox.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) *
            ((Real.logb 2 ((((2 ^ (m - t) : ℕ) : ℝ) + 1) / (Tb.card : ℝ)) + 2) ^ 8) ∧
          (midCount261 Tbox : ℝ) ≤ midRepInt Tb ∧
          (j : ℝ) ≤ Cstep265 *
            Real.logb 2 ((((2 ^ (m - t) : ℕ) : ℝ) + 1) / (Tb.card : ℝ))) := by
  classical
  have hbadsub : badInt492 (k := k) Xtil γ ⊆ Xtil := badInt492_subset
  obtain ⟨b, hb1, hb2, hb3⟩ :=
    dyadic_bad_interval492 (A := badInt492 (k := k) Xtil γ) ht (hbadsub.trans hXtil)
  set Tb : Finset ℤ := (Xtil.filter
    (fun x => b ≤ x ∧ x < b + ((2 ^ (m - t) : ℕ) : ℤ))).image (fun x => x - b) with hTbdef
  have hTbSub : Tb ⊆ Finset.Icc (0 : ℤ) ((2 ^ (m - t) : ℕ) : ℤ) := by
    intro y hy
    rw [hTbdef] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_Icc]
    omega
  have hTbinj : Function.Injective (fun x : ℤ => x - b) := by
    intro a c h
    have h' : a - b = c - b := h
    omega
  have hTbcard : Tb.card =
      (Xtil.filter (fun x => b ≤ x ∧ x < b + ((2 ^ (m - t) : ℕ) : ℤ))).card := by
    rw [hTbdef]
    exact Finset.card_image_of_injective _ hTbinj
  have hcpos : 0 < countIn492 (badInt492 (k := k) Xtil γ) b ((2 ^ (m - t) : ℕ) : ℤ) := by
    by_contra hc
    have hc0 : countIn492 (badInt492 (k := k) Xtil γ) b ((2 ^ (m - t) : ℕ) : ℤ) = 0 :=
      Nat.eq_zero_of_not_pos hc
    rw [hc0] at hb3
    simp only [Nat.cast_zero, mul_zero] at hb3
    have hposR : (0 : ℝ) < ((badInt492 (k := k) Xtil γ).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hBadne
    linarith
  have hcardge : countIn492 (badInt492 (k := k) Xtil γ) b ((2 ^ (m - t) : ℕ) : ℤ) ≤
      Tb.card := by
    rw [hTbcard]
    unfold countIn492
    exact Finset.card_le_card (Finset.filter_subset_filter _ hbadsub)
  have hTbpos : 0 < Tb.card := lt_of_lt_of_le hcpos hcardge
  refine ⟨b, Tb, hb1, hb2, rfl, hb3, ?_⟩
  exact km_dichotomy_int492 hTbSub hTbpos hε0 hε1

/-! ## §4. Counting in the many-triples branch: correct form and insufficiency -/

theorem sum_intRowCount492_split {A B : Finset ℤ} (hB : B ⊆ A) :
    (∑ x ∈ A, (intRowCount492 A x : ℝ)) =
      (∑ x ∈ B, (intRowCount492 A x : ℝ)) +
        (∑ x ∈ A \ B, (intRowCount492 A x : ℝ)) := by
  have h := Finset.sum_sdiff (f := fun x => (intRowCount492 A x : ℝ)) hB
  linarith [h]

/-- **Counting lemma (many-triples branch)**: a lower bound
`c|A|² ≤ midRepInt A` against bad-row upper bounds and the trivial
per-row bound `rowCount ≤ |A|` gives
`c|A|² ≤ |Bad|·γ|A|(1-1/dR) + (|A|-|Bad|)|A|`. -/
theorem midcount_counting492 {A B : Finset ℤ} (hB : B ⊆ A) {c γ dR : ℝ}
    (hmid : c * (A.card : ℝ) ^ 2 ≤ midRepInt A)
    (hbadrow : ∀ x ∈ B, (intRowCount492 A x : ℝ) ≤
      γ * (A.card : ℝ) * (1 - 1 / dR)) :
    c * (A.card : ℝ) ^ 2 ≤
      (B.card : ℝ) * (γ * (A.card : ℝ) * (1 - 1 / dR)) +
        ((A.card : ℝ) - (B.card : ℝ)) * (A.card : ℝ) := by
  classical
  have hsum := sum_intRowCount492 A
  have hsplit := sum_intRowCount492_split hB
  have hBsum : (∑ x ∈ B, (intRowCount492 A x : ℝ)) ≤
      (B.card : ℝ) * (γ * (A.card : ℝ) * (1 - 1 / dR)) := by
    calc (∑ x ∈ B, (intRowCount492 A x : ℝ))
        ≤ ∑ _x ∈ B, γ * (A.card : ℝ) * (1 - 1 / dR) :=
          Finset.sum_le_sum hbadrow
      _ = (B.card : ℝ) * (γ * (A.card : ℝ) * (1 - 1 / dR)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hGsum : (∑ x ∈ A \ B, (intRowCount492 A x : ℝ)) ≤
      ((A \ B).card : ℝ) * (A.card : ℝ) := by
    calc (∑ x ∈ A \ B, (intRowCount492 A x : ℝ))
        ≤ ∑ _x ∈ A \ B, (A.card : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            exact_mod_cast intRowCount492_le A x
      _ = ((A \ B).card : ℝ) * (A.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcarddiff : (((A \ B).card : ℝ)) = (A.card : ℝ) - (B.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB,
      Nat.cast_sub (Finset.card_le_card hB)]
  rw [hcarddiff] at hGsum
  linarith [hmid, hsum, hsplit, hBsum, hGsum]

/-- **Bad-mass bound from a many-triples coefficient**: the best conclusion
counting gives is `|Bad| ≤ (1-c)/(1-γ(1-1/dR)) · |A|`. -/
theorem badMassBound_of_midcount492 {A B : Finset ℤ} (hB : B ⊆ A)
    (hAne : A.Nonempty) {c γ dR : ℝ}
    (hmid : c * (A.card : ℝ) ^ 2 ≤ midRepInt A)
    (hbadrow : ∀ x ∈ B, (intRowCount492 A x : ℝ) ≤
      γ * (A.card : ℝ) * (1 - 1 / dR))
    (hγlt : γ * (1 - 1 / dR) < 1) :
    (B.card : ℝ) ≤ ((1 - c) / (1 - γ * (1 - 1 / dR))) * (A.card : ℝ) := by
  classical
  have hcount := midcount_counting492 hB hmid hbadrow
  have ha : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  have h2 : (A.card : ℝ) * (B.card : ℝ) * (1 - γ * (1 - 1 / dR)) ≤
      (1 - c) * (A.card : ℝ) ^ 2 := by
    have e : (B.card : ℝ) * (γ * (A.card : ℝ) * (1 - 1 / dR)) +
        ((A.card : ℝ) - (B.card : ℝ)) * (A.card : ℝ) =
        (A.card : ℝ) ^ 2 - (A.card : ℝ) * (B.card : ℝ) * (1 - γ * (1 - 1 / dR)) := by
      ring
    rw [e] at hcount
    linarith
  have key : (B.card : ℝ) * (1 - γ * (1 - 1 / dR)) ≤ (1 - c) * (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ ha).mp
    calc ((B.card : ℝ) * (1 - γ * (1 - 1 / dR))) * (A.card : ℝ)
        = (A.card : ℝ) * (B.card : ℝ) * (1 - γ * (1 - 1 / dR)) := by ring
      _ ≤ (1 - c) * (A.card : ℝ) ^ 2 := h2
      _ = ((1 - c) * (A.card : ℝ)) * (A.card : ℝ) := by ring
  have hpos : (0 : ℝ) < 1 - γ * (1 - 1 / dR) := sub_pos.mpr hγlt
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact key

/-- The KM many-triples coefficient is at most `1/2`. -/
theorem kmCoeff_le_half492 {d0 : ℝ} (hd0 : 0 ≤ d0) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) ≤ 1 / 2 := by
  have hB : 0 ≤ B407 := B407_nonneg412
  have hJ : (1 : ℝ) ≤ J407 B407 := by
    unfold J407
    have h1 := mul_nonneg
      (show (0 : ℝ) ≤ 2 * Cstep265 + 1 by linarith [Cstep265_nonneg]) hB
    linarith
  have hD : (1 : ℝ) ≤ (d0 + 2) ^ 12 := one_le_pow₀ (by linarith)
  have hE : (1 : ℝ) ≤ J407 B407 * (d0 + 2) ^ 12 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ J407 B407 * (d0 + 2) ^ 12 :=
          mul_le_mul hJ hD zero_le_one (zero_le_one.trans hJ)
  calc (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12))
      ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hE)
    _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num

/-- **Threshold insufficiency**: contradicting `|Bad| ≥ η|A|` by counting
would need `c > 1 - η(1-γ(1-1/dR)) ≥ 1/2`, but the KM coefficient is
`≤ 1/2`. -/
theorem kmCoeff_not_threshold492 {η γt d0 : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hγt0 : 0 ≤ γt) (hγt1 : γt ≤ 1) (hd0 : 0 ≤ d0) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) ≤ 1 - η * (1 - γt) := by
  have hc := kmCoeff_le_half492 hd0
  have hmul : η * (1 - γt) ≤ η :=
    mul_le_of_le_one_right hη0 (by linarith)
  linarith

/-- Re-export of Sub529's necessity counterexample: the averaged bound
alone (first moment) does not give kept mass. -/
theorem avg_alone_insufficient492 :
    ∃ r : Fin 2 → ℝ, (∀ i, 0 ≤ r i) ∧ (1 : ℝ) ≤ (∑ i, r i) / 2 ∧
      ((Finset.univ.filter
        (fun i => 1 - 1 / (9216 * (1 : ℝ) ^ 2) ≤ r i)).card : ℝ) <
        (1 - 1 / (10000 * (9216 * (1 : ℝ) ^ 2))) * 2 :=
  avg_alone_not_kept491

/-! ## §5. Second moment: variance budget replaces the false upper bound -/

/-- **Chebyshev bad-mass bound**: if `Σ_x (r x - 1)^2 ≤ V|s|`, the rows
below `1 - 1/dR` number at most `dR^2 * V * |s|`. -/
theorem bad_card_le_of_variance492 {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {dR V : ℝ} (hdR : 0 < dR)
    (hvar : (∑ x ∈ s, (r x - 1) ^ 2) ≤ V * (s.card : ℝ)) :
    (((s.filter (fun x => ¬(1 - 1 / dR ≤ r x))).card : ℝ)) ≤
      dR ^ 2 * V * (s.card : ℝ) := by
  classical
  have hdRne : dR ≠ 0 := hdR.ne'
  set B : Finset ι := s.filter (fun x => ¬(1 - 1 / dR ≤ r x)) with hBdef
  have hterm : ∀ x ∈ B, (1 / dR) ^ 2 ≤ (r x - 1) ^ 2 := by
    intro x hx
    rw [hBdef, Finset.mem_filter] at hx
    have hlt : r x < 1 - 1 / dR := not_le.mp hx.2
    have h1 : (0 : ℝ) < (1 - r x) - 1 / dR := by linarith
    have h2 : (0 : ℝ) < (1 - r x) + 1 / dR := by
      have hpos : (0 : ℝ) < 1 / dR := by positivity
      linarith
    nlinarith [mul_pos h1 h2]
  have hsumB : (B.card : ℝ) * (1 / dR) ^ 2 ≤ ∑ x ∈ B, (r x - 1) ^ 2 := by
    calc (B.card : ℝ) * (1 / dR) ^ 2 = ∑ _x ∈ B, (1 / dR) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, (r x - 1) ^ 2 := Finset.sum_le_sum hterm
  have hsumle : (∑ x ∈ B, (r x - 1) ^ 2) ≤ ∑ x ∈ s, (r x - 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => by positivity)
  have hle : (B.card : ℝ) * (1 / dR) ^ 2 ≤ V * (s.card : ℝ) :=
    le_trans hsumB (le_trans hsumle hvar)
  have hmul := mul_le_mul_of_nonneg_left hle
    (show (0 : ℝ) ≤ dR ^ 2 by positivity)
  have e : dR ^ 2 * ((B.card : ℝ) * (1 / dR) ^ 2) = (B.card : ℝ) := by
    field_simp
  rw [e] at hmul
  calc (B.card : ℝ) ≤ dR ^ 2 * (V * (s.card : ℝ)) := hmul
    _ = dR ^ 2 * V * (s.card : ℝ) := by ring

/-- **Kept mass from an `L^2` row budget** at the Sub519 kernel: with
`V ≤ 1/(20000·(9216k²)^3)`, bad mass is `≤ (η/2)|X0|` and kept mass
`≥ (1-η)|X0|`, `η = eta492 k`. -/
theorem kept492_of_variance492 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 V : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hvar : (∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 x - 1) ^ 2) ≤
      V * (X0.card : ℝ))
    (hV : V ≤ 1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3)) :
    (1 - eta492 k) * (X0.card : ℝ) ≤
        ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) ∧
      ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) ≤
        (eta492 k / 2) * (X0.card : ℝ) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdR : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  have hdRne : (9216 * (k : ℝ) ^ 2) ≠ 0 := hdR.ne'
  have hbadle := bad_card_le_of_variance492 X0
    (rowMeanZ491 X0 (W0of X0) γ0) hdR hvar
  have hbadle' : ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) ≤
      (9216 * (k : ℝ) ^ 2) ^ 2 * V * (X0.card : ℝ) := hbadle
  have hbudget : (9216 * (k : ℝ) ^ 2) ^ 2 * V * (X0.card : ℝ) ≤
      (eta492 k / 2) * (X0.card : ℝ) := by
    have h1 : (9216 * (k : ℝ) ^ 2) ^ 2 * V ≤ eta492 k / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hV
        (show (0 : ℝ) ≤ (9216 * (k : ℝ) ^ 2) ^ 2 by positivity)
      have e : (9216 * (k : ℝ) ^ 2) ^ 2 *
          (1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3)) = eta492 k / 2 := by
        unfold eta492; field_simp; ring
      rwa [e] at hmul
    calc (9216 * (k : ℝ) ^ 2) ^ 2 * V * (X0.card : ℝ)
        = ((9216 * (k : ℝ) ^ 2) ^ 2 * V) * (X0.card : ℝ) := by ring
      _ ≤ (eta492 k / 2) * (X0.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hbad2 : ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) ≤
      (eta492 k / 2) * (X0.card : ℝ) := le_trans hbadle' hbudget
  have hpart : (kept491 (k := k) X0 (W0of X0) γ0).card +
        (bad491 (k := k) X0 (W0of X0) γ0).card = X0.card :=
    Finset.card_filter_add_card_filter_not (s := X0)
      (fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMeanZ491 X0 (W0of X0) γ0 x)
  have hpartR : ((kept491 (k := k) X0 (W0of X0) γ0).card : ℝ) +
        ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) = (X0.card : ℝ) := by
    exact_mod_cast hpart
  have heta : (0 : ℝ) ≤ eta492 k := (eta492_pos hk).le
  have hnR : (0 : ℝ) ≤ (X0.card : ℝ) := Nat.cast_nonneg _
  have hhalf : (eta492 k / 2) * (X0.card : ℝ) ≤ eta492 k * (X0.card : ℝ) := by
    nlinarith [mul_nonneg heta hnR]
  refine ⟨?_, hbad2⟩
  have e : (1 - eta492 k) * (X0.card : ℝ) =
      (X0.card : ℝ) - eta492 k * (X0.card : ℝ) := by ring
  rw [e]
  linarith [hbad2, hpartR, hhalf]

/-- **KM492 discharged modulo the `L^2` budget**: if the row means at `X0`
satisfy `Σ_x (rowMean x - 1)^2 ≤ V|X0|` with
`V ≤ 1/(20000·(9216k²)^3)`, then `KM492 X0 γ0` holds (bad mass is
`≤ (η/2)|X0| < η|X0|`, so the antecedent of `KM492` is impossible). -/
theorem KM492_of_variance492 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 V : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hvar : (∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 x - 1) ^ 2) ≤
      V * (X0.card : ℝ))
    (hV : V ≤ 1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3)) :
    KM492 (k := k) X0 γ0 := by
  obtain ⟨-, hbad2⟩ := kept492_of_variance492 hk hX0 hγ0 hvar hV
  intro hge
  have hpos : (0 : ℝ) < eta492 k * (X0.card : ℝ) :=
    mul_pos (eta492_pos hk) (by exact_mod_cast Finset.card_pos.mpr hX0)
  have e : (eta492 k / 2) * (X0.card : ℝ) = (eta492 k * (X0.card : ℝ)) / 2 := by
    ring
  rw [e] at hbad2
  have hcontra : False := by linarith [hge, hbad2, hpos]
  exact False.elim hcontra

/-- KM492 from a strict bad-mass bound (the vacuous form of the
equivalence of §header). -/
theorem KM492_of_badMassLt492 {k N : ℕ} [NeZero N] {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (h : ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) <
      eta492 k * (X0.card : ℝ)) :
    KM492 (k := k) X0 γ0 := by
  intro hge
  have hcontra : False := by linarith [h, hge]
  exact False.elim hcontra

/-- At a produced tuple: kept mass from the `L^2` budget, via
`KM492_of_variance492` fed into Sub535 `kept_mass492_of_KM492`. -/
theorem kept_mass_produced_of_variance492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀} {γ0 V : ℝ}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hkf : 0 < kf) (hγ0 : 0 < γ0)
    (hvar : (∑ x ∈ X''.image f,
        (rowMeanZ491 (X''.image f) (W0of (X''.image f)) γ0 x - 1) ^ 2) ≤
      V * ((X''.image f).card : ℝ))
    (hV : V ≤ 1 / (20000 * (9216 * (kf : ℝ) ^ 2) ^ 3)) :
    (1 - eta492 kf) * ((X''.image f).card : ℝ) ≤
      ((kept491 (k := kf) (X''.image f) (W0of (X''.image f)) γ0).card : ℝ) := by
  have hprod0 := hprod
  have hXne : X''.Nonempty := by
    obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
      hXpne, _hthrXp, _hXsub, hhalf, _hf2, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod0
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXpposR]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hne : (X''.image f).Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  exact Sub535Dens490km.kept_mass492_of_KM492 hprod hf
    (KM492_of_variance492 hkf hne hγ0 hvar hV)

/-! ## §6. ℤ Meshalkin: dense interval `⇒` AP in `X''` `⇒` False at produced -/

/-- **Dense interval datum in `ℤ`**: starts in `[l, l+M]`, differences in
`[1, M]`, all length-`2kf` AP points in `[l, l+M+2kf·M]`, holes few enough
for Meshalkin (`holes·(2kf) < M+1`). -/
def DenseInterval492 {kf : ℕ} (Xtil : Finset ℤ) : Prop :=
  ∃ (l : ℤ) (M : ℕ), 0 < M ∧
    (((Finset.Icc l (l + (((M + 2 * kf * M : ℕ)) : ℤ))) \ Xtil).card * (2 * kf) < M + 1)

theorem exists_intAP_of_denseInterval492 {kf : ℕ} (hkf : 1 ≤ kf)
    {Xtil : Finset ℤ} (h : DenseInterval492 (kf := kf) Xtil) :
    ∃ a d : ℤ, d ≠ 0 ∧ ∀ j < 2 * kf, a + j • d ∈ Xtil := by
  classical
  obtain ⟨l, M, hM, hholes⟩ := h
  set P : Finset ℤ := Finset.Icc l (l + (((M + 2 * kf * M : ℕ)) : ℤ)) with hPdef
  set P0 : Finset ℤ := Finset.Icc l (l + (M : ℤ)) with hP0def
  set D : Finset ℤ := Finset.Icc 1 (M : ℤ) with hDdef
  have hP0card : P0.card = M + 1 := by
    rw [hP0def, Int.card_Icc]
    have e1 : l + (M : ℤ) + 1 - l = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, Int.toNat_natCast]
  have hPA : P \ (Xtil ∩ P) = P \ Xtil := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hxP, hx⟩
      exact ⟨hxP, fun hxX => hx ⟨hxX, hxP⟩⟩
    · rintro ⟨hxP, hxX⟩
      exact ⟨hxP, fun hx => hxX hx.1⟩
  have hDne : (D \ {0}).Nonempty := by
    refine ⟨1, ?_⟩
    rw [hDdef, Finset.mem_sdiff]
    refine ⟨Finset.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hM⟩, by simp⟩
  have hAP : ∀ a ∈ P0, ∀ d ∈ D, ∀ j < 2 * kf, a + j • d ∈ P := by
    intro a ha d hd j hj
    rw [hP0def, Finset.mem_Icc] at ha
    rw [hDdef, Finset.mem_Icc] at hd
    rw [hPdef, Finset.mem_Icc]
    have hcast : (((M + 2 * kf * M : ℕ)) : ℤ) =
        (M : ℤ) + 2 * (kf : ℤ) * (M : ℤ) := by push_cast; ring
    rw [nsmul_eq_mul, hcast]
    have hj2 : (j : ℤ) ≤ 2 * (kf : ℤ) := by
      have hjk : j ≤ 2 * kf := by omega
      exact_mod_cast hjk
    have hjd : (j : ℤ) * d ≤ 2 * (kf : ℤ) * (M : ℤ) :=
      mul_le_mul hj2 hd.2 (by linarith [hd.1]) (by positivity)
    have hnn : (0 : ℤ) ≤ (j : ℤ) * d :=
      mul_nonneg (Int.natCast_nonneg j) (by linarith [hd.1])
    constructor <;> linarith [ha.1, ha.2, hjd, hnn]
  have hdense : (P \ (Xtil ∩ P)).card * (2 * kf) < P0.card := by
    rw [hPA, hP0card]
    exact hholes
  obtain ⟨a, _haP0, d, _hdD, hd0, hpts⟩ :=
    exists_AP_avoid492 (P0 := P0) (P := P) (A := Xtil ∩ P) (D := D) (L := 2 * kf)
      (by omega) hAP Finset.inter_subset_right hDne hdense
  exact ⟨a, d, hd0, fun j hj => (Finset.mem_inter.mp (hpts j hj)).1⟩

/-- **Dense intervals in `X''` are impossible at produced tuples**
(Meshalkin + evens, `ℤ` form). -/
theorem false_of_denseInterval492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (h : DenseInterval492 (kf := kf) X'') : False := by
  have hkf1 : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  obtain ⟨a, d, hd0, hpts⟩ := exists_intAP_of_denseInterval492 hkf1 h
  exact Sub518Evens.no_fullAP_produced489 hprod hd0
    (show 2 * kf ≤ (2 * kf - 1) + 2 by omega)
    (fun j hj => by
      have hjp : j < 2 * kf := by omega
      simpa [nsmul_eq_mul] using hpts j hjp)

/-- **KM492 at produced tuples modulo the dense-interval implication**:
if bad mass `≥ η|X0|` (at `X0 = X''.image f`) always yields a dense
interval in `X''`, then `KM492` holds at the produced tuple. -/
theorem KM492_of_denseIntervalImp492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀} {γ0 : ℝ}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (himp : eta492 kf * ((X''.image f).card : ℝ) ≤
        ((bad491 (k := kf) (X''.image f) (W0of (X''.image f)) γ0).card : ℝ) →
      DenseInterval492 (kf := kf) X'') :
    KM492 (k := kf) (X''.image f) γ0 := by
  intro hge
  exact False.elim (false_of_denseInterval492 hprod (himp hge))

/-! ## §7. Retained-isomorphism pullback interface (Sub406/Sub410 gap) -/

/-- `X''` is nonempty at a produced tuple (halving from `Xp`). -/
theorem Xpp_nonempty_of_produced492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f) :
    X''.Nonempty := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hXpposR : (0 : ℝ) < (Xp.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hXpne
  have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXpposR]
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

/-- **Freiman pullback of a progression** (forward preservation + injectivity
on the terminal set): a progression `a + j•d ∈ T` (`d ≠ 0`) maps under an
order-2 Freiman map `φ` (both directions on `T`, as retained by a
`nice_to_box` step) to a progression in `T.image φ` with nonzero step.
This is the pullback half of the missing infrastructure; it is proved here
unconditionally. -/
theorem exists_intAP_image_of_freimanIso492 {α : Type*} [AddCommGroup α]
    [DecidableEq α] {T : Finset α} {φ : α → ℤ}
    (hhom : ∀ x ∈ T, ∀ y ∈ T, ∀ u ∈ T, ∀ v ∈ T, x + y = u + v →
      φ x + φ y = φ u + φ v)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y)
    {a d : α} {L : ℕ} (hd : d ≠ 0) (hL2 : 2 ≤ L)
    (hAP : ∀ j < L, a + j • d ∈ T) :
    ∃ x0 step : ℤ, step ≠ 0 ∧ ∀ j < L, x0 + (j : ℤ) * step ∈ T.image φ := by
  classical
  set y : ℕ → ℤ := fun j => φ (a + j • d) with hydef
  have hrel : ∀ {i j k : ℕ}, i < L → j < L → k < L → i + j = 2 * k →
      y i + y j = y k + y k := by
    intro i j k hi hj hk hijk
    have hdom : (a + i • d) + (a + j • d) = (a + k • d) + (a + k • d) := by
      have e1 : (a + i • d) + (a + j • d) = (a + a) + (i + j) • d := by
        rw [add_nsmul]; abel
      have e2 : (a + k • d) + (a + k • d) = (a + a) + (2 * k) • d := by
        rw [show (2 * k) = k + k by ring, add_nsmul]; abel
      rw [e1, e2, hijk]
    show φ (a + i • d) + φ (a + j • d) = φ (a + k • d) + φ (a + k • d)
    exact hhom _ (hAP i hi) _ (hAP j hj) _ (hAP k hk) _ (hAP k hk) hdom
  set step : ℤ := y 1 - y 0 with hstepdef
  have hstepne : step ≠ 0 := by
    intro hstep0
    have hy10 : y 1 = y 0 := sub_eq_zero.mp hstep0
    have hpp := hinj (a + 1 • d) (hAP 1 (by omega)) (a + 0 • d)
      (hAP 0 (by omega)) hy10
    simp only [one_nsmul, zero_nsmul, add_zero] at hpp
    exact hd (by simpa using hpp)
  have hAPy : ∀ j < L, y j = y 0 + (j : ℤ) * step := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      by_cases hj1 : j = 1
      · subst hj1
        rw [hstepdef]
        push_cast
        ring
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hj' : j' < L := by omega
        have hj'1 : j' + 1 < L := by omega
        have h1 := ih j' (by omega) hj'
        have h2 := ih (j' + 1) (by omega) hj'1
        have hr := hrel hj' hj (k := j' + 1) (by omega) (by ring)
        rw [h1, h2] at hr
        push_cast at hr ⊢
        linarith
  refine ⟨y 0, step, hstepne, fun j hj => ?_⟩
  have hmem : y j ∈ T.image φ :=
    Finset.mem_image.mpr ⟨a + j • d, hAP j hj, rfl⟩
  rwa [hAPy j hj] at hmem

/-- **Terminal dense-box datum** (the exported conclusions of Sub535
`km_dichotomy492` / `iter407` for a terminal piece `T ⊆ box261 Ms`, with
initial cardinal `A0card` and initial triple count `midA0`).  Note: no
relation of `T` to the initial set `A0` is part of this datum — that is
exactly the forgotten `nice_to_box` iso. -/
def DenseBoxDatum492 {s : ℕ} (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
    (ε : ℝ) (j : ℕ) (d0 A0card midA0 : ℝ) : Prop :=
  T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
    (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * A0card ≤ (T.card : ℝ) ∧
    ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
    (midCount261 T : ℝ) ≤ midA0 ∧
    (j : ℝ) ≤ Cstep265 * d0

/-- **Missing infrastructure (i): retained iso.**  The iterated
`nice_to_box` step (Sub406, consumed by Sub410 `iter407` and Sub535
`km_dichotomy492`) should produce, for the terminal dense piece `T`, an
order-2 Freiman map `φ` from `T` into the initial set `A0` (forward
preservation of pair-sum equalities, injectivity on `T`, image in `A0`).
The exported statements forget `φ`; this interface names exactly it. -/
def NiceToBox492 {kf : ℕ} (A0 : Finset ℤ) (ε : ℝ) : Prop :=
  ∀ {s : ℕ} {Ms : Fin s → ℕ} {T : Finset (Fin s → ℤ)} {j : ℕ} {d0 : ℝ},
    DenseBoxDatum492 Ms T ε j d0 (A0.card : ℝ) (midRepInt A0) →
    ∃ φ : (Fin s → ℤ) → ℤ,
      (∀ x ∈ T, ∀ y ∈ T, ∀ u ∈ T, ∀ v ∈ T, x + y = u + v →
        φ x + φ y = φ u + φ v) ∧
      (∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y) ∧
      (∀ x ∈ T, φ x ∈ A0)

/-- **Missing infrastructure (ii): AP in a dense terminal box**
(Meshalkin/Szemerédi in `ℤ^s` at the iter407 size/rank accounting). -/
def DenseBoxAP492 {kf : ℕ} (ε : ℝ) : Prop :=
  ∀ {s : ℕ} {Ms : Fin s → ℕ} {T : Finset (Fin s → ℤ)} {j : ℕ} {d0 : ℝ}
    {A0card midA0 : ℝ},
    DenseBoxDatum492 Ms T ε j d0 A0card midA0 →
    ∃ a d : (Fin s → ℤ), d ≠ 0 ∧ ∀ i < 2 * kf, a + i • d ∈ T

/-- **Dense terminal datum ⇒ AP in the initial set**, modulo the two named
interfaces (i)+(ii): the box AP pulls back along the retained iso
(`exists_intAP_image_of_freimanIso492`, proved above). -/
theorem exists_AP_of_denseBoxDatum492 {kf : ℕ} {A0 : Finset ℤ} {ε : ℝ}
    (hNice : NiceToBox492 (kf := kf) A0 ε)
    (hBoxAP : DenseBoxAP492 (kf := kf) ε)
    {s : ℕ} {Ms : Fin s → ℕ} {T : Finset (Fin s → ℤ)} {j : ℕ} {d0 : ℝ}
    (hkf : 1 ≤ kf)
    (hdat : DenseBoxDatum492 Ms T ε j d0 (A0.card : ℝ) (midRepInt A0)) :
    ∃ x0 step : ℤ, step ≠ 0 ∧ ∀ i < 2 * kf, x0 + (i : ℤ) * step ∈ A0 := by
  classical
  obtain ⟨φ, hhom, hinj, hφsub⟩ := hNice hdat
  obtain ⟨a, d, hd0, hAPbox⟩ := hBoxAP hdat
  obtain ⟨x0, step, hstep, hAPim⟩ :=
    exists_intAP_image_of_freimanIso492 hhom hinj hd0 (by omega) hAPbox
  refine ⟨x0, step, hstep, fun i hi => ?_⟩
  obtain ⟨z, hzT, hzi⟩ := Finset.mem_image.mp (hAPim i hi)
  rw [← hzi]
  exact hφsub z hzT

/-- **Missing branch input (iii): many-triples contradiction.**  For a
dyadic piece `Tb` (shifted `Xtil ∩ J`) with the dyadic bad-count bound,
the KM many-triples bound `c|Tb|² ≤ midRepInt Tb` (with the Sub535
coefficient at `d0 = logb₂((2^ℓ+1)/|Tb|)`) should contradict bad mass.
This is *not* supplied by `km_dichotomy492`: §4 proves the KM coefficient
is below the counting threshold (`kmCoeff_not_threshold492`), so this
interface is exactly the remaining analytic content of that branch. -/
def ManyTriples492 {kf : ℕ} (Xtil : Finset ℤ) (γ0 : ℝ) : Prop :=
  ∀ (b : ℤ) (ℓ t : ℕ) (Tb : Finset ℤ),
    Tb = (Xtil.filter (fun x => b ≤ x ∧ x < b + ((2 ^ ℓ : ℕ) : ℤ))).image
      (fun x => x - b) →
    ((badInt492 (k := kf) Xtil γ0).card : ℝ) ≤ (2 : ℝ) ^ t *
      ((countIn492 (badInt492 (k := kf) Xtil γ0) b ((2 ^ ℓ : ℕ) : ℤ) : ℝ)) →
    (2 : ℝ) ^ (-(J407 B407 *
        ((Real.logb 2 ((((2 ^ ℓ : ℕ) : ℝ) + 1) / (Tb.card : ℝ)) + 2) ^ 12))) *
          (Tb.card : ℝ) ^ 2 ≤ midRepInt Tb → False

/-- **KM492 at produced tuples, modulo the named pullback interfaces**:
bad mass `≥ η|X0|` at `X0 = X''.image f` transfers to `Bad̃ ⊆ X''`
(§1), dyadic descent + KM dichotomy (§2–§3, `dyadic_bad_then_km492`) gives
a terminal piece; the dense branch pulls an AP back into the dyadic piece
and hence into `X''` (interfaces (i)+(ii) + the proved pullback lemma),
contradicting Sub518 evens; the many-triples branch is interface (iii).
Hence `KM492` holds.  (Compare `KM492_of_variance492`: the `L^2` budget
discharges the same conclusion through the averaged branch instead.) -/
theorem KM492_of_pullback492 {kf N₀ : ℕ} [NeZero N₀] (hkf : 1 ≤ kf)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀} {γ0 : ℝ}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hγ0 : 0 < γ0)
    {m t : ℕ} (ht : t ≤ m)
    (hm : X'' ⊆ Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ))
    (hNice : ∀ A0 : Finset ℤ, NiceToBox492 (kf := kf) A0
      (1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))))
    (hBoxAP : DenseBoxAP492 (kf := kf)
      (1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)))))
    (hMany : ManyTriples492 (kf := kf) X'' γ0) :
    KM492 (k := kf) (X''.image f) γ0 := by
  classical
  set ε : ℝ := 1 / (16 * (kf : ℝ) * Real.log (2 * (kf : ℝ))) with hεdef
  have hkfR1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkfR : (0 : ℝ) < (kf : ℝ) := by linarith
  have hlogpos : (0 : ℝ) < Real.log (2 * (kf : ℝ)) :=
    Real.log_pos (by linarith)
  have hdenpos : (0 : ℝ) < 16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)) :=
    mul_pos (mul_pos (by norm_num) hkfR) hlogpos
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact one_div_pos.mpr hdenpos
  have hε1 : ε < 1 := by
    have hlogge : Real.log 2 ≤ Real.log (2 * (kf : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2 := Real.log_two_gt_d9
    have h1 : (1 : ℝ) * Real.log 2 ≤
        (kf : ℝ) * Real.log (2 * (kf : ℝ)) :=
      mul_le_mul hkfR1 hlogge (Real.log_pos (by norm_num)).le (by linarith)
    have hden : (1 : ℝ) < 16 * (kf : ℝ) * Real.log (2 * (kf : ℝ)) := by
      nlinarith [h1, hlog2]
    rw [hεdef, div_lt_one hdenpos]
    exact hden
  intro hge
  have hXne : X''.Nonempty := Xpp_nonempty_of_produced492 hprod
  have hcardimg : (X''.image f).card = X''.card :=
    card_image486 (Finset.Subset.refl _) hf
  have hbadcard : ((badInt492 (k := kf) X'' γ0).card : ℝ) =
      ((bad491 (k := kf) (X''.image f) (W0of (X''.image f)) γ0).card : ℝ) := by
    exact_mod_cast badInt492_card_eq hf hXne hγ0
  have hbadge : eta492 kf * (X''.card : ℝ) ≤
      ((badInt492 (k := kf) X'' γ0).card : ℝ) := by
    rw [hcardimg] at hge
    rw [← hbadcard] at hge
    exact hge
  have hBadne : (badInt492 (k := kf) X'' γ0).Nonempty :=
    Finset.card_pos.mp (by
      have hposR : (0 : ℝ) < ((badInt492 (k := kf) X'' γ0).card : ℝ) :=
        lt_of_lt_of_le
          (mul_pos (eta492_pos hkf)
            (by exact_mod_cast Finset.card_pos.mpr hXne)) hbadge
      exact_mod_cast hposR)
  obtain ⟨b, Tb, _hb1, _hb2, hTbEq, hcount, hbranches⟩ :=
    dyadic_bad_then_km492 ht hm γ0 hε0 hε1 hBadne
  have hkf2kf : 2 * kf ≤ (2 * kf - 1) + 2 := by omega
  rcases hbranches with hmanyc | hdense
  · exact False.elim (hMany b (m - t) t Tb hTbEq hcount hmanyc)
  · obtain ⟨j, s, Ms, Tbox, hTsub, hden, hsize, hrank, hmidT, hj⟩ := hdense
    have hdat : DenseBoxDatum492 Ms Tbox ε j
        (Real.logb 2 ((((2 ^ (m - t) : ℕ) : ℝ) + 1) / (Tb.card : ℝ)))
        (Tb.card : ℝ) (midRepInt Tb) :=
      ⟨hTsub, hden, hsize, hrank, hmidT, hj⟩
    obtain ⟨x0, step, hstep, hAPTb⟩ :=
      exists_AP_of_denseBoxDatum492 (hNice Tb) hBoxAP hkf hdat
    have htrans : ∀ i < 2 * kf, (x0 + b) + (i : ℤ) * step ∈ X'' := by
      intro i hi
      have hxi := hAPTb i hi
      rw [hTbEq] at hxi
      obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hxi
      rw [Finset.mem_filter] at hz
      have ez : z = (x0 + b) + (i : ℤ) * step := by linarith [hzi]
      rw [← ez]
      exact hz.1
    exact False.elim (Sub518Evens.no_fullAP_produced489 hprod hstep
      hkf2kf (fun i hi => htrans i (by omega)))

end

#print axioms Erdos787Analytic.Sub537Km492.sum_intRowCount492
#print axioms Erdos787Analytic.Sub537Km492.rowCount_image_f492
#print axioms Erdos787Analytic.Sub537Km492.badInt492_image_f
#print axioms Erdos787Analytic.Sub537Km492.dyadic_descent492
#print axioms Erdos787Analytic.Sub537Km492.dyadic_density492
#print axioms Erdos787Analytic.Sub537Km492.km_dichotomy_int492
#print axioms Erdos787Analytic.Sub537Km492.dyadic_bad_then_km492
#print axioms Erdos787Analytic.Sub537Km492.midcount_counting492
#print axioms Erdos787Analytic.Sub537Km492.badMassBound_of_midcount492
#print axioms Erdos787Analytic.Sub537Km492.kmCoeff_le_half492
#print axioms Erdos787Analytic.Sub537Km492.kmCoeff_not_threshold492
#print axioms Erdos787Analytic.Sub537Km492.bad_card_le_of_variance492
#print axioms Erdos787Analytic.Sub537Km492.kept492_of_variance492
#print axioms Erdos787Analytic.Sub537Km492.KM492_of_variance492
#print axioms Erdos787Analytic.Sub537Km492.exists_intAP_of_denseInterval492
#print axioms Erdos787Analytic.Sub537Km492.false_of_denseInterval492
#print axioms Erdos787Analytic.Sub537Km492.KM492_of_denseIntervalImp492
#print axioms Erdos787Analytic.Sub537Km492.exists_intAP_image_of_freimanIso492
#print axioms Erdos787Analytic.Sub537Km492.exists_AP_of_denseBoxDatum492
#print axioms Erdos787Analytic.Sub537Km492.KM492_of_pullback492
#print axioms Erdos787Analytic.Sub537Km492.kept_mass_produced_of_variance492

end Erdos787Analytic.Sub537Km492
