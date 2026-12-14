import Erdos787Analytic.Sub272SandersAudit
import Erdos787Analytic.Sub255FibreUniform

/-!
# Sub260 (scratch): `hEquid` restricted to fibres

Two parts.

* §1 (`fibreUniform_of_fibreEquid260`): the fibre-only conditional core.
  Sub272's `fibreUniform_of_gap_model259` assumed the equidistribution
  transfer `pairCount Box A ≤ R * intPairCount X'' A` for **every**
  `A ⊆ X''`.  Here the same conclusion `FibreUniformInt255 X'' f (2^d * R)`
  (Sub255, loss `2^d * R`) follows from that transfer assumed **only for
  the fibre sets** `A = X''.filter (f · ∈ extSet38 S r y)` (all `r, y`,
  in particular for all good `y`), given genuine GAP data (coordinates
  in the box, `gapEval` = identity on `X''`).  Proof: Sub272's
  `gap_midpoint_mem_box259` + `card_sq_le_two_pow_mul_pairCount_box259`
  applied to each fibre, then the fibre equidistribution hypothesis.
  This isolates exactly what remains to be proved; §2 shows it cannot
  be obtained from GAP density `|Box| ≤ R₂|X''|` plus the fibre-witness
  property alone.

* §2 (`not_fibreEquid260`): refutation of the density form
  `pairCount_Box(A_y) ≤ 2^d * R₂ * C * intPairCount X'' A_y`
  (`R₂ = |Box|/|X''|`, any fixed `C`) from GAP + fibre-witness data.
  Family (digit coordinates, `m = 6`, then `t` large): `V` a Behrend
  sphere in `[0,t)^6` (Sub252 `exists_sphere252`/`sphere_apfree252`),
  `U = {t + v : v ∈ V}` (coordinates in `[t,2t)`), `2U` its digitwise
  double (coordinates in `[2t,4t)`), `X'' = {0} ∪ U ∪ 2U` encoded in
  base `B = 8t+1`, `Box = [0,4t)^6` encoded likewise.  For `y = 0`
  (`r = 1`) the fibre is exactly `A_0 = {0} ∪ 2U` (the `U`-points are
  excluded: their halves lie in `[t/2,t)`, disjoint from `X''`), every
  pair of `2U` is a box pair (all coordinates even, midpoint
  `u + u' ∈ Box`), but an `X''`-midpoint pair inside `2U` forces
  `u + u' = 2w` with `w ∈ V`, hence `u = w = u'` by sphere AP-freeness.
  Thus `pairCount_Box(A_0) ≥ |V|²` while
  `intPairCount X'' A_0 ≤ 3(|V|+1)`, `|Box| = (4t)^6`, `|X''| ≥ |V|`,
  and `|V| ≥ t^4/7`; choosing `t² > 77070336 * C` violates the bound.
  The mechanism failure is pointwise: witnesses `u = (a+y)/2`,
  `u' = (a'+y)/2 ∈ X''` give only `u + u' = m + y` for the pair
  midpoint `m`, i.e. `m + y ∈ X'' + X''`, not `m ∈ X''`.

  Note (see report): this refutes the `2^d * R₂ * C` form.  It does
  **not** refute a bound with `R = exp(O((log Dd)^2))` for a doubling
  bound `Dd` of `X''`: here `log ratio ≍ log|V| ≍ 4 log t` (for `m=6`)
  while `(log Dd_ub)^2 ≍ (2 log t)^2` for the span doubling bound
  `Dd_ub = (8t)^6/|V|`; numerics confirm `log ratio < (log Dd)^2`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub277FibreEquid

/-! ## §1. Fibre-only equidistribution ⇒ FibreUniform (conditional core) -/

/-- Per-set core: for one `A ⊆ X''` with genuine GAP coordinates and the
equidistribution transfer at `A`, `|A|² ≤ (2^d * R) * intPairCount X'' A`.
(Sub272 `uniform_of_gap_model259` proof, per set.) -/
theorem card_sq_le_of_equid260 {d : ℕ} {step lo hi : Fin d → ℤ}
    {coord : ℤ → Fin d → ℤ} {X'' A : Finset ℤ} {R : ℝ} (_hR : 0 ≤ R)
    (hcoord : ∀ a ∈ X'', coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ Sub272SandersAudit.gapEval259 step (coord a) = a)
    (hA : A ⊆ X'')
    (hEq : Sub272SandersAudit.pairCount259 (Sub272SandersAudit.gapBox259 step lo hi) A
      ≤ R * Sub252MainTerm.intPairCount X'' A) :
    (A.card : ℝ) ^ 2
      ≤ ((2 ^ d : ℝ) * R) * Sub252MainTerm.intPairCount X'' A := by
  have h1 := Sub272SandersAudit.card_sq_le_two_pow_mul_pairCount_box259
    (Box := Sub272SandersAudit.gapBox259 step lo hi) (A := A)
    (fun a ha b hb hpar =>
      Sub272SandersAudit.gap_midpoint_mem_box259
        (fun x hx => hcoord x (hA hx)) ha hb hpar)
  rw [Sub272SandersAudit.intPairCount_eq_pairCount259] at hEq
  calc (A.card : ℝ) ^ 2
      ≤ (2 ^ d : ℝ) * Sub272SandersAudit.pairCount259
          (Sub272SandersAudit.gapBox259 step lo hi) A := h1
    _ ≤ (2 ^ d : ℝ) * (R * Sub272SandersAudit.pairCount259 X'' A) :=
        mul_le_mul_of_nonneg_left hEq (pow_nonneg (by norm_num) _)
    _ = ((2 ^ d : ℝ) * R) * Sub272SandersAudit.pairCount259 X'' A := by ring
    _ = ((2 ^ d : ℝ) * R) * Sub252MainTerm.intPairCount X'' A := by
        rw [Sub272SandersAudit.intPairCount_eq_pairCount259]

/-- **Fibre-only conditional core (`hEquid` on fibres ⇒ FibreUniform)**:
assume genuine GAP data for `X''` and the equidistribution transfer
`pairCount Box A ≤ R * intPairCount X'' A` **only for fibre sets**
`A = X''.filter (f · ∈ extSet38 (X''.image f) r y)` (every `r, y`;
hence in particular every good `y` in Sub255's `FibreUniformInt255`).
Then `FibreUniformInt255 X'' f (2^d * R)`, with the same explicit loss
as Sub272's all-subsets version.  The `r = 0` case of the hypothesis
gives the `A = X''` clause of `FibreUniformInt255`. -/
theorem fibreUniform_of_fibreEquid260 {N : ℕ} [NeZero N] {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
    {X'' : Finset ℤ} {f : ℤ → ZMod N} {R : ℝ} (hR : 0 ≤ R)
    (hcoord : ∀ a ∈ X'', coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ Sub272SandersAudit.gapEval259 step (coord a) = a)
    (hEquidFibre : ∀ (r : ℕ) (y : Fin r → ZMod N),
      Sub272SandersAudit.pairCount259 (Sub272SandersAudit.gapBox259 step lo hi)
          (X''.filter (fun a => f a ∈
            Sub38ExtensionEnergy.extSet38 (X''.image f) r y))
        ≤ R * Sub252MainTerm.intPairCount X''
            (X''.filter (fun a => f a ∈
              Sub38ExtensionEnergy.extSet38 (X''.image f) r y))) :
    Sub255FibreUniform.FibreUniformInt255 X'' f ((2 ^ d : ℝ) * R) := by
  refine ⟨?_, ?_⟩
  · -- base case `A = X''`, from `r = 0` (filter is everything)
    have hfilter : X''.filter (fun a => f a ∈
        Sub38ExtensionEnergy.extSet38 (X''.image f) 0 (0 : Fin 0 → ZMod N)) = X'' := by
      apply Finset.filter_true_of_mem
      intro a ha
      rw [Sub38ExtensionEnergy.extSet38_zero]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hEq := hEquidFibre 0 (0 : Fin 0 → ZMod N)
    rw [hfilter] at hEq
    exact card_sq_le_of_equid260 hR hcoord Finset.Subset.rfl hEq
  · intro r y _hy
    exact card_sq_le_of_equid260 hR hcoord (Finset.filter_subset _ _)
      (hEquidFibre r y)

/-! ## §2. Digit encoding -/

/-- Base-`B` encoding of a digit vector `Fin m → ℕ` (natural form). -/
def encN260 (m B : ℕ) (v : Fin m → ℕ) : ℕ :=
  ∑ i, v i * B ^ (i.val)

/-- Base-`B` encoding, integer form. -/
def encB260 (m B : ℕ) (v : Fin m → ℕ) : ℤ :=
  (encN260 m B v : ℤ)

theorem encN260_add {m B : ℕ} (p q : Fin m → ℕ) :
    encN260 m B (fun i => p i + q i) = encN260 m B p + encN260 m B q := by
  unfold encN260
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul]

theorem encN260_two {m B : ℕ} (p : Fin m → ℕ) :
    encN260 m B (fun i => 2 * p i) = 2 * encN260 m B p := by
  unfold encN260
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem encB260_add {m B : ℕ} (p q : Fin m → ℕ) :
    encB260 m B (fun i => p i + q i) = encB260 m B p + encB260 m B q := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (encN260_add (m := m) (B := B) p q)
  simpa [encB260] using h

theorem encB260_two {m B : ℕ} (p : Fin m → ℕ) :
    encB260 m B (fun i => 2 * p i) = 2 * encB260 m B p := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (encN260_two (m := m) (B := B) p)
  simpa [encB260] using h

theorem encB260_zero {m B : ℕ} : encB260 m B (0 : Fin m → ℕ) = 0 := by
  simp [encB260, encN260]

/-- Digit uniqueness for the encoding (Sub252 `digits_eq_of_sum_eq252`). -/
theorem encB260_inj {m B : ℕ} (hB : 2 ≤ B) {p q : Fin m → ℕ}
    (hp : ∀ i, p i < B) (hq : ∀ i, q i < B)
    (h : encB260 m B p = encB260 m B q) : p = q := by
  have hN : encN260 m B p = encN260 m B q := Nat.cast_injective h
  funext i
  exact Sub252MainTerm.digits_eq_of_sum_eq252 m B hB p q hp hq hN i

theorem encB260_injOn_of_lt {m B : ℕ} (hB : 2 ≤ B) {s : Finset (Fin m → ℕ)}
    (hs : ∀ d ∈ s, ∀ i, d i < B) : Set.InjOn (encB260 m B) ↑s := by
  intro p hp q hq h
  exact encB260_inj hB (hs p (Finset.mem_coe.mp hp)) (hs q (Finset.mem_coe.mp hq)) h

/-! ## §2. The shifted doubled-sphere digit model -/

/-- `U = {t + v : v ∈ V}` (coordinates in `[t, 2t)`). -/
def UD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset (Fin m → ℕ) :=
  V.image (fun v i => t + (v i).val)

/-- `2U = {2(t + v) : v ∈ V}` (coordinates in `[2t, 4t)`). -/
def twoUD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset (Fin m → ℕ) :=
  V.image (fun v i => 2 * (t + (v i).val))

/-- Digit set of `X'' = {0} ∪ U ∪ 2U`. -/
def XD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset (Fin m → ℕ) :=
  insert 0 (UD260 V ∪ twoUD260 V)

/-- Digit fibre set for `y = 0`: `{0} ∪ 2U`. -/
def AfibreD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset (Fin m → ℕ) :=
  insert 0 (twoUD260 V)

/-- Digit box `[0, 4t)^m`. -/
def BoxD260 (m t : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ : Fin m => Finset.range (4 * t))

/-- Encoded `X''` in `ℤ` (base `8t+1`, so all digit sums `< 8t` are carry-free). -/
def X260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset ℤ :=
  (XD260 V).image (encB260 m (8 * t + 1))

/-- Encoded box in `ℤ`. -/
def Box260 (m t : ℕ) : Finset ℤ :=
  (BoxD260 m t).image (encB260 m (8 * t + 1))

/-- Encoded fibre digit set `{0} ∪ 2U` in `ℤ`. -/
def Afibre260 {m t : ℕ} (V : Finset (Fin m → Fin t)) : Finset ℤ :=
  (AfibreD260 V).image (encB260 m (8 * t + 1))

theorem mem_UD260 {m t : ℕ} {V : Finset (Fin m → Fin t)} {d : Fin m → ℕ} :
    d ∈ UD260 V ↔ ∃ v ∈ V, ∀ i, d i = t + (v i).val := by
  constructor
  · intro hd
    obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hd
    exact ⟨v, hv, fun i => congrFun hdv.symm i⟩
  · rintro ⟨v, hv, hd⟩
    exact Finset.mem_image.mpr ⟨v, hv, funext fun i => (hd i).symm⟩

theorem mem_twoUD260 {m t : ℕ} {V : Finset (Fin m → Fin t)} {d : Fin m → ℕ} :
    d ∈ twoUD260 V ↔ ∃ v ∈ V, ∀ i, d i = 2 * (t + (v i).val) := by
  constructor
  · intro hd
    obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hd
    exact ⟨v, hv, fun i => congrFun hdv.symm i⟩
  · rintro ⟨v, hv, hd⟩
    exact Finset.mem_image.mpr ⟨v, hv, funext fun i => (hd i).symm⟩

theorem mem_XD260_cases {m t : ℕ} {V : Finset (Fin m → Fin t)} {d : Fin m → ℕ} :
    d ∈ XD260 V ↔ d = 0 ∨ d ∈ UD260 V ∨ d ∈ twoUD260 V := by
  simp only [XD260, Finset.mem_insert, Finset.mem_union]

theorem mem_AfibreD260_cases {m t : ℕ} {V : Finset (Fin m → Fin t)} {d : Fin m → ℕ} :
    d ∈ AfibreD260 V ↔ d = 0 ∨ d ∈ twoUD260 V := by
  simp [AfibreD260]

theorem XD260_lt {m t : ℕ} (ht : 1 ≤ t) {V : Finset (Fin m → Fin t)}
    {d : Fin m → ℕ} (hd : d ∈ XD260 V) : ∀ i, d i < 4 * t := by
  rw [mem_XD260_cases] at hd
  intro i
  rcases hd with rfl | hd | hd
  · simp only [Pi.zero_apply]; omega
  · obtain ⟨v, _hv, hdv⟩ := mem_UD260.mp hd
    rw [hdv i]; have := (v i).isLt; omega
  · obtain ⟨v, _hv, hdv⟩ := mem_twoUD260.mp hd
    rw [hdv i]; have := (v i).isLt; omega

theorem mem_twoUD260_subset_XD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    twoUD260 V ⊆ XD260 V := by
  intro d hd
  rw [mem_XD260_cases]
  exact Or.inr (Or.inr hd)

theorem mem_UD260_subset_XD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    UD260 V ⊆ XD260 V := by
  intro d hd
  rw [mem_XD260_cases]
  exact Or.inr (Or.inl hd)

theorem zero_mem_XD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (0 : Fin m → ℕ) ∈ XD260 V := by
  rw [mem_XD260_cases]
  exact Or.inl rfl

theorem card_UD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (UD260 V).card = V.card := by
  apply Finset.card_image_of_injOn
  intro v _hv w _hw h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  exact Nat.add_left_cancel hi

theorem card_twoUD260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (twoUD260 V).card = V.card := by
  apply Finset.card_image_of_injOn
  intro v _hv w _hw h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only at hi
  omega

theorem mem_BoxD260 {m t : ℕ} {d : Fin m → ℕ} :
    d ∈ BoxD260 m t ↔ ∀ i, d i < 4 * t := by
  simp [BoxD260, Fintype.mem_piFinset]

theorem card_BoxD260 (m t : ℕ) : (BoxD260 m t).card = (4 * t) ^ m := by
  simp [BoxD260, Fintype.card_piFinset]

/-- Encoding is injective on `BoxD260 m t` (digits `< 4t < 8t+1`; needs `1 ≤ t`
only for `2 ≤ 8t+1`). -/
theorem encB_injOn_BoxD260 {m t : ℕ} (ht : 1 ≤ t) :
    Set.InjOn (encB260 m (8 * t + 1)) ↑(BoxD260 m t) := by
  apply encB260_injOn_of_lt (by omega)
  intro d hd i
  have := (mem_BoxD260.mp hd) i
  omega

theorem encB_injOn_XD260 {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    Set.InjOn (encB260 m (8 * t + 1)) ↑(XD260 V) := by
  apply encB260_injOn_of_lt (by omega)
  intro d hd i
  have := XD260_lt ht hd i
  omega

theorem card_Box260 {m t : ℕ} (ht : 1 ≤ t) :
    (Box260 m t).card = (4 * t) ^ m := by
  unfold Box260
  rw [Finset.card_image_of_injOn (encB_injOn_BoxD260 ht), card_BoxD260]

theorem card_twoUD260_enc {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    ((twoUD260 V).image (encB260 m (8 * t + 1))).card = V.card := by
  rw [Finset.card_image_of_injOn, card_twoUD260]
  apply encB260_injOn_of_lt (by omega)
  intro d hd i
  obtain ⟨v, _hv, hdv⟩ := mem_twoUD260.mp hd
  rw [hdv i]; have := (v i).isLt; omega

theorem card_Afibre260_le {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (Afibre260 V).card ≤ V.card + 1 := by
  calc (Afibre260 V).card ≤ (AfibreD260 V).card := Finset.card_image_le
    _ ≤ (twoUD260 V).card + 1 := Finset.card_insert_le _ _
    _ = V.card + 1 := by rw [card_twoUD260]

theorem card_V_le_card_X260 {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    V.card ≤ (X260 V).card := by
  have hsub : (twoUD260 V).image (encB260 m (8 * t + 1)) ⊆ X260 V :=
    Finset.image_subset_image (mem_twoUD260_subset_XD260 V)
  calc V.card = ((twoUD260 V).image (encB260 m (8 * t + 1))).card :=
        (card_twoUD260_enc ht V).symm
    _ ≤ (X260 V).card := Finset.card_le_card hsub

theorem zero_mem_Afibre260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (0 : ℤ) ∈ Afibre260 V := by
  apply Finset.mem_image.mpr
  refine ⟨0, ?_, by rw [encB260_zero]⟩
  simp [AfibreD260]

theorem zero_mem_X260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    (0 : ℤ) ∈ X260 V := by
  apply Finset.mem_image.mpr
  exact ⟨0, zero_mem_XD260 V, by rw [encB260_zero]⟩

/-- **Fibre characterisation**: the `y = 0` (`r = 1`) fibre in `ℤ`,
`{a ∈ X'' : ∃ z ∈ X'', a = z + z}` (written with the image predicate),
is exactly `{0} ∪ 2U` encoded.  The `U`-points drop out because their
halves would have coordinates `< t`, hence lie outside `X''`. -/
theorem Afibre260_eq_filter {m t : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (V : Finset (Fin m → Fin t)) :
    Afibre260 V = (X260 V).filter
      (fun a => a ∈ (X260 V).image (fun z => z + z)) := by
  classical
  ext a
  simp only [Finset.mem_filter]
  constructor
  · intro ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_AfibreD260_cases] at hd
    have hdX : d ∈ XD260 V := by
      rw [mem_XD260_cases]
      rcases hd with rfl | hd
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hd)
    refine ⟨Finset.mem_image.mpr ⟨d, hdX, rfl⟩, ?_⟩
    rcases hd with rfl | hd
    · -- a = enc 0 = 0, witness z = 0
      exact Finset.mem_image.mpr ⟨0, zero_mem_X260 V, by simp [encB260_zero]⟩
    · obtain ⟨v, hv, hdv⟩ := mem_twoUD260.mp hd
      have huX : (fun i => t + (v i).val) ∈ XD260 V :=
        mem_UD260_subset_XD260 V (mem_UD260.mpr ⟨v, hv, fun i => rfl⟩)
      refine Finset.mem_image.mpr ⟨encB260 m (8 * t + 1) (fun i => t + (v i).val),
        Finset.mem_image.mpr ⟨_, huX, rfl⟩, ?_⟩
      have hfun : (fun i => 2 * (t + (v i).val)) = d :=
        funext fun i => (hdv i).symm
      calc encB260 m (8 * t + 1) (fun i => t + (v i).val)
            + encB260 m (8 * t + 1) (fun i => t + (v i).val)
          = encB260 m (8 * t + 1) (fun i => 2 * (t + (v i).val)) := by
            rw [encB260_two]; ring
        _ = encB260 m (8 * t + 1) d := by rw [hfun]
  · rintro ⟨haX, ha2⟩
    obtain ⟨d, hdX, rfl⟩ := Finset.mem_image.mp haX
    obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp ha2
    obtain ⟨w, hwX, rfl⟩ := Finset.mem_image.mp hzX
    -- digit equality: d = 2w pointwise
    have hdig : ∀ i, d i = 2 * w i := by
      have henc : encB260 m (8 * t + 1) d
          = encB260 m (8 * t + 1) (fun i => 2 * w i) := by
        rw [encB260_two]
        have h := hzsum.symm
        linarith [h]
      have heq := encB260_inj (m := m) (B := 8 * t + 1) (by omega)
        (p := d) (q := fun i => 2 * w i)
        (fun i => by have := XD260_lt ht hdX i; omega)
        (fun i => by have := XD260_lt ht hwX i; omega) henc
      intro i
      have := congrFun heq i
      exact this
    -- now case on d
    apply Finset.mem_image.mpr
    rw [mem_XD260_cases] at hdX
    have hdA : d ∈ AfibreD260 V := by
      rw [mem_AfibreD260_cases]
      rcases hdX with rfl | hdU | hd2
      · exact Or.inl rfl
      · -- d ∈ U: contradiction via coordinate 0
        exfalso
        obtain ⟨v, _hv, hdv⟩ := mem_UD260.mp hdU
        rw [mem_XD260_cases] at hwX
        obtain ⟨i0⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        have hdi := hdig i0
        have hdvi := hdv i0
        have hlt := (v i0).isLt
        rcases hwX with hw0 | hwU | hw2
        · have : w i0 = 0 := by rw [hw0]; rfl
          omega
        · obtain ⟨v', _hv', hdv'⟩ := mem_UD260.mp hwU
          have := hdv' i0
          omega
        · obtain ⟨v', _hv', hdv'⟩ := mem_twoUD260.mp hw2
          have := hdv' i0
          omega
      · exact Or.inr hd2
    exact ⟨d, hdA, rfl⟩

/-- **Box-pair lower bound**: every pair of `2U` (encoded) is a box pair,
since the midpoint digit vector `u + u'` has coordinates `< 4t`.
Hence `pairCount_Box(A_0) ≥ |V|²`. -/
theorem pairBox_ge260 {m t : ℕ} (ht : 1 ≤ t) (V : Finset (Fin m → Fin t)) :
    ((V.card : ℝ)) ^ 2
      ≤ Sub272SandersAudit.pairCount259 (Box260 m t) (Afibre260 V) := by
  classical
  set B := 8 * t + 1 with hBdef
  set twoUenc := (twoUD260 V).image (encB260 m B) with htwoU
  have hsub : twoUenc ×ˢ twoUenc
      ⊆ Sub272SandersAudit.pairSetMid259 (Box260 m t) (Afibre260 V) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨da, hda, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨db, hdb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, _hv, hdv⟩ := mem_twoUD260.mp hda
    obtain ⟨v', _hv', hdv'⟩ := mem_twoUD260.mp hdb
    -- midpoint digit vector
    set md : Fin m → ℕ := fun i => (t + (v i).val) + (t + (v' i).val) with hmd
    have hmdBox : md ∈ BoxD260 m t := by
      rw [mem_BoxD260]
      intro i
      have h1 := (v i).isLt; have h2 := (v' i).isLt
      simp only [hmd]; omega
    have haA : encB260 m B da ∈ Afibre260 V := by
      apply Finset.mem_image.mpr
      exact ⟨da, by rw [mem_AfibreD260_cases]; exact Or.inr hda, rfl⟩
    have hbA : encB260 m B db ∈ Afibre260 V := by
      apply Finset.mem_image.mpr
      exact ⟨db, by rw [mem_AfibreD260_cases]; exact Or.inr hdb, rfl⟩
    have hsum : encB260 m B da + encB260 m B db
        = encB260 m B md + encB260 m B md := by
      have hfun : (fun i => da i + db i) = (fun i => 2 * md i) := by
        funext i
        rw [hdv i, hdv' i]
        simp only [hmd]
        ring
      calc encB260 m B da + encB260 m B db
          = encB260 m B (fun i => da i + db i) := (encB260_add da db).symm
        _ = encB260 m B (fun i => 2 * md i) := by rw [hfun]
        _ = encB260 m B md + encB260 m B md := by rw [encB260_two]; ring
    show (encB260 m B da, encB260 m B db)
      ∈ Sub272SandersAudit.pairSetMid259 (Box260 m t) (Afibre260 V)
    unfold Sub272SandersAudit.pairSetMid259
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨haA, hbA⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨encB260 m B md, Finset.mem_image.mpr ⟨md, hmdBox, rfl⟩, hsum.symm⟩
  have hcardle := Finset.card_le_card hsub
  have hcardtwo : (twoUenc).card = V.card := card_twoUD260_enc ht V
  rw [Finset.card_product, hcardtwo] at hcardle
  unfold Sub272SandersAudit.pairCount259
  have hcast : ((V.card * V.card : ℕ) : ℝ)
      ≤ ((Sub272SandersAudit.pairSetMid259 (Box260 m t) (Afibre260 V)).card : ℝ) :=
    Nat.cast_le.mpr hcardle
  push_cast at hcast
  calc ((V.card : ℝ)) ^ 2 = (V.card : ℝ) * (V.card : ℝ) := by ring
    _ ≤ _ := hcast

/-- **Int-pair upper bound**: an `X''`-midpoint pair in `A_0 = {0} ∪ 2U`
either involves `0`, or lies in `2U × 2U` with midpoint digit `u + u'`;
the latter in `X''` forces `u + u' = 2w` on the sphere, hence
`u = u'` by Sub252 AP-freeness.  Thus
`intPairCount X'' A_0 ≤ 3(|V| + 1)`. -/
theorem intPair_le260 {m t R : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    {V : Finset (Fin m → Fin t)} (hV : ∀ v ∈ V, Sub252MainTerm.normSq252 m t v = R) :
    Sub252MainTerm.intPairCount (X260 V) (Afibre260 V)
      ≤ 3 * ((V.card : ℝ) + 1) := by
  classical
  set B := 8 * t + 1 with hBdef
  obtain ⟨i0⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsub : Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)
      ⊆ (Afibre260 V).diag ∪ (({0} : Finset ℤ) ×ˢ Afibre260 V)
          ∪ (Afibre260 V ×ˢ ({0} : Finset ℤ)) := by
    rintro ⟨a, b⟩ hp
    have hp' := hp
    unfold Sub272SandersAudit.pairSetMid259 at hp'
    rw [Finset.mem_filter, Finset.mem_product] at hp'
    obtain ⟨⟨haA, hbA⟩, hzmem⟩ := hp'
    obtain ⟨z, hzX, hzsum⟩ := Finset.mem_image.mp hzmem
    obtain ⟨da, hdaA, hdaeq⟩ := Finset.mem_image.mp haA
    obtain ⟨db, hdbA, hdbeq⟩ := Finset.mem_image.mp hbA
    obtain ⟨w, hwX, hweq⟩ := Finset.mem_image.mp hzX
    have haA' : a ∈ Afibre260 V := haA
    have hbA' : b ∈ Afibre260 V := hbA
    have hdaeq' : encB260 m B da = a := hdaeq
    have hdbeq' : encB260 m B db = b := hdbeq
    have hweq' : encB260 m B w = z := hweq
    have hzsum' : z + z = a + b := hzsum
    rw [mem_AfibreD260_cases] at hdaA hdbA
    -- if a = 0 or b = 0, in a cross term
    rcases hdaA with hda0 | hda2
    · have ha0 : a = 0 := by
        rw [← hdaeq', hda0, encB260_zero]
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      rw [Finset.mem_product]
      exact ⟨Finset.mem_singleton.mpr ha0, hbA'⟩
    rcases hdbA with hdb0 | hdb2
    · have hb0 : b = 0 := by
        rw [← hdbeq', hdb0, encB260_zero]
      apply Finset.mem_union_right
      rw [Finset.mem_product]
      exact ⟨haA', Finset.mem_singleton.mpr hb0⟩
    -- both in 2U: digit equation da + db = 2w pointwise
    obtain ⟨v, hv, hdv⟩ := mem_twoUD260.mp hda2
    obtain ⟨v', hv', hdv'⟩ := mem_twoUD260.mp hdb2
    have hsum_enc : encB260 m B da + encB260 m B db = 2 * encB260 m B w := by
      have h := hzsum'.symm
      rw [← hdaeq', ← hdbeq', ← hweq'] at h
      linarith [h]
    have hdig : ∀ i, da i + db i = 2 * w i := by
      have henc : encB260 m B (fun i => da i + db i)
          = encB260 m B (fun i => 2 * w i) := by
        rw [encB260_add, encB260_two]; exact hsum_enc
      have hdX : da ∈ XD260 V := mem_twoUD260_subset_XD260 V hda2
      have hdbX : db ∈ XD260 V := mem_twoUD260_subset_XD260 V hdb2
      have hplt : ∀ i, (fun i => da i + db i) i < B := by
        intro i
        dsimp only
        have h1 := XD260_lt ht hdX i
        have h2 := XD260_lt ht hdbX i
        omega
      have hqlt : ∀ i, (fun i => 2 * w i) i < B := by
        intro i
        dsimp only
        have h1 := XD260_lt ht hwX i
        omega
      have heq := encB260_inj (m := m) (B := B) (by omega) hplt hqlt henc
      intro i
      exact congrFun heq i
    -- case on w
    rw [mem_XD260_cases] at hwX
    rcases hwX with hw0 | hwU | hw2
    · exfalso
      have hwi : w i0 = 0 := by rw [hw0]; rfl
      have hdi := hdig i0
      have hdv1 := hdv i0
      have hdv2 := hdv' i0
      omega
    · exfalso
      obtain ⟨v'', _hv'', hdv''⟩ := mem_UD260.mp hwU
      have hdi := hdig i0
      have hdv1 := hdv i0
      have hdv2 := hdv' i0
      have hwv := hdv'' i0
      have h1 := (v i0).isLt; have h2 := (v' i0).isLt; have h3 := (v'' i0).isLt
      omega
    · obtain ⟨v'', hv'', hdv''⟩ := mem_twoUD260.mp hw2
      -- sphere AP-freeness
      have hpoint : ∀ i, (v i).val + (v' i).val = 2 * (v'' i).val := by
        intro i
        have hdi := hdig i
        have e1 := hdv i; have e2 := hdv' i; have e3 := hdv'' i
        omega
      have henc252 : ∀ x : Fin m → Fin t,
          Sub252MainTerm.enc252 m t x
            = encN260 m (2 * t) (fun i => (x i).val) := fun x => rfl
      have henc : Sub252MainTerm.enc252 m t v + Sub252MainTerm.enc252 m t v'
          = 2 * Sub252MainTerm.enc252 m t v'' := by
        calc Sub252MainTerm.enc252 m t v + Sub252MainTerm.enc252 m t v'
            = encN260 m (2 * t) (fun i => (v i).val)
              + encN260 m (2 * t) (fun i => (v' i).val) := by
              rw [henc252 v, henc252 v']
          _ = encN260 m (2 * t) (fun i => (v i).val + (v' i).val) :=
              (encN260_add _ _).symm
          _ = encN260 m (2 * t) (fun i => 2 * (v'' i).val) := by
              congr 1; funext i; exact hpoint i
          _ = 2 * encN260 m (2 * t) (fun i => (v'' i).val) :=
              encN260_two _
          _ = 2 * Sub252MainTerm.enc252 m t v'' := by rw [henc252 v'']
      have hvv : v = v'' :=
        Sub252MainTerm.sphere_apfree252 ht hV hv hv' hv'' henc
      have henc2 : Sub252MainTerm.enc252 m t v' + Sub252MainTerm.enc252 m t v
          = 2 * Sub252MainTerm.enc252 m t v'' := by
        rw [add_comm]; exact henc
      have hv'v : v' = v'' :=
        Sub252MainTerm.sphere_apfree252 ht hV hv' hv hv'' henc2
      have hab : a = b := by
        have hdab : da = db := by
          funext i
          rw [hdv i, hdv' i]
          have e1 : (v i).val = (v'' i).val := by rw [hvv]
          have e2 : (v' i).val = (v'' i).val := by rw [hv'v]
          omega
        rw [← hdaeq', ← hdbeq', hdab]
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_diag]
      exact ⟨haA', hab⟩
  -- cardinal bound
  have hcardA : (Afibre260 V).card ≤ V.card + 1 := card_Afibre260_le V
  have hNat : (Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)).card
      ≤ 3 * (V.card + 1) := by
    calc (Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)).card
        ≤ ((Afibre260 V).diag ∪ (({0} : Finset ℤ) ×ˢ Afibre260 V)
            ∪ (Afibre260 V ×ˢ ({0} : Finset ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Afibre260 V).diag ∪ (({0} : Finset ℤ) ×ˢ Afibre260 V)).card
            + (Afibre260 V ×ˢ ({0} : Finset ℤ)).card :=
          Finset.card_union_le _ _
      _ ≤ ((Afibre260 V).diag.card + (({0} : Finset ℤ) ×ˢ Afibre260 V).card)
            + (Afibre260 V ×ˢ ({0} : Finset ℤ)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = (Afibre260 V).card + (Afibre260 V).card + (Afibre260 V).card := by
          simp [Finset.diag_card]
      _ ≤ 3 * (V.card + 1) := by omega
  rw [Sub272SandersAudit.intPairCount_eq_pairCount259]
  unfold Sub272SandersAudit.pairCount259
  have hcast : (((Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)).card : ℕ) : ℝ)
      ≤ ((3 * (V.card + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hNat
  push_cast at hcast
  calc (((Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)).card : ℕ) : ℝ)
      ≤ 3 * ((V.card : ℝ) + 1) := by linarith [hcast]

/-- `intPairCount X260 (Afibre260)` is positive (the pair `(0,0)` counts). -/
theorem intPair_pos260 {m t : ℕ} (V : Finset (Fin m → Fin t)) :
    0 < Sub252MainTerm.intPairCount (X260 V) (Afibre260 V) := by
  rw [Sub272SandersAudit.intPairCount_eq_pairCount259]
  unfold Sub272SandersAudit.pairCount259
  have hmem : ((0 : ℤ), (0 : ℤ))
      ∈ Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V) := by
    unfold Sub272SandersAudit.pairSetMid259
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨zero_mem_Afibre260 V, zero_mem_Afibre260 V⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨0, zero_mem_X260 V, by ring⟩
  have hcard : 0 < (Sub272SandersAudit.pairSetMid259 (X260 V) (Afibre260 V)).card :=
    Finset.card_pos.mpr ⟨(0, 0), hmem⟩
  exact_mod_cast hcard

/-! ## §3. Refutation of the `2^d * R₂ * C` fibre-equidistribution form -/

/-- **Refutation (cross-multiplied form)**: for every `C : ℕ` there are
`t ≥ 1` and a Behrend sphere `V ⊆ (Fin 6 → Fin t)` such that, with
`X'' = X260 V`, `Box = Box260 6 t`, `A₀ = Afibre260 V` (the `y = 0`,
`r = 1` fibre), `R₂ = |Box| / |X''|`:
`(2^6) * |Box| * C * intPairCount X'' A₀ < pairCount_Box(A₀) * |X''|`,
i.e. `pairCount_Box(A₀) > 2^6 * R₂ * C * intPairCount X'' A₀`.
So the bound `intPairCount X'' A_y ≥ pairCount_Box(A_y) / (2^d * R₂ * C)`
does **not** follow from GAP data + density `R₂` + the fibre-witness
property (here `y = 0 ∈ X''`, witnesses exist by construction), for any
fixed explicit `C`. -/
theorem not_fibreEquid260 (C : ℕ) :
    ∃ (t : ℕ) (V : Finset (Fin 6 → Fin t)),
      1 ≤ t ∧ (∃ R : ℕ, ∀ v ∈ V, Sub252MainTerm.normSq252 6 t v = R)
      ∧ t ^ 6 ≤ V.card * (6 * t ^ 2 + 1)
      ∧ (2 ^ 6 : ℝ) * (Box260 6 t).card * (C : ℝ)
          * Sub252MainTerm.intPairCount (X260 V) (Afibre260 V)
        < Sub272SandersAudit.pairCount259 (Box260 6 t) (Afibre260 V)
          * (X260 V).card := by
  -- choose t with t^2 > 77070336 * C
  obtain ⟨t, htC⟩ := exists_nat_gt ((77070336 * C : ℕ) : ℝ)
  have ht1 : 1 ≤ t :=
    Nat.cast_pos.mp (lt_of_le_of_lt (Nat.cast_nonneg _) htC)
  have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have htposR : (0 : ℝ) < (t : ℝ) := by linarith
  have ht2R : (77070336 : ℝ) * (C : ℝ) < (t : ℝ) ^ 2 := by
    have h1 : ((77070336 * C : ℕ) : ℝ) < (t : ℝ) := htC
    push_cast at h1
    nlinarith [h1, ht1R]
  obtain ⟨R, V, hVnorm, hVcard⟩ :=
    Sub252MainTerm.exists_sphere252 6 t (by norm_num) ht1
  refine ⟨t, V, ht1, ⟨R, hVnorm⟩, hVcard, ?_⟩
  -- |V| ≥ t^4 / 7 in ℝ
  have hVge : (t : ℝ) ^ 4 / 7 ≤ (V.card : ℝ) := by
    have hcast : (t : ℝ) ^ 6 ≤ (V.card : ℝ) * (6 * (t : ℝ) ^ 2 + 1) := by
      have h := hVcard
      have h' : ((t ^ 6 : ℕ) : ℝ) ≤ ((V.card * (6 * t ^ 2 + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      push_cast at h'
      calc (t : ℝ) ^ 6 ≤ (V.card : ℝ) * (6 * (t : ℝ) ^ 2 + 1) := by
            nlinarith [h']
        _ = (V.card : ℝ) * (6 * (t : ℝ) ^ 2 + 1) := rfl
    have hle2 : (6 : ℝ) * (t : ℝ) ^ 2 + 1 ≤ 7 * (t : ℝ) ^ 2 := by
      nlinarith [ht1R, sq_nonneg ((t : ℝ) - 1)]
    have hVnn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
    have h1 : (t : ℝ) ^ 6 ≤ (V.card : ℝ) * (7 * (t : ℝ) ^ 2) :=
      le_trans hcast (mul_le_mul_of_nonneg_left hle2 hVnn)
    have h2 : (t : ℝ) ^ 4 * (t : ℝ) ^ 2 ≤ (7 * (V.card : ℝ)) * (t : ℝ) ^ 2 := by
      nlinarith [h1]
    have h3 : (t : ℝ) ^ 4 ≤ 7 * (V.card : ℝ) :=
      le_of_mul_le_mul_right h2 (pow_pos htposR 2)
    linarith [h3]
  have hVposR : (0 : ℝ) < (V.card : ℝ) := by
    have : (0 : ℝ) < (t : ℝ) ^ 4 / 7 := by positivity
    linarith [hVge]
  have hVge1 : (1 : ℝ) ≤ (V.card : ℝ) := by
    have hpos : 0 < V.card := by
      by_contra hc
      push Not at hc
      have h0 : V.card = 0 := by omega
      rw [h0] at hVcard
      simp at hVcard
      have ht6 : 0 < t ^ 6 := pow_pos (by omega) 6
      omega
    exact_mod_cast hpos
  -- key numeric: |V|^2 > 1572864 * C * t^6
  have hkey : (1572864 : ℝ) * (C : ℝ) * (t : ℝ) ^ 6 < ((V.card : ℝ)) ^ 2 := by
    have hsq : ((t : ℝ) ^ 4 / 7) ^ 2 ≤ ((V.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hVge 2
    have hlt : (1572864 : ℝ) * (C : ℝ) * (t : ℝ) ^ 6 < ((t : ℝ) ^ 4 / 7) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left ht2R
        (show (0 : ℝ) < (t : ℝ) ^ 6 / 49 by positivity)
      -- hmul : (t^6/49) * (77070336 * C) < (t^6/49) * t^2
      nlinarith [hmul]
    linarith [hsq, hlt]
  -- pair / int / box / X bounds
  have hpair := pairBox_ge260 (m := 6) ht1 V
  have hint := intPair_le260 (m := 6) (t := t) (R := R) (by norm_num) ht1 hVnorm
  have hBoxcard : ((Box260 6 t).card : ℝ) = (4 * (t : ℝ)) ^ 6 := by
    rw [card_Box260 ht1]; push_cast; ring
  have hXge : (V.card : ℝ) ≤ ((X260 V).card : ℝ) := by
    exact_mod_cast card_V_le_card_X260 ht1 V
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hpnn : (0 : ℝ) ≤ Sub272SandersAudit.pairCount259 (Box260 6 t) (Afibre260 V) := by
    unfold Sub272SandersAudit.pairCount259; positivity
  calc (2 ^ 6 : ℝ) * (Box260 6 t).card * (C : ℝ)
        * Sub252MainTerm.intPairCount (X260 V) (Afibre260 V)
      ≤ (2 ^ 6 : ℝ) * (Box260 6 t).card * (C : ℝ) * (6 * (V.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hint, hVge1]
    _ = ((2 ^ 6 : ℝ) * (4 * (t : ℝ)) ^ 6 * (C : ℝ) * 6) * (V.card : ℝ) := by
        rw [hBoxcard]; ring
    _ < (((V.card : ℝ)) ^ 2) * (V.card : ℝ) := by
        apply mul_lt_mul_of_pos_right _ hVposR
        nlinarith [hkey]
    _ ≤ Sub272SandersAudit.pairCount259 (Box260 6 t) (Afibre260 V)
          * ((X260 V).card : ℝ) :=
        mul_le_mul hpair hXge (Nat.cast_nonneg _) hpnn

/-- **Refutation (ratio form)**: the same instance violates
`pairCount_Box(A₀) ≤ 2^6 * (|Box|/|X''|) * C * intPairCount X'' A₀`. -/
theorem fibreEquid_ratio_false260 (C : ℕ) :
    ∃ (t : ℕ) (V : Finset (Fin 6 → Fin t)),
      ¬ (Sub272SandersAudit.pairCount259 (Box260 6 t) (Afibre260 V)
        ≤ (2 ^ 6 : ℝ) * (((Box260 6 t).card : ℝ) / ((X260 V).card : ℝ)) * (C : ℝ)
          * Sub252MainTerm.intPairCount (X260 V) (Afibre260 V)) := by
  obtain ⟨t, V, ht1, _hsp, hcardV, hlt⟩ := not_fibreEquid260 C
  refine ⟨t, V, ?_⟩
  intro hle
  have hXpos : (0 : ℝ) < ((X260 V).card : ℝ) := by
    have h1 : (V.card : ℝ) ≤ ((X260 V).card : ℝ) := by
      exact_mod_cast card_V_le_card_X260 ht1 V
    have hVpos : 0 < V.card := by
      by_contra hc
      push Not at hc
      have h0 : V.card = 0 := by omega
      rw [h0] at hcardV
      simp at hcardV
      have ht6 : 0 < t ^ 6 := pow_pos (by omega) 6
      omega
    have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
    exact lt_of_lt_of_le hVposR h1
  have hmul := mul_le_mul_of_nonneg_right hle hXpos.le
  have heq : ((2 ^ 6 : ℝ) * (((Box260 6 t).card : ℝ) / ((X260 V).card : ℝ)) * (C : ℝ)
        * Sub252MainTerm.intPairCount (X260 V) (Afibre260 V)) * ((X260 V).card : ℝ)
      = (2 ^ 6 : ℝ) * (Box260 6 t).card * (C : ℝ)
        * Sub252MainTerm.intPairCount (X260 V) (Afibre260 V) := by
    field_simp
  rw [heq] at hmul
  linarith [hlt, hmul]

end Erdos787Analytic.Sub277FibreEquid

#print axioms Erdos787Analytic.Sub277FibreEquid.fibreUniform_of_fibreEquid260
#print axioms Erdos787Analytic.Sub277FibreEquid.Afibre260_eq_filter
#print axioms Erdos787Analytic.Sub277FibreEquid.pairBox_ge260
#print axioms Erdos787Analytic.Sub277FibreEquid.intPair_le260
#print axioms Erdos787Analytic.Sub277FibreEquid.not_fibreEquid260
#print axioms Erdos787Analytic.Sub277FibreEquid.fibreEquid_ratio_false260
