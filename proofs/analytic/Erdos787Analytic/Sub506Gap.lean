import Erdos787Analytic.Sub319SuccMinC
import Erdos787Analytic.Sub312Bridges
import Erdos787Analytic.BohrSets

/-!
# Sub486 scratch: a proper GAP inside a Bohr set in `ZMod N` (arbitrary `Γ`)

Scratch only: `C:\Temp\opencode\sub486_gap.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub486_gap.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub506Gap`.

In-tree Bohr definition quoted verbatim (`BohrSets.lean:26-28`; chordal form):

```lean
noncomputable def bohrSet (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  Finset.univ.filter (fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ)
```

For `G = ZMod N`, every `γ` is `χ_a(x) = exp(2πi·a·x/N)` for
`a = freq265 γ ∈ ZMod N` (`Sub303SuccMin`), so this is the `Γ = {χ_{a₁},…,χ_d}`
Bohr set of the assignment, with `d = Γ.card`.

## Route and obstruction

The in-tree successive-minima machine (`Sub303`/`Sub308` lattice
`Λ = {w : Γ → ℤ | ∃ t, ∀ γ, (w γ : ZMod N) = ξγ * t}`, Minkowski-II-for-the-cube
via Henk counting, assembled as `SuccMinDataC269`/`ProdDirichletC269` in
`Sub319`) proves a proper GAP in `Bohr(Γ,ρ)` only under **primitivity**
`∃ γ ∈ Γ, addOrderOf γ = N`: primitivity is exactly `gcd(N, ξγ ∀γ) = 1`, i.e.
`[ℤ^Γ : Λ] = N^(d-1)`.  Without it the index is `g·N^(d-1)`,
`g = gcd(N, ξγ ∀γ)`, and the product bound loses the factor `g`, which can be
as large as `N` (e.g. `Γ = {0}` the trivial character, `g = N`; or
`N = 45`, `Γ = {χ₁₅}`, `g = 15`).  This is the precise obstruction to a
dual-basis (`aⱼvᵢ ≡ δᵢⱼ (mod N)`) construction for arbitrary `aᵢ` in a
composite `ZMod N`: such `vᵢ` need not exist.

**Fix used here (rank +1):** enlarge `Γ` by the standard primitive character
`χ₁ = ZMod.stdAddChar` (`addOrderOf χ₁ = N`, `Sub312Bridges.addOrderOf_stdAddChar267`).
For `Γ' = insert χ₁ Γ` primitivity is automatic, the in-tree C-form
Prop 7.7 (`Sub319.prodDirichletC_pad_of_succMinC269`, rank padded to
`R = Γ.card + 1`) gives a proper GAP in the *smaller* set `Bohr(Γ',ρ) ⊆ Bohr(Γ,ρ)`,
hence in `Bohr(Γ,ρ)`, for **arbitrary** `Γ` (including `∅`) and arbitrary
`NeZero N` (oddness is not used).  Bohr regularity (`IsRegularBohr`) is also
not used: the result holds for every `0 ≤ ρ ≤ 1`; regularity only enters the
size comparison through a lower bound `ρ ≳ 1/R`.

## Theorems proved

* `bohr_sup_gap486`: `∃ P c L`, `P = gapSet262 0 c L` (in-tree one-sided GAP,
  coefficients in `[0,Lᵢ)`), `IsProperGap262 0 c L`, `P ⊆ bohrSet Γ ρ`,
  every point `gapEval262 c x` (`x` in the box) lies in `bohrSet Γ ρ`, and
  - absolute size `(ρ/(2πR))^R·N/2^(R-1) ≤ #P` with `R = Γ.card+1`;
  - relative size `#Bohr(Γ,ρ) · (ρ/(2πR))^R/2^(R-1) ≤ #P`
    (using only `#Bohr ≤ N`).
* `bohr_sup_gap486_regular_loss`: if `ρ ≥ 1/(2R)` (the regular scale,
  cf. `ρ_D = 1/(2(D.card+1))` in `Sub274`), then
  `#Bohr(Γ,ρ) ≤ (200·R²)^R · #P`, i.e. loss `(C·d)^{O(d)} = exp(O(d log d))`.
* `bohr_sup_gap486_symmetric`: recentred symmetric-box form
  `Σ mᵢ•wᵢ ∈ Bohr(Γ,ρ)` for `|mᵢ| ≤ Mᵢ`, injective on the signed box, with
  `∏(2Mᵢ+1)` comparable to `#P` (proved at radius `ρ/2` and recentred; the
  box is anisotropic `Mᵢ`, not uniform, because lengths `Lᵢ = 1` occur).

Not obtained: the exact paper constant `(ρ/(2πR))^R·N` (loss `2^(R-1)` from
Sub308's Henk counting, times the rank `+1` enlargement).  See the `.md`.
-/

open Erdos787Analytic Erdos787Analytic.Sub319SuccMinC
  Erdos787Analytic.Sub312Bridges Erdos787Analytic.Sub285Km7

namespace Erdos787Analytic.Sub506Gap

set_option maxHeartbeats 1000000

/-! ## §0. Quoted definitions and the antitone-in-`Γ` lemma -/

/-- The in-tree `bohrSet` unfolded (`BohrSets.lean:26-28`). -/
theorem bohrSet_spec486 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohrSet Γ ρ = Finset.univ.filter (fun x => ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ) :=
  rfl

/-- Bohr sets are antitone in the frequency set: enlarging `Γ` shrinks
`Bohr(Γ,ρ)`.  This is the only transfer needed for the `+1` enlargement. -/
theorem bohrSet_subset_of_subset486 {N : ℕ} [NeZero N]
    {Γ Γ' : Finset (AddChar (ZMod N) ℂ)} (hΓΓ' : Γ ⊆ Γ') (ρ : ℝ) :
    bohrSet Γ' ρ ⊆ bohrSet Γ ρ := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  exact fun γ hγ => hx γ (hΓΓ' hγ)

/-- Cardinality of the ambient group bound `#Bohr(Γ,ρ) ≤ N`. -/
theorem card_bohrSet_le486 {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) :
    ((bohrSet Γ ρ).card : ℝ) ≤ (N : ℝ) := by
  have h : (bohrSet Γ ρ).card ≤ N := by
    have hle := Finset.card_le_univ (bohrSet Γ ρ)
    rwa [ZMod.card N] at hle
  exact_mod_cast h

/-! ## §1. Main theorem: proper GAP in `Bohr(Γ,ρ)` for arbitrary `Γ` -/

/-- **Main (`bohr_sup_gap486`)**: for arbitrary `Γ : Finset (AddChar (ZMod N) ℂ)`
and `0 ≤ ρ ≤ 1` (no primitivity, no regularity, `N` odd not needed), there is
a proper GAP `P = gapSet262 0 c L` of rank `R = Γ.card + 1` inside
`Bohr(Γ,ρ)` with `#P ≥ (ρ/(2πR))^R·N/2^(R-1)` and
`#P ≥ #Bohr(Γ,ρ)·(ρ/(2πR))^R/2^(R-1)`. -/
theorem bohr_sup_gap486 {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (P : Finset (ZMod N)) (c : Fin (Γ.card + 1) → ZMod N)
      (L : Fin (Γ.card + 1) → ℕ),
      P = gapSet262 0 c L ∧ IsProperGap262 0 c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ) ∧
      (ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1) * (N : ℝ)
          / (2 : ℝ) ^ (Γ.card + 1 - 1) ≤ (P.card : ℝ) ∧
      ((bohrSet Γ ρ).card : ℝ)
          * ((ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
            / (2 : ℝ) ^ (Γ.card + 1 - 1)) ≤ (P.card : ℝ) := by
  classical
  -- Enlarged frequency set Γ' = Γ ∪ {χ₁}, χ₁ the standard primitive character.
  set Γ' : Finset (AddChar (ZMod N) ℂ) := insert ZMod.stdAddChar Γ with hΓ'def
  have hΓ'ne : Γ'.Nonempty :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _⟩
  have hprim : ∃ γ ∈ Γ', addOrderOf γ = N :=
    ⟨ZMod.stdAddChar, Finset.mem_insert_self _ _, addOrderOf_stdAddChar267⟩
  obtain ⟨data⟩ := exists_succMinDataC269 hΓ'ne hprim
  have hcardle : Γ'.card ≤ Γ.card + 1 := Finset.card_insert_le _ _
  obtain ⟨c, L, hLpos, hinj, hcont', hprod⟩ :=
    prodDirichletC_pad_of_succMinC269 data hρ0 hρ1 (R := Γ.card + 1) hcardle
  -- Transfer containment from Γ' down to Γ (Γ ⊆ Γ').
  have hΓsub : Γ ⊆ Γ' := Finset.subset_insert _ _
  have hanti := bohrSet_subset_of_subset486 hΓsub ρ
  have hcont : ∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ :=
    fun x hx => hanti (hcont' x hx)
  have hproper : IsProperGap262 (0 : ZMod N) c L := by
    simpa [IsProperGap262] using hinj
  have hPsub : gapSet262 0 c L ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_gapSet262.mp hy
    have hxbox : x ∈ gapBox262 L := mem_gapBox262.mpr hx
    rw [← hxy]
    simpa using hcont x hxbox
  have hcardR : ((gapSet262 0 c L).card : ℝ) = ∏ i, (L i : ℝ) := by
    rw [card_gapSet262 hproper]
    push_cast
    rfl
  have hsizeN : (ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
        * (N : ℝ) / (2 : ℝ) ^ (Γ.card + 1 - 1)
      ≤ ((gapSet262 0 c L).card : ℝ) := hcardR ▸ hprod
  -- Relative form: #Bohr ≤ N times the (nonnegative) factor.
  have hf_nn : (0 : ℝ) ≤ (ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
      / (2 : ℝ) ^ (Γ.card + 1 - 1) := by
    apply div_nonneg _ (by positivity)
    apply pow_nonneg
    apply div_nonneg hρ0
    positivity
  have hrel : ((bohrSet Γ ρ).card : ℝ)
        * ((ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
          / (2 : ℝ) ^ (Γ.card + 1 - 1))
      ≤ ((gapSet262 0 c L).card : ℝ) := by
    calc ((bohrSet Γ ρ).card : ℝ)
          * ((ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
            / (2 : ℝ) ^ (Γ.card + 1 - 1))
        ≤ (N : ℝ)
          * ((ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
            / (2 : ℝ) ^ (Γ.card + 1 - 1)) :=
          mul_le_mul_of_nonneg_right (card_bohrSet_le486 Γ ρ) hf_nn
      _ = (ρ / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1) * (N : ℝ)
            / (2 : ℝ) ^ (Γ.card + 1 - 1) := by ring
      _ ≤ ((gapSet262 0 c L).card : ℝ) := hsizeN
  exact ⟨gapSet262 0 c L, c, L, rfl, hproper, hPsub, hLpos, hcont, hsizeN, hrel⟩

/-! ## §2. Regular-scale loss `(C·d)^{O(d)}` -/

/-- **Regular-scale relative bound**: at `ρ ≥ 1/(2R)`, `R = Γ.card + 1` (the
scale of a regular Bohr radius `ρ_D = 1/(2(D.card+1))`), the GAP of
`bohr_sup_gap486` satisfies `#Bohr(Γ,ρ) ≤ (200·R²)^R · #P`, an
`exp(O(d log d))` loss.  The factor bound used is
`1/(200R²)^R ≤ (ρ/(2πR))^R / 2^(R-1)`, from `ρ/(2πR) ≥ 1/(100R²)`
(`2πR ≤ 100R²ρ` since `Rρ ≥ 1/2` and `π < 4 ≤ 25`). -/
theorem bohr_sup_gap486_regular_loss {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρlb : 1 / (2 * ((Γ.card : ℝ) + 1)) ≤ ρ) :
    ∃ (P : Finset (ZMod N)) (c : Fin (Γ.card + 1) → ZMod N)
      (L : Fin (Γ.card + 1) → ℕ),
      P = gapSet262 0 c L ∧ IsProperGap262 0 c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      ((bohrSet Γ ρ).card : ℝ)
        ≤ (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) * (P.card : ℝ) := by
  classical
  obtain ⟨P, c, L, hPeq, hproper, hPsub, hLpos, _hcont, _hsizeN, hrel⟩ :=
    bohr_sup_gap486 Γ hρ0 hρ1
  refine ⟨P, c, L, hPeq, hproper, hPsub, hLpos, ?_⟩
  set n : ℕ := Γ.card + 1 with hndef
  set R : ℝ := (Γ.card : ℝ) + 1 with hRdef
  have hRpos : (0 : ℝ) < R := by
    rw [hRdef]; positivity
  have hRcast : ((n : ℕ) : ℝ) = R := by rw [hndef, hRdef]; push_cast; ring
  have hρlbR : 1 / (2 * R) ≤ ρ := hρlb
  have hRρ : (1 : ℝ) / 2 ≤ R * ρ := by
    have h := mul_le_mul_of_nonneg_left hρlbR hRpos.le
    have he : R * (1 / (2 * R)) = 1 / 2 := by
      rw [mul_one_div, div_eq_iff (mul_ne_zero two_ne_zero hRpos.ne')]
      ring
    rwa [he] at h
  -- Base estimate: 1/(100R²) ≤ ρ/(2πR).
  have hbase : 1 / (100 * R ^ 2) ≤ ρ / (2 * Real.pi * R) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hRR : R * (1 / 2 : ℝ) ≤ R * (R * ρ) :=
      mul_le_mul_of_nonneg_left hRρ hRpos.le
    calc (1 : ℝ) * (2 * Real.pi * R) = R * (2 * Real.pi) := by ring
      _ ≤ R * 50 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) hRpos.le
      _ ≤ ρ * (100 * R ^ 2) := by nlinarith [hRR]
  have hpowbase : (1 / (100 * R ^ 2)) ^ n ≤ (ρ / (2 * Real.pi * R)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  -- Hence 1/(200R²)^n ≤ (ρ/(2πR))^n / 2^(n-1).
  have hdenpos : (0 : ℝ) < (100 * R ^ 2) ^ n * (2 : ℝ) ^ (n - 1) := by positivity
  have hdenle : (100 * R ^ 2) ^ n * (2 : ℝ) ^ (n - 1) ≤ (200 * R ^ 2) ^ n := by
    calc (100 * R ^ 2) ^ n * (2 : ℝ) ^ (n - 1)
        ≤ (100 * R ^ 2) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (by positivity)
      _ = (200 * R ^ 2) ^ n := by
          rw [← mul_pow]; congr 1; ring
  have hf_ge : 1 / (200 * R ^ 2) ^ n
      ≤ (ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1) := by
    have h1 : (1 / (100 * R ^ 2)) ^ n = 1 / (100 * R ^ 2) ^ n := by
      rw [div_pow, one_pow]
    have h2 : (1 / (100 * R ^ 2) ^ n) / (2 : ℝ) ^ (n - 1)
        = 1 / ((100 * R ^ 2) ^ n * (2 : ℝ) ^ (n - 1)) := by
      rw [div_div]
    have h3 : (1 : ℝ) / (200 * R ^ 2) ^ n
        ≤ 1 / ((100 * R ^ 2) ^ n * (2 : ℝ) ^ (n - 1)) :=
      one_div_le_one_div_of_le hdenpos hdenle
    rw [hRcast]
    exact le_trans h3 (by rw [← h2, ← h1]; exact div_le_div_of_nonneg_right hpowbase (by positivity))
  have hlosspos : (0 : ℝ) ≤ (200 * R ^ 2) ^ n := by positivity
  have h1le : (1 : ℝ) ≤ (200 * R ^ 2) ^ n
      * ((ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1)) := by
    calc (1 : ℝ) = (200 * R ^ 2) ^ n * (1 / (200 * R ^ 2) ^ n) :=
            (mul_one_div_cancel (by positivity : (200 * R ^ 2) ^ n ≠ 0)).symm
      _ ≤ (200 * R ^ 2) ^ n
            * ((ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left hf_ge hlosspos
  have hrel' : ((bohrSet Γ ρ).card : ℝ)
        * ((ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1))
      ≤ (P.card : ℝ) := hrel
  calc ((bohrSet Γ ρ).card : ℝ)
      = 1 * ((bohrSet Γ ρ).card : ℝ) := (one_mul _).symm
    _ ≤ ((200 * R ^ 2) ^ n
          * ((ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1)))
          * ((bohrSet Γ ρ).card : ℝ) :=
        mul_le_mul_of_nonneg_right h1le (Nat.cast_nonneg _)
    _ = (200 * R ^ 2) ^ n
          * (((bohrSet Γ ρ).card : ℝ)
            * ((ρ / (2 * Real.pi * ((n : ℕ) : ℝ))) ^ n / (2 : ℝ) ^ (n - 1))) := by ring
    _ ≤ (200 * R ^ 2) ^ n * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_left hrel' hlosspos
    _ = (200 * ((Γ.card : ℝ) + 1) ^ 2) ^ (Γ.card + 1) * (P.card : ℝ) := rfl

/-! ## §3. Symmetric-box form (recentred) -/

/-- **Symmetric form**: there are steps `w` and half-lengths `Mᵢ = (Lᵢ-1)/2`
such that every signed combination `Σ mᵢ•wᵢ` with `|mᵢ| ≤ Mᵢ` lies in
`Bohr(Γ,ρ)`, the signed evaluation is injective on that box, and
`∏(2Mᵢ+1) ≥ ((ρ/2)/(2πR))^R·N/2^(R-1)/2^R`.
Proved by applying `bohr_sup_gap486` at radius `ρ/2` and recentring the
one-sided box by the shift `Σ Mᵢ•wᵢ ∈ Bohr(Γ,ρ/2)` (both halves in
`Bohr(Γ,ρ/2)`, so their difference is in `Bohr(Γ,ρ)`).  The box must be
anisotropic: a uniform `M` would be `0` whenever some `Lᵢ = 1`. -/
theorem bohr_sup_gap486_symmetric {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (w : Fin (Γ.card + 1) → ZMod N) (M : Fin (Γ.card + 1) → ℕ),
      (∀ m : Fin (Γ.card + 1) → ℤ, (∀ i, |m i| ≤ (M i : ℤ)) →
        (∑ i, m i • w i) ∈ bohrSet Γ ρ) ∧
      (∀ m m' : Fin (Γ.card + 1) → ℤ, (∀ i, |m i| ≤ (M i : ℤ)) →
        (∀ i, |m' i| ≤ (M i : ℤ)) →
        (∑ i, m i • w i) = (∑ i, m' i • w i) → m = m') ∧
      (((ρ / 2) / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1) * (N : ℝ)
          / (2 : ℝ) ^ (Γ.card + 1 - 1)) / (2 : ℝ) ^ (Γ.card + 1)
        ≤ ∏ i, ((2 * M i + 1 : ℕ) : ℝ) := by
  classical
  have hρ0' : (0 : ℝ) ≤ ρ / 2 := by linarith
  have hρ1' : ρ / 2 ≤ 1 := by linarith
  obtain ⟨P, c, L, hPeq, hproper, _hPsub, hLpos, hcont, hsizeN, _hrel⟩ :=
    bohr_sup_gap486 Γ hρ0' hρ1'
  -- Key recentring: signed eval = gapEval(u) - gapEval(M), u ∈ box.
  -- (stated before the `refine` so all three goals inherit it)
  have key : ∀ m : Fin (Γ.card + 1) → ℤ,
      (∀ i, |m i| ≤ (((L i - 1) / 2 : ℕ) : ℤ)) →
      ∃ u : Fin (Γ.card + 1) → ℕ, u ∈ gapBox262 L ∧
        (∀ i, ((u i : ℤ)) = m i + (((L i - 1) / 2 : ℕ) : ℤ)) ∧
        (∑ i, m i • c i) = gapEval262 c u
          - gapEval262 c (fun i => (L i - 1) / 2) := by
    intro m hm
    have hnn : ∀ i, (0 : ℤ) ≤ m i + (((L i - 1) / 2 : ℕ) : ℤ) := by
      intro i
      have h1 := (abs_le.mp (hm i)).1
      linarith
    refine ⟨fun i => (m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat, ?_, ?_, ?_⟩
    · rw [mem_gapBox262]
      intro i
      have hcast : (((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat : ℤ))
          = m i + (((L i - 1) / 2 : ℕ) : ℤ) := Int.toNat_of_nonneg (hnn i)
      have hub : (m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat ≤ 2 * ((L i - 1) / 2) := by
        have hle_int : (((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat : ℤ))
            ≤ ((2 * ((L i - 1) / 2) : ℕ) : ℤ) := by
          rw [hcast]
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          have h2 := (abs_le.mp (hm i)).2
          linarith
        exact_mod_cast hle_int
      have hLi := hLpos i
      omega
    · intro i
      exact Int.toNat_of_nonneg (hnn i)
    · have hterm : ∀ i, m i • c i
          = ((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat) • c i
            - (((L i - 1) / 2 : ℕ)) • c i := by
        intro i
        have hmi : m i = (((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat : ℤ))
            - (((L i - 1) / 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (hnn i), add_sub_cancel_right]
        calc m i • c i
            = ((((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat : ℤ))
                - (((L i - 1) / 2 : ℕ) : ℤ)) • c i := by
              conv_lhs => rw [hmi]
          _ = ((m i + (((L i - 1) / 2 : ℕ) : ℤ)).toNat) • c i
                - (((L i - 1) / 2 : ℕ)) • c i := by
              rw [sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
      simp only [gapEval262]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  have hMbox : (fun i => (L i - 1) / 2) ∈ gapBox262 L := by
    rw [mem_gapBox262]
    intro i
    have hLi := hLpos i
    omega
  refine ⟨c, fun i => (L i - 1) / 2, ?_, ?_, ?_⟩
  · -- Containment of the symmetric box in Bohr(Γ,ρ).
    intro m hm
    obtain ⟨u, hubox, _hcast, heval⟩ := key m hm
    have h1 : gapEval262 c u ∈ bohrSet Γ (ρ / 2) := hcont u hubox
    have h2 : -gapEval262 c (fun i => (L i - 1) / 2) ∈ bohrSet Γ (ρ / 2) :=
      neg_mem_bohrSet (hcont _ hMbox)
    have hsum := add_mem_bohrSet h1 h2
    rw [show ρ / 2 + ρ / 2 = ρ from by ring] at hsum
    have heq : (∑ i, m i • c i) = gapEval262 c u
        + (-gapEval262 c (fun i => (L i - 1) / 2)) := by
      rw [heval, sub_eq_add_neg]
    rw [heq]
    exact hsum
  · -- Injectivity on the signed box, from properness of the one-sided box.
    intro m m' hm hm' heq
    obtain ⟨u, hubox, hcast, heval⟩ := key m hm
    obtain ⟨u', hubox', hcast', heval'⟩ := key m' hm'
    have hgap : gapEval262 c u = gapEval262 c u' := by
      calc gapEval262 c u
          = (∑ i, m i • c i) + gapEval262 c (fun i => (L i - 1) / 2) := by
            rw [heval, sub_add_cancel]
        _ = (∑ i, m' i • c i) + gapEval262 c (fun i => (L i - 1) / 2) := by
            rw [heq]
        _ = gapEval262 c u' := by
            rw [heval', sub_add_cancel]
    have huu : u = u' := hproper (Finset.mem_coe.mpr hubox)
      (Finset.mem_coe.mpr hubox') (by simpa using hgap)
    funext i
    have hi : ((u i : ℤ)) = ((u' i : ℤ)) := by exact_mod_cast congrFun huu i
    rw [hcast i, hcast' i] at hi
    omega
  · -- Size: ∏ Lᵢ ≤ ∏ 2(2Mᵢ+1) = 2^R · ∏(2Mᵢ+1), and ∏Lᵢ = #P.
    have hcardR : (P.card : ℝ) = ∏ i, (L i : ℝ) := by
      rw [hPeq, card_gapSet262 hproper]
      push_cast
      rfl
    have hcoord : ∀ i, (L i : ℝ) ≤ 2 * ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ) := by
      intro i
      have hnat : L i ≤ 2 * (2 * ((L i - 1) / 2) + 1) := by
        have hLi := hLpos i
        omega
      exact_mod_cast hnat
    have hprodle : ∏ i, (L i : ℝ)
        ≤ ∏ i, (2 * ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcoord i)
    have hprod2 : ∏ i, (2 * ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ))
        = (2 : ℝ) ^ (Γ.card + 1) * ∏ i, ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hboundle : (((ρ / 2) / (2 * Real.pi * ((Γ.card + 1 : ℕ) : ℝ))) ^ (Γ.card + 1)
          * (N : ℝ) / (2 : ℝ) ^ (Γ.card + 1 - 1)) / (2 : ℝ) ^ (Γ.card + 1)
        ≤ (∏ i, (L i : ℝ)) / (2 : ℝ) ^ (Γ.card + 1) :=
      (div_le_div_iff_of_pos_right (by positivity)).mpr (hcardR ▸ hsizeN)
    have hdivle : (∏ i, (L i : ℝ)) / (2 : ℝ) ^ (Γ.card + 1)
        ≤ ∏ i, ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Γ.card + 1))]
      calc ∏ i, (L i : ℝ)
          ≤ (2 : ℝ) ^ (Γ.card + 1)
              * ∏ i, ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ) := by
            rw [← hprod2]; exact hprodle
        _ = (∏ i, ((2 * ((L i - 1) / 2) + 1 : ℕ) : ℝ))
              * (2 : ℝ) ^ (Γ.card + 1) := by ring
    exact le_trans hboundle hdivle

end Erdos787Analytic.Sub506Gap

#print axioms Erdos787Analytic.Sub506Gap.bohrSet_spec486
#print axioms Erdos787Analytic.Sub506Gap.bohrSet_subset_of_subset486
#print axioms Erdos787Analytic.Sub506Gap.card_bohrSet_le486
#print axioms Erdos787Analytic.Sub506Gap.bohr_sup_gap486
#print axioms Erdos787Analytic.Sub506Gap.bohr_sup_gap486_regular_loss
#print axioms Erdos787Analytic.Sub506Gap.bohr_sup_gap486_symmetric
