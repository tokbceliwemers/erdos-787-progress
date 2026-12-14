import Erdos787Analytic.Sub285Km7

/-!
# Sub263 (KM §7, Prop 7.7): the Dirichlet-steps input `DirichletSteps77`

Scratch only: `C:\Temp\opencode\sub263_km77.lean` (+ report
`C:\Temp\opencode\sub263_km77.md`).  No edits to `proofs/`.  No
`sorry`/`native_decide`.  Verify with `lake env lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Sources (checked verbatim)

* KM arXiv:2302.05537v6 §7, Prop 7.7 (`\label{progression_in_bohr_set}`,
  "Large progression in a Bohr set"): if `B = Bohr(Γ,ρ) ⊆ ℤ_N` has
  rank `|Γ| ≤ r` and `ρ ∈ [0,1]`, then `B` contains a proper
  progression of rank `r` and size `≥ (ρ/(2πr))ʳ·N`.  **The KM text
  gives no proof** — it is stated immediately before §7.3 with the
  citation `[Proposition 4.23]{tao-vu}` and no proof environment
  follows.  Tao–Vu Prop 4.23's proof (checked in the published PDF)
  uses **Minkowski's second theorem** (successive minima of the
  lattice `Λ = NZᵈ + ℤ·(ξ₁,…,ξ_d)` against the cube), *not* an
  induction on rank with Bohr-regularity dilates.  So the assignment's
  suggested proof route ("Dirichlet in each coordinate + regularity")
  does not occur in either source; what is formalised here is the
  complete *conditional* induction skeleton (rank-1 shadow + a
  one-step extension lemma proved in full), with the Minkowski /
  successive-minima content isolated as the explicit hypothesis
  `OneStep263`.

* In-tree rank-1 Dirichlet (`TuranConflict.lean:22188,22255,22360`):
  `exists_nsmul_mem_bohrSet_zmod` (parameterised: `1 ≤ K`,
  `K ^ Γ.card < N`, `ℓ·(2π/K) ≤ ρ` ⟹ `∃ x ≠ 0, ∀ j ≤ ℓ, j•x ∈
  Bohr(Γ,ρ)` — **the same radius `ρ`**, not `ρ/r`), its floor form
  `exists_nsmul_mem_bohrSet_zmod_floor` (`ℓ = ⌊ρK/(2π)⌋₊`), and
  `exists_nsmul_mem_bohrSet_zmod_rpow` (maximal `K^d < N ≤ (K+1)^d`,
  bound `ρ·N^(1/d)/(4π) − 1 ≤ ⌊ρK/(2π)⌋₊`).  Constants loss vs.
  Prop 7.7's `ρ/(2πr)`: a factor `2` (root rounding `K+1 ≤ 2K`),
  the `−1` (floor), and truncation at `addOrderOf x − 1` for
  properness (Sub285Km7 `exists_properAP_in_bohr262`).

## What is proved here

1. `dirichletSteps77_unfold263`: Sub285Km7's `DirichletSteps77`
   unfolded verbatim.
2. `ProdDirichlet263`: the **product-form** weakening actually
   needed for Prop 7.7's conclusion (`∏ Lᵢ ≥ (ρ/(2πr))ʳ·N` instead
   of every `Lᵢ ≥ (ρ/(2πr))·N^(1/r)`).
   `prodDirichlet263_of_dirichletSteps77` (their input implies ours)
   and `prop77_of_prodDirichlet263` (ours implies KM Prop 7.7's
   conclusion, same statement shape as Sub285's
   `prop77_of_dirichlet262`).
3. `not_dirichletSteps77_of_neg263`: `DirichletSteps77` as stated in
   Sub285Km7 is **false** without side conditions — for `Γ ≠ ∅` and
   `ρ < 0` the Bohr set is empty but the GAP box is nonempty.  The
   paper's hypotheses `|Γ| ≤ r`, `ρ ∈ [0,1]` are absent from the def.
4. `rankOne_gap263`: unconditional rank-1 GAP data from Sub285Km7's
   shadow (proper, inside `Bohr(Γ,ρ)`, in-tree bound).
5. **Complete induction step** (`injOn_snoc263`,
   `gapEval_snoc_mem_bohr263`, `prodDirichlet_succ263`,
   `prodDirichlet_succ_of_onestep263`, `prodDirichlet_iterate263`):
   extending a proper rank-`r` GAP by one step preserves
   properness (under the explicit separation hypothesis `Sep263`),
   containment in the dilated Bohr set (radius split
   `ρa + ρb ≤ ρ`, via in-tree `add_mem_bohrSet`), and length product
   (`∏` over `Fin (r+1)` splits by `Fin.prod_univ_castSucc`).
6. `rankTwo263`: the `r = 2` case from the rank-1 shadow + the
   one-step input at rank 1.
7. `prodDirichlet_succ_pad263`: padding `r → r+1` with `(y,L') =
   (0,1)` is unconditional given `0 ≤ ρ ≤ 2π` (target bound is
   monotone in `r`), which is the paper's `|Γ| ≤ r` padding.

Remaining gap (see report): constructing `OneStep263` (a step `y`
with many multiples in `Bohr(Γ,ρb)`, separated from the rank-`r`
GAP, with the product bound) and the rank-1 product bound — that is
exactly the Minkowski successive-minima argument of TV Prop 4.23.
No regularity/dilate argument is used or present in the sources.
-/

open Erdos787Analytic Erdos787Analytic.Sub285Km7

namespace Erdos787Analytic.Sub289Km77

/-! ## §0. The exact statement needed from Sub285Km7 -/

/-- Sub285Km7's `DirichletSteps77`, unfolded verbatim
(`Sub285Km7.lean:520-526`): steps `c` and lengths `L` with every
`L i > 0`, `gapEval262 c` injective on the box, the GAP contained in
`bohrSet Γ ρ`, and **every** length `≥ (ρ/(2πr))·N^(1/r)`. -/
theorem dirichletSteps77_unfold263 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) :
    DirichletSteps77 (N := N) (r := r) Γ ρ ↔
      ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
        (∀ i, 0 < L i)
          ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
          ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
          ∧ (∀ i, ρ / (2 * Real.pi * (r : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
              ≤ (L i : ℝ)) :=
  Iff.rfl

/-- **Product-form Dirichlet input** (what Prop 7.7's conclusion
actually needs): a proper rank-`r` GAP in `Bohr(Γ,ρ)` whose length
*product* is `≥ (ρ/(2πr))ʳ·N`.  Strictly weaker than
`DirichletSteps77` (which demands the bound coordinatewise). -/
def ProdDirichlet263 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) : Prop :=
  ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
    (∀ i, 0 < L i)
      ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
      ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
      ∧ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) ≤ ∏ i, (L i : ℝ)

/-- Sub285Km7's per-coordinate `DirichletSteps77` implies the
product form (the `rpow` computation of
`Sub285Km7.prop77_of_dirichlet262`). -/
theorem prodDirichlet263_of_dirichletSteps77 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : 1 ≤ r)
    (hDir : DirichletSteps77 (N := N) (r := r) Γ ρ) :
    ProdDirichlet263 (N := N) (r := r) Γ ρ := by
  obtain ⟨c, L, hLpos, hInj, hcont, hlen⟩ := hDir
  refine ⟨c, L, hLpos, hInj, hcont, ?_⟩
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hbase_nn : 0 ≤ ρ / (2 * Real.pi * (r : ℝ)) := by
    apply div_nonneg hρ
    positivity
  have hq_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hprod : ∏ _i : Fin r, (ρ / (2 * Real.pi * (r : ℝ)) *
        ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)))) ≤ ∏ i, (L i : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg hbase_nn hq_nn) (fun i _ => hlen i)
  have hconst : ∏ _i : Fin r,
        (ρ / (2 * Real.pi * (r : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))))
      = (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    congr 1
    calc ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r
        = (N : ℝ) ^ (((1 : ℝ) / (r : ℝ)) * (r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      _ = (N : ℝ) ^ (1 : ℝ) := by
          congr 1
          field_simp
      _ = (N : ℝ) := Real.rpow_one _
  rw [hconst] at hprod
  exact hprod

/-- **KM Prop 7.7 from the product form** (same conclusion shape as
Sub285Km7 `prop77_of_dirichlet262`): a proper rank-`r` progression
`P ⊆ Bohr(Γ,ρ)` with `#P ≥ (ρ/(2πr))ʳ·N`.  No side conditions are
needed beyond `ProdDirichlet263` itself — the product bound *is*
the size bound, by properness (`card_gapSet262`). -/
theorem prop77_of_prodDirichlet263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hDir : ProdDirichlet263 (N := N) (r := r) Γ ρ) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin r → ZMod N) (L : Fin r → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) ≤ (P.card : ℝ) := by
  classical
  obtain ⟨c, L, hLpos, hInj, hcont, hprod⟩ := hDir
  have hproper : IsProperGap262 (0 : ZMod N) c L := by
    simpa [IsProperGap262] using hInj
  have hsubset : gapSet262 (0 : ZMod N) c L ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_gapSet262.mp hy
    have hxbox : x ∈ gapBox262 L := mem_gapBox262.mpr hx
    rw [← hxy]
    simpa using hcont x hxbox
  have hcardR : ((gapSet262 (0 : ZMod N) c L).card : ℝ) = ∏ i, (L i : ℝ) := by
    rw [card_gapSet262 hproper]
    push_cast
    rfl
  exact ⟨gapSet262 0 c L, 0, c, L, rfl, hproper, hsubset, hLpos,
    hcardR ▸ hprod⟩

/-- `DirichletSteps77` as defined in Sub285Km7 has **no** hypotheses
on `Γ, ρ, r` — and is literally false without them: for `Γ ≠ ∅` and
`ρ < 0`, `bohrSet Γ ρ = ∅` (norms are `≥ 0 > ρ`) but the GAP box
(the `0` coefficient vector) evaluates to `0`, which would have to
lie in the empty Bohr set.  The paper's `|Γ| ≤ r`, `ρ ∈ [0,1]` must
be added before `DirichletSteps77` can hold (see report). -/
theorem not_dirichletSteps77_of_neg263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} (hΓ : Γ.Nonempty) {ρ : ℝ} (hρ : ρ < 0) :
    ¬ DirichletSteps77 (N := N) (r := r) Γ ρ := by
  rintro ⟨c, L, hLpos, _hInj, hcont, _hlen⟩
  have h0box : (0 : Fin r → ℕ) ∈ gapBox262 L :=
    mem_gapBox262.mpr (fun i => hLpos i)
  have hmem := hcont 0 h0box
  simp only [gapEval262, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero] at hmem
  obtain ⟨γ, hγ⟩ := hΓ
  have hγ0 := (mem_bohrSet.mp hmem) γ hγ
  simp at hγ0
  linarith

/-! ## §1. Rank-1 Dirichlet step (in-tree, exact form) -/

/-- Parameterised in-tree Dirichlet box lemma, restated
(`TuranConflict.lean:22188`): if `1 ≤ K`, `K ^ Γ.card < N` and
`ℓ·(2π/K) ≤ ρ`, some `x ≠ 0` has `j•x ∈ Bohr(Γ,ρ)` (same `ρ`) for
all `j ≤ ℓ`. -/
theorem exists_step_box263 {N K ℓ : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hK : 1 ≤ K) (hcount : K ^ Γ.card < N)
    (hℓ : (ℓ : ℝ) * (2 * Real.pi / (K : ℝ)) ≤ ρ) :
    ∃ x : ZMod N, x ≠ 0 ∧ ∀ j : ℕ, j ≤ ℓ → j • x ∈ bohrSet Γ ρ :=
  exists_nsmul_mem_bohrSet_zmod hK hcount hℓ

/-- Floor form (`TuranConflict.lean:22255`):
`ℓ = ⌊ρK/(2π)⌋₊`. -/
theorem exists_step_floor263 {N K : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hK : 1 ≤ K) (hcount : K ^ Γ.card < N) :
    ∃ x : ZMod N, x ≠ 0 ∧
      ∀ j : ℕ, j ≤ ⌊ρ * (K : ℝ) / (2 * Real.pi)⌋₊ → j • x ∈ bohrSet Γ ρ :=
  exists_nsmul_mem_bohrSet_zmod_floor hρ hK hcount

/-- **Rank-1 GAP data (unconditional)** extracted from Sub285Km7's
`exists_properAP_in_bohr262`: a proper 1-dimensional GAP
`{j•x : j ≤ ell}` inside `Bohr(Γ,ρ)`, `ell` = Dirichlet length
`ell0` truncated at `addOrderOf x − 1`, with the in-tree real bound
`ρ·N^(1/#Γ)/(4π) − 1 ≤ ell0`.  Note the bound is on `ell0`, not on
the truncated length `ell + 1 = L 0` — the factor-`2`/floor/
truncation losses are exactly why this does not give
`ProdDirichlet263` at rank 1 with the paper constants. -/
theorem rankOne_gap263 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hN : 2 ≤ N) (hΓ : 1 ≤ Γ.card) :
    ∃ (c : Fin 1 → ZMod N) (L : Fin 1 → ℕ) (ell ell0 : ℕ),
      (∀ i, 0 < L i) ∧ L 0 = ell + 1 ∧ ell ≤ ell0 ∧ ell < addOrderOf (c 0) ∧
      Set.InjOn (gapEval262 c) ↑(gapBox262 L) ∧
      (∀ u ∈ gapBox262 L, gapEval262 c u ∈ bohrSet Γ ρ) ∧
      ρ * (N : ℝ) ^ ((1 : ℝ) / (Γ.card : ℝ)) / (4 * Real.pi) - 1 ≤ (ell0 : ℝ) := by
  classical
  obtain ⟨x, ell, ell0, _hxne, hell_le, hell_lt, _hprog, hbound, hsubset,
    _hcard, hgap_eq, hproper⟩ :=
    exists_properAP_in_bohr262 hρ hN hΓ
  have hLpos : ∀ _i : Fin 1, 0 < ell + 1 := fun _ => by omega
  refine ⟨fun _ => x, fun _ => ell + 1, ell, ell0,
    hLpos, rfl, hell_le, hell_lt, ?_, ?_, hbound⟩
  · simpa [IsProperGap262] using hproper
  · intro u hu
    have hmem : gapEval262 (fun _ : Fin 1 => x) u ∈
        gapSet262 (0 : ZMod N) (fun _ : Fin 1 => x) (fun _ => ell + 1) :=
      mem_gapSet262.mpr ⟨u, mem_gapBox262.mp hu, by simp⟩
    rw [← hgap_eq] at hmem
    exact hsubset hmem

/-! ## §2. One-step extension of a GAP (complete, unconditional algebra) -/

/-- **Separation** of a new step `y` (length `L'`) from a rank-`r`
GAP: no collision between different `y`-layers, i.e.
`gapEval c x + j•y = gapEval c x' + j'•y` forces `j = j'`.  This is
the linear-independence/properness content that the
successive-minima construction must supply. -/
def Sep263 {N r : ℕ} (c : Fin r → ZMod N) (L : Fin r → ℕ)
    (y : ZMod N) (L' : ℕ) : Prop :=
  ∀ (x x' : Fin r → ℕ) (j j' : ℕ),
    x ∈ gapBox262 L → x' ∈ gapBox262 L → j < L' → j' < L' →
    gapEval262 c x + j • y = gapEval262 c x' + j' • y → j = j'

/-- Evaluation splits at the last coordinate. -/
theorem gapEval_snoc263 {N r : ℕ} (c : Fin r → ZMod N) (y : ZMod N)
    (u : Fin (r + 1) → ℕ) :
    gapEval262 (Fin.snoc c y) u =
      gapEval262 c (fun i => u i.castSucc) + (u (Fin.last r)) • y := by
  simp only [gapEval262, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The initial segment of a box point lies in the lower box. -/
theorem mem_gapBox_snoc_init263 {r : ℕ} {L : Fin r → ℕ} {L' : ℕ}
    {u : Fin (r + 1) → ℕ} (hu : u ∈ gapBox262 (Fin.snoc L L')) :
    (fun i => u i.castSucc) ∈ gapBox262 L := by
  rw [mem_gapBox262] at hu ⊢
  intro i
  have h := hu i.castSucc
  simpa [Fin.snoc_castSucc] using h

/-- The last coordinate of a box point is `< L'`. -/
theorem last_lt_of_mem_gapBox_snoc263 {r : ℕ} {L : Fin r → ℕ} {L' : ℕ}
    {u : Fin (r + 1) → ℕ} (hu : u ∈ gapBox262 (Fin.snoc L L')) :
    u (Fin.last r) < L' := by
  rw [mem_gapBox262] at hu
  have h := hu (Fin.last r)
  simpa [Fin.snoc_last] using h

/-- **Properness extends** under separation: `snoc` of an injective
evaluation by a separated step is injective. -/
theorem injOn_snoc263 {N r : ℕ} [NeZero N] {c : Fin r → ZMod N}
    {L : Fin r → ℕ} {y : ZMod N} {L' : ℕ}
    (hinj : Set.InjOn (gapEval262 c) ↑(gapBox262 L))
    (hsep : Sep263 c L y L') :
    Set.InjOn (gapEval262 (Fin.snoc c y)) ↑(gapBox262 (Fin.snoc L L')) := by
  intro u hu v hv heq
  have hu' : u ∈ gapBox262 (Fin.snoc L L') := Finset.mem_coe.mp hu
  have hv' : v ∈ gapBox262 (Fin.snoc L L') := Finset.mem_coe.mp hv
  have hx : (fun i => u i.castSucc) ∈ gapBox262 L :=
    mem_gapBox_snoc_init263 hu'
  have hx' : (fun i => v i.castSucc) ∈ gapBox262 L :=
    mem_gapBox_snoc_init263 hv'
  have hjlt : u (Fin.last r) < L' := last_lt_of_mem_gapBox_snoc263 hu'
  have hj'lt : v (Fin.last r) < L' := last_lt_of_mem_gapBox_snoc263 hv'
  rw [gapEval_snoc263 c y u, gapEval_snoc263 c y v] at heq
  have hj : u (Fin.last r) = v (Fin.last r) :=
    hsep _ _ _ _ hx hx' hjlt hj'lt heq
  have heval : gapEval262 c (fun i => u i.castSucc) =
      gapEval262 c (fun i => v i.castSucc) := by
    rw [hj] at heq
    exact add_right_cancel heq
  have hxeq : (fun i : Fin r => u i.castSucc) = (fun i : Fin r => v i.castSucc) :=
    hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx') heval
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact hj
  · intro i
    exact congrFun hxeq i

/-- **Containment extends** under a radius split: the rank-`r` part
lies in `Bohr(Γ,ρa)`, the new step's multiples in `Bohr(Γ,ρb)`, and
`ρa + ρb ≤ ρ` (in-tree `add_mem_bohrSet`) puts the sum in
`Bohr(Γ,ρ)`.  This is the "keep the progression inside the dilated
Bohr set" step — no regularity is needed, only the triangle
inequality for `‖γ·−1‖`. -/
theorem gapEval_snoc_mem_bohr263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    {c : Fin r → ZMod N} {L : Fin r → ℕ} {y : ZMod N} {L' : ℕ}
    (hρ : ρa + ρb ≤ ρ)
    (hc : ∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa)
    (hy : ∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) :
    ∀ u ∈ gapBox262 (Fin.snoc L L'),
      gapEval262 (Fin.snoc c y) u ∈ bohrSet Γ ρ := by
  intro u hu
  have hx : (fun i => u i.castSucc) ∈ gapBox262 L :=
    mem_gapBox_snoc_init263 hu
  have hjlt : u (Fin.last r) < L' := last_lt_of_mem_gapBox_snoc263 hu
  rw [gapEval_snoc263 c y u]
  apply bohrSet_mono hρ
  exact add_mem_bohrSet (hc _ hx) (hy _ hjlt)

/-- Length product splits. -/
theorem prod_snoc263 {r : ℕ} (L : Fin r → ℕ) (L' : ℕ) :
    ∏ i : Fin (r + 1), (((Fin.snoc L L' : Fin (r + 1) → ℕ) i : ℕ) : ℝ) =
      (∏ i, (L i : ℝ)) * (L' : ℝ) := by
  simp [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The one-step Dirichlet input** at rank `r`: a new step `y` of
length `L'`, separated from `(c,L)`, with multiples in
`Bohr(Γ,ρb)`, radius split `ρa + ρb ≤ ρ`, and the product bound at
rank `r+1`.  Constructing this for every `r` (for the GAPs produced
by the previous step) is exactly the remaining analytic content —
the Minkowski successive-minima argument (TV Prop 4.23). -/
def OneStep263 {N r : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρa ρb ρ : ℝ) (c : Fin r → ZMod N) (L : Fin r → ℕ) : Prop :=
  ∃ (y : ZMod N) (L' : ℕ), 0 < L' ∧ Sep263 c L y L' ∧
    (∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) ∧ ρa + ρb ≤ ρ ∧
    (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ) ≤
      (∏ i, (L i : ℝ)) * (L' : ℝ)

/-- **Induction step `r → r+1` (data form), complete**: a proper
rank-`r` GAP in `Bohr(Γ,ρa)` plus one-step data `(y,L')` gives
`ProdDirichlet263` at rank `r+1` and radius `ρ`. -/
theorem prodDirichlet_succ263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    {c : Fin r → ZMod N} {L : Fin r → ℕ} {y : ZMod N} {L' : ℕ}
    (hLpos : ∀ i, 0 < L i)
    (hinj : Set.InjOn (gapEval262 c) ↑(gapBox262 L))
    (hcont : ∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa)
    (hL'pos : 0 < L') (hsep : Sep263 c L y L')
    (hy : ∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) (hρ : ρa + ρb ≤ ρ)
    (hnum : (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ) ≤
      (∏ i, (L i : ℝ)) * (L' : ℝ)) :
    ProdDirichlet263 (N := N) (r := r + 1) Γ ρ := by
  refine ⟨Fin.snoc c y, Fin.snoc L L', ?_, injOn_snoc263 hinj hsep,
    gapEval_snoc_mem_bohr263 hρ hcont hy, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hL'pos
    · intro i
      simpa [Fin.snoc_castSucc] using hLpos i
  · rw [prod_snoc263]
    exact hnum

/-- **Induction step `r → r+1` (packaged form)**: `ProdDirichlet263`
at rank `r` plus the one-step input for the resulting GAP(s) gives
`ProdDirichlet263` at rank `r+1`. -/
theorem prodDirichlet_succ_of_onestep263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    (hProd : ProdDirichlet263 (N := N) (r := r) Γ ρa)
    (hstep : ∀ (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa) →
      OneStep263 (N := N) (r := r) Γ ρa ρb ρ c L) :
    ProdDirichlet263 (N := N) (r := r + 1) Γ ρ := by
  obtain ⟨c, L, hLpos, hinj, hcont, _hprod⟩ := hProd
  obtain ⟨y, L', hL'pos, hsep, hy, hρ, hnum⟩ := hstep c L hLpos hinj hcont
  exact prodDirichlet_succ263 hLpos hinj hcont hL'pos hsep hy hρ hnum

/-- **Rank-2 case**: the unconditional rank-1 shadow at radius
`ρa` plus the one-step input at rank 1 gives `ProdDirichlet263` at
rank 2 (hence, by `prop77_of_prodDirichlet263`, a proper rank-2
progression in `Bohr(Γ,ρ)` of size `≥ (ρ/(4π))²·N`). -/
theorem rankTwo263 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρa ρb ρ : ℝ}
    (hρa : 0 ≤ ρa) (hN : 2 ≤ N) (hΓ : 1 ≤ Γ.card)
    (hstep : ∀ (c : Fin 1 → ZMod N) (L : Fin 1 → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρa) →
      OneStep263 (N := N) (r := 1) Γ ρa ρb ρ c L) :
    ProdDirichlet263 (N := N) (r := 2) Γ ρ := by
  obtain ⟨c, L, _ell, _ell0, hLpos, _hL0, _hell_le, _hell_lt, hinj, hcont,
    _hbound⟩ := rankOne_gap263 hρa hN hΓ
  obtain ⟨y, L', hL'pos, hsep, hy, hρ, hnum⟩ := hstep c L hLpos hinj hcont
  exact prodDirichlet_succ263 hLpos hinj hcont hL'pos hsep hy hρ hnum

/-- The full induction, conditional on the one-step input at every
rank and a rank-1 product bound at radius `σ 1`: for every
`r ≥ 1`, a proper rank-`r` GAP in `Bohr(Γ,σ r)` with product
`≥ (σ r/(2πr))ʳ·N`.  (Radii `σ` are abstract: e.g. any sequence
with `σ(r+1)` split as `σ r + σb r`.  Closing Prop 7.7 at radius
`ρ` and rank `R` needs `σ R = ρ` (or `σ R ≤ ρ` plus monotonicity
of the target bound in the radius) and the rank-1 base with the
paper constants — see report.) -/
theorem prodDirichlet_iterate263 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ σb : ℕ → ℝ}
    (hbase : ProdDirichlet263 (N := N) (r := 1) Γ (σ 1))
    (hstep : ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStep263 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L) :
    ∀ r, 1 ≤ r → ProdDirichlet263 (N := N) (r := r) Γ (σ r) := by
  have key : ∀ k, ProdDirichlet263 (N := N) (r := 1 + k) Γ (σ (1 + k)) := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
        have h := prodDirichlet_succ_of_onestep263 ih
          (fun c L hp hi hc => hstep (1 + k) c L hp hi hc)
        have e : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [e]
        exact h
  intro r hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
  rw [hk]
  exact key k

/-! ## §3. Padding `r → r+1` (the paper's `|Γ| ≤ r`) -/

/-- The target bound `(ρ/(2π(r+1)))^(r+1)` is `≤ (ρ/(2πr))^r` for
`0 ≤ ρ ≤ 2π`, `r ≥ 1` (write `t = ρ/(2π) ≤ 1`:
`(t/(r+1))^(r+1) = (t/(r+1))^r·(t/(r+1)) ≤ (t/r)^r·1`). -/
theorem target_succ_le263 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 2 * Real.pi)
    {r : ℕ} (hr : 1 ≤ r) :
    (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) ≤
      (ρ / (2 * Real.pi * (r : ℝ))) ^ r := by
  set t : ℝ := ρ / (2 * Real.pi) with htdef
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht0 : 0 ≤ t := div_nonneg hρ0 hπ.le
  have ht1 : t ≤ 1 := (div_le_one hπ).mpr hρle
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have heq1 : ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ)) = t / ((r : ℝ) + 1) := by
    rw [htdef]
    push_cast
    rw [div_div]
  have heq2 : ρ / (2 * Real.pi * (r : ℝ)) = t / (r : ℝ) := by
    rw [htdef, div_div]
  rw [heq1, heq2]
  have hdiv_le : t / ((r : ℝ) + 1) ≤ t / (r : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hrR]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0
  have hlast_le : t / ((r : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hdiv_nn : 0 ≤ t / ((r : ℝ) + 1) := div_nonneg ht0 (by linarith)
  calc (t / ((r : ℝ) + 1)) ^ (r + 1)
      = (t / ((r : ℝ) + 1)) ^ r * (t / ((r : ℝ) + 1)) := pow_succ _ _
    _ ≤ (t / (r : ℝ)) ^ r * 1 :=
        mul_le_mul (pow_le_pow_left₀ hdiv_nn hdiv_le r) hlast_le hdiv_nn
          (pow_nonneg (div_nonneg ht0 hrR.le) r)
    _ = (t / (r : ℝ)) ^ r := mul_one _

/-- **Padding is unconditional**: from `ProdDirichlet263` at rank
`r` (same `Γ, ρ`) to rank `r+1`, with the trivial step `(y,L') =
(0,1)`.  Hence (iterating) rank `d = |Γ|` implies every rank
`r ≥ d` — the paper's `|Γ| ≤ r` hypothesis. -/
theorem prodDirichlet_succ_pad263 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 2 * Real.pi) (hr : 1 ≤ r)
    (h : ProdDirichlet263 (N := N) (r := r) Γ ρ) :
    ProdDirichlet263 (N := N) (r := r + 1) Γ ρ := by
  obtain ⟨c, L, hLpos, hinj, hcont, hprod⟩ := h
  refine prodDirichlet_succ263 (y := (0 : ZMod N)) (L' := 1) (ρb := 0)
    hLpos hinj hcont (by norm_num) ?_ ?_ (by simp) ?_
  · intro x x' j j' _ _ hj hj' _
    omega
  · intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp only [zero_smul]
    exact zero_mem_bohrSet le_rfl
  · calc (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ)
        ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (target_succ_le263 hρ0 hρle hr)
            (Nat.cast_nonneg _)
      _ ≤ (∏ i, (L i : ℝ)) * ((1 : ℕ) : ℝ) := by
          simpa using hprod

/-- **KM Prop 7.7, conditional closure**: given the rank-1 product
base and the one-step input at every rank (radii `σ`), every rank
`R ≥ 1` admits a proper progression in `Bohr(Γ,σ R)` of size
`≥ (σ R/(2πR))ᴿ·N`.  The two hypotheses are exactly the unproved
analytic inputs (Minkowski content); everything else —
properness, containment, product bound, size — is proved above. -/
theorem prop77_of_oneSteps263 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {σ σb : ℕ → ℝ}
    (hbase : ProdDirichlet263 (N := N) (r := 1) Γ (σ 1))
    (hstep : ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStep263 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L) :
    ∀ R, 1 ≤ R →
      ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin R → ZMod N) (L : Fin R → ℕ),
        P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ (σ R) ∧
        (∀ i, 0 < L i) ∧
        (σ R / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) ≤ (P.card : ℝ) :=
  fun R hR => prop77_of_prodDirichlet263
    (prodDirichlet_iterate263 hbase hstep R hR)

end Erdos787Analytic.Sub289Km77

#print axioms Erdos787Analytic.Sub289Km77.dirichletSteps77_unfold263
#print axioms Erdos787Analytic.Sub289Km77.prodDirichlet263_of_dirichletSteps77
#print axioms Erdos787Analytic.Sub289Km77.prop77_of_prodDirichlet263
#print axioms Erdos787Analytic.Sub289Km77.not_dirichletSteps77_of_neg263
#print axioms Erdos787Analytic.Sub289Km77.exists_step_box263
#print axioms Erdos787Analytic.Sub289Km77.exists_step_floor263
#print axioms Erdos787Analytic.Sub289Km77.rankOne_gap263
#print axioms Erdos787Analytic.Sub289Km77.injOn_snoc263
#print axioms Erdos787Analytic.Sub289Km77.gapEval_snoc_mem_bohr263
#print axioms Erdos787Analytic.Sub289Km77.prodDirichlet_succ263
#print axioms Erdos787Analytic.Sub289Km77.prodDirichlet_succ_of_onestep263
#print axioms Erdos787Analytic.Sub289Km77.rankTwo263
#print axioms Erdos787Analytic.Sub289Km77.prodDirichlet_iterate263
#print axioms Erdos787Analytic.Sub289Km77.prop77_of_oneSteps263
#print axioms Erdos787Analytic.Sub289Km77.target_succ_le263
#print axioms Erdos787Analytic.Sub289Km77.prodDirichlet_succ_pad263
