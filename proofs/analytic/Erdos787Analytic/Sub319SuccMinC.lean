import Erdos787Analytic.Sub308Mink2
import Erdos787Analytic.Sub297OneStep
import Erdos787Analytic.Sub302KmAssembly

/-!
# Sub269: C-constant successive minima adapted to Prop 7.7

Scratch only: `C:\Temp\opencode\sub269_succminC.lean`
(+ report `C:\Temp\opencode\sub269_succminC.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.

## Reading notes (verbatim fields, see report for line refs)

* Sub308 already has the C-structure: `SuccMinData264C266` (Sub308Mink2.lean
  :1601-1614, fields identical to Sub297 `SuccMinData264` except
  `hprodC : ∏ j, lam j ≤ 2^(d-1) * N^(d-1)`), the existence theorem
  `exists_succMinData264C266` (:1616-1618, hypotheses `Γ.Nonempty` +
  primitivity `∃ γ ∈ Γ, addOrderOf γ = N`), and the corrected product bound
  `prod_succLen_ge266C` (:1665-1668). §1 below mirrors that structure as
  `SuccMinDataC269` with conversions, so the ported §2 theorems are stated
  for the 269 structure as assigned.
* Sub302 has no top-level `Prop77Gap810` field. The consumed Prop-7.7 shape
  is the second `∀`-argument of the `hB3stage3` field of `KmInputs265`
  (Sub302KmAssembly.lean:302-310):
  ```
  ∀ {Nmon} [NeZero Nmon] {Γc} {R} {ρ0}, Γc.Nonempty →
    (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R → 0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ P a c L, P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2πR))^R · Nmon ≤ #P
  ```
  i.e. the SAME `ρ0` in containment and in the size bound, with exactly the
  `2π` base. In `step265` it is supplied as `h77` (Sub302:968-980) from the
  `hSuccMin` field (:180-182, exact `SuccMinData264`) via Sub297
  `prop77_of_succMin264`.
* Sub294 `Prop77Gap810` (Sub294Km810.lean:503-509) is
  `ProdDirichlet263 (r:=1) Γ (σ 1) ∧ ∀ r c L, … → OneStep263 Γ (σ r) (σb r)
  (σ (r+1)) c L`, where `ProdDirichlet263` (Sub289Km77.lean:104-110) and
  `OneStep263` (:348-353) carry the exact `(ρ/(2πr))^r·N` product bounds.
  §4 defines the C-analogues and shows the loss is `2^(r-1)` (resp. `2^r`
  for the one-step at rank `r+1`); at rank 1 the loss is `2^0 = 1`.

## What is proved here

* §1 `SuccMinDataC269` + conversions to/from Sub308 `SuccMinData264C266` +
  `exists_succMinDataC269` (wrapping Sub308, primitivity verbatim).
* §2 ports of Sub297 `nsmul_step_mem_bohr264`, `gapEval_mem_bohr264`,
  `injOn_succMin264` (proofs never use `hprod`, so they port unchanged);
  `prod_succLen_ge269C` reuses Sub308 `prod_succLen_ge266C` via the §1
  conversion: `∏ L_j ≥ (ρ/(2πd))^d·N/2^(d-1)`.
* §3 `ProdDirichletC269`, padding `r → r+1` (trivial step `(0,1)`, using
  Sub289 `target_succ_le263`: the C-bound at `r+1` is `≤` the C-bound at
  `r`), and Prop 7.7 C-form `prop77C269`: for every primitive nonempty
  `Γ ⊆ AddChar (ZMod N) ℂ`, `R ≥ #Γ`, `0 ≤ ρ ≤ 1`, a proper GAP
  `P ⊆ Bohr(Γ,ρ)` with `#P ≥ (ρ/(2πR))^R·N/2^(R-1)`.
* §4 loss accounting: `c_bound_eq269`
  `(ρ/(2πd))^d·N/2^(d-1) = 2·(ρ/(4πd))^d·N` (`d ≥ 1`), hence the C-form
  proves the Sub302 field shape with `4π` in place of `2π`
  (`prop77Field4π269`), but NOT the verbatim Sub302 field:
  `c_bound_lt_exact269` (`d ≥ 2`, `ρ > 0`, `N > 0`) shows the two size
  bounds differ strictly, and `c_bound_not_exact269` exhibits a value
  satisfying the C-bound and violating the exact bound. Also
  `OneStepC269` + prefix one-step `onestepC_of_succMinC269` (the only form
  in which successive minima give a one-step; the `∀`-GAP form of
  Sub294 `Prop77Gap810` is not proved — same flaw as the exact version,
  Sub297OneStep.lean:35-39), and `hprodC_bound_not_exact269` (the C product
  bound does not imply Sub297 `hprod`, so `hSuccMin` in Sub302 cannot be
  filled by Sub308 data).
* §5 primitivity/ambient: the C existence theorem needs exactly
  `Γ.Nonempty` + `(∃ γ ∈ Γ, addOrderOf γ = N)`, matching Sub302 `hSuccMin`
  (:180-182) and the `h77` argument (:303-304) — at the single-cyclic
  ambient `ZMod N`. The product ambient `∀ i, ZMod (Ns' i)` of stage 3
  (Sub302:252-254) is NOT covered: transport needs CRT
  (`ZMod (∏ Ns' i) ≃ ∏ ZMod (Ns' i)` for distinct primes, cf. Sub302:152-155)
  and, after transport, primitivity means a character of order `∏ Ns' i`
  in the transported `Γ`; the `hEx73` field (:211-215) states no
  primitivity clause for its `Γ`, so this is an obligation of the B3
  discharger, not discharged in-tree. See report.
-/

open Erdos787Analytic Erdos787Analytic.Sub297OneStep Erdos787Analytic.Sub308Mink2
  Erdos787Analytic.Sub289Km77 Erdos787Analytic.Sub285Km7

namespace Erdos787Analytic.Sub319SuccMinC

/-! ## §1. The C-structure (mirrors Sub308 `SuccMinData264C266` verbatim) -/

/-- Successive-minima data with the `2^(d-1)`-corrected product bound.
Fields are verbatim those of Sub297 `SuccMinData264`, except `hprodC`
(= Sub308 `SuccMinData264C266`, Sub308Mink2.lean:1601-1614). -/
structure SuccMinDataC269 {N : ℕ} [NeZero N] (d : ℕ)
    (Γ : Finset (AddChar (ZMod N) ℂ)) where
  v : Fin d → ↥Γ → ℤ
  t : Fin d → ZMod N
  lam : Fin d → ℝ
  hdpos : 1 ≤ d
  hdcard : d = Γ.card
  hlampos : ∀ j, 0 < lam j
  hnorm : ∀ j (γ : ↥Γ), |(v j γ : ℝ)| ≤ lam j
  hli : ∀ m : Fin d → ℤ, (∀ γ : ↥Γ, ∑ j, m j * v j γ = 0) → ∀ j, m j = 0
  hstepbohr : ∀ j, t j ∈ bohrSet Γ (2 * Real.pi * lam j / (N : ℝ))
  hcong : ∀ m : Fin d → ℤ, ∑ j, m j • t j = 0 →
    ∀ γ : ↥Γ, (N : ℤ) ∣ ∑ j, m j * v j γ
  hprodC : ∏ j, lam j ≤ (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)

/-- The 269 C-structure is definitionally Sub308's `SuccMinData264C266`. -/
def SuccMinDataC269.to266C {N : ℕ} [NeZero N] {d : ℕ}
    {Γ : Finset (AddChar (ZMod N) ℂ)} (data : SuccMinDataC269 d Γ) :
    SuccMinData264C266 d Γ where
  v := data.v
  t := data.t
  lam := data.lam
  hdpos := data.hdpos
  hdcard := data.hdcard
  hlampos := data.hlampos
  hnorm := data.hnorm
  hli := data.hli
  hstepbohr := data.hstepbohr
  hcong := data.hcong
  hprodC := data.hprodC

/-- Inverse conversion. -/
def SuccMinDataC269.of266C {N : ℕ} [NeZero N] {d : ℕ}
    {Γ : Finset (AddChar (ZMod N) ℂ)} (data : SuccMinData264C266 d Γ) :
    SuccMinDataC269 d Γ where
  v := data.v
  t := data.t
  lam := data.lam
  hdpos := data.hdpos
  hdcard := data.hdcard
  hlampos := data.hlampos
  hnorm := data.hnorm
  hli := data.hli
  hstepbohr := data.hstepbohr
  hcong := data.hcong
  hprodC := data.hprodC

/-- Existence of C-successive-minima data: Sub308
`exists_succMinData264C266` transported. Hypotheses (nonemptiness +
primitivity `∃ γ ∈ Γ, addOrderOf γ = N`) are verbatim those needed by
Sub308 and by Sub302's `hSuccMin`/`h77` fields. -/
theorem exists_succMinDataC269 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} (hΓne : Γ.Nonempty)
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinDataC269 Γ.card Γ) := by
  obtain ⟨data⟩ := exists_succMinData264C266 hΓne hprim
  exact ⟨SuccMinDataC269.of266C data⟩

/-! ## §2. Ports of Sub297: containment, properness, product bound -/

/-- Port of Sub297 `nsmul_step_mem_bohr264` (proof does not use `hprod`). -/
theorem nsmul_step_mem_bohr269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ : 0 ≤ ρ) (j : Fin d) (n : ℕ)
    (hn : n ≤ ⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊) :
    n • data.t j ∈ bohrSet Γ (ρ / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlam : 0 < data.lam j := data.hlampos j
  have hden : (0 : ℝ) ≤ 2 * Real.pi * (d : ℝ) * data.lam j :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      hdR.le) hlam.le
  have ha0 : (0 : ℝ) ≤ ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j) :=
    div_nonneg (mul_nonneg hρ hNposR.le) hden
  have hnR : (n : ℝ) ≤ ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j) :=
    le_trans (by exact_mod_cast hn) (Nat.floor_le ha0)
  have hw : (0 : ℝ) ≤ 2 * Real.pi * data.lam j / (N : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      hlam.le) hNposR.le
  have hrad : (n : ℝ) * (2 * Real.pi * data.lam j / (N : ℝ)) ≤ ρ / (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hnR hw
    have heq : (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)) *
        (2 * Real.pi * data.lam j / (N : ℝ)) = ρ / (d : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := hNposR.ne'
      have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
      have hlam0 : data.lam j ≠ 0 := hlam.ne'
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rwa [heq] at hmul
  exact bohrSet_mono hrad (nsmul_mem_bohrSet hw (data.hstepbohr j) n)

/-- Port of Sub297 `gapEval_mem_bohr264`: containment in `Bohr(Γ, ρ)`
(does not use `hprod`). -/
theorem gapEval_mem_bohr269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ : 0 ≤ ρ)
    {u : Fin d → ℕ} (hu : u ∈ gapBox262 (succLen264 N ρ data.lam)) :
    gapEval262 data.t u ∈ bohrSet Γ ρ := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  rw [mem_gapBox262] at hu
  have hterm : ∀ j ∈ Finset.univ, (u j) • data.t j ∈ bohrSet Γ (ρ / (d : ℝ)) := by
    intro j _
    apply nsmul_step_mem_bohr269 data hρ j (u j)
    have hj : u j < ⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ + 1 :=
      hu j
    exact Nat.lt_succ_iff.mp hj
  have hsum : (∑ j ∈ Finset.univ, u j • data.t j) ∈
      bohrSet Γ ((Finset.univ.card : ℝ) * (ρ / (d : ℝ))) :=
    @sum_mem_bohrSet (ZMod N) _ _ _ Γ (Fin d) _ Finset.univ
      (fun j => u j • data.t j) (ρ / (d : ℝ)) hterm
  have hcard : (((Finset.univ : Finset (Fin d)).card : ℝ) * (ρ / (d : ℝ))) = ρ := by
    have hc : ((Finset.univ : Finset (Fin d)).card : ℝ) = (d : ℝ) := by simp
    rw [hc]
    exact mul_div_cancel₀ ρ hdR.ne'
  rw [hcard] at hsum
  exact hsum

/-- Port of Sub297 `injOn_succMin264`: properness (does not use `hprod`;
uses `hcong`, `hnorm`, `hli` and `ρ ≤ 1`). -/
theorem injOn_succMin269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Set.InjOn (gapEval262 data.t) ↑(gapBox262 (succLen264 N ρ data.lam)) := by
  intro x hx x' hx' heq
  have hxbox : x ∈ gapBox262 (succLen264 N ρ data.lam) := Finset.mem_coe.mp hx
  have hx'box : x' ∈ gapBox262 (succLen264 N ρ data.lam) := Finset.mem_coe.mp hx'
  rw [mem_gapBox262] at hxbox hx'box
  set m : Fin d → ℤ := fun j => (x j : ℤ) - (x' j : ℤ) with hmdef
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have ha0 : ∀ j, (0 : ℝ) ≤ ρ * (N : ℝ) /
      (2 * Real.pi * (d : ℝ) * data.lam j) := by
    intro j
    apply div_nonneg (mul_nonneg hρ0 hNposR.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      hdR.le) (data.hlampos j).le
  have hsum0 : ∑ j, m j • data.t j = 0 := by
    have h1 : ∀ j, m j • data.t j = x j • data.t j - x' j • data.t j := by
      intro j
      have hmj : m j = (x j : ℤ) - (x' j : ℤ) := rfl
      rw [hmj, sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have hmle : ∀ j, |(m j : ℝ)| ≤ ρ * (N : ℝ) /
      (2 * Real.pi * (d : ℝ) * data.lam j) := by
    intro j
    have hxlt : x j < ⌊ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ + 1 := hxbox j
    have hx'lt : x' j < ⌊ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ + 1 := hx'box j
    have hxle : x j ≤ ⌊ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ :=
      Nat.lt_succ_iff.mp hxlt
    have hx'le : x' j ≤ ⌊ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ :=
      Nat.lt_succ_iff.mp hx'lt
    have hfloorR : (⌊ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) ≤ ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j) :=
      Nat.floor_le (ha0 j)
    have hmabs : |(m j : ℝ)| ≤
        (⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) := by
      have hx0 : (0 : ℝ) ≤ (x j : ℝ) := Nat.cast_nonneg _
      have hx'0 : (0 : ℝ) ≤ (x' j : ℝ) := Nat.cast_nonneg _
      have hxR : (x j : ℝ) ≤
          (⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) := by
        exact_mod_cast hxle
      have hx'R : (x' j : ℝ) ≤
          (⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) := by
        exact_mod_cast hx'le
      have hmR : (m j : ℝ) = (x j : ℝ) - (x' j : ℝ) := by
        simp [hmdef]
      rw [hmR, abs_le]
      constructor <;> linarith
    exact le_trans hmabs hfloorR
  have hterm : ∀ j, |(m j : ℝ)| * data.lam j ≤
      ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ)) := by
    intro j
    have hlam : 0 < data.lam j := data.hlampos j
    have heq : (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)) *
        data.lam j = ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ)) := by
      have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
      have hlam0 : data.lam j ≠ 0 := hlam.ne'
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    calc |(m j : ℝ)| * data.lam j
        ≤ (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)) *
            data.lam j :=
          mul_le_mul_of_nonneg_right (hmle j) hlam.le
      _ = ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ)) := heq
  have hcoord : ∀ γ : ↥Γ, ∑ j, m j * data.v j γ = 0 := by
    intro γ
    have hdvd : (N : ℤ) ∣ ∑ j, m j * data.v j γ := data.hcong m hsum0 γ
    have hboundR : |((∑ j, m j * data.v j γ : ℤ) : ℝ)| < (N : ℝ) := by
      have h1 : |((∑ j, m j * data.v j γ : ℤ) : ℝ)| ≤
          ∑ j, |(m j : ℝ)| * data.lam j := by
        have hcast : ((∑ j, m j * data.v j γ : ℤ) : ℝ) =
            ∑ j, (m j : ℝ) * (data.v j γ : ℝ) := by
          simp [Int.cast_sum, Int.cast_mul]
        rw [hcast]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (data.hnorm j γ) (abs_nonneg _)
      have h2 : ∑ j, |(m j : ℝ)| * data.lam j ≤
          ρ * (N : ℝ) / (2 * Real.pi) := by
        calc ∑ j, |(m j : ℝ)| * data.lam j
            ≤ ∑ _j : Fin d, ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ)) :=
              Finset.sum_le_sum (fun j _ => hterm j)
          _ = (d : ℝ) * (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ))) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ρ * (N : ℝ) / (2 * Real.pi) := by
              have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
              have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
              field_simp
      have h3 : ρ * (N : ℝ) / (2 * Real.pi) < (N : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc ρ * (N : ℝ) ≤ (N : ℝ) := by
              have h := mul_le_mul_of_nonneg_right hρ1 hNposR.le
              simpa using h
          _ < (N : ℝ) * (2 * Real.pi) := by
              have h := mul_lt_mul_of_pos_left
                (show (1 : ℝ) < 2 * Real.pi by
                  linarith [Real.pi_gt_three]) hNposR
              simpa using h
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    have hnatlt : (∑ j, m j * data.v j γ).natAbs < N := by
      have hR : (((∑ j, m j * data.v j γ).natAbs : ℕ) : ℝ) < (N : ℝ) := by
        simpa using hboundR
      exact_mod_cast hR
    have hdvdNat : (N : ℕ) ∣ (∑ j, m j * data.v j γ).natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h
    have hzeroNat : (∑ j, m j * data.v j γ).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvdNat hnatlt
    exact Int.natAbs_eq_zero.mp hzeroNat
  have hm0 : ∀ j, m j = 0 := data.hli m hcoord
  funext j
  have hj0 : (x j : ℤ) - (x' j : ℤ) = 0 := hm0 j
  have hjeq : (x j : ℤ) = (x' j : ℤ) := sub_eq_zero.mp hj0
  exact_mod_cast hjeq

/-- C-version of Sub297 `prod_succLen_ge264`: reuses Sub308
`prod_succLen_ge266C` via the §1 conversion. The loss is exactly the
factor `2^(d-1)` in the denominator. -/
theorem prod_succLen_ge269C {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ : 0 ≤ ρ) :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1) ≤
      ∏ j, (succLen264 N ρ data.lam j : ℝ) :=
  prod_succLen_ge266C data.to266C hρ

/-! ## §3. Prop 7.7 in C-form -/

/-- C-analogue of Sub289 `ProdDirichlet263`: same properness/containment,
product bound weakened by `2^(r-1)`. -/
def ProdDirichletC269 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) : Prop :=
  ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
    (∀ i, 0 < L i)
      ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
      ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
      ∧ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (r - 1)
          ≤ ∏ i, (L i : ℝ)

/-- C-ProdDirichlet at rank `d` from C-successive-minima data. -/
theorem prodDirichletC_of_succMinC269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ProdDirichletC269 (N := N) (r := d) Γ ρ :=
  ⟨data.t, succLen264 N ρ data.lam, fun j => succLen264_pos j,
    injOn_succMin269 data hρ0 hρ1,
    fun _u hu => gapEval_mem_bohr269 data hρ0 hu,
    prod_succLen_ge269C data hρ0⟩

/-- The C-target bound is monotone under padding: exact bound at `r+1`
(`≤` exact bound at `r` by Sub289 `target_succ_le263`) divided by the
larger `2^r`. -/
theorem c_bound_succ_le269 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 2 * Real.pi)
    {r : ℕ} (hr : 1 ≤ r) {N : ℕ} :
    (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ) / (2 : ℝ) ^ r
      ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (r - 1) := by
  have htarget := target_succ_le263 hρ0 hρle hr
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hbase_nn : (0 : ℝ) ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r := by
    apply pow_nonneg
    apply div_nonneg hρ0
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    positivity
  have h1 : (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ)
      ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) :=
    mul_le_mul_of_nonneg_right htarget hNnn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have hle2 : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
  have h2 : (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ r
      ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (r - 1) :=
    div_le_div_of_nonneg_left (mul_nonneg hbase_nn hNnn) h2pos hle2
  have h3 : (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ)
        / (2 : ℝ) ^ r
      ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ r :=
    div_le_div_of_nonneg_right h1 (by positivity)
  exact le_trans h3 h2

/-- Padding `r → r+1` for the C-form (trivial step `(y,L') = (0,1)`,
as in Sub289 `prodDirichlet_succ_pad263`; the C-bound only gets weaker). -/
theorem prodDirichletC_succ_pad269 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 2 * Real.pi) (hr : 1 ≤ r)
    (h : ProdDirichletC269 (N := N) (r := r) Γ ρ) :
    ProdDirichletC269 (N := N) (r := r + 1) Γ ρ := by
  obtain ⟨c, L, hLpos, hinj, hcont, hprod⟩ := h
  refine ⟨Fin.snoc c 0, Fin.snoc L 1, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro i
      simpa [Fin.snoc_castSucc] using hLpos i
  · apply injOn_snoc263 hinj
    intro x x' j j' _ _ hj hj' _
    omega
  · apply gapEval_snoc_mem_bohr263 (ρb := 0) (by simp) hcont
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp only [zero_smul]
    exact zero_mem_bohrSet le_rfl
  · rw [prod_snoc263]
    simp only [Nat.cast_one, mul_one]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    exact le_trans (c_bound_succ_le269 hρ0 hρle hr) hprod

/-- Padding `d → R ≥ d` for the C-form, from successive-minima data. -/
theorem prodDirichletC_pad_of_succMinC269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {R : ℕ} (hR : Γ.card ≤ R) :
    ProdDirichletC269 (N := N) (r := R) Γ ρ := by
  have hρle : ρ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three, hρ1]
  have hdle : d ≤ R := by rw [data.hdcard]; exact hR
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdle
  have key : ∀ k, ProdDirichletC269 (N := N) (r := d + k) Γ ρ := by
    intro k
    induction k with
    | zero =>
        simpa using prodDirichletC_of_succMinC269 data hρ0 hρ1
    | succ k ih =>
        have h1 : 1 ≤ d + k := by have := data.hdpos; omega
        have h := prodDirichletC_succ_pad269 hρ0 hρle h1 ih
        have e : d + (k + 1) = (d + k) + 1 := by ring
        rw [e]
        exact h
  rw [hk]
  exact key k

/-- Prop 7.7 conclusion from C-ProdDirichlet (proof as Sub289
`prop77_of_prodDirichlet263`, with the C size bound). -/
theorem prop77C_of_prodDirichletC269 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hDir : ProdDirichletC269 (N := N) (r := r) Γ ρ) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin r → ZMod N) (L : Fin r → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (r - 1)
        ≤ (P.card : ℝ) := by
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

/-- **Prop 7.7, C-form at rank `d = #Γ`** (the form of assignment item 3):
proper GAP `P ⊆ Bohr(Γ,ρ)` with `#P ≥ (ρ/(2πd))^d·N/2^(d-1)`. -/
theorem prop77C_at_card269 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hΓne : Γ.Nonempty) (hprim : ∃ γ ∈ Γ, addOrderOf γ = N)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin Γ.card → ZMod N)
      (L : Fin Γ.card → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (ρ / (2 * Real.pi * (Γ.card : ℝ))) ^ Γ.card * (N : ℝ)
        / (2 : ℝ) ^ (Γ.card - 1) ≤ (P.card : ℝ) := by
  obtain ⟨data⟩ := exists_succMinDataC269 hΓne hprim
  have h := prop77C_of_prodDirichletC269
    (prodDirichletC_of_succMinC269 data hρ0 hρ1)
  rw [data.hdcard] at h
  exact h

/-- **Prop 7.7, C-form at every padded rank `R ≥ #Γ`** — the Sub302
`h77` shape (Sub302KmAssembly.lean:968-977) with the size bound weakened
by exactly `2^(R-1)`. -/
theorem prop77C269 : ∀ {Nmon : ℕ} [NeZero Nmon]
    {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon)
      (c : Fin R → ZMod Nmon) (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) / (2 : ℝ) ^ (R - 1)
        ≤ (P.card : ℝ) := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨data⟩ := exists_succMinDataC269 hΓcne hprim
  exact prop77C_of_prodDirichletC269
    (prodDirichletC_pad_of_succMinC269 data hρ0nn hρ1le hcardle)

/-! ## §3b. Fixed-loss padding (denominator frozen at `2^(d-1)`) -/

/-- C-ProdDirichlet with the loss denominator frozen at the initial rank
`d0` (instead of the current rank): padding with trivial steps does not
change the product, and the exact target only shrinks
(Sub289 `target_succ_le263`), so the fixed loss `2^(d0-1)` persists at
every padded rank. This is stronger than §3's `2^(R-1)` when `R > d0`. -/
def ProdDirichletCFixed269 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) (d0 : ℕ) : Prop :=
  ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
    (∀ i, 0 < L i)
      ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
      ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
      ∧ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (d0 - 1)
          ≤ ∏ i, (L i : ℝ)

theorem prodDirichletCFixed_of_succMinC269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ProdDirichletCFixed269 (N := N) (r := d) Γ ρ d :=
  ⟨data.t, succLen264 N ρ data.lam, fun j => succLen264_pos j,
    injOn_succMin269 data hρ0 hρ1,
    fun _u hu => gapEval_mem_bohr269 data hρ0 hu,
    prod_succLen_ge269C data hρ0⟩

theorem prodDirichletCFixed_succ_pad269 {N r d0 : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρle : ρ ≤ 2 * Real.pi) (hr : 1 ≤ r)
    (h : ProdDirichletCFixed269 (N := N) (r := r) Γ ρ d0) :
    ProdDirichletCFixed269 (N := N) (r := r + 1) Γ ρ d0 := by
  obtain ⟨c, L, hLpos, hinj, hcont, hprod⟩ := h
  refine ⟨Fin.snoc c 0, Fin.snoc L 1, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro i
      simpa [Fin.snoc_castSucc] using hLpos i
  · apply injOn_snoc263 hinj
    intro x x' j j' _ _ hj hj' _
    omega
  · apply gapEval_snoc_mem_bohr263 (ρb := 0) (by simp) hcont
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp only [zero_smul]
    exact zero_mem_bohrSet le_rfl
  · rw [prod_snoc263]
    simp only [Nat.cast_one, mul_one]
    have htarget := target_succ_le263 hρ0 hρle hr
    have h1 : (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ)
        ≤ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) :=
      mul_le_mul_of_nonneg_right htarget (Nat.cast_nonneg _)
    exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) hprod

theorem prodDirichletCFixed_pad_of_succMinC269 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {R : ℕ} (hR : Γ.card ≤ R) :
    ProdDirichletCFixed269 (N := N) (r := R) Γ ρ d := by
  have hρle : ρ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three, hρ1]
  have hdle : d ≤ R := by rw [data.hdcard]; exact hR
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdle
  have key : ∀ k, ProdDirichletCFixed269 (N := N) (r := d + k) Γ ρ d := by
    intro k
    induction k with
    | zero =>
        simpa using prodDirichletCFixed_of_succMinC269 data hρ0 hρ1
    | succ k ih =>
        have h1 : 1 ≤ d + k := by have := data.hdpos; omega
        have h := prodDirichletCFixed_succ_pad269 hρ0 hρle h1 ih
        have e : d + (k + 1) = (d + k) + 1 := by ring
        rw [e]
        exact h
  rw [hk]
  exact key k

/-- Prop 7.7 conclusion from fixed-loss C-ProdDirichlet. -/
theorem prop77CFixed_of_prodDirichletCFixed269 {N r d0 : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hDir : ProdDirichletCFixed269 (N := N) (r := r) Γ ρ d0) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin r → ZMod N) (L : Fin r → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
      (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) / (2 : ℝ) ^ (d0 - 1)
        ≤ (P.card : ℝ) := by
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

/-- **Prop 7.7, C-form with fixed loss at every padded rank `R ≥ #Γ`**:
`#P ≥ (ρ/(2πR))^R·N/2^(#Γ-1)`. Log₂-loss `(#Γ-1)` independent of `R`. -/
theorem prop77C269_fixed : ∀ {Nmon : ℕ} [NeZero Nmon]
    {Γc : Finset (AddChar (ZMod Nmon) ℂ)} {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon)
      (c : Fin R → ZMod Nmon) (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (2 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ)
        / (2 : ℝ) ^ (Γc.card - 1) ≤ (P.card : ℝ) := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨data⟩ := exists_succMinDataC269 hΓcne hprim
  exact prop77CFixed_of_prodDirichletCFixed269
    (prodDirichletCFixed_pad_of_succMinC269 data hρ0nn hρ1le hcardle)

/-! ## §4. Loss accounting vs the Sub302 field and Sub294 `Prop77Gap810` -/

/-- The C-bound reshaped: `(ρ/(2πd))^d·N/2^(d-1) = 2·(ρ/(4πd))^d·N`
(`d ≥ 1`). So the C-form is the exact shape with `4π` for `2π`, times 2. -/
theorem c_bound_eq269 {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} {N : ℕ} :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
      = 2 * ((ρ / (4 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hbase : ρ / (4 * Real.pi * (d : ℝ))
      = (ρ / (2 * Real.pi * (d : ℝ))) / 2 := by
    field_simp
    ring
  have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ]
    ring
  have hne : ((2 : ℝ) ^ (d - 1)) ≠ 0 := by positivity
  rw [hbase]
  simp only [div_pow, h2pow]
  field_simp [hne]

/-- The C-bound is strictly below the exact bound when `d ≥ 2`, `ρ > 0`,
`0 < N`: the loss `2^(d-1) > 1` is genuine at the level of the bounds. -/
theorem c_bound_lt_exact269 {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {N : ℕ} (hN : 0 < N) :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
      < (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hApos : (0 : ℝ) < (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) := by
    apply mul_pos _ hNposR
    apply pow_pos
    positivity
  have hden1 : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hdenpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  rw [div_lt_iff₀ hdenpos]
  calc (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)
      = (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) * 1 := by ring
    _ < (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) * (2 : ℝ) ^ (d - 1) :=
        mul_lt_mul_of_pos_left hden1 hApos

/-- Arithmetic non-implication: the value `x =` C-bound satisfies the
C-bound and violates the exact Sub302 size bound. (This is a statement
about the two bounds, not about existence of other GAPs.) -/
theorem c_bound_not_exact269 {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {N : ℕ} (hN : 0 < N) :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
        ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
      ∧ ¬ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)
          ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1) :=
  ⟨le_rfl, not_le.mpr (c_bound_lt_exact269 hd hρ hN)⟩

/-- The Sub302 `h77` field shape with `4π` (equivalently: halved radius
in the size expression only; containment is still at `ρ0`, NOT at
`ρ0/2`) — this weakened field IS proved by the C-form. -/
def Prop77Field4π269 : Prop :=
  ∀ {Nmon : ℕ} [NeZero Nmon] {Γc : Finset (AddChar (ZMod Nmon) ℂ)}
    {R : ℕ} {ρ0 : ℝ},
    Γc.Nonempty → (∃ γ ∈ Γc, addOrderOf γ = Nmon) → Γc.card ≤ R →
    0 ≤ ρ0 → ρ0 ≤ 1 →
    ∃ (P : Finset (ZMod Nmon)) (a : ZMod Nmon)
      (c : Fin R → ZMod Nmon) (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧
      P ⊆ bohrSet Γc ρ0 ∧ (∀ i, 0 < L i) ∧
      (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) ≤ (P.card : ℝ)

/-- The `4π` field follows from the C-form via `c_bound_eq269`
(the factor 2 is dropped). -/
theorem prop77Field4π269 : Prop77Field4π269 := by
  intro Nmon _ Γc R ρ0 hΓcne hprim hcardle hρ0nn hρ1le
  obtain ⟨P, a, c, L, hP, hproper, hsub, hLpos, hsize⟩ :=
    prop77C269 hΓcne hprim hcardle hρ0nn hρ1le
  have hR1 : 1 ≤ R := le_trans (Finset.card_pos.mpr hΓcne) hcardle
  have heq := c_bound_eq269 (d := R) hR1 (ρ := ρ0) (N := Nmon)
  have hnn : (0 : ℝ) ≤ (ρ0 / (4 * Real.pi * (R : ℝ))) ^ R * (Nmon : ℝ) := by
    apply mul_nonneg _ (Nat.cast_nonneg _)
    apply pow_nonneg
    apply div_nonneg hρ0nn
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    positivity
  refine ⟨P, a, c, L, hP, hproper, hsub, hLpos, ?_⟩
  rw [heq] at hsize
  linarith [hsize, hnn]

/-- The C product bound does not imply Sub297's exact `hprod`
(`x ≤ 2^(d-1)·N^(d-1)` does not give `x ≤ N^(d-1)`), so Sub308 data
cannot fill Sub302's `hSuccMin` field (`Nonempty (SuccMinData264 _ _)`). -/
theorem hprodC_bound_not_exact269 {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 0 < N) :
    ¬ ∀ x : ℝ, x ≤ (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1) →
      x ≤ (N : ℝ) ^ (d - 1) := by
  intro h
  have hMpos : (0 : ℝ) < (N : ℝ) ^ (d - 1) :=
    pow_pos (by exact_mod_cast hN) _
  have hle := h ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)) le_rfl
  have hden1 : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hle1 : (2 : ℝ) ^ (d - 1) ≤ 1 := by
    have h' : (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)
        ≤ 1 * (N : ℝ) ^ (d - 1) := by simpa using hle
    exact le_of_mul_le_mul_right h' hMpos
  linarith

/-- C-analogue of Sub289 `OneStep263` (Sub294 `Prop77Gap810`'s step):
product bound weakened by `2^r` (rank `r+1` loss `2^((r+1)-1)`). -/
def OneStepC269 {N r : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (ρa ρb ρ : ℝ) (c : Fin r → ZMod N) (L : Fin r → ℕ) : Prop :=
  ∃ (y : ZMod N) (L' : ℕ), 0 < L' ∧ Sep263 c L y L' ∧
    (∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) ∧ ρa + ρb ≤ ρ ∧
    (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ) / (2 : ℝ) ^ r
      ≤ (∏ i, (L i : ℝ)) * (L' : ℝ)

/-- C-analogue of Sub294 `Prop77Gap810`: rank-1 C-base (loss-free,
`2^0 = 1`) + one-step C at every rank, for every GAP. NOT proved here:
successive minima give the one-step only for their own prefixes
(`onestepC_of_succMinC269` below), exactly as in the exact case
(Sub297OneStep.lean:35-39, 478-484). -/
def Prop77GapC810269 {N : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ))
    (σ σb : ℕ → ℝ) : Prop :=
  ProdDirichletC269 (N := N) (r := 1) Γ (σ 1)
    ∧ ∀ r (c : Fin r → ZMod N) (L : Fin r → ℕ),
      (∀ i, 0 < L i) → Set.InjOn (gapEval262 c) ↑(gapBox262 L) →
      (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ (σ r)) →
      OneStepC269 (N := N) (r := r) Γ (σ r) (σb r) (σ (r + 1)) c L

/-- **Corrected one-step, C-form** (port of Sub297
`onestep263_of_succMin264`): for C-data of rank `r+1`, the prefix GAP
extends by the last successive-minimum step, with the C product bound.
This is the true one-step content; the `∀`-GAP form in
`Prop77GapC810269` (and in Sub294 `Prop77Gap810`) is not available. -/
theorem onestepC_of_succMinC269 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinDataC269 (N := N) (r + 1) Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    OneStepC269 (N := N) (r := r) Γ
      ((r : ℝ) * ρ / ((r + 1 : ℕ) : ℝ)) (ρ / ((r + 1 : ℕ) : ℝ)) ρ
      (fun i => data.t i.castSucc)
      (fun i => succLen264 N ρ data.lam i.castSucc) := by
  have hinj := injOn_succMin269 data hρ0 hρ1
  have hsnoc_t : Fin.snoc (fun i : Fin r => data.t i.castSucc)
      (data.t (Fin.last r)) = data.t := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  have hsnoc_L : Fin.snoc (fun i : Fin r => succLen264 N ρ data.lam i.castSucc)
      (succLen264 N ρ data.lam (Fin.last r)) = succLen264 N ρ data.lam := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨data.t (Fin.last r), succLen264 N ρ data.lam (Fin.last r),
    succLen264_pos _, ?_, ?_, ?_, ?_⟩
  · rw [← hsnoc_t, ← hsnoc_L] at hinj
    exact sep263_of_injOn_snoc264 hinj
  · intro j hj
    have hjlt : j < ⌊ρ * (N : ℝ) /
        (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * data.lam (Fin.last r))⌋₊ + 1 := hj
    have hjle : j ≤ ⌊ρ * (N : ℝ) /
        (2 * Real.pi * ((r + 1 : ℕ) : ℝ) * data.lam (Fin.last r))⌋₊ :=
      Nat.lt_succ_iff.mp hjlt
    exact nsmul_step_mem_bohr269 data hρ0 (Fin.last r) j hjle
  · have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos r
    have heq : (r : ℝ) * ρ / ((r + 1 : ℕ) : ℝ) +
        ρ / ((r + 1 : ℕ) : ℝ) = ρ := by
      rw [← add_div,
        show (r : ℝ) * ρ + ρ = ((r + 1 : ℕ) : ℝ) * ρ by push_cast; ring]
      exact mul_div_cancel_left₀ ρ hr1.ne'
    exact le_of_eq heq
  · have hprod := prod_succLen_ge269C data hρ0
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub] at hprod
    have hsplit := prod_snoc263 (fun i : Fin r =>
      succLen264 N ρ data.lam i.castSucc) (succLen264 N ρ data.lam (Fin.last r))
    rw [hsnoc_L] at hsplit
    rw [← hsplit]
    exact hprod

/-! ## §5. Primitivity / ambient bookkeeping (statements only) -/

/-- The primitivity hypothesis in the form used by Sub308/Sub302, with
`Γ.Nonempty` redundant given it (kept to match the Sub302 field shape). -/
theorem nonempty_of_prim269 {N : ℕ} {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) : Γ.Nonempty := by
  obtain ⟨γ, hγ, _⟩ := hprim
  exact ⟨γ, hγ⟩

/-- Variant of `exists_succMinDataC269` with primitivity alone (the
`Γ.Nonempty` hypothesis of the Sub302 fields is then automatic). -/
theorem exists_succMinDataC269_of_prim {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinDataC269 Γ.card Γ) :=
  exists_succMinDataC269 (nonempty_of_prim269 hprim) hprim

end Erdos787Analytic.Sub319SuccMinC

#print axioms Erdos787Analytic.Sub319SuccMinC.exists_succMinDataC269
#print axioms Erdos787Analytic.Sub319SuccMinC.gapEval_mem_bohr269
#print axioms Erdos787Analytic.Sub319SuccMinC.injOn_succMin269
#print axioms Erdos787Analytic.Sub319SuccMinC.prod_succLen_ge269C
#print axioms Erdos787Analytic.Sub319SuccMinC.prop77C269
#print axioms Erdos787Analytic.Sub319SuccMinC.prop77C269_fixed
#print axioms Erdos787Analytic.Sub319SuccMinC.prop77Field4π269
#print axioms Erdos787Analytic.Sub319SuccMinC.c_bound_eq269
#print axioms Erdos787Analytic.Sub319SuccMinC.c_bound_lt_exact269
#print axioms Erdos787Analytic.Sub319SuccMinC.onestepC_of_succMinC269
